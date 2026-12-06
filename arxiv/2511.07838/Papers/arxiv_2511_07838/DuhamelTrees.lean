module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.ElementaryDifferentials
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Duhamel Orbit-Stabilizer Counting and Decorated-Tree B-Series

This module establishes the finite enumeration of planar Duhamel shapes, the exact
orbit-stabilizer multinomial identity relating symmetry factors $S(T)$ to elementary differentials
$\Upsilon(T)$, and the exact equality between the unordered decorated-tree B-series
$U_k^r(t, u_0)$ (`\eqref{genscheme}`) and the unweighted sum over planar Duhamel shapes.

## Main declarations

- `planarShapesOfOrd`, `planarShapesLe`, `erasedShapesOfOrd`, `erasedShapesLe`, `planarFiber`:
  finite enumerations of planar and unordered edge-only Duhamel tree shapes.
- `card_planarFiber_mul_treeSymFactor`: exact orbit-stabilizer identity
  $\#\mathrm{Fiber}(T_0) \cdot S(T_0) = (n_+!\,n_-!)^{|T_0|_{\mathrm{ord}}}$.
- `planarTerm`, `upsilonTreeTerm`, `shapeTerm`, `treeSeries`, `treeSeries_eq_sum_planarTerm`:
  decorated-tree B-series $U_k^r(t, u_0)$ (`\eqref{genscheme}`) and its exact equivalence with
  the unweighted planar Duhamel tree expansion.

## Source correspondence

- Symmetry-factor B-series `\eqref{genscheme}` (`arXiv:2511.07838`, Section 2):
  `treeSeries`, `treeSeries_eq_sum_planarTerm`, `card_planarFiber_mul_treeSymFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Finite shape enumerations and exact orbit-stabilizer multinomial identity -/

/-- Finite set of all planar Duhamel shapes of exact order `m`. -/
noncomputable def planarShapesOfOrd (nPos nNeg : ℕ) : ℕ → Finset (PlanarShape nPos nNeg)
  | 0 => {.single}
  | m + 1 => by
      classical
      let P := (Fintype.piFinset fun (_ : Fin nPos) ↦ Finset.range (m + 1)) ×ˢ
        (Fintype.piFinset fun (_ : Fin nNeg) ↦ Finset.range (m + 1))
      let S := P.filter fun pq ↦ (∑ i, pq.1 i) + (∑ j, pq.2 j) = m
      exact S.attach.biUnion fun pq ↦
        have hpos : ∀ i : Fin nPos, pq.1.1 i < m + 1 := fun i ↦
          Finset.mem_range.mp
            ((Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp pq.2).1).1) i)
        have hneg : ∀ j : Fin nNeg, pq.1.2 j < m + 1 := fun j ↦
          Finset.mem_range.mp
            ((Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp pq.2).1).2) j)
        ((Fintype.piFinset fun i ↦ planarShapesOfOrd nPos nNeg (pq.1.1 i)) ×ˢ
          (Fintype.piFinset fun j ↦ planarShapesOfOrd nPos nNeg (pq.1.2 j))).image
          fun ch ↦ PlanarShape.node ch.1 ch.2
termination_by m => m
decreasing_by
  · exact hpos i
  · exact hneg j

/-- Membership characterization: `π ∈ planarShapesOfOrd nPos nNeg m ↔ π.ord = m`. -/
theorem mem_planarShapesOfOrd {nPos nNeg m : ℕ} {π : PlanarShape nPos nNeg} :
    π ∈ planarShapesOfOrd nPos nNeg m ↔ π.ord = m := by
  classical
  induction m using Nat.strong_induction_on generalizing π with
  | ind m ih =>
    cases m with
    | zero =>
      rw [planarShapesOfOrd]
      cases π with
      | single => simp
      | node _ _ => simp
    | succ m =>
      rw [planarShapesOfOrd, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨⟨p, q⟩, hpq⟩, _, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨⟨posCh, negCh⟩, hch, rfl⟩
        rcases Finset.mem_filter.mp hpq with ⟨hpqP, hsum⟩
        rcases Finset.mem_product.mp hpqP with ⟨hp, hq⟩
        rcases Finset.mem_product.mp hch with ⟨hposCh, hnegCh⟩
        have ho1 : ∀ i, (posCh i).ord = p i := fun i ↦
          (ih (p i) (Finset.mem_range.mp (Fintype.mem_piFinset.mp hp i))).mp
            (Fintype.mem_piFinset.mp hposCh i)
        have ho2 : ∀ j, (negCh j).ord = q j := fun j ↦
          (ih (q j) (Finset.mem_range.mp (Fintype.mem_piFinset.mp hq j))).mp
            (Fintype.mem_piFinset.mp hnegCh j)
        dsimp only at hsum
        simp only [PlanarShape.ord_node, ho1, ho2]; omega
      · intro hord
        cases π with
        | single => simp at hord
        | node posCh negCh =>
          simp only [PlanarShape.ord_node] at hord
          let p : Fin nPos → ℕ := fun i ↦ (posCh i).ord
          let q : Fin nNeg → ℕ := fun j ↦ (negCh j).ord
          have hsum : (∑ i, p i) + (∑ j, q j) = m := by dsimp only [p, q]; omega
          have hp_lt : ∀ i, p i < m + 1 := fun i ↦ by
            have := Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hq_lt : ∀ j, q j < m + 1 := fun j ↦ by
            have := Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega
          have hpq : (p, q) ∈ ((Fintype.piFinset fun (_ : Fin nPos) ↦ Finset.range (m + 1)) ×ˢ
              (Fintype.piFinset fun (_ : Fin nNeg) ↦ Finset.range (m + 1))).filter
              fun pq ↦ (∑ i, pq.1 i) + (∑ j, pq.2 j) = m :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hp_lt i),
               Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (hq_lt j)⟩, hsum⟩
          exact ⟨⟨(p, q), hpq⟩, Finset.mem_attach _ _,
            Finset.mem_image.mpr ⟨(posCh, negCh), Finset.mem_product.mpr
              ⟨Fintype.mem_piFinset.mpr fun i ↦ (ih (p i) (hp_lt i)).mpr rfl,
               Fintype.mem_piFinset.mpr fun j ↦ (ih (q j) (hq_lt j)).mpr rfl⟩, rfl⟩⟩

/-- Finite set of all planar Duhamel shapes of order `≤ r`. -/
noncomputable def planarShapesLe (nPos nNeg r : ℕ) : Finset (PlanarShape nPos nNeg) := by
  classical exact (Finset.range (r + 1)).biUnion (planarShapesOfOrd nPos nNeg)

theorem mem_planarShapesLe {nPos nNeg r : ℕ} {π : PlanarShape nPos nNeg} :
    π ∈ planarShapesLe nPos nNeg r ↔ π.ord ≤ r := by
  classical
  simp only [planarShapesLe, Finset.mem_biUnion, Finset.mem_range, mem_planarShapesOfOrd]
  exact ⟨fun ⟨_, hm, hord⟩ ↦ by omega, fun hle ↦ ⟨π.ord, by omega, rfl⟩⟩

/-- Finite set of unordered edge-only tree shapes of exact order `m` and root parity `a`. -/
noncomputable def erasedShapesOfOrd {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (m : ℕ) :
    Finset (DecTree ι) := by
  classical exact (planarShapesOfOrd nPos nNeg m).image (PlanarShape.toErasedTree a)

/-- Finite set of unordered edge-only tree shapes of order `≤ r` and root parity `a`. -/
noncomputable def erasedShapesLe {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (r : ℕ) :
    Finset (DecTree ι) := by
  classical exact (planarShapesLe nPos nNeg r).image (PlanarShape.toErasedTree a)

/-- Fiber of planar Duhamel shapes of order `m` mapping to a given unordered shape `T₀`. -/
noncomputable def planarFiber {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (m : ℕ)
    (T₀ : DecTree ι) : Finset (PlanarShape nPos nNeg) := by
  classical exact (planarShapesOfOrd nPos nNeg m).filter fun π ↦ π.toErasedTree a = T₀

/-- Membership in `erasedShapesOfOrd`: unordered shapes arising from order-`m` planar shapes. -/
theorem mem_erasedShapesOfOrd {ι : Type*} {nPos nNeg m : ℕ} {a : EdgeParity} {T₀ : DecTree ι} :
    T₀ ∈ erasedShapesOfOrd nPos nNeg a m ↔
      ∃ π ∈ planarShapesOfOrd nPos nNeg m, π.toErasedTree a = T₀ := by
  classical simp [erasedShapesOfOrd]

/-- Membership in `erasedShapesLe`: unordered shapes arising from planar shapes of order `≤ r`. -/
theorem mem_erasedShapesLe {ι : Type*} {nPos nNeg r : ℕ} {a : EdgeParity} {T₀ : DecTree ι} :
    T₀ ∈ erasedShapesLe nPos nNeg a r ↔
      ∃ π ∈ planarShapesLe nPos nNeg r, π.toErasedTree a = T₀ := by
  classical simp [erasedShapesLe]

/-- Membership in `planarFiber`: planar shapes of order `m` mapping to `T₀`. -/
theorem mem_planarFiber {ι : Type*} {nPos nNeg m : ℕ} {a : EdgeParity} {T₀ : DecTree ι}
    {π : PlanarShape nPos nNeg} :
    π ∈ planarFiber nPos nNeg a m T₀ ↔
      π ∈ planarShapesOfOrd nPos nNeg m ∧ π.toErasedTree a = T₀ := by
  classical simp [planarFiber]

private lemma univ_val_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).val =
      (0 : Fin (n + 1)) ::ₘ Finset.univ.val.map Fin.succ := by
  have h : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  rw [h, Finset.insert_val_of_notMem (by simp)]; simp [Finset.map_val]

private lemma map_perm_univ {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset.univ.val.map σ = (Finset.univ : Finset (Fin n)).val := by
  have h : Finset.univ.map σ.toEmbedding = Finset.univ := by ext x; simp
  have hv := congrArg Finset.val h
  simp only [Finset.map_val] at hv
  exact hv

private lemma toErasedTree_node_inj {ι : Type*} {nPos nNeg : ℕ} {a : EdgeParity}
    {pos₁ pos₂ : Fin nPos → PlanarShape nPos nNeg}
    {neg₁ neg₂ : Fin nNeg → PlanarShape nPos nNeg}
    (h : (PlanarShape.node pos₁ neg₁).toErasedTree (ι := ι) a =
      (PlanarShape.node pos₂ neg₂).toErasedTree a) :
    (Finset.univ.val.map fun i ↦ (pos₁ i).toErasedTree (ι := ι) a) =
      (Finset.univ.val.map fun i ↦ (pos₂ i).toErasedTree (ι := ι) a) ∧
    (Finset.univ.val.map fun j ↦ (neg₁ j).toErasedTree (ι := ι) a.flip) =
      (Finset.univ.val.map fun j ↦ (neg₂ j).toErasedTree (ι := ι) a.flip) := by
  simp only [PlanarShape.toErasedTree_node, plantT1_def, plantT2_def] at h
  have hsum : (Finset.univ.val.map fun i ↦ (pos₁ i).toErasedTree (ι := ι) a) +
      (Finset.univ.val.map fun j ↦ (neg₁ j).toErasedTree (ι := ι) a.flip) =
      (Finset.univ.val.map fun i ↦ (pos₂ i).toErasedTree (ι := ι) a) +
      (Finset.univ.val.map fun j ↦ (neg₂ j).toErasedTree (ι := ι) a.flip) :=
    (DecTree.plant_injective (Multiset.singleton_inj.mp (DecTree.plant_injective h).2.2)).2.2
  have hne : a ≠ a.flip := by cases a <;> simp
  have hpos : (Finset.univ.val.map fun i ↦ (pos₁ i).toErasedTree (ι := ι) a) =
      (Finset.univ.val.map fun i ↦ (pos₂ i).toErasedTree (ι := ι) a) := by
    have hfa := congrArg (Multiset.filter fun c : DecTree ι ↦ c.rootLabel.2 = a) hsum
    rw [Multiset.filter_add, Multiset.filter_add] at hfa
    have hf1 : ∀ f : Fin nPos → PlanarShape nPos nNeg,
        (Finset.univ.val.map fun i ↦ (f i).toErasedTree (ι := ι) a).filter
          (fun c ↦ c.rootLabel.2 = a) = Finset.univ.val.map fun i ↦ (f i).toErasedTree a :=
      fun f ↦ Multiset.filter_eq_self.mpr fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨i, _, rfl⟩; simp
    have hf2 : ∀ g : Fin nNeg → PlanarShape nPos nNeg,
        (Finset.univ.val.map fun j ↦ (g j).toErasedTree (ι := ι) a.flip).filter
          (fun c ↦ c.rootLabel.2 = a) = 0 :=
      fun g ↦ Multiset.filter_eq_nil.mpr fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨j, _, rfl⟩; simp [hne.symm]
    rw [hf1 pos₁, hf1 pos₂, hf2 neg₁, hf2 neg₂, add_zero, add_zero] at hfa
    exact hfa
  rw [hpos] at hsum
  exact ⟨hpos, add_left_cancel hsum⟩

private lemma multiset_prod_eq_prod_toFinset {α : Type*} [DecidableEq α] (M : Multiset α)
    (f : α → ℕ) : (M.map f).prod = ∏ x ∈ M.toFinset, (f x) ^ (M.count x) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by ext x; simp [ha]
      rw [hfin, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr ha),
        ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr ha),
        Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
    · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by ext x; simp
      rw [hfin, Finset.prod_insert (by simpa using ha), Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
      rw [Multiset.count_cons_of_ne hne]

private lemma prod_factorial_count_erase {α : Type*} [DecidableEq α] (M : Multiset α)
    {y : α} (hy : y ∈ M) :
    ∏ z ∈ M.toFinset, (M.count z).factorial =
      M.count y * ∏ z ∈ (M.erase y).toFinset, ((M.erase y).count z).factorial := by
  have hyf : y ∈ M.toFinset := Multiset.mem_toFinset.mpr hy
  rw [← Finset.mul_prod_erase _ _ hyf]
  have hpos : 0 < M.count y := Multiset.count_pos.mpr hy
  have hfac : (M.count y).factorial = M.count y * (M.count y - 1).factorial := by
    cases h : M.count y with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfac, mul_assoc]; congr 1
  by_cases hy' : y ∈ M.erase y
  · have hfin : (M.erase y).toFinset = M.toFinset := by
      ext z; simp only [Multiset.mem_toFinset]
      refine ⟨Multiset.mem_of_mem_erase, fun hz ↦ ?_⟩
      by_cases hzy : z = y
      · exact hzy ▸ hy'
      · exact (Multiset.mem_erase_of_ne hzy).mpr hz
    rw [hfin, ← Finset.mul_prod_erase _ _ hyf, Multiset.count_erase_self]
    congr 1
    exact Finset.prod_congr rfl fun z hz ↦ by
      rw [Multiset.count_erase_of_ne (Finset.mem_erase.mp hz).1]
  · have hc1 : M.count y = 1 := by
      have h0 : (M.erase y).count y = 0 := Multiset.count_eq_zero.mpr hy'
      rw [Multiset.count_erase_self] at h0; omega
    have hfin : (M.erase y).toFinset = M.toFinset.erase y := by
      ext z; simp only [Multiset.mem_toFinset, Finset.mem_erase]
      exact ⟨fun hz ↦ ⟨fun hzy ↦ hy' (hzy ▸ hz), Multiset.mem_of_mem_erase hz⟩,
        fun ⟨hne, hz⟩ ↦ (Multiset.mem_erase_of_ne hne).mpr hz⟩
    rw [hfin, hc1]; simp only [Nat.sub_self, Nat.factorial_zero, one_mul]
    exact Finset.prod_congr rfl fun z hz ↦ by
      rw [Multiset.count_erase_of_ne (Finset.mem_erase.mp hz).1]

private lemma card_fin_tuples_mul_prod_factorial {β : Type*} [DecidableEq β] (n : ℕ)
    (M : Multiset β) (hcard : M.card = n) :
    ((Fintype.piFinset fun (_ : Fin n) ↦ M.toFinset).filter
        fun g ↦ Finset.univ.val.map g = M).card *
      (∏ y ∈ M.toFinset, (M.count y).factorial) = n.factorial := by
  induction n generalizing M with
  | zero =>
    have hM : M = 0 := Multiset.card_eq_zero.mp hcard
    subst hM
    have h1 : ((Fintype.piFinset fun (_ : Fin 0) ↦ (0 : Multiset β).toFinset).filter
        fun g ↦ Finset.univ.val.map g = 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext g; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h ↦ h ▸ ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩
    rw [h1]; simp
  | succ n ih =>
    set T := (Fintype.piFinset fun (_ : Fin (n + 1)) ↦ M.toFinset).filter
      fun g ↦ Finset.univ.val.map g = M
    have hT_card : T.card = ∑ y ∈ M.toFinset,
        ((Fintype.piFinset fun (_ : Fin n) ↦ (M.erase y).toFinset).filter
          fun g' ↦ Finset.univ.val.map g' = M.erase y).card := by
      rw [Finset.card_eq_sum_card_fiberwise (s := T) (t := M.toFinset) (f := fun g ↦ g 0)
        fun g hg ↦ Multiset.mem_toFinset.mpr (by
          rw [← (Finset.mem_filter.mp hg).2]
          exact Multiset.mem_map_of_mem g (Finset.mem_univ (0 : Fin (n + 1))))]
      refine Finset.sum_congr rfl fun y hy ↦
        Finset.card_bij (fun g _ ↦ fun i : Fin n ↦ g i.succ) ?_ ?_ ?_
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgT, hg0⟩
        have hcons : g 0 ::ₘ Finset.univ.val.map (fun i : Fin n ↦ g i.succ) = M := by
          have h := (Finset.mem_filter.mp hgT).2
          rw [univ_val_succ, Multiset.map_cons, Multiset.map_map] at h
          exact h
        have herase : Finset.univ.val.map (fun i : Fin n ↦ g i.succ) = M.erase y := by
          rw [← hcons, hg0, Multiset.erase_cons_head]
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, herase⟩
        rw [Multiset.mem_toFinset, ← herase]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      · intro g₁ hg₁ g₂ hg₂ heq
        ext i; refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
        rw [(Finset.mem_filter.mp hg₁).2, (Finset.mem_filter.mp hg₂).2]
      · intro g' hg'
        rcases Finset.mem_filter.mp hg' with ⟨_, hg'map⟩
        refine ⟨Fin.cons y g', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩,
          by ext i; simp⟩
        · refine Fintype.mem_piFinset.mpr fun i ↦ Fin.cases hy (fun j ↦ ?_) i
          exact Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase
            (by rw [← hg'map]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)))
        · rw [univ_val_succ, Multiset.map_cons, Multiset.map_map]
          have hcomp : Fin.cons y g' ∘ Fin.succ = g' := funext fun j ↦ by simp
          rw [hcomp, hg'map, Fin.cons_zero, Multiset.cons_erase (Multiset.mem_toFinset.mp hy)]
    rw [hT_card, Finset.sum_mul]
    have hstep : ∀ y ∈ M.toFinset,
        ((Fintype.piFinset fun (_ : Fin n) ↦ (M.erase y).toFinset).filter
            fun g' ↦ Finset.univ.val.map g' = M.erase y).card *
          (∏ z ∈ M.toFinset, (M.count z).factorial) = M.count y * n.factorial := fun y hy ↦ by
      rw [prod_factorial_count_erase M (Multiset.mem_toFinset.mp hy)]
      have hcard_e : (M.erase y).card = n := by
        rw [Multiset.card_erase_of_mem (Multiset.mem_toFinset.mp hy), hcard]; simp
      calc
        _ = M.count y * (((Fintype.piFinset fun (_ : Fin n) ↦ (M.erase y).toFinset).filter
              fun g' ↦ Finset.univ.val.map g' = M.erase y).card *
            ∏ z ∈ (M.erase y).toFinset, ((M.erase y).count z).factorial) := by ring
        _ = M.count y * n.factorial := by rw [ih (M.erase y) hcard_e]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, Multiset.toFinset_sum_count_eq, hcard,
      Nat.factorial_succ]

private lemma forestSymFactor_add_of_disjoint {ι : Type*} (F₁ F₂ : Forest ι)
    (h1 : ∀ c ∈ F₁, eraseFreq c = c) (h2 : ∀ c ∈ F₂, eraseFreq c = c)
    (hdisj : ∀ c₁ ∈ F₁, ∀ c₂ ∈ F₂, c₁ ≠ c₂) :
    forestSymFactor (F₁ + F₂) = forestSymFactor F₁ * forestSymFactor F₂ := by
  classical
  have hm1 : F₁.map eraseFreq = F₁ := by
    simpa using Multiset.map_congr (s := F₁) (f := eraseFreq) (g := id) rfl h1
  have hm2 : F₂.map eraseFreq = F₂ := by
    simpa using Multiset.map_congr (s := F₂) (f := eraseFreq) (g := id) rfl h2
  rw [forestSymFactor_eq_prod_eraseFreq, forestSymFactor_eq_prod_eraseFreq,
    forestSymFactor_eq_prod_eraseFreq, Multiset.map_add, hm1, hm2]
  have hd : Disjoint F₁.toFinset F₂.toFinset := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    hdisj x (Multiset.mem_toFinset.mp hx1) x (Multiset.mem_toFinset.mp hx2) rfl
  rw [Multiset.toFinset_add, Finset.prod_union hd]
  congr 1
  · refine Finset.prod_congr rfl fun S hS ↦ ?_
    have hnot : S ∉ F₂ := fun h2' ↦ hdisj S (Multiset.mem_toFinset.mp hS) S h2' rfl
    simp [Multiset.count_add, Multiset.count_eq_zero.mpr hnot]
  · refine Finset.prod_congr rfl fun S hS ↦ ?_
    have hnot : S ∉ F₁ := fun h1' ↦ hdisj S h1' S (Multiset.mem_toFinset.mp hS) rfl
    simp [Multiset.count_add, Multiset.count_eq_zero.mpr hnot]

/-- **Orbit-Stabilizer Multinomial Counting Theorem**: for every unordered edge-only tree shape
`T₀` of order `m` and parity `a`, the number of planar Duhamel trees mapping to `T₀` times its
symmetry factor $S(T_0)$ equals $(n_+!\, n_-!)^m$. -/
theorem card_planarFiber_mul_treeSymFactor {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (m : ℕ)
    {T₀ : DecTree ι} (hT₀ : T₀ ∈ erasedShapesOfOrd nPos nNeg a m) :
    (planarFiber nPos nNeg a m T₀).card * treeSymFactor T₀ =
      (nPos.factorial * nNeg.factorial) ^ m := by
  classical
  induction m using Nat.strong_induction_on generalizing a T₀ with
  | ind m ih =>
    rcases Finset.mem_image.mp hT₀ with ⟨π₀, hπ₀mem, rfl⟩
    have hπ₀ord : π₀.ord = m := mem_planarShapesOfOrd.mp hπ₀mem
    cases π₀ with
    | single =>
      simp only [PlanarShape.ord_single] at hπ₀ord; subst hπ₀ord
      have hfib : planarFiber nPos nNeg a 0
          ((PlanarShape.single (nPos := nPos) (nNeg := nNeg)).toErasedTree (ι := ι) a) =
          {.single} := by
        ext π
        simp only [planarFiber, planarShapesOfOrd, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩
      rw [hfib, Finset.card_singleton, one_mul, PlanarShape.toErasedTree_single, treeSymFactor_leaf,
        pow_zero]
    | node pos₀ neg₀ =>
      set Mpos : Forest ι := Finset.univ.val.map fun i ↦ (pos₀ i).toErasedTree a
      set Mneg : Forest ι := Finset.univ.val.map fun j ↦ (neg₀ j).toErasedTree a.flip
      have hS_split : treeSymFactor ((PlanarShape.node pos₀ neg₀).toErasedTree (ι := ι) a) =
          forestSymFactor Mpos * forestSymFactor Mneg := by
        rw [PlanarShape.toErasedTree_node, plantT1_def, treeSymFactor_plant,
          forestSymFactor_eq_prod_eraseFreq]
        simp only [Multiset.map_singleton, Multiset.toFinset_singleton, Finset.prod_singleton,
          Multiset.count_singleton_self, pow_one, Nat.factorial_one, mul_one,
          treeSymFactor_eraseFreq, plantT2_def, treeSymFactor_plant]
        refine forestSymFactor_add_of_disjoint Mpos Mneg
          (fun c hc ↦ by rcases Multiset.mem_map.mp hc with ⟨i, _, rfl⟩; simp)
          (fun c hc ↦ by rcases Multiset.mem_map.mp hc with ⟨j, _, rfl⟩; simp) ?_
        intro c₁ hc₁ c₂ hc₂ heq
        rcases Multiset.mem_map.mp hc₁ with ⟨i, _, rfl⟩
        rcases Multiset.mem_map.mp hc₂ with ⟨j, _, rfl⟩
        have hr := congrArg (fun T ↦ T.rootLabel.2) heq
        simp only [PlanarShape.toErasedTree_rootLabel] at hr
        cases a <;> simp at hr
      have hF_count : ∀ (n : ℕ) (b : EdgeParity) (M : Forest ι),
          M.card = n → (∀ S ∈ M, treeOrd S < m) →
          (∀ S ∈ M, S ∈ erasedShapesOfOrd nPos nNeg b (treeOrd S)) →
          (∀ S ∈ M, eraseFreq S = S) →
          ((Fintype.piFinset fun (_ : Fin n) ↦
              M.toFinset.biUnion fun S ↦ planarFiber nPos nNeg b (treeOrd S) S).filter
            fun f ↦ Finset.univ.val.map (fun i ↦ (f i).toErasedTree b) = M).card *
              forestSymFactor M =
            n.factorial * (nPos.factorial * nNeg.factorial) ^ (forestOrd M) := by
        intro n b M hMc hMlt hMmem hMer
        set Q := (Fintype.piFinset fun (_ : Fin n) ↦
            M.toFinset.biUnion fun S ↦ planarFiber nPos nNeg b (treeOrd S) S).filter
          fun f ↦ Finset.univ.val.map (fun i ↦ (f i).toErasedTree b) = M
        set G := (Fintype.piFinset fun (_ : Fin n) ↦ M.toFinset).filter
          fun g ↦ Finset.univ.val.map g = M
        have hQ_card : Q.card =
            G.card * (M.map fun S ↦ (planarFiber nPos nNeg b (treeOrd S) S).card).prod := by
          rw [Finset.card_eq_sum_card_fiberwise (s := Q) (t := G)
            (f := fun f i ↦ (f i).toErasedTree b) fun f hf ↦ by
              have hfm := (Finset.mem_filter.mp hf).2
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hfm⟩
              rw [Multiset.mem_toFinset, ← hfm]
              exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)]
          have hconst : ∀ g ∈ G,
              (Q.filter fun f ↦ (fun i ↦ (f i).toErasedTree b) = g).card =
                (M.map fun S ↦ (planarFiber nPos nNeg b (treeOrd S) S).card).prod := fun g hg ↦ by
            have hgmap : Finset.univ.val.map g = M := (Finset.mem_filter.mp hg).2
            have heq_set : (Q.filter fun f ↦ (fun i ↦ (f i).toErasedTree b) = g) =
                Fintype.piFinset fun i ↦ planarFiber nPos nNeg b (treeOrd (g i)) (g i) := by
              ext f
              simp only [Q, Finset.mem_filter, Fintype.mem_piFinset, planarFiber,
                mem_planarShapesOfOrd, Finset.mem_biUnion]
              constructor
              · rintro ⟨_, hfg⟩ i
                have hi := congrFun hfg i
                exact ⟨by rw [← hi, PlanarShape.treeOrd_toErasedTree], hi⟩
              · intro hf
                have hfg : (fun i ↦ (f i).toErasedTree b) = g := funext fun i ↦ (hf i).2
                refine ⟨⟨fun i ↦ ⟨g i, ?_, (hf i).1, (hf i).2⟩, by simp [hfg, hgmap]⟩, hfg⟩
                rw [Multiset.mem_toFinset, ← hgmap]
                exact Multiset.mem_map_of_mem g (Finset.mem_univ i)
            rw [heq_set, Fintype.card_piFinset, ← hgmap, Multiset.map_map]; rfl
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hSym : forestSymFactor M =
            (M.map treeSymFactor).prod * (∏ S ∈ M.toFinset, (M.count S).factorial) := by
          rw [forestSymFactor_eq_prod_eraseFreq]
          have hm : M.map eraseFreq = M := by
            simpa using Multiset.map_congr (s := M) (f := eraseFreq) (g := id) rfl hMer
          rw [hm, Finset.prod_mul_distrib, multiset_prod_eq_prod_toFinset]
        have hprod_ih : (M.map fun S ↦ (planarFiber nPos nNeg b (treeOrd S) S).card).prod *
            (M.map treeSymFactor).prod = (nPos.factorial * nNeg.factorial) ^ (forestOrd M) := by
          rw [← Multiset.prod_map_mul]
          have hcongr : M.map (fun S ↦ (planarFiber nPos nNeg b (treeOrd S) S).card *
              treeSymFactor S) = M.map (fun S ↦ (nPos.factorial * nNeg.factorial) ^ (treeOrd S)) :=
            Multiset.map_congr rfl fun S hS ↦ ih (treeOrd S) (hMlt S hS) b (hMmem S hS)
          rw [hcongr, forestOrd_def]
          clear hcongr hQ_card hSym hMlt hMmem hMer hMc
          induction M using Multiset.induction_on with
          | empty => simp
          | cons _ _ ihM => simp [pow_add, ihM]
        rw [hQ_card, hSym]
        calc
          _ = (G.card * ∏ S ∈ M.toFinset, (M.count S).factorial) *
                ((M.map fun S ↦ (planarFiber nPos nNeg b (treeOrd S) S).card).prod *
                  (M.map treeSymFactor).prod) := by ring
          _ = n.factorial * (nPos.factorial * nNeg.factorial) ^ (forestOrd M) := by
                rw [card_fin_tuples_mul_prod_factorial n M hMc, hprod_ih]
      set Qpos := (Fintype.piFinset fun (_ : Fin nPos) ↦
          Mpos.toFinset.biUnion fun S ↦ planarFiber nPos nNeg a (treeOrd S) S).filter
        fun f ↦ Finset.univ.val.map (fun i ↦ (f i).toErasedTree a) = Mpos
      set Qneg := (Fintype.piFinset fun (_ : Fin nNeg) ↦
          Mneg.toFinset.biUnion fun S ↦ planarFiber nPos nNeg a.flip (treeOrd S) S).filter
        fun f ↦ Finset.univ.val.map (fun j ↦ (f j).toErasedTree a.flip) = Mneg
      have hfib_card : (planarFiber nPos nNeg a m
          ((PlanarShape.node pos₀ neg₀).toErasedTree (ι := ι) a)).card =
          Qpos.card * Qneg.card := by
        rw [← Finset.card_product]
        symm
        refine Finset.card_bij (fun p _ ↦ PlanarShape.node p.1 p.2) ?_ ?_ ?_
        · intro ⟨f, g⟩ hfg
          rcases Finset.mem_product.mp hfg with ⟨hf, hg⟩
          have htree : (PlanarShape.node f g).toErasedTree (ι := ι) a =
              (PlanarShape.node pos₀ neg₀).toErasedTree a := by
            simp [PlanarShape.toErasedTree_node, (Finset.mem_filter.mp hf).2,
              (Finset.mem_filter.mp hg).2, Mpos, Mneg]
          refine Finset.mem_filter.mpr ⟨mem_planarShapesOfOrd.mpr ?_, htree⟩
          have ho := congrArg treeOrd htree
          rw [PlanarShape.treeOrd_toErasedTree, PlanarShape.treeOrd_toErasedTree, hπ₀ord] at ho
          exact ho
        · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; cases heq; rfl
        · intro π hπ
          rcases Finset.mem_filter.mp hπ with ⟨_, htree⟩
          cases π with
          | single =>
            have hc := congrArg DecTree.children htree
            simp [leaf_def, plantT1_def] at hc
          | node f g =>
            obtain ⟨hfmap, hgmap⟩ := toErasedTree_node_inj htree
            refine ⟨(f, g), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
            · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
                Finset.mem_biUnion.mpr ⟨(f i).toErasedTree a, ?_,
                  by simp [planarFiber, mem_planarShapesOfOrd]⟩, hfmap⟩
              rw [Multiset.mem_toFinset]
              dsimp only [Mpos]
              rw [← hfmap]
              exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
            · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
                Finset.mem_biUnion.mpr ⟨(g j).toErasedTree a.flip, ?_,
                  by simp [planarFiber, mem_planarShapesOfOrd]⟩, hgmap⟩
              rw [Multiset.mem_toFinset]
              dsimp only [Mneg]
              rw [← hgmap]
              exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
      have hpos_res := hF_count nPos a Mpos (by simp [Mpos])
        (fun S hS ↦ by
          rcases Multiset.mem_map.mp hS with ⟨i, _, rfl⟩
          rw [PlanarShape.treeOrd_toErasedTree]
          have := Finset.single_le_sum (f := fun k ↦ (pos₀ k).ord)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          simp only [PlanarShape.ord_node] at hπ₀ord; omega)
        (fun S hS ↦ by
          rcases Multiset.mem_map.mp hS with ⟨i, _, rfl⟩
          rw [PlanarShape.treeOrd_toErasedTree]
          exact Finset.mem_image.mpr ⟨pos₀ i, mem_planarShapesOfOrd.mpr rfl, rfl⟩)
        (fun S hS ↦ by rcases Multiset.mem_map.mp hS with ⟨i, _, rfl⟩; simp)
      have hneg_res := hF_count nNeg a.flip Mneg (by simp [Mneg])
        (fun S hS ↦ by
          rcases Multiset.mem_map.mp hS with ⟨j, _, rfl⟩
          rw [PlanarShape.treeOrd_toErasedTree]
          have := Finset.single_le_sum (f := fun k ↦ (neg₀ k).ord)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          simp only [PlanarShape.ord_node] at hπ₀ord; omega)
        (fun S hS ↦ by
          rcases Multiset.mem_map.mp hS with ⟨j, _, rfl⟩
          rw [PlanarShape.treeOrd_toErasedTree]
          exact Finset.mem_image.mpr ⟨neg₀ j, mem_planarShapesOfOrd.mpr rfl, rfl⟩)
        (fun S hS ↦ by rcases Multiset.mem_map.mp hS with ⟨j, _, rfl⟩; simp)
      have hord_sum : 1 + forestOrd Mpos + forestOrd Mneg = m := by
        have h1 : forestOrd Mpos = ∑ i, (pos₀ i).ord := by
          rw [forestOrd_def, Multiset.map_map]
          change ∑ i : Fin nPos, treeOrd ((pos₀ i).toErasedTree (ι := ι) a) = _
          exact Finset.sum_congr rfl fun i _ ↦ PlanarShape.treeOrd_toErasedTree a (pos₀ i)
        have h2 : forestOrd Mneg = ∑ j, (neg₀ j).ord := by
          rw [forestOrd_def, Multiset.map_map]
          change ∑ j : Fin nNeg, treeOrd ((neg₀ j).toErasedTree (ι := ι) a.flip) = _
          exact Finset.sum_congr rfl fun j _ ↦ PlanarShape.treeOrd_toErasedTree a.flip (neg₀ j)
        rw [h1, h2]; simpa [PlanarShape.ord_node] using hπ₀ord
      rw [hfib_card, hS_split]
      calc
        Qpos.card * Qneg.card * (forestSymFactor Mpos * forestSymFactor Mneg)
          = (Qpos.card * forestSymFactor Mpos) * (Qneg.card * forestSymFactor Mneg) := by ring
        _ = (nPos.factorial * (nPos.factorial * nNeg.factorial) ^ forestOrd Mpos) *
              (nNeg.factorial * (nPos.factorial * nNeg.factorial) ^ forestOrd Mneg) := by
                rw [hpos_res, hneg_res]
        _ = (nPos.factorial * nNeg.factorial) ^ (1 + forestOrd Mpos + forestOrd Mneg) := by
              rw [pow_add, pow_add, pow_one]; ring
        _ = (nPos.factorial * nNeg.factorial) ^ m := by rw [hord_sum]

/-! ### 2. Planar tree evaluator, B-series $U_k^r(t, u_0)$, and exact equivalence -/

/-- Sum over all leaf frequency assignments of a single planar Duhamel shape `π` with root
frequency `k`, weighted by the leaf modes `u₀` and evaluated oscillatory integral `Π`. -/
noncomputable def planarTerm {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
    else 0

theorem planarTerm_def {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    planarTerm nPos nNeg ω μ a π k t u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
        else 0 := by rfl

/-- B-series contribution $\sum_{\kappa} \frac{\Upsilon(T)(u_0)}{S(T)} (\Pi T)(t)$ along a planar
representative `π` of an unordered decorated tree shape. -/
noncomputable def upsilonTreeTerm {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      (elemDiff nPos nNeg (π.decorate a κ) (fun ℓ ↦ u₀ (symToFreq ℓ)) /
        (treeSymFactor (π.decorate a κ) : ℂ)) *
        treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
    else 0

theorem upsilonTreeTerm_eq_scale_planarTerm {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    upsilonTreeTerm nPos nNeg ω μ a π k t u₀ =
      ((((nPos.factorial * nNeg.factorial) ^ π.ord : ℕ) : ℂ) /
        (treeSymFactor (π.toErasedTree (ι := Fin d) a) : ℂ)) *
        planarTerm nPos nNeg ω μ a π k t u₀ := by
  rw [upsilonTreeTerm, planarTerm, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  split_ifs with hk
  · rw [PlanarShape.elemDiff_decorate, ← treeSymFactor_eraseFreq (π.decorate a κ),
      PlanarShape.eraseFreq_decorate]; ring
  · simp

private lemma exists_perm_of_map_eq {β : Type*} {n : ℕ} (f g : Fin n → β)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  classical
  induction n with
  | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have hmem : f 0 ∈ Finset.univ.val.map g := by
      rw [← h]; exact Multiset.mem_map_of_mem f (Finset.mem_univ (0 : Fin (n + 1)))
    rcases Multiset.mem_map.mp hmem with ⟨j₀, _, hj₀⟩
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    have hgτ0 : g (τ 0) = f 0 := by simp [τ, hj₀]
    have hmap_τ : Finset.univ.val.map (g ∘ τ) = Finset.univ.val.map g := by
      rw [← Multiset.map_map, map_perm_univ]
    have hcons : f 0 ::ₘ Finset.univ.val.map (fun i : Fin n ↦ f i.succ) =
        g (τ 0) ::ₘ Finset.univ.val.map (fun i : Fin n ↦ g (τ i.succ)) := by
      have h' : Finset.univ.val.map f = Finset.univ.val.map (g ∘ τ) := h.trans hmap_τ.symm
      rw [univ_val_succ, Multiset.map_cons, Multiset.map_cons, Multiset.map_map,
        Multiset.map_map] at h'
      exact h'
    rw [hgτ0] at hcons
    obtain ⟨σ', hσ'⟩ := ih (fun i ↦ f i.succ) (fun i ↦ g (τ i.succ))
      ((Multiset.cons_inj_right _).mp hcons)
    let σ_lift : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (σ' i).succ)
        invFun := Fin.cases 0 (fun i ↦ (σ'.symm i).succ)
        left_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i }
    refine ⟨σ_lift.trans τ, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
    · simp [σ_lift, hgτ0]
    · simpa [σ_lift] using hσ' j

/-- Two planar Duhamel shapes with identical edge-only unordered tree admit a leaf bijection
preserving root frequency, leaf product, and decorated tree construction. -/
theorem exists_leafEquiv_of_toErasedTree_eq {nPos nNeg d : ℕ} (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg}
    (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a) :
    ∃ e : π₁.Leaf ≃ π₂.Leaf,
      (∀ κ : π₂.Leaf → Fin d → ℤ, π₁.rootFreq (κ ∘ e) = π₂.rootFreq κ) ∧
      (∀ (κ : π₂.Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ),
        π₁.leafProd a (κ ∘ e) v = π₂.leafProd a κ v) ∧
      (∀ κ : π₂.Leaf → Fin d → ℤ, π₁.decorate a (κ ∘ e) = π₂.decorate a κ) := by
  induction π₁ generalizing a π₂ with
  | single =>
    cases π₂ with
    | single => exact ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    | node _ _ =>
      have hc := congrArg DecTree.children h
      simp [leaf_def, plantT1_def] at hc
  | node pos₁ neg₁ ihpos ihneg =>
    cases π₂ with
    | single =>
      have hc := congrArg DecTree.children h
      simp [leaf_def, plantT1_def] at hc
    | node pos₂ neg₂ =>
      obtain ⟨hpos_eq, hneg_eq⟩ := toErasedTree_node_inj h
      obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq _ _ hpos_eq
      obtain ⟨τ, hτ⟩ := exists_perm_of_map_eq _ _ hneg_eq
      choose ePos hPosFreq hPosProd hPosDec using fun i ↦ ihpos i a (hσ i)
      choose eNeg hNegFreq hNegProd hNegDec using fun j ↦ ihneg j a.flip (hτ j)
      let e : (PlanarShape.node pos₁ neg₁).Leaf ≃ (PlanarShape.node pos₂ neg₂).Leaf :=
        Equiv.sumCongr (Equiv.sigmaCongr σ ePos) (Equiv.sigmaCongr τ eNeg)
      have hrf : ∀ κ : (PlanarShape.node pos₂ neg₂).Leaf → Fin d → ℤ,
          (PlanarShape.node pos₁ neg₁).rootFreq (κ ∘ e) =
            (PlanarShape.node pos₂ neg₂).rootFreq κ := fun κ ↦ by
        simp only [PlanarShape.rootFreq_node]
        congr 1
        · calc
            ∑ i, (pos₁ i).rootFreq (fun ℓ ↦ (κ ∘ e) (Sum.inl ⟨i, ℓ⟩))
              = ∑ i, (pos₂ (σ i)).rootFreq (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩)) :=
                Finset.sum_congr rfl fun i _ ↦
                  hPosFreq i (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩))
            _ = ∑ i, (pos₂ i).rootFreq (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) :=
                Equiv.sum_comp σ fun i ↦ (pos₂ i).rootFreq (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩))
        · calc
            ∑ j, (neg₁ j).rootFreq (fun ℓ ↦ (κ ∘ e) (Sum.inr ⟨j, ℓ⟩))
              = ∑ j, (neg₂ (τ j)).rootFreq (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩)) :=
                Finset.sum_congr rfl fun j _ ↦
                  hNegFreq j (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩))
            _ = ∑ j, (neg₂ j).rootFreq (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) :=
                Equiv.sum_comp τ fun j ↦ (neg₂ j).rootFreq (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))
      refine ⟨e, hrf, fun κ v ↦ ?_, fun κ ↦ ?_⟩
      · simp only [PlanarShape.leafProd_node]
        congr 1
        · calc
            ∏ i, (pos₁ i).leafProd a (fun ℓ ↦ (κ ∘ e) (Sum.inl ⟨i, ℓ⟩)) v
              = ∏ i, (pos₂ (σ i)).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩)) v :=
                Finset.prod_congr rfl fun i _ ↦
                  hPosProd i (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩)) v
            _ = ∏ i, (pos₂ i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) v :=
                Equiv.prod_comp σ fun i ↦ (pos₂ i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) v
        · calc
            ∏ j, (neg₁ j).leafProd a.flip (fun ℓ ↦ (κ ∘ e) (Sum.inr ⟨j, ℓ⟩)) v
              = ∏ j, (neg₂ (τ j)).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩)) v :=
                Finset.prod_congr rfl fun j _ ↦
                  hNegProd j (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩)) v
            _ = ∏ j, (neg₂ j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) v :=
                Equiv.prod_comp τ fun j ↦ (neg₂ j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) v
      · simp only [PlanarShape.decorate_node, hrf κ]
        congr 3; congr 1
        · have h1 : (Finset.univ.val.map fun i ↦
              (pos₁ i).decorate a fun ℓ ↦ (κ ∘ e) (Sum.inl ⟨i, ℓ⟩)) =
              Finset.univ.val.map fun i ↦
                (pos₂ (σ i)).decorate a fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩) :=
            Multiset.map_congr rfl fun i _ ↦ hPosDec i (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩))
          rw [h1]
          conv_rhs => rw [← map_perm_univ σ, Multiset.map_map]
          rfl
        · have h1 : (Finset.univ.val.map fun j ↦
              (neg₁ j).decorate a.flip fun ℓ ↦ (κ ∘ e) (Sum.inr ⟨j, ℓ⟩)) =
              Finset.univ.val.map fun j ↦
                (neg₂ (τ j)).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩) :=
            Multiset.map_congr rfl fun j _ ↦ hNegDec j (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩))
          rw [h1]
          conv_rhs => rw [← map_perm_univ τ, Multiset.map_map]
          rfl

/-- Unconditional fiber invariance: two planar Duhamel shapes mapping to the same unordered
edge-only tree yield identical `planarTerm` values. -/
theorem planarTerm_eq_of_toErasedTree_eq {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) {π₁ π₂ : PlanarShape nPos nNeg}
    (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    planarTerm nPos nNeg ω μ a π₁ k t u₀ = planarTerm nPos nNeg ω μ a π₂ k t u₀ := by
  obtain ⟨e, hrf, hlp, hdec⟩ := exists_leafEquiv_of_toErasedTree_eq a h
  let E : (π₂.Leaf → Fin d → ℤ) ≃ (π₁.Leaf → Fin d → ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  rw [planarTerm, planarTerm, ← Equiv.tsum_eq E]
  refine tsum_congr fun κ ↦ ?_
  have hE : E κ = κ ∘ e := rfl
  rw [hE, hrf κ, hlp κ u₀, hdec κ]

/-- Unconditional fiber invariance for `upsilonTreeTerm`. -/
theorem upsilonTreeTerm_eq_of_toErasedTree_eq {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) {π₁ π₂ : PlanarShape nPos nNeg}
    (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    upsilonTreeTerm nPos nNeg ω μ a π₁ k t u₀ =
      upsilonTreeTerm nPos nNeg ω μ a π₂ k t u₀ := by
  have hord : π₁.ord = π₂.ord := by
    have := congrArg treeOrd h
    simpa [PlanarShape.treeOrd_toErasedTree] using this
  rw [upsilonTreeTerm_eq_scale_planarTerm, upsilonTreeTerm_eq_scale_planarTerm, h, hord,
    planarTerm_eq_of_toErasedTree_eq nPos nNeg ω μ a h]

/-- Canonical B-series contribution of an unordered edge-only shape `T₀`, independent of the
chosen planar representative. -/
noncomputable def shapeTerm {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (T₀ : DecTree (Fin d)) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) : ℂ := by
  classical
  exact if h : ∃ π : PlanarShape nPos nNeg, π.toErasedTree (ι := Fin d) a = T₀ then
    upsilonTreeTerm nPos nNeg ω μ a h.choose k t u₀
  else 0

@[simp]
theorem shapeTerm_toErasedTree {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    shapeTerm nPos nNeg ω μ a (π.toErasedTree a) k t u₀ =
      upsilonTreeTerm nPos nNeg ω μ a π k t u₀ := by
  classical
  rw [shapeTerm]
  split_ifs with h
  · exact upsilonTreeTerm_eq_of_toErasedTree_eq nPos nNeg ω μ a h.choose_spec k t u₀
  · exact absurd ⟨π, rfl⟩ h

/-- Order-$r$ decorated-tree B-series $U_k^r(t, u_0)$ from `\eqref{genscheme}`:
$$U_k^r(t, u_0) = \sum_{T \in \mathcal{T}_0^{\le r, k}}
  \frac{\Upsilon(T)(u_0)}{S(T)} (\Pi T)(t).$$ -/
noncomputable def treeSeries {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (r : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
    shapeTerm nPos nNeg ω μ .pos T₀ k t u₀

theorem treeSeries_def {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (r : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    treeSeries nPos nNeg ω μ r k t u₀ =
      ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
        shapeTerm nPos nNeg ω μ .pos T₀ k t u₀ := by rfl

/-- Exact B-series identity: the unordered decorated-tree series $U_k^r(t, u_0)$ weighted by
$\Upsilon(T)/S(T)$ equals the unweighted sum over planar Duhamel trees of order `≤ r`. -/
theorem treeSeries_eq_sum_planarTerm {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (r : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    treeSeries nPos nNeg ω μ r k t u₀ =
      ∑ m ∈ Finset.range (r + 1),
        ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          planarTerm nPos nNeg ω μ .pos π k t u₀ := by
  classical
  have hle_eq : erasedShapesLe (ι := Fin d) nPos nNeg .pos r =
      (Finset.range (r + 1)).biUnion (erasedShapesOfOrd (ι := Fin d) nPos nNeg .pos) := by
    ext T₀
    simp only [erasedShapesLe, erasedShapesOfOrd, planarShapesLe, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨π, ⟨m, hm, hπm⟩, h⟩ ↦ ⟨m, hm, π, hπm, h⟩,
      fun ⟨m, hm, π, hπm, h⟩ ↦ ⟨π, ⟨m, hm, hπm⟩, h⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
      (erasedShapesOfOrd (ι := Fin d) nPos nNeg .pos) := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T₀ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨π₁, hπ₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨π₂, hπ₂, heq⟩
    have ho1 : treeOrd (π₁.toErasedTree (ι := Fin d) .pos) = m₁ := by
      rw [PlanarShape.treeOrd_toErasedTree, mem_planarShapesOfOrd.mp hπ₁]
    have ho2 : treeOrd (π₂.toErasedTree (ι := Fin d) .pos) = m₂ := by
      rw [PlanarShape.treeOrd_toErasedTree, mem_planarShapesOfOrd.mp hπ₂]
    exact hne (by rw [← ho1, ← heq, ho2])
  rw [treeSeries_def, hle_eq, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := planarShapesOfOrd nPos nNeg m)
    (t := erasedShapesOfOrd (ι := Fin d) nPos nNeg .pos m)
    (g := PlanarShape.toErasedTree (ι := Fin d) .pos)
    (fun π hπ ↦ Finset.mem_image.mpr ⟨π, hπ, rfl⟩)]
  refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
  rcases Finset.mem_image.mp hT₀ with ⟨π₀, hπ₀, rfl⟩
  have hord : π₀.ord = m := mem_planarShapesOfOrd.mp hπ₀
  have hconst : ∀ π ∈ (planarShapesOfOrd nPos nNeg m).filter
      (fun π ↦ π.toErasedTree (ι := Fin d) .pos = π₀.toErasedTree .pos),
      planarTerm nPos nNeg ω μ .pos π k t u₀ = planarTerm nPos nNeg ω μ .pos π₀ k t u₀ :=
    fun π hπ ↦ planarTerm_eq_of_toErasedTree_eq nPos nNeg ω μ .pos
      (Finset.mem_filter.mp hπ).2 k t u₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    shapeTerm_toErasedTree, upsilonTreeTerm_eq_scale_planarTerm, hord]
  have hcard := card_planarFiber_mul_treeSymFactor nPos nNeg .pos m hT₀
  have hS_ne : (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (treeSymFactor_pos _).ne'
  have hcard_c :
      ((planarFiber nPos nNeg .pos m (π₀.toErasedTree (ι := Fin d) .pos)).card : ℂ) =
        (((nPos.factorial * nNeg.factorial) ^ m : ℕ) : ℂ) /
          (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℂ) := by
    rw [eq_div_iff hS_ne]; exact_mod_cast hcard
  simpa [planarFiber] using congrArg (· * planarTerm nPos nNeg ω μ .pos π₀ k t u₀) hcard_c.symm

end Papers.arxiv_2511_07838
