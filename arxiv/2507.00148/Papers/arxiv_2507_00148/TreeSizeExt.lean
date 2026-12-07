module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.TreeSize
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplexer Decision Tree Size and Limited-Uncertainty Size/Depth Bounds

This module formalizes Section 5.1 (MUX) and Section 6 of *Sensitivity and Query Complexity
under Uncertainty* (`arXiv:2507.00148`):

- Lemma 5.1 (`lem_lalpha`) and Theorem 1.8 (`thm_muxsize`):
  `2 * 4^n ≤ size_u(MUX_n) ≤ 4^(n+1) - 3^n`.
- Section 6 (`PartialTernaryTree`, `kBitTree`, `thm_kbitsize`, `thm_kbitsize_ternary`): from a
  Boolean decision tree of size `s` and depth `d` for `f`, for every `k : ℕ` there is a decision
  tree (`PartialTernaryTree`) computing `f̃` on inputs with at most `k` uncertain bits of size at
  most `s^(2^(k+1) - 1)` and depth at most `2^k * d` (and a full `TernaryTree` for `k ≥ 1`).
-/

public section

namespace Papers.arxiv_2507_00148

open Finset

/-! ## Section 5.1: Lemma 5.1 (`lem:lalpha`) and Theorem 1.8 (`thm:muxsize`) -/

/-- Selector part `α : K3String n` of an input to `MUX_n`. -/
private noncomputable def muxSel {n : ℕ} (z : K3String (n + 2 ^ n)) : K3String n :=
  fun i => z (muxIdxEquiv n (Sum.inl i))

/-- Data part of an input to `MUX_n`. -/
private noncomputable def muxData {n : ℕ} (z : K3String (n + 2 ^ n)) : (Fin n → Bool) → K3 :=
  fun s => z (muxIdxEquiv n (Sum.inr s))

/-- Build a `MUX_n` input from selector `α` and data `d`. -/
private noncomputable def mkMuxInput {n : ℕ} (α : K3String n) (d : (Fin n → Bool) → K3) :
    K3String (n + 2 ^ n) :=
  fun k => match (muxIdxEquiv n).symm k with
    | Sum.inl i => α i
    | Sum.inr s => d s

private theorem muxSel_mkMuxInput {n : ℕ} (α : K3String n) (d : (Fin n → Bool) → K3) :
    muxSel (mkMuxInput α d) = α := by
  funext i; simp [muxSel, mkMuxInput]

private theorem muxData_mkMuxInput {n : ℕ} (α : K3String n) (d : (Fin n → Bool) → K3) :
    muxData (mkMuxInput α d) = d := by
  funext s; simp [muxData, mkMuxInput]

private theorem hazardFreeExt_muxFun {n : ℕ} (α : K3String n) (d : (Fin n → Bool) → K3) :
    hazardFreeExt (muxFun n) (mkMuxInput α d) =
      if ∀ s ∈ resolutions α, d s = .false then .false
      else if ∀ s ∈ resolutions α, d s = .true then .true
      else .unknown := by
  have hres : ∀ y : Cslib.BitString (n + 2 ^ n), y ∈ resolutions (mkMuxInput α d) ↔
      (fun i => y (muxIdxEquiv n (Sum.inl i))) ∈ resolutions α ∧
        ∀ s : Fin n → Bool, ∀ b : Bool, d s = .ofBool b →
          y (muxIdxEquiv n (Sum.inr s)) = b := by
    intro y
    simp only [mem_resolutions_iff]
    constructor
    · intro h
      exact ⟨fun i b hi => h (muxIdxEquiv n (Sum.inl i)) b (by simp [mkMuxInput, hi]),
        fun s b hs => h (muxIdxEquiv n (Sum.inr s)) b (by simp [mkMuxInput, hs])⟩
    · rintro ⟨h1, h2⟩ k b hk
      have heq : k = muxIdxEquiv n ((muxIdxEquiv n).symm k) := (Equiv.apply_symm_apply _ k).symm
      rw [heq]
      cases hsym : (muxIdxEquiv n).symm k with
      | inl i =>
        rw [heq] at hk; simp only [mkMuxInput, hsym, Equiv.symm_apply_apply] at hk
        exact h1 i b hk
      | inr s =>
        rw [heq] at hk; simp only [mkMuxInput, hsym, Equiv.symm_apply_apply] at hk
        exact h2 s b hk
  split_ifs with h0 h1
  · rw [hazardFreeExt_eq_false_iff]
    intro y hy
    obtain ⟨hs, hd⟩ := (hres y).mp hy
    simp only [muxFun_apply]
    exact hd _ false (h0 _ hs)
  · rw [hazardFreeExt_eq_true_iff]
    intro y hy
    obtain ⟨hs, hd⟩ := (hres y).mp hy
    simp only [muxFun_apply]
    exact hd _ true (h1 _ hs)
  · rw [hazardFreeExt_eq_unknown_iff]
    push Not at h0 h1
    obtain ⟨s0, hs0, hds0⟩ := h1
    obtain ⟨s1, hs1, hds1⟩ := h0
    constructor
    · let y0 : Cslib.BitString (n + 2 ^ n) := fun k =>
        match (muxIdxEquiv n).symm k with
        | Sum.inl i => s0 i
        | Sum.inr s => (d s).toOption.getD false
      refine ⟨y0, (hres y0).mpr ⟨by simpa [y0] using hs0, fun s b hs => by
        cases b <;> simp [y0, hs]⟩, ?_⟩
      simp only [muxFun_apply, y0, Equiv.symm_apply_apply]
      cases hds : d s0 with
      | true => exact absurd hds hds0
      | false => rfl
      | unknown => rfl
    · let y1 : Cslib.BitString (n + 2 ^ n) := fun k =>
        match (muxIdxEquiv n).symm k with
        | Sum.inl i => s1 i
        | Sum.inr s => (d s).toOption.getD true
      refine ⟨y1, (hres y1).mpr ⟨by simpa [y1] using hs1, fun s b hs => by
        cases b <;> simp [y1, hs]⟩, ?_⟩
      simp only [muxFun_apply, y1, Equiv.symm_apply_apply]
      cases hds : d s1 with
      | false => exact absurd hds hds1
      | true => rfl
      | unknown => rfl

/-- **Lemma 5.1 (`lem:lalpha`) of `arXiv:2507.00148`**:
For any `α : K3String n` with `k` uncertain bits, the set of distinct paths of any ternary tree
`t` computing `MUX̃_n` reached by inputs with selector `α` querying all selector bits has size at
least `2^(k+1)`. -/
theorem lem_lalpha {n : ℕ} (t : TernaryTree (Fin (n + 2 ^ n)) K3)
    (ht : t.Computes (hazardFreeExt (muxFun n))) (α : K3String n) :
    let Lα := ((Finset.univ : Finset (K3String (n + 2 ^ n))).filter fun z =>
      (fun i => z (muxIdxEquiv n (Sum.inl i))) = α ∧
        ∀ i : Fin n, muxIdxEquiv n (Sum.inl i) ∈ t.queries z).image t.path
    2 ^ (unknownCount α + 1) ≤ Lα.card := by
  intro Lα
  have hcard_res : (resolutions α).card = 2 ^ unknownCount α := by
    let U := Finset.univ.filter fun i : Fin n => α i = .unknown
    have hbij : (resolutions α).card = (Finset.univ : Finset (U → Bool)).card := by
      refine Finset.card_bij (fun y _ i => y i.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ h
        funext i
        cases hαi : α i with
        | unknown =>
          have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαi⟩
          exact congrFun h ⟨i, hiU⟩
        | false =>
          exact (mem_resolutions_iff.mp hy₁ i false hαi).trans
            (mem_resolutions_iff.mp hy₂ i false hαi).symm
        | true =>
          exact (mem_resolutions_iff.mp hy₁ i true hαi).trans
            (mem_resolutions_iff.mp hy₂ i true hαi).symm
      · intro g _
        let y : Cslib.BitString n := fun i =>
          if h : i ∈ U then g ⟨i, h⟩ else (α i).toOption.getD false
        refine ⟨y, mem_resolutions_iff.mpr fun i b hαi => ?_, ?_⟩
        · have hnot : i ∉ U := by simp [U, hαi]
          cases b <;> simp [y, hnot, hαi]
        · funext ⟨i, hi⟩; simp [y, hi]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rfl
  -- Define `I_α` (single `0` at `s ∈ Res(α)`, else `1`) and `J_α` (single `u` at `s`, else `1`).
  let zI (s : Cslib.BitString n) : K3String (n + 2 ^ n) :=
    mkMuxInput α (fun r => if r = s then .false else .true)
  let zJ (s : Cslib.BitString n) : K3String (n + 2 ^ n) :=
    mkMuxInput α (fun r => if r = s then .unknown else .true)
  -- Every `z ∈ I_α ∪ J_α` queries all `n` selector bits and its distinguished data bit `s`!
  have hmust_sel : ∀ (v : K3) (hv : v ≠ .true) (s : Cslib.BitString n) (hs : s ∈ resolutions α)
      (j : Fin n),
      muxIdxEquiv n (Sum.inl j) ∈ t.queries (mkMuxInput α (fun r => if r =
        s then v else .true)) := by
    intro v hv s hs j
    by_contra hnot
    let z := mkMuxInput α (fun r => if r = s then v else .true)
    -- Flip selector bit `j` to `¬ s j` (which is definite and differs from `s j`).
    let z' := Function.update z (muxIdxEquiv n (Sum.inl j)) (.ofBool (!s j))
    have hsame : t.eval z' = t.eval z := t.eval_eq_of_forall_mem_queries fun k hk => by
      have hkj : k ≠ muxIdxEquiv n (Sum.inl j) := fun h => hnot (h ▸ hk)
      exact Function.update_of_ne hkj _ _
    rw [ht, ht] at hsame
    have hz_ne1 : hazardFreeExt (muxFun n) z ≠ .true := by
      rw [hazardFreeExt_muxFun]
      have hnot1 : ¬ ∀ r ∈ resolutions α, (if r = s then v else Cslib.Logic.Kleene.Value.true) =
          .true := fun h => hv (by simpa using h s hs)
      simp only [hnot1, ↓reduceIte]
      split_ifs <;> decide
    have hz'_eq1 : hazardFreeExt (muxFun n) z' = .true := by
      have hz'_eq : z' = mkMuxInput (Function.update α j (.ofBool (!s j)))
          (fun r => if r = s then v else .true) := by
        funext k
        by_cases hkj : k = muxIdxEquiv n (Sum.inl j)
        · subst hkj; simp [z', mkMuxInput]
        · simp only [z', Function.update_of_ne hkj, z, mkMuxInput]
          cases hsym : (muxIdxEquiv n).symm k with
          | inl i =>
            have hij : i ≠ j :=
              fun h => hkj (by rw [← Equiv.apply_symm_apply (muxIdxEquiv n) k, hsym, h])
            simp [hij]
          | inr r => rfl
      rw [hz'_eq, hazardFreeExt_muxFun]
      have hall1 : ∀ r ∈ resolutions (Function.update α j (.ofBool (!s j))),
          (if r = s then v else Cslib.Logic.Kleene.Value.true) = .true := fun r hr => by
        have hrj : r j = !s j := mem_resolutions_iff.mp hr j (!s j) (by simp)
        have hrs : r ≠ s := fun h => by rw [h] at hrj; cases s j <;> simp at hrj
        simp [hrs]
      have hnot0 : ¬ ∀ r ∈ resolutions (Function.update α j (.ofBool (!s j))),
          (if r = s then v else Cslib.Logic.Kleene.Value.true) = .false := by
        obtain ⟨r0, hr0⟩ := resolutions_nonempty (Function.update α j (.ofBool (!s j)))
        intro h
        have := h r0 hr0
        rw [hall1 r0 hr0] at this; cases this
      simp only [hnot0, ↓reduceIte]
      split_ifs with h
      · rfl
      · exact absurd hall1 h
    exact hz_ne1 (hz'_eq1 ▸ hsame.symm)
  have hmust_data : ∀ (v : K3) (hv : v ≠ .true) (s : Cslib.BitString n) (hs : s ∈ resolutions α),
      muxIdxEquiv n (Sum.inr s) ∈ t.queries (mkMuxInput α (fun r => if r =
        s then v else .true)) := by
    intro v hv s hs
    by_contra hnot
    let z := mkMuxInput α (fun r => if r = s then v else .true)
    let z' := Function.update z (muxIdxEquiv n (Sum.inr s)) .true
    have hsame : t.eval z' = t.eval z := t.eval_eq_of_forall_mem_queries fun k hk => by
      have hks : k ≠ muxIdxEquiv n (Sum.inr s) := fun h => hnot (h ▸ hk)
      exact Function.update_of_ne hks _ _
    rw [ht, ht] at hsame
    have hz_ne1 : hazardFreeExt (muxFun n) z ≠ .true := by
      rw [hazardFreeExt_muxFun]
      have hnot1 : ¬ ∀ r ∈ resolutions α, (if r = s then v else Cslib.Logic.Kleene.Value.true) =
          .true := fun h => hv (by simpa using h s hs)
      simp only [hnot1, ↓reduceIte]
      split_ifs <;> decide
    have hz'_eq1 : hazardFreeExt (muxFun n) z' = .true := by
      have hz'_eq : z' = mkMuxInput α (fun _ => .true) := by
        funext k
        by_cases hks : k = muxIdxEquiv n (Sum.inr s)
        · subst hks; simp [z', mkMuxInput]
        · simp only [z', Function.update_of_ne hks, z, mkMuxInput]
          cases hsym : (muxIdxEquiv n).symm k with
          | inl i => rfl
          | inr r =>
            have hrs : r ≠ s :=
              fun h => hks (by rw [← Equiv.apply_symm_apply (muxIdxEquiv n) k, hsym, h])
            simp [hrs]
      rw [hz'_eq, hazardFreeExt_muxFun]
      have hnot0 : ¬ ∀ r ∈ resolutions α, (Cslib.Logic.Kleene.Value.true : K3) = .false :=
        fun h => by have := h s hs; cases this
      simp only [hnot0, ↓reduceIte]
      split_ifs with h
      · rfl
      · exact absurd (fun _ _ => trivial) h
    exact hz_ne1 (hz'_eq1 ▸ hsame.symm)
  -- Helper: inputs on the same path agree on all queried variables.
  have hsame_q : ∀ (s : TernaryTree (Fin (n + 2 ^ n)) K3) (a b : K3String (n + 2 ^ n)),
      s.path a = s.path b → ∀ i ∈ s.queries a, a i = b i := by
    intro s; induction s with
    | leaf => intro _ _ _ _ hi; simp at hi
    | node i a0 au a1 ih0 ihu ih1 =>
      intro a b hpath j hj
      simp only [TernaryTree.path_node, List.cons.injEq] at hpath
      simp only [TernaryTree.queries_node, Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hpath.1
      · have hbi : b i = a i := hpath.1.symm
        cases ha : a i with
        | false => simp only [ha, hbi] at hpath hj; exact ih0 a b hpath.2 j hj
        | unknown => simp only [ha, hbi] at hpath hj; exact ihu a b hpath.2 j hj
        | true => simp only [ha, hbi] at hpath hj; exact ih1 a b hpath.2 j hj
  -- Embed `(resolutions α) × Bool` into `Lα` via `zI` (for `false`) and `zJ` (for `true`).
  let emb : (Cslib.BitString n × Bool) → K3String (n + 2 ^ n) :=
    fun p => if p.2 then zJ p.1 else zI p.1
  let Pset := (resolutions α) ×ˢ (Finset.univ : Finset Bool)
  have hPcard : Pset.card = 2 ^ (unknownCount α + 1) := by
    rw [Finset.card_product, hcard_res, Finset.card_univ, Fintype.card_bool, pow_succ]
  have hmaps : ∀ p ∈ Pset, t.path (emb p) ∈ Lα := by
    rintro ⟨s, b⟩ hp
    have hs : s ∈ resolutions α := (Finset.mem_product.mp hp).1
    refine Finset.mem_image.mpr ⟨emb (s, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
    · cases b <;> exact muxSel_mkMuxInput _ _
    · intro j; cases b <;> exact hmust_sel _ (by decide) s hs j
  have hinj : Set.InjOn (fun p => t.path (emb p)) (Pset : Set _) := by
    rintro ⟨s1, b1⟩ h1 ⟨s2, b2⟩ h2 hpath
    have hs1 : s1 ∈ resolutions α := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
    have hs2 : s2 ∈ resolutions α := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1
    have hq1 : muxIdxEquiv n (Sum.inr s1) ∈ t.queries (emb (s1, b1)) := by
      cases b1 <;> exact hmust_data _ (by decide) s1 hs1
    have hagree := hsame_q t (emb (s1, b1)) (emb (s2, b2)) hpath _ hq1
    have hval1 : emb (s1, b1) (muxIdxEquiv n (Sum.inr s1)) = if b1 then .unknown else .false := by
      cases b1 <;> simp [emb, zI, zJ, mkMuxInput]
    have hval2 : emb (s2, b2) (muxIdxEquiv n (Sum.inr s1)) =
        if s1 = s2 then (if b2 then .unknown else .false) else .true := by
      cases b2 <;> simp [emb, zI, zJ, mkMuxInput]
    rw [hval1, hval2] at hagree
    by_cases hs12 : s1 = s2
    · subst hs12
      simp only [↓reduceIte] at hagree
      cases b1 <;> cases b2 <;> simp at hagree <;> rfl
    · simp only [hs12, ↓reduceIte] at hagree
      cases b1 <;> cases hagree
  rw [← hPcard, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

/-- Upper-bound subtree `T_α` for `MUX_n` on a fixed list of data bits `l` (Section 5.1, L831):
queries `l` sequentially to check whether all queried data bits equal `0` or all equal `1`. -/
private def muxDataSubtree {ι : Type*} : List ι → TernaryTree ι K3
  | [] => .leaf .unknown
  | [i] => .node i (.leaf .false) (.leaf .unknown) (.leaf .true)
  | i :: l =>
    .node i (mkAllFalse l) (.leaf .unknown) (mkAllTrue l)
where
  mkAllFalse : List ι → TernaryTree ι K3
    | [] => .leaf .false
    | j :: js => .node j (mkAllFalse js) (.leaf .unknown) (.leaf .unknown)
  mkAllTrue : List ι → TernaryTree ι K3
    | [] => .leaf .true
    | j :: js => .node j (.leaf .unknown) (.leaf .unknown) (mkAllTrue js)

private theorem leafCount_mkAllFalse {ι : Type*} (l : List ι) :
    (muxDataSubtree.mkAllFalse l).leafCount = 2 * l.length + 1 := by
  induction l with
  | nil => simp [muxDataSubtree.mkAllFalse]
  | cons _ l ih => simp [muxDataSubtree.mkAllFalse, ih]; omega

private theorem leafCount_mkAllTrue {ι : Type*} (l : List ι) :
    (muxDataSubtree.mkAllTrue l).leafCount = 2 * l.length + 1 := by
  induction l with
  | nil => simp [muxDataSubtree.mkAllTrue]
  | cons _ l ih => simp [muxDataSubtree.mkAllTrue, ih]; omega

private theorem leafCount_muxDataSubtree {ι : Type*} (l : List ι) (hl : 0 < l.length) :
    (muxDataSubtree l).leafCount = 4 * l.length - 1 := by
  cases l with
  | nil => simp at hl
  | cons i js =>
    cases js with
    | nil => simp [muxDataSubtree]
    | cons j ks =>
      simp only [muxDataSubtree, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
        leafCount_mkAllFalse, leafCount_mkAllTrue, List.length_cons]
      omega

private theorem eval_mkAllFalse {ι : Type*} (l : List ι) (x : ι → K3) :
    (muxDataSubtree.mkAllFalse l).eval x = if ∀ j ∈ l, x j = .false then .false else .unknown := by
  induction l with
  | nil => simp [muxDataSubtree.mkAllFalse]
  | cons j js ih =>
    simp only [muxDataSubtree.mkAllFalse, TernaryTree.eval_leaf, TernaryTree.eval_node,
      List.mem_cons, forall_eq_or_imp]
    cases x j <;> simp [ih]

private theorem eval_mkAllTrue {ι : Type*} (l : List ι) (x : ι → K3) :
    (muxDataSubtree.mkAllTrue l).eval x = if ∀ j ∈ l, x j = .true then .true else .unknown := by
  induction l with
  | nil => simp [muxDataSubtree.mkAllTrue]
  | cons j js ih =>
    simp only [muxDataSubtree.mkAllTrue, TernaryTree.eval_leaf, TernaryTree.eval_node,
      List.mem_cons, forall_eq_or_imp]
    cases x j <;> simp [ih]

private theorem eval_muxDataSubtree {ι : Type*} (l : List ι) (hl : 0 < l.length) (x : ι → K3) :
    (muxDataSubtree l).eval x =
      if ∀ j ∈ l, x j = .false then .false
      else if ∀ j ∈ l, x j = .true then .true
      else .unknown := by
  cases l with
  | nil => simp at hl
  | cons i js =>
    cases js with
    | nil =>
      simp only [muxDataSubtree, TernaryTree.eval_leaf, TernaryTree.eval_node, List.mem_singleton,
        forall_eq]
      cases x i <;> simp
    | cons j ks =>
      simp only [muxDataSubtree, TernaryTree.eval_leaf, TernaryTree.eval_node, eval_mkAllFalse,
        eval_mkAllTrue,
        List.mem_cons, forall_eq_or_imp]
      cases x i <;> simp

/-- **Theorem 1.8 (`thm:muxsize`) of `arXiv:2507.00148`**:
`2 * 4^n ≤ size_u(MUX_n) ≤ 4^(n+1) - 3^n`. -/
theorem thm_muxsize (n : ℕ) :
    2 * 4 ^ n ≤ TernaryTree.uSize (muxFun n) ∧
      TernaryTree.uSize (muxFun n) ≤ 4 ^ (n + 1) - 3 ^ n := by
  constructor
  · -- Lower bound: sum `|L_α| ≥ 2^(k+1)` over all `α ∈ K3String n`.
    obtain ⟨t, ht, hcard⟩ := TernaryTree.exists_computes_leafCount_eq_uSize (muxFun n)
    let L (α : K3String n) :=
      ((Finset.univ : Finset (K3String (n + 2 ^ n))).filter fun z =>
        muxSel z = α ∧ ∀ i : Fin n, muxIdxEquiv n (Sum.inl i) ∈ t.queries z).image t.path
    have hdisj : ((Finset.univ : Finset (K3String n)) : Set (K3String n)).PairwiseDisjoint L := by
      intro α₁ _ α₂ _ hne
      change Disjoint (L α₁) (L α₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨z₂, hz₂, hpath⟩ := Finset.mem_image.mp hp2
      have ⟨hα1, hq1⟩ := (Finset.mem_filter.mp hz₁).2
      have ⟨hα2, _⟩ := (Finset.mem_filter.mp hz₂).2
      have hsame_q : ∀ (s : TernaryTree (Fin (n + 2 ^ n)) K3) (a b : K3String (n + 2 ^ n)),
          s.path a = s.path b → ∀ i ∈ s.queries a, a i = b i := by
        intro s; induction s with
        | leaf => intro _ _ _ _ hi; simp at hi
        | node i a0 au a1 ih0 ihu ih1 =>
          intro a b hp j hj
          simp only [TernaryTree.path_node, List.cons.injEq] at hp
          simp only [TernaryTree.queries_node, Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · exact hp.1
          · have hbi : b i = a i := hp.1.symm
            cases ha : a i with
            | false => simp only [ha, hbi] at hp hj; exact ih0 a b hp.2 j hj
            | unknown => simp only [ha, hbi] at hp hj; exact ihu a b hp.2 j hj
            | true => simp only [ha, hbi] at hp hj; exact ih1 a b hp.2 j hj
      apply hne
      rw [← hα1, ← hα2]
      funext i
      exact hsame_q t z₁ z₂ hpath.symm _ (hq1 i)
    have hsub : (Finset.univ : Finset (K3String n)).biUnion L ⊆
        (Finset.univ : Finset (K3String (n + 2 ^ n))).image t.path :=
      Finset.biUnion_subset.mpr fun α _ => Finset.image_subset_image (Finset.filter_subset _ _)
    have hsum_le : ∑ α : K3String n, (L α).card ≤ t.leafCount := by
      rw [← Finset.card_biUnion hdisj]
      exact (Finset.card_le_card hsub).trans (t.card_image_path_le_leafCount Finset.univ)
    have hsum_ge : 2 * 4 ^ n ≤ ∑ α : K3String n, 2 ^ (unknownCount α + 1) := by
      -- Partition `α` by `k = unknownCount α` and sum `C(n, k) * 2^(n-k) * 2^(k+1) = 2 * 4^n`.
      have hfib : ∑ α : K3String n, 2 ^ (unknownCount α + 1) =
          ∑ k ∈ Finset.range (n + 1),
            (Finset.univ.filter fun α : K3String n => unknownCount α = k).card * 2 ^ (k + 1) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := unknownCount) (t := Finset.range (n + 1))
          (fun α _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl fun α hα => by rw [(Finset.mem_filter.mp hα).2],
          Finset.sum_const, smul_eq_mul]
      have hcnt : ∀ k ∈ Finset.range (n + 1),
          (Finset.univ.filter fun α : K3String n => unknownCount α = k).card =
            n.choose k * 2 ^ (n - k) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        -- Map `α` to `(U, fun j => ...)` where `U = {i | α i = .unknown}` has size `k`.
        let F := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).sigma fun U =>
          (Finset.univ : Finset (↥((Finset.univ : Finset (Fin n)) \ U) → Bool))
        have hF : F.card = n.choose k * 2 ^ (n - k) := by
          rw [Finset.card_sigma]
          rw [Finset.sum_congr rfl fun U hU => by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
              Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
              Fintype.card_fin, (Finset.mem_powersetCard.mp hU).2]]
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        rw [← hF]
        refine Finset.card_bij
          (fun α _ => ⟨Finset.univ.filter fun i => α i =
            .unknown, fun j => (α j.1).toOption.getD false⟩)
          ?_ ?_ ?_
        · intro α hα
          rw [Finset.mem_sigma, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _⟩
        · intro α₁ _ α₂ _ heq
          have hU : (Finset.univ.filter fun i => α₁ i = .unknown) =
              Finset.univ.filter fun i => α₂ i = .unknown := congrArg Sigma.fst heq
          funext i
          by_cases hi : α₁ i = .unknown
          · have : i ∈ Finset.univ.filter fun j => α₂ j = .unknown := by
              rw [← hU]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            rw [hi, (Finset.mem_filter.mp this).2]
          · have hi2 : α₂ i ≠ .unknown := fun h => hi (by
              have : i ∈ Finset.univ.filter fun j => α₁ j = .unknown := by
                rw [hU]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              exact (Finset.mem_filter.mp this).2)
            have hi_mem1 : i ∈ (Finset.univ : Finset (Fin n)) \
                Finset.univ.filter (fun j => α₁ j = .unknown) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
            have hi_mem2 : i ∈ (Finset.univ : Finset (Fin n)) \
                Finset.univ.filter (fun j => α₂ j = .unknown) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hi2]⟩
            have hsig : ∀ (U1 U2 : Finset (Fin n))
                (f1 : ↥((Finset.univ : Finset (Fin n)) \ U1) → Bool)
                (f2 : ↥((Finset.univ : Finset (Fin n)) \ U2) → Bool),
                (⟨U1, f1⟩ : Σ U : Finset (Fin n),
                  ↥((Finset.univ : Finset (Fin n)) \ U) → Bool) = ⟨U2, f2⟩ →
                ∀ (j : Fin n) (hj1 : j ∈ Finset.univ \ U1) (hj2 : j ∈ Finset.univ \ U2),
                  f1 ⟨j, hj1⟩ = f2 ⟨j, hj2⟩ := by
              rintro U1 U2 f1 f2 heq j hj1 hj2; cases heq; rfl
            have h12 : (α₁ i).toOption.getD false = (α₂ i).toOption.getD false :=
              hsig _ _ _ _ heq i hi_mem1 hi_mem2
            cases h1 : α₁ i <;> cases h2 : α₂ i <;> simp_all
        · rintro ⟨U, b⟩ hUb
          rw [Finset.mem_sigma, Finset.mem_powersetCard] at hUb
          let α : K3String n := fun i =>
            if h : i ∈ U then .unknown else .ofBool (b ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              h⟩⟩)
          have hUeq : (Finset.univ.filter fun i => α i = .unknown) = U := by
            ext i; by_cases h : i ∈ U <;> simp [α, h, Cslib.Logic.Kleene.Value.ofBool_ne_unknown]
          refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [unknownCount_eq_card]; rw [hUeq]; exact hUb.1.2⟩, ?_⟩
          have hsig : ∀ (U' : Finset (Fin n))
              (f' : ↥((Finset.univ : Finset (Fin n)) \ U') → Bool),
              U' = U →
              (∀ (j : Fin n) (hj' : j ∈ Finset.univ \ U') (hj : j ∈ Finset.univ \ U),
                f' ⟨j, hj'⟩ = b ⟨j, hj⟩) →
              (⟨U', f'⟩ : Σ V : Finset (Fin n),
                ↥((Finset.univ : Finset (Fin n)) \ V) → Bool) = ⟨U, b⟩ := by
            rintro _ _ rfl hf
            exact Sigma.ext rfl (heq_of_eq (funext fun ⟨j, hj⟩ => hf j hj hj))
          refine hsig _ _ hUeq fun i hi' hi => ?_
          have hnotU : i ∉ U := (Finset.mem_sdiff.mp hi).2
          simp [α, hnotU]
      rw [hfib]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (Finset.univ.filter fun α : K3String n => unknownCount α = k).card * 2 ^ (k + 1) =
            2 * 2 ^ n * n.choose k := fun k hk => by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hcnt k hk]
        have hpow : 2 ^ (n - k) * 2 ^ (k + 1) = 2 * 2 ^ n := by
          rw [← pow_add, show n - k + (k + 1) = n + 1 by omega, pow_succ]; ring
        calc
          n.choose k * 2 ^ (n - k) * 2 ^ (k + 1) = n.choose k * (2 ^ (n - k) * 2 ^ (k + 1)) := by
            ring
          _ = 2 * 2 ^ n * n.choose k := by rw [hpow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose]
      have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      linarith
    rw [← hcard]
    exact hsum_ge.trans ((Finset.sum_le_sum fun α _ => lem_lalpha t ht α).trans hsum_le)
  · -- Upper bound: query all `n` selector bits, then run `muxDataSubtree` on `resolutions α`.
    let tree : TernaryTree (Fin (n + 2 ^ n)) K3 :=
      TernaryTree.graft
        ((Finset.univ : Finset (Fin n)).toList.map fun i => muxIdxEquiv n (Sum.inl i))
        (fun a => muxDataSubtree
          ((resolutions (muxSel a)).toList.map fun s => muxIdxEquiv n (Sum.inr s)))
        (fun _ => .unknown)
    have hcomp : tree.Computes (hazardFreeExt (muxFun n)) := fun z => by
      rw [TernaryTree.eval_graft]
      set a' : K3String (n + 2 ^ n) := fun j =>
        if j ∈ (Finset.univ : Finset (Fin n)).toList.map (fun i => muxIdxEquiv n (Sum.inl i))
        then z j else .unknown
      have hsel : muxSel a' = muxSel z := by
        funext i
        simp [muxSel, a']
      have hlen : 0 < ((resolutions (muxSel a')).toList.map
          fun s => muxIdxEquiv n (Sum.inr s)).length := by
        rw [List.length_map, Finset.length_toList]
        exact Finset.card_pos.mpr (resolutions_nonempty _)
      rw [eval_muxDataSubtree _ hlen, hsel]
      have hz_eq : z = mkMuxInput (muxSel z) (muxData z) := by
        funext k
        have heq : k = muxIdxEquiv n ((muxIdxEquiv n).symm k) := (Equiv.apply_symm_apply _ k).symm
        conv_lhs => rw [heq]
        cases hsym : (muxIdxEquiv n).symm k with
        | inl i => simp [mkMuxInput, muxSel, hsym]
        | inr s => simp [mkMuxInput, muxData, hsym]
      conv_rhs => rw [hz_eq]
      rw [hazardFreeExt_muxFun]
      have hiff0 : (∀ k ∈ (resolutions (muxSel z)).toList.map
            (fun s => muxIdxEquiv n (Sum.inr s)), z k = .false) ↔
          ∀ s ∈ resolutions (muxSel z), muxData z s = .false := by
        simp [muxData]
      have hiff1 : (∀ k ∈ (resolutions (muxSel z)).toList.map
            (fun s => muxIdxEquiv n (Sum.inr s)), z k = .true) ↔
          ∀ s ∈ resolutions (muxSel z), muxData z s = .true := by
        simp [muxData]
      simp only [hiff0, hiff1]
    -- Compute `leafCount` of `graft l k a` = `∑_{assignments to l} (k ...).leafCount`.
    have hleaf_graft : ∀ (l : List (Fin n)) (k : K3String (n + 2 ^ n) →
      TernaryTree (Fin (n + 2 ^ n)) K3)
        (a : K3String (n + 2 ^ n)), l.Nodup →
        (TernaryTree.graft (l.map fun i => muxIdxEquiv n (Sum.inl i)) k a).leafCount =
          ∑ α : (Fin n → K3),
            if ∀ i, i ∉ l → α i = a (muxIdxEquiv n (Sum.inl i)) then
              (k (fun j => match (muxIdxEquiv n).symm j with
                | Sum.inl i => α i
                | Sum.inr s => a (muxIdxEquiv n (Sum.inr s)))).leafCount
            else 0 := by
      intro l
      induction l with
      | nil =>
        intro k a _
        let α₀ : K3String n := fun i => a (muxIdxEquiv n (Sum.inl i))
        rw [Finset.sum_eq_single α₀]
        · simp only [List.map_nil, TernaryTree.graft_nil]
          have : (fun j => match (muxIdxEquiv n).symm j with
              | Sum.inl i => α₀ i
              | Sum.inr s => a (muxIdxEquiv n (Sum.inr s))) = a := by
            funext j
            have heq := (Equiv.apply_symm_apply (muxIdxEquiv n) j).symm
            cases hsym : (muxIdxEquiv n).symm j <;> simp [α₀, ← hsym, ← heq]
          rw [this]
          have hall : ∀ i, i ∉ ([] : List (Fin n)) → α₀ i = a (muxIdxEquiv n (Sum.inl i)) :=
            fun _ _ => rfl
          split_ifs
          rfl
        · intro α _ hne
          have hnot : ¬ ∀ i, i ∉ ([] : List (Fin n)) → α i = a (muxIdxEquiv n (Sum.inl i)) :=
            fun h => hne (funext fun i => h i List.not_mem_nil)
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      | cons i0 ls ih =>
        intro k a hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, TernaryTree.graft_cons,
          TernaryTree.leafCount_node]
        rw [ih _ _ hnd.2, ih _ _ hnd.2, ih _ _ hnd.2, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hcond : (∀ i, i ∉ i0 :: ls → α i = a (muxIdxEquiv n (Sum.inl i))) ↔
            (∀ i, i ∉ ls → i ≠ i0 → α i = a (muxIdxEquiv n (Sum.inl i))) := by
          constructor
          · intro h i hi hii; exact h i (by simp [hi, hii])
          · intro h i hi
            rw [List.mem_cons, not_or] at hi
            exact h i hi.2 hi.1
        by_cases hrest : ∀ i, i ∉ ls → i ≠ i0 → α i = a (muxIdxEquiv n (Sum.inl i))
        · have hi0_in : ∀ v : K3,
              (∀ i, i ∉ ls → α i = Function.update a (muxIdxEquiv n (Sum.inl i0)) v
                (muxIdxEquiv n (Sum.inl i))) ↔ α i0 = v := fun v => by
            constructor
            · intro h; simpa using h i0 hnd.1
            · intro h i hi
              by_cases hii : i = i0
              · subst hii; simpa using h
              · simp [hii, hrest i hi hii]
          have hupd_eq : ∀ v : K3,
              (fun j => match (muxIdxEquiv n).symm j with
                | Sum.inl i => α i
                | Sum.inr s => Function.update a (muxIdxEquiv n (Sum.inl i0)) v
                    (muxIdxEquiv n (Sum.inr s))) =
              (fun j => match (muxIdxEquiv n).symm j with
                | Sum.inl i => α i
                | Sum.inr s => a (muxIdxEquiv n (Sum.inr s))) := fun v => by
            funext j; cases (muxIdxEquiv n).symm j <;> simp
          have hcond_pos : ∀ i, i ∉ i0 :: ls → α i = a (muxIdxEquiv n (Sum.inl i)) :=
            hcond.mpr hrest
          simp only [hi0_in .false, hi0_in .unknown, hi0_in .true, hupd_eq]
          cases hα0 : α i0 <;> simp only [↓reduceIte, reduceCtorEq, add_zero, zero_add] <;>
            (split_ifs; rfl)
        · have hnot0 : ¬ ∀ i, i ∉ ls → α i = Function.update a (muxIdxEquiv n (Sum.inl i0)) .false
              (muxIdxEquiv n (Sum.inl i)) := fun h => hrest fun i hi hii => by
            simpa [hii] using h i hi
          have hnotu : ¬ ∀ i, i ∉ ls → α i = Function.update a (muxIdxEquiv n (Sum.inl i0)) .unknown
              (muxIdxEquiv n (Sum.inl i)) := fun h => hrest fun i hi hii => by
            simpa [hii] using h i hi
          have hnot1 : ¬ ∀ i, i ∉ ls → α i = Function.update a (muxIdxEquiv n (Sum.inl i0)) .true
              (muxIdxEquiv n (Sum.inl i)) := fun h => hrest fun i hi hii => by
            simpa [hii] using h i hi
          have hnot_c : ¬ ∀ i, i ∉ i0 :: ls → α i = a (muxIdxEquiv n (Sum.inl i)) :=
            fun h => hrest (hcond.mp h)
          simp only [hnot_c, hnot0, hnotu, hnot1, ↓reduceIte, add_zero]
    have htree_leaf : tree.leafCount = 4 ^ (n + 1) - 3 ^ n := by
      have h1 := hleaf_graft (Finset.univ : Finset (Fin n)).toList
        (fun a => muxDataSubtree
          ((resolutions (muxSel a)).toList.map fun s => muxIdxEquiv n (Sum.inr s)))
        (fun _ => .unknown) (Finset.nodup_toList _)
      have htree_eq : tree.leafCount = ∑ α : K3String n, (4 * 2 ^ unknownCount α - 1) := by
        rw [h1]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hcond : ∀ i : Fin n, i ∉ (Finset.univ : Finset (Fin n)).toList →
            α i = (fun _ => Cslib.Logic.Kleene.Value.unknown) (muxIdxEquiv n (Sum.inl i)) :=
          fun i hi => absurd (Finset.mem_toList.mpr (Finset.mem_univ i)) hi
        split_ifs with h; swap
        · exact absurd hcond h
        have hsel_eq : muxSel (fun j => match (muxIdxEquiv n).symm j with
            | Sum.inl i => α i
            | Sum.inr _ => Cslib.Logic.Kleene.Value.unknown) = α := by
          funext i; simp [muxSel]
        rw [hsel_eq]
        have hlen : ((resolutions α).toList.map fun s => muxIdxEquiv n (Sum.inr s)).length =
            2 ^ unknownCount α := by
          rw [List.length_map, Finset.length_toList]
          -- Reuse the cardinality calculation for `resolutions α`!
          let U := Finset.univ.filter fun i : Fin n => α i = .unknown
          have hbij : (resolutions α).card = (Finset.univ : Finset (U → Bool)).card := by
            refine Finset.card_bij (fun y _ i => y i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro y₁ hy₁ y₂ hy₂ h
              funext i
              cases hαi : α i with
              | unknown => exact congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαi⟩⟩
              | false =>
                exact (mem_resolutions_iff.mp hy₁ i false hαi).trans
                  (mem_resolutions_iff.mp hy₂ i false hαi).symm
              | true =>
                exact (mem_resolutions_iff.mp hy₁ i true hαi).trans
                  (mem_resolutions_iff.mp hy₂ i true hαi).symm
            · intro g _
              let y : Cslib.BitString n := fun i =>
                if h : i ∈ U then g ⟨i, h⟩ else (α i).toOption.getD false
              refine ⟨y, mem_resolutions_iff.mpr fun i b hαi => ?_, by
                funext ⟨i, hi⟩; simp [y, hi]⟩
              have hnot : i ∉ U := by simp [U, hαi]
              cases b <;> simp [y, hnot, hαi]
          rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          rfl
        rw [leafCount_muxDataSubtree _ (by rw [hlen]; exact Nat.one_le_pow _ _ (by decide)), hlen]
      rw [htree_eq]
      -- Compute `∑ α, (4 * 2^(unknownCount α) - 1) = 4^(n+1) - 3^n`.
      have hpos_term : ∀ α : K3String n, 1 ≤ 4 * 2 ^ unknownCount α := fun α => by
        have := Nat.one_le_pow (unknownCount α) 2 (by decide); omega
      have hsum_add : (∑ α : K3String n, (4 * 2 ^ unknownCount α - 1)) + 3 ^ n =
          ∑ α : K3String n, 4 * 2 ^ unknownCount α := by
        have h3 : (∑ _α : K3String n, (1 : ℕ)) = 3 ^ n := by
          simp; rfl
        rw [← h3, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ => Nat.sub_add_cancel (hpos_term α)
      have hsum_4 : ∑ α : K3String n, 4 * 2 ^ unknownCount α = 4 ^ (n + 1) := by
        have hfib : ∑ α : K3String n, 4 * 2 ^ unknownCount α =
            2 * ∑ α : K3String n, 2 ^ (unknownCount α + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by rw [pow_succ]; ring
        -- Reuse the `2 * 4^n` sum calculation!
        have hsum2 : ∑ α : K3String n, 2 ^ (unknownCount α + 1) = 2 * 4 ^ n := by
          have hfib' : ∑ α : K3String n, 2 ^ (unknownCount α + 1) =
              ∑ k ∈ Finset.range (n + 1),
                (Finset.univ.filter fun α : K3String n => unknownCount α =
                  k).card * 2 ^ (k + 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := unknownCount) (t := Finset.range (n + 1))
              (fun α _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
                ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))))]
            refine Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_congr rfl fun α hα => by rw [(Finset.mem_filter.mp hα).2],
                Finset.sum_const, smul_eq_mul]
          -- Wait: even simpler! Product over coordinates `∏_{i : Fin n} (if α i = .unknown then 2
          -- else 1)`!
          have hprod : ∑ α : K3String n, 2 ^ unknownCount α = (2 + 1 + 1) ^ n := by
            have hterm : ∀ α : K3String n,
                2 ^ unknownCount α = ∏ i : Fin n, (match α i with | .unknown => 2 | _ => 1) :=
                  fun α => by
              have : (∏ i : Fin n, (match α i with | .unknown => (2 : ℕ) | _ => 1)) =
                  ∏ i ∈ Finset.univ.filter (fun i : Fin n => α i = .unknown), 2 := by
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
                  (fun i : Fin n => α i = .unknown)]
                have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => α i = .unknown),
                    match α i with | .unknown => (2 : ℕ) | _ => 1) =
                    ∏ i ∈ Finset.univ.filter (fun i : Fin n => α i = .unknown), 2 :=
                  Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
                have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ α i = .unknown),
                    match α i with | .unknown => (2 : ℕ) | _ => 1) = 1 :=
                  Finset.prod_eq_one fun i hi => by
                    cases h : α i with
                    | unknown => exact absurd h (Finset.mem_filter.mp hi).2
                    | false => rfl
                    | true => rfl
                rw [h1, h2, mul_one]
              rw [this, Finset.prod_const]; rfl
            have hps := Fintype.prod_sum (fun (_ : Fin n) (v : K3) =>
              match v with | .unknown => (2 : ℕ) | _ => 1)
            rw [Finset.sum_congr rfl fun α _ => hterm α, ← hps]
            have hsum_k3 : ∑ v : K3, (match v with | .unknown => (2 : ℕ) | _ => 1) = 2 + 1 + 1 := by
              decide
            simp [hsum_k3]
          have hmul2 : ∑ α : K3String n, 2 ^ (unknownCount α + 1) =
              2 * ∑ α : K3String n, 2 ^ unknownCount α := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by rw [pow_succ]; ring
          rw [hmul2, hprod]
        rw [hfib, hsum2, pow_succ]; ring
      omega
    exact (TernaryTree.uSize_le_leafCount hcomp).trans_eq htree_leaf

/-! ## Section 6: Theorem 1.12 (`thm:kbitsize`) — Limited Uncertainty -/

/-- The `k`-bit hazard-free decision tree `T^k` constructed from a Boolean decision tree `T`
(Section 6, `app:kbit`). -/
@[expose] def kBitTree {ι : Type*} : ℕ → Cslib.DecisionTree ι Bool → TernaryTree ι K3
  | 0, t =>
    match t with
    | .leaf b => .leaf (.ofBool b)
    | .node i l r => .node i (kBitTree 0 l) (.leaf .unknown) (kBitTree 0 r)
  | k + 1, t =>
    match t with
    | .leaf b => .leaf (.ofBool b)
    | .node i l r =>
      .node i (kBitTree (k + 1) l) ((kBitTree k l).product (kBitTree k r)) (kBitTree (k + 1) r)

private theorem eval_kBitTree_zero {n : ℕ} (t : Cslib.DecisionTree (Fin n) Bool)
    (x : K3String n) (hx : unknownCount x = 0) :
    (kBitTree 0 t).eval x = .ofBool (t.eval fun i => (x i).toOption.getD false) := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr =>
    have hxi : x i ≠ .unknown := fun h => by
      have : 0 < unknownCount x :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    cases h : x i with
    | unknown => exact absurd h hxi
    | false => simpa [kBitTree, TernaryTree.eval_leaf, TernaryTree.eval_node, h] using ihl
    | true => simpa [kBitTree, TernaryTree.eval_leaf, TernaryTree.eval_node, h] using ihr

private theorem eval_kBitTree {n : ℕ} (k : ℕ) (t : Cslib.DecisionTree (Fin n) Bool)
    (ρ : Cslib.BitString.PartialAssignment (Fin n)) (hro : IsReadOnce t ρ)
    (f : Cslib.BooleanFunction n)
    (hf : ∀ y : Cslib.BitString n, ρ.Agrees y → t.eval y = f y)
    (x : K3String n) (hx : K3Agrees ρ x) (hk : unknownCount x ≤ k) :
    (kBitTree k t).eval x = hazardFreeExt f x := by
  induction k generalizing t ρ x with
  | zero =>
    have h0 : unknownCount x = 0 := Nat.le_zero.mp hk
    rw [eval_kBitTree_zero t x h0]
    let y : Cslib.BitString n := fun i => (x i).toOption.getD false
    have hxy : x = ofBitString y := by
      funext i
      cases hxi : x i with
      | unknown =>
        have : 0 < unknownCount x :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
        omega
      | false => simp [y, ofBitString_apply, hxi]
      | true => simp [y, ofBitString_apply, hxi]
    rw [hxy, hazardFreeExt_ofBitString]
    have hy : (fun i => (ofBitString y i).toOption.getD false) = y :=
      funext fun i => by rw [ofBitString_apply]; cases y i <;> rfl
    rw [hy]
    congr 1
    exact hf y fun i b hi => by
      have := hx i b hi
      rw [hxy, ofBitString_apply, Cslib.Logic.Kleene.Value.ofBool_inj] at this
      exact this
  | succ k ihk =>
    induction t generalizing ρ x with
    | leaf b =>
      simp only [kBitTree, TernaryTree.eval_leaf]
      symm
      rw [hazardFreeExt_eq_ofBool_iff]
      intro y hy
      exact (hf y fun i c hc => mem_resolutions_iff.mp hy i c (hx i c hc)).symm
    | node i left right ihl ihr =>
      obtain ⟨hρi, hroL, hroR⟩ := hro
      have hfL : ∀ y : Cslib.BitString n,
          Cslib.BitString.PartialAssignment.Agrees (Function.update ρ i (some false)) y →
          left.eval y = f y := fun y hy => by
        have hya : ρ.Agrees y := fun j c hj => by
          by_cases hji : j = i
          · subst hji; rw [hρi] at hj; cases hj
          · exact hy j c (by rwa [Function.update_of_ne hji])
        have hyi : y i = false := hy i false (by simp)
        simpa [Cslib.DecisionTree.eval_node, hyi] using hf y hya
      have hfR : ∀ y : Cslib.BitString n,
          Cslib.BitString.PartialAssignment.Agrees (Function.update ρ i (some true)) y →
          right.eval y = f y := fun y hy => by
        have hya : ρ.Agrees y := fun j c hj => by
          by_cases hji : j = i
          · subst hji; rw [hρi] at hj; cases hj
          · exact hy j c (by rwa [Function.update_of_ne hji])
        have hyi : y i = true := hy i true (by simp)
        simpa [Cslib.DecisionTree.eval_node, hyi] using hf y hya
      simp only [kBitTree, TernaryTree.eval_node]
      cases hxi : x i with
      | false =>
        refine ihl (Function.update ρ i (some false)) hroL hfL x (fun j c hj => ?_) hk
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]; rfl
        · exact hx j c (by rwa [Function.update_of_ne hji] at hj)
      | true =>
        refine ihr (Function.update ρ i (some true)) hroR hfR x (fun j c hj => ?_) hk
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]; rfl
        · exact hx j c (by rwa [Function.update_of_ne hji] at hj)
      | unknown =>
        rw [TernaryTree.eval_product]
        have hcnt_upd : ∀ b : Bool, unknownCount (Function.update x i (.ofBool b)) ≤ k :=
          fun b => by
          have hset : (Finset.univ.filter fun j : Fin n => Function.update x i (.ofBool b) j =
            .unknown) =
              (Finset.univ.filter fun j : Fin n => x j = .unknown).erase i := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [Cslib.Logic.Kleene.Value.ofBool_ne_unknown]
            · simp [hji]
          dsimp only [unknownCount_eq_card]
          have hmem : i ∈ Finset.univ.filter fun j : Fin n => x j = .unknown :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
          rw [hset, Finset.card_erase_of_mem hmem]
          change unknownCount x - 1 ≤ k; omega
        have hindep : ∀ (m : ℕ) (s : Cslib.DecisionTree (Fin n) Bool)
            (σ : Cslib.BitString.PartialAssignment (Fin n)) (z : K3String n) (v : K3),
            IsReadOnce s σ → σ i ≠ none →
              (kBitTree m s).eval (Function.update z i v) = (kBitTree m s).eval z := by
          intro m; induction m with
          | zero =>
            intro s; induction s with
            | leaf => intro _ _ _ _ _; rfl
            | node j l r ihll ihrr =>
              intro σ z v ⟨hσj, hl, hr⟩ hσi
              have hji : j ≠ i := fun h => hσi (h ▸ hσj)
              simp only [kBitTree, TernaryTree.eval_leaf, TernaryTree.eval_node,
                Function.update_of_ne hji]
              cases z j with
              | unknown => rfl
              | false => exact ihll _ z v hl (by rwa [Function.update_of_ne hji.symm])
              | true => exact ihrr _ z v hr (by rwa [Function.update_of_ne hji.symm])
          | succ m ihm =>
            intro s; induction s with
            | leaf => intro _ _ _ _ _; rfl
            | node j l r ihll ihrr =>
              intro σ z v ⟨hσj, hl, hr⟩ hσi
              have hji : j ≠ i := fun h => hσi (h ▸ hσj)
              simp only [kBitTree, TernaryTree.eval_node,
                Function.update_of_ne hji]
              cases z j with
              | false => exact ihll _ z v hl (by rwa [Function.update_of_ne hji.symm])
              | true => exact ihrr _ z v hr (by rwa [Function.update_of_ne hji.symm])
              | unknown =>
                rw [TernaryTree.eval_product, TernaryTree.eval_product,
                  ihm l _ z v hl (by rwa [Function.update_of_ne hji.symm]),
                  ihm r _ z v hr (by rwa [Function.update_of_ne hji.symm])]
        have hagree_upd : ∀ b : Bool,
            K3Agrees (Function.update ρ i (some b)) (Function.update x i (.ofBool b)) :=
              fun b j c hj => by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; simp [hj]
          · rw [Function.update_of_ne hji] at hj ⊢; exact hx j c hj
        have hev0 : (kBitTree k left).eval x = hazardFreeExt f (Function.update x i .false) := by
          rw [← hindep k left (Function.update ρ i (some false)) x .false hroL (by simp)]
          exact ihk left (Function.update ρ i (some false)) hroL hfL _ (hagree_upd false)
            (hcnt_upd false)
        have hev1 : (kBitTree k right).eval x = hazardFreeExt f (Function.update x i .true) := by
          rw [← hindep k right (Function.update ρ i (some true)) x .true hroR (by simp)]
          exact ihk right (Function.update ρ i (some true)) hroR hfR _ (hagree_upd true)
            (hcnt_upd true)
        rw [hev0, hev1]
        have hdiff : ∀ (a b : K3),
            hazardFreeExt f (Function.update x i .false) = a →
            hazardFreeExt f (Function.update x i .true) = b →
            (if a = b then a else .unknown) = hazardFreeExt f x := fun a b ha hb => by
          cases a <;> cases b <;> simp only [↓reduceIte, reduceCtorEq]
          all_goals
            first
            | exact ((hazardFreeExt_update_unknown f hxi false).mpr ⟨ha, hb⟩).symm
            | exact ((hazardFreeExt_update_unknown f hxi true).mpr ⟨ha, hb⟩).symm
            | (cases hu : hazardFreeExt f x with
               | unknown => rfl
               | false =>
                 have ⟨hfa, hfb⟩ := (hazardFreeExt_update_unknown f hxi false).mp hu
                 rw [hfa] at ha; rw [hfb] at hb
                 simp [Cslib.Logic.Kleene.Value.ofBool_false] at ha hb
               | true =>
                 have ⟨hta, htb⟩ := (hazardFreeExt_update_unknown f hxi true).mp hu
                 rw [hta] at ha; rw [htb] at hb
                 simp [Cslib.Logic.Kleene.Value.ofBool_true] at ha hb)
        exact hdiff _ _ rfl rfl

private theorem depth_kBitTree_zero {ι : Type*} (t : Cslib.DecisionTree ι Bool) :
    (kBitTree 0 t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ ihl ihr =>
    simp only [kBitTree, TernaryTree.depth_node, TernaryTree.depth_leaf,
      Cslib.DecisionTree.depth_node, ihl, ihr]
    omega

private theorem leafCount_kBitTree_zero {ι : Type*} (t : Cslib.DecisionTree ι Bool) :
    (kBitTree 0 t).leafCount = 2 * t.leafCount - 1 := by
  induction t with
  | leaf => simp [kBitTree, Cslib.DecisionTree.leafCount]
  | node _ l r ihl ihr =>
    have hl := l.leafCount_pos; have hr := r.leafCount_pos
    simp only [kBitTree, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
      Cslib.DecisionTree.leafCount, ihl, ihr]
    omega

/-- Key recurrence for `kBitTree (k + 1)` leaf count:
`L(T^{k+1}) ≤ L(T) + ∑_{v ∈ I(T)} L(T^k_{v,0}) * L(T^k_{v,1})`. -/
private theorem leafCount_kBitTree_succ_le_sum {ι : Type*} (k : ℕ)
    (t : Cslib.DecisionTree ι Bool) (B : ℕ)
    (hB : ∀ (l r : Cslib.DecisionTree ι Bool),
      l.leafCount + r.leafCount ≤ t.leafCount →
        (kBitTree k l).leafCount * (kBitTree k r).leafCount ≤ B) :
    (kBitTree (k + 1) t).leafCount ≤ t.leafCount + t.nodeCount * B := by
  have hgen : ∀ s : Cslib.DecisionTree ι Bool, s.leafCount ≤ t.leafCount →
      (kBitTree (k + 1) s).leafCount ≤ s.leafCount + s.nodeCount * B := by
    intro s
    induction s with
    | leaf b => intro _; simp [kBitTree, Cslib.DecisionTree.leafCount]
    | node i l r ihl ihr =>
      intro hs
      have hlr : l.leafCount + r.leafCount ≤ t.leafCount := hs
      have hl : l.leafCount ≤ t.leafCount := (Nat.le_add_right _ _).trans hlr
      have hr : r.leafCount ≤ t.leafCount := (Nat.le_add_left _ _).trans hlr
      have hprod :=
        (TernaryTree.leafCount_product_le (kBitTree k l) (kBitTree k r)).trans (hB l r hlr)
      have h1 := ihl hl
      have h2 := ihr hr
      simp only [kBitTree, TernaryTree.leafCount_node, Cslib.DecisionTree.leafCount,
        Cslib.DecisionTree.nodeCount_node]
      calc
        (kBitTree (k + 1) l).leafCount + ((kBitTree k l).product (kBitTree k r)).leafCount +
            (kBitTree (k + 1) r).leafCount
            ≤ (l.leafCount + l.nodeCount * B) + B + (r.leafCount + r.nodeCount * B) := by omega
        _ = (l.leafCount + r.leafCount) + (l.nodeCount + r.nodeCount + 1) * B := by ring
  exact hgen t le_rfl

private theorem leafCount_kBitTree_one_le {ι : Type*} (t : Cslib.DecisionTree ι Bool) :
    (kBitTree 1 t).leafCount ≤ t.leafCount ^ 3 := by
  have hB : ∀ (l r : Cslib.DecisionTree ι Bool),
      l.leafCount + r.leafCount ≤ t.leafCount →
        (kBitTree 0 l).leafCount * (kBitTree 0 r).leafCount ≤ (t.leafCount - 1) ^ 2 := by
    intro l r hlr
    rw [leafCount_kBitTree_zero, leafCount_kBitTree_zero]
    have hl := l.leafCount_pos; have hr := r.leafCount_pos
    have h1 : (2 * l.leafCount - 1) * (2 * r.leafCount - 1) ≤
      (l.leafCount + r.leafCount - 1) ^ 2 := by
      zify [hl, hr, show 1 ≤ 2 * l.leafCount by omega, show 1 ≤ 2 * r.leafCount by omega,
        show 1 ≤ l.leafCount + r.leafCount by omega]
      nlinarith [sq_nonneg ((l.leafCount : ℤ) - r.leafCount)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  have hsum := leafCount_kBitTree_succ_le_sum 0 t ((t.leafCount - 1) ^ 2) hB
  have hnode := t.leafCount_eq_nodeCount_add_one
  have hpos := t.leafCount_pos
  have hstep : t.leafCount + t.nodeCount * (t.leafCount - 1) ^ 2 ≤ t.leafCount ^ 3 := by
    zify [hpos]
    have hnode' : (t.nodeCount : ℤ) = (t.leafCount : ℤ) - 1 := by omega
    rw [hnode']
    nlinarith
  exact hsum.trans hstep

private theorem leafCount_kBitTree_sub_le {ι : Type*} (k : ℕ) (t : Cslib.DecisionTree ι Bool) :
    (kBitTree (k + 1) t).leafCount ≤ t.leafCount ^ (2 ^ (k + 2) - 1) := by
  induction k generalizing t with
  | zero =>
    simpa using leafCount_kBitTree_one_le t
  | succ k ih =>
    -- Prove by induction on `s` that if `s` has `s.leafCount < t.leafCount`... even simpler:
    -- `leafCount (kBitTree (k + 1) l) ≤ l.leafCount ^ (2^(k+2) - 1) ≤ (t.leafCount - 1) ^ (2^(k+2)
    -- - 1)`
    -- NO! Even sharper: `(kBitTree (k+1) l).leafCount ≤ l.leafCount ^ E`, and since `l.leafCount ≤
    -- t.leafCount - 1`
    -- whenever `l.leafCount + r.leafCount ≤ t.leafCount` and `r.leafCount ≥ 1`:
    -- Wait: `(t.leafCount - 1)^E ≤ t.leafCount^E - 1` (for `t.leafCount ≥ 1, E ≥ 1`)!
    -- So `B = (t.leafCount ^ (2^(k+2) - 1) - 1) ^ 2` works!
    set E := 2 ^ (k + 2) - 1
    have hEpos : 1 ≤ E := by
      have : 4 ≤ 2 ^ (k + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hB : ∀ (l r : Cslib.DecisionTree ι Bool),
        l.leafCount + r.leafCount ≤ t.leafCount →
          (kBitTree (k + 1) l).leafCount * (kBitTree (k + 1) r).leafCount ≤
            (t.leafCount ^ E - 1) ^ 2 := by
      intro l r hlr
      have hl_pos := l.leafCount_pos; have hr_pos := r.leafCount_pos
      have hl_lt : l.leafCount ≤ t.leafCount - 1 := by omega
      have hr_lt : r.leafCount ≤ t.leafCount - 1 := by omega
      have hpow_lt : ∀ a : ℕ, 1 ≤ a → a ≤ t.leafCount - 1 → a ^ E ≤ t.leafCount ^ E - 1 := by
        intro a ha hat
        have hlt : a < t.leafCount := by omega
        have hpow : a ^ E < t.leafCount ^ E :=
          Nat.pow_lt_pow_left hlt (by omega)
        omega
      have hlE : (kBitTree (k + 1) l).leafCount ≤ t.leafCount ^ E - 1 :=
        (ih l).trans (hpow_lt l.leafCount hl_pos hl_lt)
      have hrE : (kBitTree (k + 1) r).leafCount ≤ t.leafCount ^ E - 1 :=
        (ih r).trans (hpow_lt r.leafCount hr_pos hr_lt)
      calc
        (kBitTree (k + 1) l).leafCount * (kBitTree (k + 1) r).leafCount
            ≤ (t.leafCount ^ E - 1) * (t.leafCount ^ E - 1) := Nat.mul_le_mul hlE hrE
        _ = (t.leafCount ^ E - 1) ^ 2 := by ring
    have hsum := leafCount_kBitTree_succ_le_sum (k + 1) t ((t.leafCount ^ E - 1) ^ 2) hB
    have hnode := t.leafCount_eq_nodeCount_add_one
    have hpos := t.leafCount_pos
    have hpow_pos : 1 ≤ t.leafCount ^ E := Nat.one_le_pow _ _ hpos
    have hstep : t.leafCount + t.nodeCount * (t.leafCount ^ E - 1) ^ 2 ≤
        t.leafCount * (t.leafCount ^ E) ^ 2 := by
      zify [hpos, hpow_pos]
      have hnode' : (t.nodeCount : ℤ) = (t.leafCount : ℤ) - 1 := by omega
      rw [hnode']
      have h1 : (1 : ℤ) ≤ (t.leafCount : ℤ) ^ E := by exact_mod_cast hpow_pos
      nlinarith [sq_nonneg ((t.leafCount : ℤ) ^ E - 1)]
    have hexp : t.leafCount * (t.leafCount ^ E) ^ 2 = t.leafCount ^ (2 ^ (k + 3) - 1) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      have : 4 ≤ 2 ^ (k + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
      dsimp only [E]
      omega
    exact hsum.trans (hstep.trans_eq hexp)

private theorem depth_kBitTree_le {ι : Type*} (k : ℕ) (t : Cslib.DecisionTree ι Bool) :
    (kBitTree k t).depth ≤ 2 ^ k * t.depth := by
  induction k generalizing t with
  | zero => simp [depth_kBitTree_zero]
  | succ k ih =>
    have hgen : ∀ (s : Cslib.DecisionTree ι Bool) (a : ℕ),
        a + s.depth ≤ t.depth →
        a + (kBitTree (k + 1) s).depth ≤ 2 ^ (k + 1) * t.depth := by
      intro s
      induction s with
      | leaf b =>
        intro a ha
        simp only [kBitTree, TernaryTree.depth_leaf, add_zero]
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        calc a ≤ t.depth := by omega
          _ = 1 * t.depth := (one_mul _).symm
          _ ≤ 2 ^ (k + 1) * t.depth := Nat.mul_le_mul_right _ h1
      | node i l r ihl ihr =>
        intro a ha
        simp only [Cslib.DecisionTree.depth_node] at ha
        simp only [kBitTree, TernaryTree.depth_node]
        have hL := ihl (a + 1) (by omega)
        have hR := ihr (a + 1) (by omega)
        have hP : a + 1 + ((kBitTree k l).product (kBitTree k r)).depth ≤
            2 ^ (k + 1) * t.depth := by
          have hp := TernaryTree.depth_product_le (kBitTree k l) (kBitTree k r)
          have hdl := ih l
          have hdr := ih r
          have hpow : 2 ^ (k + 1) * t.depth = 2 ^ k * t.depth + 2 ^ k * t.depth := by
            rw [pow_succ]; ring
          have ha_mul : a + 1 + 2 ^ k * l.depth ≤ 2 ^ k * t.depth := by
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
            have hlt : a + 1 + l.depth ≤ t.depth := by omega
            calc a + 1 + 2 ^ k * l.depth ≤ 2 ^ k * (a + 1) + 2 ^ k * l.depth := by
                  have : a + 1 ≤ 2 ^ k * (a + 1) := Nat.le_mul_of_pos_left _ h1; omega
              _ = 2 ^ k * (a + 1 + l.depth) := by ring
              _ ≤ 2 ^ k * t.depth := Nat.mul_le_mul_left _ hlt
          have hr_le : 2 ^ k * r.depth ≤ 2 ^ k * t.depth :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        omega
    simpa using hgen t 0 (by simp)

/-- A decision tree over `{0, u, 1}` whose internal nodes either branch only on `{0, 1}`
(`node2`, omitting the `u`-branch as in `T^0 = T` at `k = 0`) or on all three values `{0, u, 1}`
(`node3`). -/
inductive PartialTernaryTree (ι : Type*) (β : Type*) where
  /-- A leaf outputting `b`. -/
  | leaf (b : β)
  /-- Query variable `i`, branching on `false` (`0`) and `true` (`1`) only (no `u` branch). -/
  | node2 (i : ι) (ifFalse ifTrue : PartialTernaryTree ι β)
  /-- Query variable `i`, branching on `false` (`0`), `unknown` (`u`), and `true` (`1`). -/
  | node3 (i : ι) (ifFalse ifUnknown ifTrue : PartialTernaryTree ι β)
  deriving DecidableEq

namespace PartialTernaryTree

variable {ι β : Type*}

/-- Evaluate a `PartialTernaryTree` on `x : ι → K3`, returning `none` if an omitted `unknown`
branch is reached at a `node2`. -/
@[expose] def eval : PartialTernaryTree ι β → (ι → K3) → Option β
  | .leaf b, _ => some b
  | .node2 i t0 t1, x =>
    match x i with
    | .false => t0.eval x
    | .unknown => none
    | .true => t1.eval x
  | .node3 i t0 tu t1, x =>
    match x i with
    | .false => t0.eval x
    | .unknown => tu.eval x
    | .true => t1.eval x

/-- Structural depth (longest root-to-leaf path) of a `PartialTernaryTree`. -/
@[expose] def depth : PartialTernaryTree ι β → ℕ
  | .leaf _ => 0
  | .node2 _ t0 t1 => max t0.depth t1.depth + 1
  | .node3 _ t0 tu t1 => max t0.depth (max tu.depth t1.depth) + 1

/-- Structural size (number of leaves) of a `PartialTernaryTree`. -/
@[expose] def leafCount : PartialTernaryTree ι β → ℕ
  | .leaf _ => 1
  | .node2 _ t0 t1 => t0.leafCount + t1.leafCount
  | .node3 _ t0 tu t1 => t0.leafCount + tu.leafCount + t1.leafCount

/-- A `PartialTernaryTree` computes `g` on a promise set `S` if every `x ∈ S` reaches a leaf
without taking an omitted branch and outputs `g x`. -/
@[expose] def ComputesOn (t : PartialTernaryTree ι β) (g : (ι → K3) → β)
    (S : Set (ι → K3)) : Prop :=
  ∀ x ∈ S, t.eval x = some (g x)

/-- Embed a Boolean decision tree into `PartialTernaryTree` using binary nodes (`node2`). -/
@[expose] def ofBoolTree : Cslib.DecisionTree ι Bool → PartialTernaryTree ι K3
  | .leaf b => .leaf (.ofBool b)
  | .node i l r => .node2 i (ofBoolTree l) (ofBoolTree r)

/-- Embed a full `TernaryTree` into `PartialTernaryTree` using ternary nodes (`node3`). -/
@[expose] def ofTernaryTree : TernaryTree ι β → PartialTernaryTree ι β
  | .leaf b => .leaf b
  | .node i t0 tu t1 => .node3 i (ofTernaryTree t0) (ofTernaryTree tu) (ofTernaryTree t1)

/-- Leaf count of `ofBoolTree t` equals `t.leafCount`. -/
theorem leafCount_ofBoolTree (t : Cslib.DecisionTree ι Bool) :
    (ofBoolTree t).leafCount = t.leafCount := by
  induction t with
  | leaf => rfl
  | node _ _ _ ihl ihr =>
    simp [ofBoolTree, leafCount, Cslib.DecisionTree.leafCount, ihl, ihr]

/-- Depth of `ofBoolTree t` equals `t.depth`. -/
theorem depth_ofBoolTree (t : Cslib.DecisionTree ι Bool) :
    (ofBoolTree t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ ihl ihr =>
    simp [ofBoolTree, depth, Cslib.DecisionTree.depth_node, ihl, ihr]

/-- Evaluation of `ofBoolTree t` on an input with no `unknown` coordinates. -/
theorem eval_ofBoolTree (t : Cslib.DecisionTree ι Bool) {x : ι → K3}
    (hx : ∀ i, x i ≠ .unknown) :
    (ofBoolTree t).eval x = some (.ofBool (t.eval fun i => (x i).toOption.getD false)) := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr =>
    simp only [ofBoolTree, eval, Cslib.DecisionTree.eval_node]
    cases hxi : x i with
    | unknown => exact absurd hxi (hx i)
    | false => simpa [hxi] using ihl
    | true => simpa [hxi] using ihr

/-- Leaf count of `ofTernaryTree t` equals `t.leafCount`. -/
theorem leafCount_ofTernaryTree (t : TernaryTree ι β) :
    (ofTernaryTree t).leafCount = t.leafCount := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih0 ihu ih1 =>
    simp [ofTernaryTree, leafCount, TernaryTree.leafCount_node, ih0, ihu, ih1]

/-- Depth of `ofTernaryTree t` equals `t.depth`. -/
theorem depth_ofTernaryTree (t : TernaryTree ι β) :
    (ofTernaryTree t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih0 ihu ih1 =>
    simp [ofTernaryTree, depth, TernaryTree.depth_node, ih0, ihu, ih1]

/-- Evaluation of `ofTernaryTree t` agrees with `t.eval`. -/
theorem eval_ofTernaryTree (t : TernaryTree ι β) (x : ι → K3) :
    (ofTernaryTree t).eval x = some (t.eval x) := by
  induction t with
  | leaf => rfl
  | node i t0 tu t1 ih0 ihu ih1 =>
    simp only [ofTernaryTree, eval, TernaryTree.eval_node]
    cases x i with
    | false => exact ih0
    | unknown => exact ihu
    | true => exact ih1

end PartialTernaryTree

/-- **Theorem 1.12 (`thm:kbitsize`) of `arXiv:2507.00148` (full ternary tree for `k ≥ 1`)**:
Given a Boolean decision tree `t` of size `s` and depth `d` computing `f`, for every `k ≥ 1`
there is a full `TernaryTree` computing `f̃` on all inputs with at most `k` uncertain bits
of size at most `s^(2^(k+1) - 1)` and depth at most `2^k * d`. -/
theorem thm_kbitsize_ternary {n : ℕ} (f : Cslib.BooleanFunction n)
    (t : Cslib.DecisionTree (Fin n) Bool) (ht : t.Computes f) (k : ℕ) (hk : 1 ≤ k) :
    ∃ t' : TernaryTree (Fin n) K3,
      t'.ComputesOn (hazardFreeExt f) {x | unknownCount x ≤ k} ∧
        t'.leafCount ≤ t.leafCount ^ (2 ^ (k + 1) - 1) ∧
        t'.depth ≤ 2 ^ k * t.depth := by
  let tp := t.prune Cslib.BitString.PartialAssignment.empty
  refine ⟨kBitTree k tp, ?_, ?_, ?_⟩
  · intro x hx
    exact eval_kBitTree k tp _ (isReadOnce_prune t _) f
      (fun y _ => by rw [Cslib.DecisionTree.eval_prune_empty]; exact ht y) x
      (fun _ _ h => by simp [Cslib.BitString.PartialAssignment.empty] at h) hx
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine (leafCount_kBitTree_sub_le m tp).trans ?_
    exact Nat.pow_le_pow_left (leafCount_prune_le t _) _
  · refine (depth_kBitTree_le k tp).trans ?_
    exact Nat.mul_le_mul_left _ (depth_prune_le t _)

/-- **Theorem 1.12 (`thm:kbitsize`) of `arXiv:2507.00148`**:
Given a Boolean decision tree `t` of size `s` and depth `d` computing `f`, for every `k : ℕ`
there is a decision tree computing `f̃` on all inputs with at most `k` uncertain bits of size at
most `s^(2^(k+1) - 1)` and depth at most `2^k * d` (realized by `T^0 = T` with no `u`-branches at
`k = 0`, and by the full ternary tree `kBitTree k (t.prune empty)` for `k ≥ 1`). -/
theorem thm_kbitsize {n : ℕ} (f : Cslib.BooleanFunction n) (t : Cslib.DecisionTree (Fin n) Bool)
    (ht : t.Computes f) (k : ℕ) :
    ∃ t' : PartialTernaryTree (Fin n) K3,
      t'.ComputesOn (hazardFreeExt f) {x | unknownCount x ≤ k} ∧
        t'.leafCount ≤ t.leafCount ^ (2 ^ (k + 1) - 1) ∧
        t'.depth ≤ 2 ^ k * t.depth := by
  rcases k with _ | k
  · refine ⟨PartialTernaryTree.ofBoolTree t, fun x hx => ?_, ?_, ?_⟩
    · have h0 : unknownCount x = 0 := Nat.le_zero.mp hx
      have hnou : ∀ i : Fin n, x i ≠ .unknown := fun i hi => by
        have : 0 < unknownCount x :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        omega
      let y : Cslib.BitString n := fun i => (x i).toOption.getD false
      have hxy : x = ofBitString y := by
        funext i
        cases hxi : x i with
        | unknown => exact absurd hxi (hnou i)
        | false => simp [y, ofBitString_apply, hxi]
        | true => simp [y, ofBitString_apply, hxi]
      rw [PartialTernaryTree.eval_ofBoolTree t hnou]
      have hy : (fun i => (x i).toOption.getD false) = y := rfl
      rw [hy, ht y, hxy, hazardFreeExt_ofBitString]
    · simp [PartialTernaryTree.leafCount_ofBoolTree]
    · simp [PartialTernaryTree.depth_ofBoolTree]
  · obtain ⟨t', hcomp, hleaf, hdepth⟩ := thm_kbitsize_ternary f t ht (k + 1) (Nat.succ_pos k)
    exact ⟨PartialTernaryTree.ofTernaryTree t',
      fun x hx => by simp [PartialTernaryTree.eval_ofTernaryTree, hcomp x hx],
      by simpa [PartialTernaryTree.leafCount_ofTernaryTree] using hleaf,
      by simpa [PartialTernaryTree.depth_ofTernaryTree] using hdepth⟩

end Papers.arxiv_2507_00148
