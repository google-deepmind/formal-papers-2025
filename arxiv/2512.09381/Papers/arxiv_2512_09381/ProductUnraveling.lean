module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames
public import Papers.arxiv_2512_09381.Semantics
public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Zorn

/-!
# Product Unraveling and Horn Product-Matching Machinery (`arXiv:2512.09381`)

Tree-product unraveling for finite $\mathbf{MGLB}[n]$-frames and the first-order Horn
product-matching engine for $\mathbf{MKB}$-frames, built on Mathlib's `FirstOrder.Language`
semantics (`BoundedFormula`, `Sentence`) and the relational 2-frame infrastructure from
`Frames.lean` and `Semantics.lean`:

1. **Skeleton of $\mathbf{MGL}[n]$-frames**: The $E$-skeleton of any $\mathbf{MGL}$-frame of
   depth at most $n$ is a $\mathbf{GL}$-frame of depth at most $n$.
2. **Direct tree-product unraveling for finite $\mathbf{MGLB}[n]$-frames**: Every finite
   $\mathbf{MGLB}$-frame of depth at most $n$ is a surjective 2-frame p-morphic image of a
   product $T \times (\mathbb{N}, \mathbb{N}^2)$ where $T$ is a $\mathbf{GL}$-frame of depth
   at most $n$.
3. **First-order Horn axiomatizability**: Formalization of positive first-order formulas,
   universal Horn sentences $\forall x \forall y \forall \vec{z}\, (\psi(x, y, \vec{z}) \to
   R(x, y))$, closed unimodal formulas, homomorphism preservation, monotone-union compactness,
   and Horn axiomatizability of unimodal logics.
4. **General Horn product-matching engine**: Every $\mathbf{MKB}$-frame validating a set of
   closed unimodal formulas and a set of positive Horn sentences is a surjective 2-frame
   p-morphic image of a product $F_1 \times (D, D^2)$ where $F_1$ validates the same closed
   formulas and Horn sentences.
5. **Unimodal canonical completeness and Horn axiomatizability**: Unconditional Kripke
   completeness and Horn axiomatizability of $\mathbf{K4} + \neg\Diamond^n\top$ (for all $n$),
   as well as $\mathbf{K}$, $\mathbf{K4}$, and $\mathbf{S4}$.

## Main declarations

- `TwoFrame.skeleton_isIrrefl_of_isMGLFrame`,
  `TwoFrame.skeleton_depthLe_of_isMGLFrame`,
  `TwoFrame.skeleton_isGLFrame_depthLe`.
- `UnravelTree`, `UnravelDirectChild`,
  `exists_prod_pMorphism_of_finite_mglb_depthLe`,
  `validOnFrame_of_mem_productLogic_gl_withDepth_of_finite`.
- `KripkeRel`, `kripkeLang`, `kripkeRelSym`,
  `KripkeFrame.foStructure`, `KripkeFrame.RealizeFO`,
  `KripkeFrame.SatisfiesFO`, `IsPositiveFO`,
  `realize_positive_of_hom`, `realize_positive_of_monotone_union`,
  `hornSentence`, `IsHornSentence`,
  `IsClosedUnimodal`, `satisfies_closed_iff_of_pMorphism`,
  `frameValid_closed_iff_of_surjective_pMorphism`,
  `IsHornAxiomatizable`.
- `exists_prod_pMorphism_of_horn`,
  `exists_prod_pMorphism_of_isHornAxiomatizable`,
  `validOnFrame_of_mem_productLogic_of_isHornAxiomatizable`,
  `isProductMatching_of_isHornAxiomatizable`.
- `transHornSentence`, `reflHornSentence`,
  `isKripkeComplete_k4_negDiaIterTop`,
  `isHornAxiomatizable_k4_negDiaIterTop`,
  `isHornAxiomatizable_k`, `isHornAxiomatizable_k4`,
  `isHornAxiomatizable_s4`.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`:

- Section 3 (`\label{Horn_axiom}`, lines 538–605): Horn axiomatizability (`IsHornAxiomatizable`),
  product-matching engine (`exists_prod_pMorphism_of_horn`,
  `isProductMatching_of_isHornAxiomatizable`), Horn axiomatizability of
  $\mathbf{K4} + \neg \Diamond^n \top$ (`isHornAxiomatizable_k4_negDiaIterTop`), and direct
  tree-product unraveling of finite $\mathbf{MGLB}[n]$-frames
  (`exists_prod_pMorphism_of_finite_mglb_depthLe`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

universe u

/-! ### Skeleton of an $\mathbf{MGL}[n]$-Frame -/

section SkeletonGL

/-- The $E$-skeleton of any $\mathbf{MGL}$-frame is irreflexive. -/
theorem TwoFrame.skeleton_isIrrefl_of_isMGLFrame {F : TwoFrame.{u}} (hMGL : F.IsMGLFrame) :
    (F.skeleton hMGL.1).IsIrrefl := by
  intro q hqq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have hQ : F.Q x x := (TwoFrame.skeleton_rel_mk F hMGL.1 x x).mp hqq
  obtain ⟨z, hxz, hzx⟩ := hQ
  exact TwoFrame.not_R_of_E_of_isMGLFrame hMGL x z (F.E_symm hzx) hxz

private lemma liftSkeletonChain {F : TwoFrame.{u}} (hLC : F.LeftComm) :
    ∀ {k : ℕ} (c : Fin k → (F.skeleton hLC).World),
      (∀ (i : ℕ) (hi : i + 1 < k),
        (F.skeleton hLC).rel (c ⟨i, Nat.lt_of_succ_lt hi⟩) (c ⟨i + 1, hi⟩)) →
      ∃ a : Fin k → F.World,
        (∀ i : Fin k, F.skeletonProj (a i) = c i) ∧
        (∀ (i : ℕ) (hi : i + 1 < k),
          F.R (a ⟨i, Nat.lt_of_succ_lt hi⟩) (a ⟨i + 1, hi⟩))
  | 0, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | 1, c, _ => by
    obtain ⟨x₀, hx₀⟩ := F.skeletonProj_surjective (c 0)
    refine ⟨fun _ ↦ x₀, fun i ↦ ?_, fun _ hi ↦ absurd hi (by omega)⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    simpa [hi0] using hx₀
  | m + 2, c, hc => by
    let cInit : Fin (m + 1) → (F.skeleton hLC).World := fun i ↦ c ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hcInit : ∀ (i : ℕ) (hi : i + 1 < m + 1),
        (F.skeleton hLC).rel (cInit ⟨i, Nat.lt_of_succ_lt hi⟩) (cInit ⟨i + 1, hi⟩) :=
      fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)
    obtain ⟨aInit, hproj, hrel⟩ := liftSkeletonChain hLC cInit hcInit
    have hLastRel : (F.skeleton hLC).rel (F.skeletonProj (aInit ⟨m, Nat.lt_succ_self m⟩))
        (c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := by
      rw [hproj ⟨m, Nat.lt_succ_self m⟩]
      exact hc m (Nat.lt_succ_self (m + 1))
    obtain ⟨y, hyR, hyProj⟩ := (F.skeletonProj_isPMorphism hLC).back hLastRel
    let y' : F.World := y
    have hyR' : F.R (aInit ⟨m, Nat.lt_succ_self m⟩) y' := hyR
    have hyProj' : F.skeletonProj y' = c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := hyProj
    let a : Fin (m + 2) → F.World := fun j ↦ if h : j.1 < m + 1 then aInit ⟨j.1, h⟩ else y'
    have ha_lt : ∀ (j : ℕ) (hj : j < m + 2) (h : j < m + 1), a ⟨j, hj⟩ = aInit ⟨j, h⟩ :=
      fun j hj h ↦ by change (if h' : j < m + 1 then aInit ⟨j, h'⟩ else y') = _; split_ifs; rfl
    have ha_last : a ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = y' := by
      change (if h' : m + 1 < m + 1 then aInit ⟨m + 1, h'⟩ else y') = y'
      split_ifs with h
      · omega
      · rfl
    refine ⟨a, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases h : i.1 < m + 1
      · rw [show i = ⟨i.1, i.2⟩ from rfl, ha_lt i.1 i.2 h]; exact hproj ⟨i.1, h⟩
      · have hiVal : i.1 = m + 1 := by have := i.isLt; omega
        rw [show i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ from Fin.ext hiVal, ha_last]; exact hyProj'
    · by_cases h1 : i + 1 < m + 1
      · rw [ha_lt i (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt h1), ha_lt (i + 1) hi h1]
        exact hrel i h1
      · have hiVal : i = m := by omega
        subst hiVal
        have ha1 : a ⟨i + 1, hi⟩ = y' := ha_last
        rw [ha_lt i (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self i), ha1]
        exact hyR'

/-- The $E$-skeleton of an $\mathbf{MGL}$-frame of depth at most $n$ has depth at most $n$. -/
theorem TwoFrame.skeleton_depthLe_of_isMGLFrame {F : TwoFrame.{u}} (hMGL : F.IsMGLFrame)
    {n : ℕ} (hDepth : F.DepthLe n) : (F.skeleton hMGL.1).DepthLe n := by
  intro k c hc
  obtain ⟨a, -, haRel⟩ := liftSkeletonChain hMGL.1 c (fun i hi ↦ (hc i hi).1)
  exact hDepth k a fun i hi ↦
    ⟨haRel i hi, fun hback ↦ hMGL.2.isIrrefl.irrefl _ (hMGL.2.1.trans (haRel i hi) hback)⟩

/-- The $E$-skeleton of an $\mathbf{MGL}$-frame of depth at most $n$ is a $\mathbf{GL}$-frame of
depth at most $n$. -/
theorem TwoFrame.skeleton_isGLFrame_depthLe {F : TwoFrame.{u}} (hMGL : F.IsMGLFrame)
    {n : ℕ} (hDepth : F.DepthLe n) :
    (F.skeleton hMGL.1).IsGLFrame ∧ (F.skeleton hMGL.1).DepthLe n :=
  let hDepthSkel := TwoFrame.skeleton_depthLe_of_isMGLFrame hMGL hDepth
  ⟨KripkeFrame.isGLFrame_of_trans_irrefl_depthLe
    ⟨F.skeleton_isTrans hMGL.1 hMGL.2.1, TwoFrame.skeleton_isIrrefl_of_isMGLFrame hMGL, hDepthSkel⟩,
    hDepthSkel⟩

end SkeletonGL

/-! ### Unified Tree-Product Unraveling and Finite $\mathbf{MGLB}[n]$-Frames -/

section TreeProductUnraveling

/-- Inductive unraveling tree over the $E$-skeleton of a left-commutative 2-frame `F`,
parameterized by an index type `D` for product coordinates. -/
inductive UnravelTree (F : TwoFrame.{0}) (hLC : F.LeftComm) (D : Type 0) :
    (F.skeleton hLC).World → Type 0
  | root (c : (F.skeleton hLC).World) : UnravelTree F hLC D c
  | step {c c' : (F.skeleton hLC).World} (p : UnravelTree F hLC D c)
      (hrel : (F.skeleton hLC).rel c c') (d₀ : D) (y₀ : F.World)
      (hy₀ : F.skeletonProj y₀ = c') : UnravelTree F hLC D c'

/-- Direct parent-to-child relation on nodes `Σ c, UnravelTree F hLC D c`. -/
inductive UnravelDirectChild (F : TwoFrame.{0}) (hLC : F.LeftComm) (D : Type 0) :
    (Σ c, UnravelTree F hLC D c) → (Σ c, UnravelTree F hLC D c) → Prop
  | step {c c' : (F.skeleton hLC).World} (p : UnravelTree F hLC D c)
      (hrel : (F.skeleton hLC).rel c c') (d₀ : D) (y₀ : F.World)
      (hy₀ : F.skeletonProj y₀ = c') :
      UnravelDirectChild F hLC D ⟨c, p⟩ ⟨c', .step p hrel d₀ y₀ hy₀⟩

private lemma exists_infFiber_of_finite_nonempty {α : Type*} [Finite α] [Nonempty α] :
    ∃ g : ℕ → α, ∀ a : α, Set.Infinite {d : ℕ | g d = a} := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hm : 0 < m := Fin.pos (e (Classical.arbitrary α))
  let g : ℕ → α := fun d ↦ e.symm ⟨(Nat.unpair d).1 % m, Nat.mod_lt _ hm⟩
  refine ⟨g, fun a ↦ ?_⟩
  let f : ℕ → ℕ := fun k ↦ Nat.pair (e a).1 k
  have hfinj : Function.Injective f := fun k₁ k₂ h ↦ (Nat.pair_eq_pair.mp h).2
  refine Set.infinite_of_injective_forall_mem hfinj fun k ↦ ?_
  change e.symm ⟨(Nat.unpair (Nat.pair (e a).1 k)).1 % m, Nat.mod_lt _ hm⟩ = a
  have hmod : (e a).1 % m = (e a).1 := Nat.mod_eq_of_lt (e a).2
  simp [Nat.unpair_pair, hmod]

private lemma exists_infFiber_on_infSet {β : Type*} {I : Set ℕ} (hI : I.Infinite)
    {S : Set β} (hSfin : S.Finite) (hSne : S.Nonempty) :
    ∃ g : ℕ → β, (∀ d ∈ I, g d ∈ S) ∧ (∀ b ∈ S, Set.Infinite {d : ℕ | d ∈ I ∧ g d = b}) := by
  classical
  have hFinS : Finite S := hSfin.to_subtype
  have hNeS : Nonempty S := hSne.to_subtype
  obtain ⟨f, hf⟩ := exists_infFiber_of_finite_nonempty (α := S)
  let eI : ℕ ↪ I := hI.natEmbedding I
  let b₀ : β := hSne.some
  have hb₀ : b₀ ∈ S := hSne.some_mem
  let g : ℕ → β := fun d ↦ if h : ∃ k : ℕ, (eI k : ℕ) = d then (f h.choose).1 else b₀
  refine ⟨g, fun d _ ↦ ?_, fun b hb ↦ ?_⟩
  · dsimp only [g]
    split_ifs with h
    · exact (f h.choose).2
    · exact hb₀
  · let J : Set ℕ := {k : ℕ | f k = ⟨b, hb⟩}
    have hJinf : J.Infinite := hf ⟨b, hb⟩
    let φ : ℕ → ℕ := fun k ↦ (eI k : ℕ)
    have hφinj : Function.Injective φ := Subtype.val_injective.comp eI.injective
    have hsub : φ '' J ⊆ {d : ℕ | d ∈ I ∧ g d = b} := by
      rintro d ⟨k, hk, rfl⟩
      refine ⟨(eI k).2, ?_⟩
      dsimp only [g]
      split_ifs with hex
      · have hch : hex.choose = k := hφinj hex.choose_spec
        rw [hch]
        exact congrArg Subtype.val hk
      · exact False.elim (hex ⟨k, rfl⟩)
    exact (hJinf.image hφinj.injOn).mono hsub

private def HasShiftCopy (W : Type 0) (I : Set (ℕ → W ⊕ Bool)) : Prop :=
  ∃ ι : (ℕ → W ⊕ Bool) → (ℕ → W ⊕ Bool), Function.Injective ι ∧ ∀ e, ι e ∈ I

private def consSeq {W : Type 0} (x : W ⊕ Bool) (e : ℕ → W ⊕ Bool) : ℕ → W ⊕ Bool
  | 0 => x
  | n + 1 => e n

private lemma consSeq_injective {W : Type 0} (x : W ⊕ Bool) :
    Function.Injective (consSeq x) := by
  intro e₁ e₂ h
  funext n
  exact congrFun h (n + 1)

private lemma hasShiftCopy_univ (W : Type 0) : HasShiftCopy W Set.univ :=
  ⟨id, Function.injective_id, fun _ ↦ trivial⟩

private lemma hasShiftCopy_nonempty {W : Type 0} {I : Set (ℕ → W ⊕ Bool)}
    (hI : HasShiftCopy W I) : I.Nonempty := by
  obtain ⟨ι, _, hmem⟩ := hI
  exact ⟨ι (fun _ ↦ Sum.inr false), hmem _⟩

private lemma hasShiftCopy_diff_singleton {W : Type 0} {I : Set (ℕ → W ⊕ Bool)}
    (hI : HasShiftCopy W I) (d₀ : ℕ → W ⊕ Bool) : HasShiftCopy W (I \ {d₀}) := by
  classical
  obtain ⟨ι, hι_inj, hι_mem⟩ := hI
  by_cases h : ∃ e₀, ι e₀ = d₀
  · obtain ⟨e₀, he₀⟩ := h
    let b : Bool := match e₀ 0 with
      | Sum.inr true => false
      | _ => true
    have hb : Sum.inr b ≠ e₀ 0 := by
      cases h0 : e₀ 0 with
      | inl w => simp [b, h0]
      | inr c => cases c <;> simp [b, h0]
    refine ⟨fun e ↦ ι (consSeq (Sum.inr b) e), hι_inj.comp (consSeq_injective _), fun e ↦ ?_⟩
    refine ⟨hι_mem _, fun heq ↦ ?_⟩
    have hseq : consSeq (Sum.inr b) e = e₀ := hι_inj (heq.trans he₀.symm)
    exact hb (congrFun hseq 0)
  · refine ⟨ι, hι_inj, fun e ↦ ⟨hι_mem e, fun heq ↦ h ⟨e, heq⟩⟩⟩

private lemma exists_shiftFiber_on_large {W : Type 0} {I : Set (ℕ → W ⊕ Bool)}
    (hI : HasShiftCopy W I) {S : Set W} (hS : S.Nonempty) :
    ∃ g : (ℕ → W ⊕ Bool) → W,
      (∀ d ∈ I, g d ∈ S) ∧ (∀ y ∈ S, HasShiftCopy W {d : ℕ → W ⊕ Bool | d ∈ I ∧ g d = y}) := by
  classical
  obtain ⟨ι, hι_inj, hι_mem⟩ := hI
  let yDef : W := hS.some
  have hyDef : yDef ∈ S := hS.some_mem
  let g : (ℕ → W ⊕ Bool) → W := fun d ↦
    if h : ∃ e, ι e = d then
      match h.choose 0 with
      | Sum.inl y => if y ∈ S then y else yDef
      | Sum.inr _ => yDef
    else yDef
  refine ⟨g, fun d _ ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [g]
    split_ifs with h
    · cases h.choose 0 with
      | inl w => by_cases hw : w ∈ S <;> simp [hw, hyDef]
      | inr _ => exact hyDef
    · exact hyDef
  · refine ⟨fun e ↦ ι (consSeq (Sum.inl y) e), hι_inj.comp (consSeq_injective _), fun e ↦ ?_⟩
    refine ⟨hι_mem _, ?_⟩
    dsimp only [g]
    split_ifs with hex
    · have hch : hex.choose = consSeq (Sum.inl y) e := hι_inj hex.choose_spec
      rw [hch]
      simp [consSeq, hy]
    · exact False.elim (hex ⟨consSeq (Sum.inl y) e, rfl⟩)

private structure FiberPolicy (F : TwoFrame.{0}) (D : Type 0) where
  Large : Set D → Prop
  univ : Large Set.univ
  mono : ∀ {I J : Set D}, I ⊆ J → Large I → Large J
  nonempty : ∀ {I : Set D}, Large I → I.Nonempty
  diff_singleton : ∀ {I : Set D} (d₀ : D), Large I → Large (I \ {d₀})
  split : ∀ {I : Set D} {S : Set F.World}, Large I → S.Nonempty →
    ∃ g : D → F.World, (∀ d ∈ I, g d ∈ S) ∧ (∀ y ∈ S, Large {d : D | d ∈ I ∧ g d = y})

private noncomputable def natFiberPolicy (F : TwoFrame.{0}) [Finite F.World] :
    FiberPolicy F ℕ where
  Large := Set.Infinite
  univ := Set.infinite_univ
  mono hsub hI := hI.mono hsub
  nonempty hI := hI.nonempty
  diff_singleton d₀ hI := hI.sdiff (Set.finite_singleton d₀)
  split hI hS := exists_infFiber_on_infSet hI (Set.toFinite _) hS

private noncomputable def shiftFiberPolicy (F : TwoFrame.{0}) :
    FiberPolicy F (ℕ → F.World ⊕ Bool) where
  Large := HasShiftCopy F.World
  univ := hasShiftCopy_univ F.World
  mono hsub := fun ⟨ι, hinj, hmem⟩ ↦ ⟨ι, hinj, fun e ↦ hsub (hmem e)⟩
  nonempty := hasShiftCopy_nonempty
  diff_singleton d₀ hI := hasShiftCopy_diff_singleton hI d₀
  split hI hS := exists_shiftFiber_on_large hI hS

private noncomputable def unravelRootData {F : TwoFrame.{0}} {D : Type 0}
    (hMKB : F.IsMKBFrame) (P : FiberPolicy F D) (c : (F.skeleton hMKB.1).World) :
    { g : D → F.World //
      (∀ d, F.skeletonProj (g d) = c) ∧
      (∀ x : F.World, F.skeletonProj x = c → P.Large {d : D | g d = x}) } := by
  classical
  let S : Set F.World := {x | F.skeletonProj x = c}
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := F.skeletonProj_surjective c
    exact ⟨x, hx⟩
  have hex := P.split P.univ hSne
  refine ⟨hex.choose, fun d ↦ hex.choose_spec.1 d trivial, fun x hx ↦ ?_⟩
  have hsub : {d : D | d ∈ Set.univ ∧ hex.choose d = x} ⊆ {d : D | hex.choose d = x} := by
    rintro d ⟨-, hd⟩
    exact hd
  exact P.mono hsub (hex.choose_spec.2 x hx)

private noncomputable def unravelStepData {F : TwoFrame.{0}} {D : Type 0}
    (hMKB : F.IsMKBFrame) (P : FiberPolicy F D) {c c' : (F.skeleton hMKB.1).World}
    (prev : D → F.World) (hproj : ∀ d, F.skeletonProj (prev d) = c)
    (hlarge : ∀ x : F.World, F.skeletonProj x = c → P.Large {d : D | prev d = x})
    (hrel : (F.skeleton hMKB.1).rel c c') (d₀ : D) (y₀ : F.World)
    (hy₀ : F.skeletonProj y₀ = c') :
    { g : D → F.World //
      (∀ d, F.skeletonProj (g d) = c') ∧
      (∀ y : F.World, F.skeletonProj y = c' → P.Large {d : D | g d = y}) ∧
      (∀ d, F.R (prev d) (g d)) ∧
      (F.R (prev d₀) y₀ → g d₀ = y₀) } := by
  classical
  let chooseNext : ∀ (x : F.World), F.skeletonProj x = c →
      { gx : D → F.World //
        (∀ d, prev d = x → F.skeletonProj (gx d) = c' ∧ F.R x (gx d)) ∧
        (∀ y, F.skeletonProj y = c' ∧ F.R x y →
          P.Large {d : D | prev d = x ∧ gx d = y}) } := fun x hx ↦ by
    let Sx : Set F.World := {y | F.skeletonProj y = c' ∧ F.R x y}
    have hSxne : Sx.Nonempty := by
      have hrel' : (F.skeleton hMKB.1).rel (F.skeletonProj x) c' := hx.symm ▸ hrel
      obtain ⟨y, hxy, hy⟩ := (F.skeletonProj_isPMorphism hMKB.1).back hrel'
      exact ⟨y, hy, hxy⟩
    have hex := P.split (hlarge x hx) hSxne
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
  let cur : D → F.World := fun d ↦
    if d = d₀ ∧ F.R (prev d₀) y₀ then y₀ else (chooseNext (prev d) (hproj d)).1 d
  refine ⟨cur, fun d ↦ ?_, fun y hy ↦ ?_, fun d ↦ ?_, fun hR ↦ ?_⟩
  · dsimp only [cur]
    split_ifs with hcond
    · exact hy₀
    · exact ((chooseNext (prev d) (hproj d)).2.1 d rfl).1
  · obtain ⟨a, ha⟩ := F.skeletonProj_surjective c
    have hQay : F.Q a y := by
      have hrel' : (F.skeleton hMKB.1).rel (F.skeletonProj a) (F.skeletonProj y) := by
        rw [ha, hy]
        exact hrel
      exact (TwoFrame.skeleton_rel_skeletonProj F hMKB.1 a y).mp hrel'
    obtain ⟨z, haz, hzy⟩ := hQay
    obtain ⟨x, hax, hxy⟩ := hMKB.2 a z y haz hzy
    have hxProj : F.skeletonProj x = c := (Quotient.sound (F.E_symm hax)).trans ha
    let J : Set D := {d : D | prev d = x ∧ (chooseNext x hxProj).1 d = y}
    have hJ : P.Large J := (chooseNext x hxProj).2.2 y ⟨hy, hxy⟩
    have hJdiff : P.Large (J \ {d₀}) := P.diff_singleton d₀ hJ
    refine P.mono ?_ hJdiff
    rintro d ⟨⟨hprevd, hgxd⟩, hne⟩
    have hcond : ¬ (d = d₀ ∧ F.R (prev d₀) y₀) := fun h ↦ hne h.1
    change cur d = y
    dsimp only [cur]
    simp only [hcond, ite_false]
    have heq_fn : (chooseNext (prev d) (hproj d)).1 = (chooseNext x hxProj).1 := by
      subst hprevd
      rfl
    rw [heq_fn]
    exact hgxd
  · dsimp only [cur]
    split_ifs with hcond
    · exact hcond.1.symm ▸ hcond.2
    · exact ((chooseNext (prev d) (hproj d)).2.1 d rfl).2
  · dsimp only [cur]
    split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨rfl, hR⟩)

private noncomputable def unravelFiberData {F : TwoFrame.{0}} {D : Type 0}
    (hMKB : F.IsMKBFrame) (P : FiberPolicy F D) :
    ∀ {c : (F.skeleton hMKB.1).World}, UnravelTree F hMKB.1 D c →
      { g : D → F.World //
        (∀ d, F.skeletonProj (g d) = c) ∧
        (∀ x : F.World, F.skeletonProj x = c → P.Large {d : D | g d = x}) }
  | c, .root _ => unravelRootData hMKB P c
  | _, .step p hrel d₀ y₀ hy₀ =>
    let prev := unravelFiberData hMKB P p
    let next := unravelStepData hMKB P prev.1 prev.2.1 prev.2.2 hrel d₀ y₀ hy₀
    ⟨next.1, next.2.1, next.2.2.1⟩

private lemma unravelFiberData_step_R {F : TwoFrame.{0}} {D : Type 0}
    (hMKB : F.IsMKBFrame) (P : FiberPolicy F D) {c c' : (F.skeleton hMKB.1).World}
    (p : UnravelTree F hMKB.1 D c) (hrel : (F.skeleton hMKB.1).rel c c')
    (d₀ : D) (y₀ : F.World) (hy₀ : F.skeletonProj y₀ = c') (d : D) :
    F.R ((unravelFiberData hMKB P p).1 d)
      ((unravelFiberData hMKB P (.step p hrel d₀ y₀ hy₀)).1 d) := by
  let prev := unravelFiberData hMKB P p
  let next := unravelStepData hMKB P prev.1 prev.2.1 prev.2.2 hrel d₀ y₀ hy₀
  exact next.2.2.2.1 d

private lemma unravelFiberData_step_at {F : TwoFrame.{0}} {D : Type 0}
    (hMKB : F.IsMKBFrame) (P : FiberPolicy F D) {c c' : (F.skeleton hMKB.1).World}
    (p : UnravelTree F hMKB.1 D c) (hrel : (F.skeleton hMKB.1).rel c c')
    (d₀ : D) (y₀ : F.World) (hy₀ : F.skeletonProj y₀ = c')
    (hR : F.R ((unravelFiberData hMKB P p).1 d₀) y₀) :
    (unravelFiberData hMKB P (.step p hrel d₀ y₀ hy₀)).1 d₀ = y₀ := by
  let prev := unravelFiberData hMKB P p
  let next := unravelStepData hMKB P prev.1 prev.2.1 prev.2.2 hrel d₀ y₀ hy₀
  exact next.2.2.2.2 hR

private lemma unravelMap_isPMorphism_of_between {F : TwoFrame.{0}} {D : Type 0}
    (hMKB : F.IsMKBFrame) (P : FiberPolicy F D)
    (R₁ : (Σ c, UnravelTree F hMKB.1 D c) → (Σ c, UnravelTree F hMKB.1 D c) → Prop)
    (hSub : ∀ u v, UnravelDirectChild F hMKB.1 D u v → R₁ u v)
    (hForth : ∀ u v d, R₁ u v →
      F.R ((unravelFiberData hMKB P u.2).1 d) ((unravelFiberData hMKB P v.2).1 d)) :
    let T : KripkeFrame.{0} := ⟨Σ c, UnravelTree F hMKB.1 D c, R₁⟩
    let f : (T.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).World → F.World :=
      fun p ↦ (unravelFiberData hMKB P p.1.2).1 p.2
    (T.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).IsPMorphism F f ∧
      Function.Surjective f := by
  intro T f
  refine ⟨?_, ?_⟩
  · rw [TwoFrame.isPMorphism_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨u, d₁⟩ ⟨v, d₂⟩ ⟨huv, hd⟩
      dsimp only at huv hd
      subst hd
      exact hForth u v d₁ huv
    · rintro ⟨⟨c, t⟩, d⟩ y' hR
      let c' : (F.skeleton hMKB.1).World := F.skeletonProj y'
      have hrel : (F.skeleton hMKB.1).rel c c' := by
        have hproj := (unravelFiberData hMKB P t).2.1 d
        rw [← hproj]
        exact (TwoFrame.skeleton_rel_skeletonProj F hMKB.1 _ y').mpr (TwoFrame.Q_of_R hR)
      let t' : UnravelTree F hMKB.1 D c' := .step t hrel d y' rfl
      refine ⟨(⟨c', t'⟩, d), ⟨hSub _ _ (.step t hrel d y' rfl), rfl⟩, ?_⟩
      exact unravelFiberData_step_at hMKB P t hrel d y' rfl hR
    · rintro ⟨⟨c, t⟩, d₁⟩ ⟨⟨c₂, t₂⟩, d₂⟩ ⟨hu, _⟩
      dsimp only at hu
      cases hu
      have h1 : F.skeletonProj ((unravelFiberData hMKB P t).1 d₁) = c :=
        (unravelFiberData hMKB P t).2.1 d₁
      have h2 : F.skeletonProj ((unravelFiberData hMKB P t).1 d₂) = c :=
        (unravelFiberData hMKB P t).2.1 d₂
      exact Quotient.exact (h1.trans h2.symm)
    · rintro ⟨⟨c, t⟩, d₁⟩ y' hE
      have hproj : F.skeletonProj y' = c := by
        have h1 : F.skeletonProj ((unravelFiberData hMKB P t).1 d₁) = c :=
          (unravelFiberData hMKB P t).2.1 d₁
        exact (Quotient.sound (F.E_symm hE)).trans h1
      obtain ⟨d₂, hd₂⟩ := P.nonempty ((unravelFiberData hMKB P t).2.2 y' hproj)
      exact ⟨(⟨c, t⟩, d₂), ⟨rfl, trivial⟩, hd₂⟩
  · intro y
    let t : UnravelTree F hMKB.1 D (F.skeletonProj y) := .root (F.skeletonProj y)
    obtain ⟨d, hd⟩ := P.nonempty ((unravelFiberData hMKB P t).2.2 y rfl)
    exact ⟨(⟨F.skeletonProj y, t⟩, d), hd⟩

private lemma transGen_directChild_fst {F : TwoFrame.{0}} {hLC : F.LeftComm} {D : Type 0}
    (hTrans : (F.skeleton hLC).IsTrans)
    {u v : Σ c, UnravelTree F hLC D c}
    (h : Relation.TransGen (UnravelDirectChild F hLC D) u v) :
    (F.skeleton hLC).rel u.1 v.1 := by
  induction h with
  | single hstep =>
    cases hstep with
    | step _ hrel _ _ _ => exact hrel
  | tail _ hstep ih =>
    cases hstep with
    | step _ hrel _ _ _ => exact hTrans.trans ih hrel

private lemma transGen_directChild_forth {F : TwoFrame.{0}} {D : Type 0}
    (hMKB : F.IsMKBFrame) (hTrans : F.toKripkeFrame.IsTrans) (P : FiberPolicy F D)
    {u v : Σ c, UnravelTree F hMKB.1 D c}
    (h : Relation.TransGen (UnravelDirectChild F hMKB.1 D) u v) (d : D) :
    F.R ((unravelFiberData hMKB P u.2).1 d) ((unravelFiberData hMKB P v.2).1 d) := by
  induction h with
  | single hstep =>
    cases hstep with
    | step p hrel d₀ y₀ hy₀ => exact unravelFiberData_step_R hMKB P p hrel d₀ y₀ hy₀ d
  | tail _ hstep ih =>
    cases hstep with
    | step p hrel d₀ y₀ hy₀ =>
      exact hTrans.trans ih (unravelFiberData_step_R hMKB P p hrel d₀ y₀ hy₀ d)

/-- Direct tree-product unraveling for finite $\mathbf{MGLB}[n]$-frames: every finite
$\mathbf{MGLB}$-frame `F` of depth at most `n` is a surjective 2-frame p-morphic image of a
product `T × (ℕ, ℕ²)` where `T` is a $\mathbf{GL}$-frame of depth at most `n`. -/
theorem exists_prod_pMorphism_of_finite_mglb_depthLe {F : TwoFrame.{0}} {n : ℕ}
    (hF : F.IsMGLBFrame) (hDepth : F.DepthLe n) [Finite F.World] :
    ∃ (T : KripkeFrame.{0})
      (f : (T.prod (KripkeFrame.totalS5 ℕ) KripkeFrame.equivalence_totalS5).World → F.World),
      T.IsGLFrame ∧ T.DepthLe n ∧
      (T.prod (KripkeFrame.totalS5 ℕ) KripkeFrame.equivalence_totalS5).IsPMorphism F f ∧
      Function.Surjective f := by
  by_cases hEmpty : IsEmpty F.World
  · let T : KripkeFrame.{0} := ⟨PEmpty, fun _ _ ↦ False⟩
    let f : (T.prod (KripkeFrame.totalS5 ℕ) KripkeFrame.equivalence_totalS5).World → F.World :=
      fun p ↦ PEmpty.elim p.1
    refine ⟨T, f, ?_, ?_, ?_, fun y ↦ hEmpty.elim y⟩
    · refine KripkeFrame.isGLFrame_of_trans_irrefl_depthLe (n := n)
        ⟨fun x ↦ PEmpty.elim x, fun x ↦ PEmpty.elim x, fun k c _ ↦ ?_⟩
      cases k with
      | zero => exact Nat.zero_le n
      | succ k' => exact PEmpty.elim (c 0)
    · intro k c _
      cases k with
      | zero => exact Nat.zero_le n
      | succ k' => exact PEmpty.elim (c 0)
    · rw [TwoFrame.isPMorphism_iff]
      exact ⟨fun x ↦ PEmpty.elim x.1, fun x ↦ PEmpty.elim x.1,
        fun x ↦ PEmpty.elim x.1, fun x ↦ PEmpty.elim x.1⟩
  · have hSkel := TwoFrame.skeleton_isGLFrame_depthLe hF.isMGLFrame hDepth
    let R₁ := Relation.TransGen (UnravelDirectChild F hF.1.1 ℕ)
    let P := natFiberPolicy F
    let T : KripkeFrame.{0} := ⟨Σ c, UnravelTree F hF.1.1 ℕ c, R₁⟩
    let f : (T.prod (KripkeFrame.totalS5 ℕ) KripkeFrame.equivalence_totalS5).World → F.World :=
      fun p ↦ (unravelFiberData hF.1 P p.1.2).1 p.2
    have hTransT : T.IsTrans := fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h1 h2
    have hIrreflT : T.IsIrrefl := fun u huu ↦
      hSkel.1.isIrrefl.irrefl u.1 (transGen_directChild_fst hSkel.1.1 huu)
    have hDepthT : T.DepthLe n := by
      intro k c hc
      refine hSkel.2 k (fun i ↦ (c i).1) fun i hi ↦ ?_
      have hrel := transGen_directChild_fst hSkel.1.1 (hc i hi).1
      exact ⟨hrel, fun hback ↦ hSkel.1.isIrrefl.irrefl _ (hSkel.1.1.trans hrel hback)⟩
    have hGLT : T.IsGLFrame :=
      KripkeFrame.isGLFrame_of_trans_irrefl_depthLe ⟨hTransT, hIrreflT, hDepthT⟩
    have hPM := unravelMap_isPMorphism_of_between hF.1 P R₁
      (fun _ _ h ↦ Relation.TransGen.single h)
      (fun _ _ d h ↦ transGen_directChild_forth hF.1 hF.2.1 P h d)
    exact ⟨T, f, hGLT, hDepthT, hPM.1, hPM.2⟩

/-- Any formula in $\mathbf{GL}[n] \times \mathbf{S5}$ is valid on every finite
$\mathbf{MGLB}[n]$-frame. -/
theorem validOnFrame_of_mem_productLogic_gl_withDepth_of_finite {F : TwoFrame.{0}} {n : ℕ}
    (hF : F.IsMGLBFrame) (hDepth : F.DepthLe n) [Finite F.World] {φ : Formula ℕ}
    (hφ : φ ∈ productLogic.{0} (UnimodalLogic (unimodalWithDepth GLAxioms n))) :
    φ.ValidOnFrame F := by
  obtain ⟨T, f, hGL, hDepthT, hPM, hSurj⟩ :=
    exists_prod_pMorphism_of_finite_mglb_depthLe hF hDepth
  have hTValid : T.Validates (UnimodalLogic (unimodalWithDepth GLAxioms n)) :=
    (kripkeFrame_validates_GL_withDepth_iff T n).mpr ⟨hGL, hDepthT⟩
  exact hPM.validOnFrame_of_surjective hSurj
    (hφ T (KripkeFrame.totalS5 ℕ) KripkeFrame.equivalence_totalS5 hTValid)

end TreeProductUnraveling

/-! ### First-Order Frame Language, Positive Formulas, Horn Sentences, and Closed Formulas -/

section FirstOrderHorn

/-- Relation family for the first-order language of Kripke frames, with one binary symbol `R`. -/
inductive KripkeRel : ℕ → Type
  | R : KripkeRel 2
  deriving DecidableEq

/-- First-order language `kripkeLang` with no function symbols and a single binary relation `R`. -/
def kripkeLang : FirstOrder.Language.{0, 0} := ⟨fun _ ↦ Empty, KripkeRel⟩

/-- Definitional expansion of `kripkeLang`. -/
lemma kripkeLang_def : kripkeLang = ⟨fun _ ↦ Empty, KripkeRel⟩ := rfl

/-- The binary accessibility relation symbol `R` in `kripkeLang`. -/
def kripkeRelSym : kripkeLang.Relations 2 := KripkeRel.R

/-- Definitional expansion of `kripkeRelSym`. -/
lemma kripkeRelSym_def : kripkeRelSym = KripkeRel.R := rfl

/-- First-order `kripkeLang`-structure induced by a unimodal `KripkeFrame`. -/
@[instance_reducible]
def KripkeFrame.foStructure (F : KripkeFrame.{u}) : kripkeLang.Structure F.World where
  funMap f _ := Empty.elim f
  RelMap | .R => fun x ↦ F.rel (x 0) (x 1)

/-- Definitional expansion of `KripkeFrame.foStructure`. -/
lemma KripkeFrame.foStructure_def (F : KripkeFrame.{u}) :
    F.foStructure = ⟨fun f _ ↦ Empty.elim f, fun | .R => fun x ↦ F.rel (x 0) (x 1)⟩ := rfl

/-- Satisfaction of a `kripkeLang`-sentence `σ` on a Kripke frame `F`. -/
def KripkeFrame.SatisfiesFO (F : KripkeFrame.{u}) (σ : kripkeLang.Sentence) : Prop :=
  @FirstOrder.Language.Sentence.Realize kripkeLang F.World F.foStructure σ

/-- Definitional expansion of `KripkeFrame.SatisfiesFO`. -/
lemma KripkeFrame.satisfiesFO_def (F : KripkeFrame.{u}) (σ : kripkeLang.Sentence) :
    F.SatisfiesFO σ =
      @FirstOrder.Language.Sentence.Realize kripkeLang F.World F.foStructure σ := rfl

/-- Characterization of `KripkeFrame.SatisfiesFO`. -/
@[simp] theorem KripkeFrame.satisfiesFO_iff (F : KripkeFrame.{u}) (σ : kripkeLang.Sentence) :
    F.SatisfiesFO σ ↔
      @FirstOrder.Language.Sentence.Realize kripkeLang F.World F.foStructure σ := Iff.rfl

/-- Realization of a `kripkeLang.BoundedFormula` in a Kripke frame `F`. -/
def KripkeFrame.RealizeFO {α : Type*} {n : ℕ} (F : KripkeFrame.{u})
    (φ : kripkeLang.BoundedFormula α n) (v : α → F.World) (xs : Fin n → F.World) : Prop :=
  @FirstOrder.Language.BoundedFormula.Realize kripkeLang F.World F.foStructure α n φ v xs

/-- Definitional expansion of `KripkeFrame.RealizeFO`. -/
lemma KripkeFrame.realizeFO_def {α : Type*} {n : ℕ} (F : KripkeFrame.{u})
    (φ : kripkeLang.BoundedFormula α n) (v : α → F.World) (xs : Fin n → F.World) :
    F.RealizeFO φ v xs =
      @FirstOrder.Language.BoundedFormula.Realize kripkeLang F.World F.foStructure α n φ v xs :=
  rfl

private lemma fo_relMap_R {F : KripkeFrame.{u}} (x : Fin 2 → F.World) :
    @FirstOrder.Language.Structure.RelMap kripkeLang F.World F.foStructure 2 kripkeRelSym x =
      F.rel (x 0) (x 1) := rfl

private lemma term_realize_comp {F G : KripkeFrame.{u}} (h : F.World → G.World) {γ : Type*}
    (v : γ → F.World) (t : kripkeLang.Term γ) :
    @FirstOrder.Language.Term.realize kripkeLang G.World G.foStructure γ (h ∘ v) t =
      h (@FirstOrder.Language.Term.realize kripkeLang F.World F.foStructure γ v t) := by
  induction t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

private lemma term_realize_frame_indep {W : Type u} (R₁ R₂ : W → W → Prop) {γ : Type*}
    (v : γ → W) : ∀ t : kripkeLang.Term γ,
      @FirstOrder.Language.Term.realize kripkeLang W (⟨W, R₁⟩ : KripkeFrame.{u}).foStructure γ v
          t =
        @FirstOrder.Language.Term.realize kripkeLang W (⟨W, R₂⟩ : KripkeFrame.{u}).foStructure γ v
          t
  | .var _ => rfl
  | .func f _ => Empty.elim f

/-- Characterization of atomic binary relation realization in `F.foStructure`. -/
@[simp] theorem KripkeFrame.realizeFO_relSym {α : Type*} {n : ℕ} (F : KripkeFrame.{u})
    (t₁ t₂ : kripkeLang.Term (α ⊕ Fin n)) (v : α → F.World) (xs : Fin n → F.World) :
    F.RealizeFO (kripkeRelSym.boundedFormula₂ t₁ t₂) v xs ↔
      F.rel (@FirstOrder.Language.Term.realize kripkeLang F.World F.foStructure _
          (Sum.elim v xs) t₁)
        (@FirstOrder.Language.Term.realize kripkeLang F.World F.foStructure _
          (Sum.elim v xs) t₂) := by
  let _ : kripkeLang.Structure F.World := F.foStructure
  change (kripkeRelSym.boundedFormula₂ t₁ t₂).Realize v xs ↔ _
  rw [FirstOrder.Language.BoundedFormula.realize_rel₂]
  exact Iff.of_eq (congrArg (fun p ↦ p) (fo_relMap_R _))

/-- Positive first-order `kripkeLang`-formulas generated from falsum, verum, equality,
atomic relation `R(t₁, t₂)`, conjunction (`⊓`), disjunction (`⊔`), and existential (`ex`). -/
inductive IsPositiveFO {α : Type} : ∀ {n : ℕ}, kripkeLang.BoundedFormula α n → Prop
  | bot {n : ℕ} : IsPositiveFO (⊥ : kripkeLang.BoundedFormula α n)
  | top {n : ℕ} : IsPositiveFO (⊤ : kripkeLang.BoundedFormula α n)
  | equal {n : ℕ} (t₁ t₂ : kripkeLang.Term (α ⊕ Fin n)) :
      IsPositiveFO (t₁.bdEqual t₂)
  | rel {n l : ℕ} (r : kripkeLang.Relations l) (ts : Fin l → kripkeLang.Term (α ⊕ Fin n)) :
      IsPositiveFO (r.boundedFormula ts)
  | inf {n : ℕ} {φ ψ : kripkeLang.BoundedFormula α n} :
      IsPositiveFO φ → IsPositiveFO ψ → IsPositiveFO (φ ⊓ ψ)
  | sup {n : ℕ} {φ ψ : kripkeLang.BoundedFormula α n} :
      IsPositiveFO φ → IsPositiveFO ψ → IsPositiveFO (φ ⊔ ψ)
  | ex {n : ℕ} {φ : kripkeLang.BoundedFormula α (n + 1)} :
      IsPositiveFO φ → IsPositiveFO φ.ex

/-- Positive first-order formulas are preserved forward by any relation homomorphism. -/
theorem realize_positive_of_hom {α : Type} {F G : KripkeFrame.{u}} (h : F.World → G.World)
    (hhom : ∀ x y : F.World, F.rel x y → G.rel (h x) (h y)) :
    ∀ {n : ℕ} {ψ : kripkeLang.BoundedFormula α n}, IsPositiveFO ψ →
      ∀ (v : α → F.World) (xs : Fin n → F.World),
        F.RealizeFO ψ v xs → G.RealizeFO ψ (h ∘ v) (h ∘ xs) := by
  intro n ψ hpos
  induction hpos with
  | bot => intro _ _ hbot; exact False.elim hbot
  | top =>
    intro v xs _
    let _ := G.foStructure
    change (⊤ : kripkeLang.BoundedFormula α _).Realize (h ∘ v) (h ∘ xs)
    rw [FirstOrder.Language.BoundedFormula.realize_top]
    trivial
  | equal t₁ t₂ =>
    intro v xs heq
    let _ := F.foStructure; let _ := G.foStructure
    change (t₁.bdEqual t₂).Realize (h ∘ v) (h ∘ xs)
    rw [FirstOrder.Language.BoundedFormula.realize_bdEqual, ← Sum.comp_elim,
      term_realize_comp, term_realize_comp]
    exact congrArg h heq
  | rel r ts =>
    cases r with
    | R =>
      intro v xs hrel
      let _ := F.foStructure; let _ := G.foStructure
      change (kripkeRelSym.boundedFormula ts).Realize (h ∘ v) (h ∘ xs)
      change (kripkeRelSym.boundedFormula ts).Realize v xs at hrel
      rw [FirstOrder.Language.BoundedFormula.realize_rel] at hrel ⊢
      change G.rel ((ts 0).realize (Sum.elim (h ∘ v) (h ∘ xs)))
        ((ts 1).realize (Sum.elim (h ∘ v) (h ∘ xs)))
      change F.rel ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs)) at hrel
      rw [← Sum.comp_elim, term_realize_comp, term_realize_comp]; exact hhom _ _ hrel
  | inf _ _ ih₁ ih₂ =>
    intro v xs hinf
    let _ := F.foStructure; let _ := G.foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_inf] at hinf ⊢
    exact ⟨ih₁ v xs hinf.1, ih₂ v xs hinf.2⟩
  | sup _ _ ih₁ ih₂ =>
    intro v xs hsup
    let _ := F.foStructure; let _ := G.foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_sup] at hsup ⊢
    exact hsup.elim (fun h₁ ↦ Or.inl (ih₁ v xs h₁)) (fun h₂ ↦ Or.inr (ih₂ v xs h₂))
  | ex _ ih =>
    intro v xs hex
    let _ := F.foStructure; let _ := G.foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_ex] at hex ⊢
    obtain ⟨x, hx⟩ := hex; refine ⟨h x, ?_⟩; rw [← Fin.comp_snoc]; exact ih v (Fin.snoc xs x) hx

/-- Positive first-order formulas holding in the union of a monotone `ℕ`-indexed chain of
relations hold at some finite stage. -/
theorem realize_positive_of_monotone_union {α : Type} {W : Type u} (R : ℕ → W → W → Prop)
    (hmono : ∀ k x y, R k x y → R (k + 1) x y) :
    ∀ {n : ℕ} {ψ : kripkeLang.BoundedFormula α n}, IsPositiveFO ψ →
      ∀ (v : α → W) (xs : Fin n → W),
        (⟨W, fun x y ↦ ∃ k : ℕ, R k x y⟩ : KripkeFrame.{u}).RealizeFO ψ v xs →
          ∃ k : ℕ, (⟨W, R k⟩ : KripkeFrame.{u}).RealizeFO ψ v xs := by
  have hle : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ x y, R k₁ x y → R k₂ x y := fun h x y hxy ↦ by
    induction h with | refl => exact hxy | step _ ih => exact hmono _ _ _ ih
  let Finf : KripkeFrame.{u} := ⟨W, fun x y ↦ ∃ k : ℕ, R k x y⟩
  intro n ψ hpos
  induction hpos with
  | bot => intro _ _ hbot; exact False.elim hbot
  | top =>
    intro v xs _
    refine ⟨0, ?_⟩
    let _ := (⟨W, R 0⟩ : KripkeFrame.{u}).foStructure
    change (⊤ : kripkeLang.BoundedFormula α _).Realize v xs
    rw [FirstOrder.Language.BoundedFormula.realize_top]; trivial
  | equal t₁ t₂ =>
    intro v xs heq
    refine ⟨0, ?_⟩
    have h1 := term_realize_frame_indep (R 0) Finf.rel (Sum.elim v xs) t₁
    have h2 := term_realize_frame_indep (R 0) Finf.rel (Sum.elim v xs) t₂
    change @FirstOrder.Language.Term.realize kripkeLang W
        (⟨W, R 0⟩ : KripkeFrame.{u}).foStructure _ (Sum.elim v xs) t₁ =
      @FirstOrder.Language.Term.realize kripkeLang W
        (⟨W, R 0⟩ : KripkeFrame.{u}).foStructure _ (Sum.elim v xs) t₂
    rw [h1, h2]; exact heq
  | rel r ts =>
    cases r with
    | R =>
      intro v xs hrel
      change Finf.rel (@FirstOrder.Language.Term.realize kripkeLang W Finf.foStructure _
        (Sum.elim v xs) (ts 0)) (@FirstOrder.Language.Term.realize kripkeLang W Finf.foStructure _
        (Sum.elim v xs) (ts 1)) at hrel
      obtain ⟨k, hk⟩ := hrel; refine ⟨k, ?_⟩
      have h0 := term_realize_frame_indep Finf.rel (R k) (Sum.elim v xs) (ts 0)
      have h1 := term_realize_frame_indep Finf.rel (R k) (Sum.elim v xs) (ts 1)
      change (⟨W, R k⟩ : KripkeFrame.{u}).rel
        (@FirstOrder.Language.Term.realize kripkeLang W (⟨W, R k⟩ : KripkeFrame.{u}).foStructure
          _ (Sum.elim v xs) (ts 0))
        (@FirstOrder.Language.Term.realize kripkeLang W (⟨W, R k⟩ : KripkeFrame.{u}).foStructure
          _ (Sum.elim v xs) (ts 1))
      rw [← h0, ← h1]; exact hk
  | inf hpos₁ hpos₂ ih₁ ih₂ =>
    intro v xs hinf
    let _ := Finf.foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_inf] at hinf
    obtain ⟨k₁, hk₁⟩ := ih₁ v xs hinf.1; obtain ⟨k₂, hk₂⟩ := ih₂ v xs hinf.2
    refine ⟨max k₁ k₂, ?_⟩
    let _ := (⟨W, R (max k₁ k₂)⟩ : KripkeFrame.{u}).foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_inf]
    exact ⟨realize_positive_of_hom (F := ⟨W, R k₁⟩) (G := ⟨W, R (max k₁ k₂)⟩) id
        (fun _ _ h ↦ hle (le_max_left _ _) _ _ h) hpos₁ v xs hk₁,
      realize_positive_of_hom (F := ⟨W, R k₂⟩) (G := ⟨W, R (max k₁ k₂)⟩) id
        (fun _ _ h ↦ hle (le_max_right _ _) _ _ h) hpos₂ v xs hk₂⟩
  | sup _ _ ih₁ ih₂ =>
    intro v xs hsup
    let _ := Finf.foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_sup] at hsup
    rcases hsup with h₁ | h₂
    · obtain ⟨k, hk⟩ := ih₁ v xs h₁; refine ⟨k, ?_⟩
      let _ := (⟨W, R k⟩ : KripkeFrame.{u}).foStructure
      rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_sup]
      exact Or.inl hk
    · obtain ⟨k, hk⟩ := ih₂ v xs h₂; refine ⟨k, ?_⟩
      let _ := (⟨W, R k⟩ : KripkeFrame.{u}).foStructure
      rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_sup]
      exact Or.inr hk
  | ex _ ih =>
    intro v xs hex
    let _ := Finf.foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_ex] at hex
    obtain ⟨x, hx⟩ := hex; obtain ⟨k, hk⟩ := ih v (Fin.snoc xs x) hx; refine ⟨k, ?_⟩
    let _ := (⟨W, R k⟩ : KripkeFrame.{u}).foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_ex]; exact ⟨x, hk⟩

/-- Universal positive Horn sentence $\forall x\forall y\forall \vec{z}\,
(\psi(x, y, \vec{z}) \to R(x, y))$ associated with a positive body `ψ`. -/
def hornSentence {m : ℕ} (ψ : kripkeLang.BoundedFormula Empty (m + 2)) :
    kripkeLang.Sentence :=
  (ψ.imp (kripkeRelSym.boundedFormula₂ (FirstOrder.Language.Term.var (Sum.inr 0))
    (FirstOrder.Language.Term.var (Sum.inr 1)))).alls

/-- Predicate asserting that a `kripkeLang.Sentence` is a positive universal Horn sentence. -/
def IsHornSentence (σ : kripkeLang.Sentence) : Prop :=
  ∃ (m : ℕ) (ψ : kripkeLang.BoundedFormula Empty (m + 2)),
    IsPositiveFO ψ ∧ σ = hornSentence ψ

/-- Characterization of `KripkeFrame.SatisfiesFO F (hornSentence ψ)`. -/
theorem satisfiesFO_hornSentence_iff {m : ℕ} (F : KripkeFrame.{u})
    (ψ : kripkeLang.BoundedFormula Empty (m + 2)) :
    F.SatisfiesFO (hornSentence ψ) ↔
      ∀ xs : Fin (m + 2) → F.World, F.RealizeFO ψ Empty.elim xs → F.rel (xs 0) (xs 1) := by
  let _ : kripkeLang.Structure F.World := F.foStructure
  change @FirstOrder.Language.Formula.Realize kripkeLang F.World F.foStructure Empty
    (hornSentence ψ) default ↔ _
  rw [hornSentence, FirstOrder.Language.BoundedFormula.realize_alls]
  refine forall_congr' fun xs ↦ ?_
  rw [FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_rel₂]
  have hdef : (default : Empty → F.World) = Empty.elim := funext fun e ↦ Empty.elim e
  rw [hdef]
  exact imp_congr Iff.rfl (Iff.of_eq (fo_relMap_R _))

/-- Closed unimodal formulas: formulas with no propositional variable occurrences (`var` never
appears). -/
inductive IsClosedUnimodal {P : Type*} : UnimodalFormula P → Prop
  | bot : IsClosedUnimodal .bot
  | imp {φ ψ : UnimodalFormula P} :
      IsClosedUnimodal φ → IsClosedUnimodal ψ → IsClosedUnimodal (φ.imp ψ)
  | box {φ : UnimodalFormula P} :
      IsClosedUnimodal φ → IsClosedUnimodal (.box φ)

/-- `IsClosedUnimodal` is closed under negation. -/
theorem IsClosedUnimodal.neg {P : Type*} {φ : UnimodalFormula P} (h : IsClosedUnimodal φ) :
    IsClosedUnimodal φ.neg := h.imp .bot

/-- `IsClosedUnimodal` holds for `UnimodalFormula.top`. -/
theorem IsClosedUnimodal.top {P : Type*} : IsClosedUnimodal (.top : UnimodalFormula P) :=
  IsClosedUnimodal.bot.neg

/-- `IsClosedUnimodal` is closed under possibility `diamond`. -/
theorem IsClosedUnimodal.diamond {P : Type*} {φ : UnimodalFormula P} (h : IsClosedUnimodal φ) :
    IsClosedUnimodal φ.diamond := (h.neg.box).neg

/-- `IsClosedUnimodal` is closed under iterated possibility `diamondIter`. -/
theorem IsClosedUnimodal.diamondIter {P : Type*} {φ : UnimodalFormula P}
    (h : IsClosedUnimodal φ) : ∀ n : ℕ, IsClosedUnimodal (UnimodalFormula.diamondIter n φ)
  | 0 => h
  | n + 1 => (IsClosedUnimodal.diamondIter h n).diamond

/-- Closed unimodal formulas are invariant under Kripke-frame p-morphisms (independently of
valuations). -/
theorem satisfies_closed_iff_of_pMorphism {P : Type*} {F₁ F₂ : KripkeFrame.{u}}
    {f : F₁.World → F₂.World} (hf : F₁.IsPMorphism F₂ f)
    (v₁ : P → Set F₁.World) (v₂ : P → Set F₂.World) (x : F₁.World)
    {φ : UnimodalFormula P} (hclosed : IsClosedUnimodal φ) :
    UnimodalFormula.satisfies F₁.rel v₁ x φ ↔ UnimodalFormula.satisfies F₂.rel v₂ (f x) φ := by
  induction hclosed generalizing x with
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [UnimodalFormula.satisfies_imp]
    exact imp_congr (ih₁ x) (ih₂ x)
  | box _ ih =>
    simp only [UnimodalFormula.satisfies_box]
    constructor
    · intro h y' hxy'
      obtain ⟨y, hxy, rfl⟩ := hf.back hxy'
      exact (ih y).mp (h y hxy)
    · intro h y hxy
      exact (ih y).mpr (h (f y) (hf.forth hxy))

/-- Frame validity of a closed unimodal formula transfers both ways along a surjective Kripke
p-morphism. -/
theorem frameValid_closed_iff_of_surjective_pMorphism {P : Type*} {F₁ F₂ : KripkeFrame.{u}}
    {f : F₁.World → F₂.World} (hf : F₁.IsPMorphism F₂ f) (hsurj : Function.Surjective f)
    {φ : UnimodalFormula P} (hclosed : IsClosedUnimodal φ) :
    UnimodalFormula.FrameValid F₁.rel φ ↔ UnimodalFormula.FrameValid F₂.rel φ := by
  constructor
  · exact hf.frameValid_of_surjective hsurj
  · intro hF₂ v x
    exact (satisfies_closed_iff_of_pMorphism hf v (fun p ↦ f '' v p) x hclosed).mpr
      (hF₂ (fun p ↦ f '' v p) (f x))

/-- Definition 3.7: A unimodal logic `L` is Horn axiomatizable if `L` is
Kripke complete and the class of `L`-frames is axiomatized by a set `C` of closed unimodal
formulas together with a set `H` of unimodal formulas corresponding to positive universal Horn
sentences. -/
def IsHornAxiomatizable (L : Set (UnimodalFormula ℕ)) : Prop :=
  IsKripkeComplete.{0} L ∧
    ∃ (C : Set (UnimodalFormula ℕ)) (H : Set (UnimodalFormula ℕ)),
      (∀ χ ∈ C, IsClosedUnimodal χ) ∧
      (∀ χ ∈ H, ∃ σ : kripkeLang.Sentence, IsHornSentence σ ∧
        ∀ F : KripkeFrame.{0}, UnimodalFormula.FrameValid F.rel χ ↔ F.SatisfiesFO σ) ∧
      (∀ F : KripkeFrame.{0}, F.Validates L ↔
        (∀ χ ∈ C, UnimodalFormula.FrameValid F.rel χ) ∧
        (∀ χ ∈ H, UnimodalFormula.FrameValid F.rel χ))

/-- Definitional expansion of `IsHornAxiomatizable`. -/
lemma isHornAxiomatizable_def (L : Set (UnimodalFormula ℕ)) :
    IsHornAxiomatizable L =
      (IsKripkeComplete.{0} L ∧
        ∃ (C : Set (UnimodalFormula ℕ)) (H : Set (UnimodalFormula ℕ)),
          (∀ χ ∈ C, IsClosedUnimodal χ) ∧
          (∀ χ ∈ H, ∃ σ : kripkeLang.Sentence, IsHornSentence σ ∧
            ∀ F : KripkeFrame.{0}, UnimodalFormula.FrameValid F.rel χ ↔ F.SatisfiesFO σ) ∧
          (∀ F : KripkeFrame.{0}, F.Validates L ↔
            (∀ χ ∈ C, UnimodalFormula.FrameValid F.rel χ) ∧
            (∀ χ ∈ H, UnimodalFormula.FrameValid F.rel χ))) := rfl

end FirstOrderHorn

/-! ### General Horn Product-Matching Engine (Theorem 3.8 `\label{Horn}`) -/

section HornProductMatching

/-- General Horn product-matching lifting theorem: for any `MKB`-frame `F`, any set `C` of closed
unimodal formulas valid on `F.toKripkeFrame`, and any set `H` of positive Horn sentences satisfied
by `F.toKripkeFrame`, there exist a Kripke frame `F₁` validating `C` and satisfying `H`, a type `D`,
and a surjective 2-frame p-morphism `F₁ × (D, D²) → F`. -/
theorem exists_prod_pMorphism_of_horn {F : TwoFrame.{0}} (hMKB : F.IsMKBFrame)
    (C : Set (UnimodalFormula ℕ)) (hC : ∀ χ ∈ C, IsClosedUnimodal χ)
    (hFC : ∀ χ ∈ C, UnimodalFormula.FrameValid F.R χ)
    (H : Set kripkeLang.Sentence) (hH : ∀ σ ∈ H, IsHornSentence σ)
    (hFH : ∀ σ ∈ H, F.toKripkeFrame.SatisfiesFO σ) :
    ∃ (F₁ : KripkeFrame.{0}) (D : Type 0)
      (f : (F₁.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).World → F.World),
      (∀ χ ∈ C, UnimodalFormula.FrameValid F₁.rel χ) ∧
      (∀ σ ∈ H, F₁.SatisfiesFO σ) ∧
      (F₁.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).IsPMorphism F f ∧
      Function.Surjective f := by
  by_cases hEmpty : IsEmpty F.World
  · let F₁ : KripkeFrame.{0} := ⟨PEmpty, fun _ _ ↦ False⟩
    let f : (F₁.prod (KripkeFrame.totalS5 PUnit) KripkeFrame.equivalence_totalS5).World →
        F.World := fun p ↦ PEmpty.elim p.1
    refine ⟨F₁, PUnit, f, fun χ _ _ x ↦ PEmpty.elim x, fun σ hσ ↦ ?_, ?_, fun y ↦ hEmpty.elim y⟩
    · obtain ⟨m, ψ, -, hσeq⟩ := hH σ hσ
      rw [hσeq, satisfiesFO_hornSentence_iff]
      intro xs
      exact PEmpty.elim (xs 0)
    · rw [TwoFrame.isPMorphism_iff]
      exact ⟨fun x ↦ PEmpty.elim x.1, fun x ↦ PEmpty.elim x.1,
        fun x ↦ PEmpty.elim x.1, fun x ↦ PEmpty.elim x.1⟩
  · have hNe : Nonempty F.World := not_isEmpty_iff.mp hEmpty
    let D : Type 0 := ℕ → F.World ⊕ Bool
    let P : FiberPolicy F D := shiftFiberPolicy F
    let V : Type 0 := Σ c, UnravelTree F hMKB.1 D c
    let baseR : V → V → Prop := UnravelDirectChild F hMKB.1 D
    let stepR : (V → V → Prop) → V → V → Prop := fun R u v ↦
      R u v ∨ ∃ (σ : kripkeLang.Sentence) (_ : σ ∈ H) (m : ℕ)
        (ψ : kripkeLang.BoundedFormula Empty (m + 2)) (_ : IsPositiveFO ψ)
        (_ : σ = hornSentence ψ) (xs : Fin (m + 2) → V),
        xs 0 = u ∧ xs 1 = v ∧ (⟨V, R⟩ : KripkeFrame.{0}).RealizeFO ψ Empty.elim xs
    let Rseq : ℕ → V → V → Prop := fun k ↦ Nat.rec baseR (fun _ ↦ stepR) k
    let Rinf : V → V → Prop := fun u v ↦ ∃ k : ℕ, Rseq k u v
    have hmono : ∀ k u v, Rseq k u v → Rseq (k + 1) u v := fun _ _ _ h ↦ Or.inl h
    have hSub : ∀ u v, baseR u v → Rinf u v := fun _ _ h ↦ ⟨0, h⟩
    have hForth_stage : ∀ k u v d, Rseq k u v →
        F.R ((unravelFiberData hMKB P u.2).1 d) ((unravelFiberData hMKB P v.2).1 d) := by
      intro k
      induction k with
      | zero =>
        intro u v d huv
        cases huv with
        | step p hrel d₀ y₀ hy₀ => exact unravelFiberData_step_R hMKB P p hrel d₀ y₀ hy₀ d
      | succ k ih =>
        rintro u v d (hprev | ⟨σ, hσH, m, ψ, hψpos, hσeq, xs, rfl, rfl, hreal⟩)
        · exact ih u v d hprev
        · let projD : V → F.World := fun w ↦ (unravelFiberData hMKB P w.2).1 d
          have hhom : ∀ a b : V, Rseq k a b → F.R (projD a) (projD b) :=
            fun a b hab ↦ ih a b d hab
          have hrealF : F.toKripkeFrame.RealizeFO ψ Empty.elim (projD ∘ xs) := by
            have hhomReal := realize_positive_of_hom (F := ⟨V, Rseq k⟩) (G := F.toKripkeFrame)
              projD hhom hψpos Empty.elim xs hreal
            have hcomp : (projD ∘ Empty.elim : Empty → F.World) = Empty.elim :=
              funext fun e ↦ Empty.elim e
            exact hcomp ▸ hhomReal
          exact (satisfiesFO_hornSentence_iff F.toKripkeFrame ψ).mp
            (hσeq ▸ hFH σ hσH) (projD ∘ xs) hrealF
    have hForth : ∀ u v d, Rinf u v →
        F.R ((unravelFiberData hMKB P u.2).1 d) ((unravelFiberData hMKB P v.2).1 d) :=
      fun u v d ⟨k, hk⟩ ↦ hForth_stage k u v d hk
    let F₁ : KripkeFrame.{0} := ⟨V, Rinf⟩
    let f : (F₁.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).World → F.World :=
      fun p ↦ (unravelFiberData hMKB P p.1.2).1 p.2
    have hPM := unravelMap_isPMorphism_of_between hMKB P Rinf hSub hForth
    have hSkelPM : F₁.IsPMorphism (F.skeleton hMKB.1) (fun u ↦ u.1) := by
      refine ⟨fun (u v : V) huv ↦ ?_, fun (u : V) c' hrel ↦ ?_⟩
      · obtain ⟨d⟩ := P.nonempty P.univ
        have hRd := hForth u v d huv
        have hproj := (F.skeletonProj_isPMorphism hMKB.1).forth hRd
        rwa [(unravelFiberData hMKB P u.2).2.1 d, (unravelFiberData hMKB P v.2).2.1 d] at hproj
      · obtain ⟨d⟩ := P.nonempty P.univ
        have hproj : F.skeletonProj ((unravelFiberData hMKB P u.2).1 d) = u.1 :=
          (unravelFiberData hMKB P u.2).2.1 d
        have hrel' : (F.skeleton hMKB.1).rel
            (F.skeletonProj ((unravelFiberData hMKB P u.2).1 d)) c' := by
          rw [hproj]
          exact hrel
        obtain ⟨y', _, hy'Proj⟩ := (F.skeletonProj_isPMorphism hMKB.1).back hrel'
        let v : V := ⟨c', .step u.2 hrel d y' hy'Proj⟩
        exact ⟨v, hSub u v (.step u.2 hrel d y' hy'Proj), rfl⟩
    have hSkelSurj : Function.Surjective (fun u : F₁.World ↦ u.1) := fun c ↦
      ⟨⟨c, .root c⟩, rfl⟩
    refine ⟨F₁, D, f, fun χ hχC ↦ ?_, fun σ hσH ↦ ?_, hPM.1, hPM.2⟩
    · have hSkelClosed : UnimodalFormula.FrameValid (F.skeleton hMKB.1).rel χ :=
        (F.skeletonProj_isPMorphism hMKB.1).frameValid_of_surjective F.skeletonProj_surjective
          (hFC χ hχC)
      exact (frameValid_closed_iff_of_surjective_pMorphism hSkelPM hSkelSurj
        (hC χ hχC)).mpr hSkelClosed
    · obtain ⟨m, ψ, hψpos, hσeq⟩ := hH σ hσH
      rw [hσeq, satisfiesFO_hornSentence_iff]
      intro xs hreal
      obtain ⟨k, hk⟩ := realize_positive_of_monotone_union Rseq hmono hψpos Empty.elim xs hreal
      exact ⟨k + 1, Or.inr ⟨σ, hσH, m, ψ, hψpos, hσeq, xs, rfl, rfl, hk⟩⟩

/-- Specialization of `exists_prod_pMorphism_of_horn` to any Horn axiomatizable logic `L`:
every `MKB`-frame validating `toMonadicBox '' L` is a surjective 2-frame p-morphic image of a
product `F₁ × (D, D²)` where `F₁` validates `L`. -/
theorem exists_prod_pMorphism_of_isHornAxiomatizable {L : Set (UnimodalFormula ℕ)}
    (hL : IsHornAxiomatizable L) {F : TwoFrame.{0}} (hMKB : F.IsMKBFrame)
    (hFL : ∀ χ ∈ L, (toMonadicBox χ).ValidOnFrame F) :
    ∃ (F₁ : KripkeFrame.{0}) (D : Type 0)
      (f : (F₁.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).World → F.World),
      F₁.Validates L ∧
      (F₁.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).IsPMorphism F f ∧
      Function.Surjective f := by
  classical
  obtain ⟨_, C, H, hCclosed, hHspec, hAx⟩ := hL
  have hCvalid : ∀ χ ∈ C, UnimodalFormula.FrameValid F.R χ := by
    intro χ hχC
    have hLvalid : F.toKripkeFrame.Validates L := fun ψ hψL ↦
      (validOnFrame_toMonadicBox_iff F ψ).mp (hFL ψ hψL)
    exact ((hAx F.toKripkeFrame).mp hLvalid).1 χ hχC
  let σOf : ∀ χ ∈ H, kripkeLang.Sentence := fun χ hχ ↦ (hHspec χ hχ).choose
  let H_sent : Set kripkeLang.Sentence :=
    {σ | ∃ (χ : UnimodalFormula ℕ) (hχ : χ ∈ H), σ = σOf χ hχ}
  have hH_horn : ∀ σ ∈ H_sent, IsHornSentence σ := by
    rintro σ ⟨χ, hχ, rfl⟩
    exact (hHspec χ hχ).choose_spec.1
  have hF_H : ∀ σ ∈ H_sent, F.toKripkeFrame.SatisfiesFO σ := by
    rintro σ ⟨χ, hχ, rfl⟩
    have hLvalid : F.toKripkeFrame.Validates L := fun ψ hψL ↦
      (validOnFrame_toMonadicBox_iff F ψ).mp (hFL ψ hψL)
    have hχValid := ((hAx F.toKripkeFrame).mp hLvalid).2 χ hχ
    exact ((hHspec χ hχ).choose_spec.2 F.toKripkeFrame).mp hχValid
  obtain ⟨F₁, D, f, hF₁C, hF₁H, hPM, hSurj⟩ :=
    exists_prod_pMorphism_of_horn hMKB C hCclosed hCvalid H_sent hH_horn hF_H
  refine ⟨F₁, D, f, (hAx F₁).mpr ⟨hF₁C, fun χ hχ ↦ ?_⟩, hPM, hSurj⟩
  exact ((hHspec χ hχ).choose_spec.2 F₁).mpr (hF₁H _ ⟨χ, hχ, rfl⟩)

/-- Every formula in `productLogic.{0} L` for a Horn axiomatizable logic `L` is valid on every
`MKB`-frame validating `toMonadicBox '' L`. -/
theorem validOnFrame_of_mem_productLogic_of_isHornAxiomatizable {L : Set (UnimodalFormula ℕ)}
    (hL : IsHornAxiomatizable L) {F : TwoFrame.{0}} (hMKB : F.IsMKBFrame)
    (hFL : ∀ χ ∈ L, (toMonadicBox χ).ValidOnFrame F) {φ : Formula ℕ}
    (hφ : φ ∈ productLogic.{0} L) : φ.ValidOnFrame F := by
  obtain ⟨F₁, D, f, hF₁L, hPM, hSurj⟩ :=
    exists_prod_pMorphism_of_isHornAxiomatizable hL hMKB hFL
  exact hPM.validOnFrame_of_surjective hSurj
    (hφ F₁ (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5 hF₁L)

/-- Completeness-reduction lemma for Theorem 3.8: a Horn axiomatizable unimodal
logic `L` is product matching with `S5` once `monadicBarcanExt L` is Kripke complete with respect
to `TwoFrame.{0}`. The full unconditional Theorem 3.8 (removing `hComp` via Fine's canonicity and
lifting to every universe `u`) is proved in `HornProductMatching.isProductMatching_horn`. -/
theorem isProductMatching_of_isHornAxiomatizable {L : Set (UnimodalFormula ℕ)}
    (hL : IsHornAxiomatizable L)
    (hComp : ∀ φ : Formula ℕ,
      (∀ F : TwoFrame.{0}, F.Validates (monadicBarcanExt L) → φ.ValidOnFrame F) →
        φ ∈ monadicBarcanExt L) :
    IsProductMatching.{0} L := by
  rw [isProductMatching_iff]
  apply Set.Subset.antisymm
  · intro φ hφ
    refine hComp φ fun F hF ↦ ?_
    have hMKB : F.IsMKBFrame := by
      have hcomL : (comL 0).ValidOnFrame F :=
        hF _ (Derives.ax (Or.inr (Or.inl rfl)))
      have hcomR : (comR 0).ValidOnFrame F :=
        hF _ (Derives.ax (Or.inr (Or.inr rfl)))
      exact ⟨(validOnFrame_comL_iff F 0).mp hcomL, (validOnFrame_comR_iff F 0).mp hcomR⟩
    have hFL : ∀ χ ∈ L, (toMonadicBox χ).ValidOnFrame F := fun χ hχ ↦
      hF _ (Derives.ax (Or.inl (Or.inl ⟨χ, hχ, rfl⟩)))
    exact validOnFrame_of_mem_productLogic_of_isHornAxiomatizable hL hMKB hFL hφ
  · exact monadicBarcanExt_subset_productLogic L

end HornProductMatching

/-! ### Unimodal Canonical Completeness and Horn Axiomatizability -/

section UnimodalCompletenessAndHorn

/-- Universal Horn sentence expressing transitivity:
$\forall x \forall y \forall z\, (R(x, z) \land R(z, y) \to R(x, y))$. -/
def transHornSentence : kripkeLang.Sentence :=
  hornSentence (m := 1)
    ((kripkeRelSym.boundedFormula₂ (FirstOrder.Language.Term.var (Sum.inr (0 : Fin 3)))
        (FirstOrder.Language.Term.var (Sum.inr (2 : Fin 3)))) ⊓
      (kripkeRelSym.boundedFormula₂ (FirstOrder.Language.Term.var (Sum.inr (2 : Fin 3)))
        (FirstOrder.Language.Term.var (Sum.inr (1 : Fin 3)))))

/-- Universal Horn sentence expressing reflexivity:
$\forall x \forall y\, (x = y \to R(x, y))$. -/
def reflHornSentence : kripkeLang.Sentence :=
  hornSentence (m := 0)
    ((FirstOrder.Language.Term.var (Sum.inr (0 : Fin 2))).bdEqual
      (FirstOrder.Language.Term.var (Sum.inr (1 : Fin 2))))

/-- `transHornSentence` is a positive universal Horn sentence. -/
theorem isHornSentence_transHornSentence : IsHornSentence transHornSentence :=
  ⟨1, _, IsPositiveFO.inf (IsPositiveFO.rel _ _) (IsPositiveFO.rel _ _), rfl⟩

/-- `reflHornSentence` is a positive universal Horn sentence. -/
theorem isHornSentence_reflHornSentence : IsHornSentence reflHornSentence :=
  ⟨0, _, IsPositiveFO.equal _ _, rfl⟩

/-- `transHornSentence` characterizes transitivity of a `KripkeFrame`. -/
theorem satisfiesFO_transHornSentence_iff (F : KripkeFrame.{u}) :
    F.SatisfiesFO transHornSentence ↔ F.IsTrans := by
  rw [transHornSentence, satisfiesFO_hornSentence_iff, KripkeFrame.isTrans_iff]
  constructor
  · intro h x y z hxy hyz
    let xs : Fin 3 → F.World := ![x, z, y]
    let _ : kripkeLang.Structure F.World := F.foStructure
    have hreal : F.RealizeFO
        ((kripkeRelSym.boundedFormula₂ (FirstOrder.Language.Term.var (Sum.inr (0 : Fin 3)))
            (FirstOrder.Language.Term.var (Sum.inr (2 : Fin 3)))) ⊓
          (kripkeRelSym.boundedFormula₂ (FirstOrder.Language.Term.var (Sum.inr (2 : Fin 3)))
            (FirstOrder.Language.Term.var (Sum.inr (1 : Fin 3)))))
        Empty.elim xs := by
      rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_inf,
        FirstOrder.Language.BoundedFormula.realize_rel₂,
        FirstOrder.Language.BoundedFormula.realize_rel₂]
      exact ⟨(fo_relMap_R _).mpr hxy, (fo_relMap_R _).mpr hyz⟩
    exact h xs hreal
  · intro hT xs hreal
    let _ : kripkeLang.Structure F.World := F.foStructure
    rw [KripkeFrame.realizeFO_def, FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_rel₂,
      FirstOrder.Language.BoundedFormula.realize_rel₂] at hreal
    exact hT (xs 0) (xs 2) (xs 1) ((fo_relMap_R _).mp hreal.1) ((fo_relMap_R _).mp hreal.2)

/-- `reflHornSentence` characterizes reflexivity of a `KripkeFrame`. -/
theorem satisfiesFO_reflHornSentence_iff (F : KripkeFrame.{u}) :
    F.SatisfiesFO reflHornSentence ↔ F.IsRefl := by
  rw [reflHornSentence, satisfiesFO_hornSentence_iff, KripkeFrame.isRefl_iff]
  constructor
  · intro h x
    exact h ![x, x] rfl
  · intro hR xs heq
    have h01 : xs 0 = xs 1 := heq
    rw [h01]
    exact hR (xs 1)

private inductive ULocalDerives (A : Set (UnimodalFormula ℕ)) (Γ : Set (UnimodalFormula ℕ)) :
    UnimodalFormula ℕ → Prop
  | thm {φ : UnimodalFormula ℕ} (h : UnimodalDerives A φ) : ULocalDerives A Γ φ
  | hyp {φ : UnimodalFormula ℕ} (h : φ ∈ Γ) : ULocalDerives A Γ φ
  | mp {φ ψ : UnimodalFormula ℕ} :
      ULocalDerives A Γ (φ.imp ψ) → ULocalDerives A Γ φ → ULocalDerives A Γ ψ

private lemma uLocalDerives_mono {A B Γ Δ : Set (UnimodalFormula ℕ)} (hAB : A ⊆ B) (hΓΔ : Γ ⊆ Δ)
    {φ : UnimodalFormula ℕ} (hd : ULocalDerives A Γ φ) : ULocalDerives B Δ φ := by
  induction hd with
  | thm h => exact .thm (h.mono hAB)
  | hyp h => exact .hyp (hΓΔ h)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma uLocalDerives_insert_iff {A Γ : Set (UnimodalFormula ℕ)} {φ ψ : UnimodalFormula ℕ} :
    ULocalDerives A (insert φ Γ) ψ ↔ ULocalDerives A Γ (φ.imp ψ) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ .mp (uLocalDerives_mono Set.Subset.rfl
    (Set.subset_insert φ Γ) hd) (.hyp (Set.mem_insert φ Γ))⟩
  induction hd with
  | thm h => exact .mp (.thm (.k _ φ)) (.thm h)
  | @hyp χ h =>
    rcases Set.mem_insert_iff.mp h with rfl | hΓ
    · exact .thm (.mp (.mp (.s χ (χ.imp χ) χ) (.k χ (χ.imp χ))) (.k χ χ))
    · exact .mp (.thm (.k _ φ)) (.hyp hΓ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.s φ _ _)) ih₁) ih₂

private lemma uLocalDerives_empty_iff {A : Set (UnimodalFormula ℕ)} {φ : UnimodalFormula ℕ} :
    ULocalDerives A ∅ φ ↔ UnimodalDerives A φ := by
  refine ⟨fun h ↦ ?_, .thm⟩
  induction h with
  | thm d => exact d
  | hyp h => exact False.elim h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma uLocalDerives_exists_finset {A Γ : Set (UnimodalFormula ℕ)} {φ : UnimodalFormula ℕ}
    (hd : ULocalDerives A Γ φ) :
    ∃ Δ : Finset (UnimodalFormula ℕ),
      (Δ : Set (UnimodalFormula ℕ)) ⊆ Γ ∧ ULocalDerives A (Δ : Set (UnimodalFormula ℕ)) φ := by
  induction hd with
  | thm h => exact ⟨∅, by simp, .thm h⟩
  | @hyp ψ h => exact ⟨{ψ}, by simpa using h, .hyp (by simp)⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, d₁⟩ := ih₁; obtain ⟨Δ₂, h₂, d₂⟩ := ih₂
    refine ⟨Δ₁ ∪ Δ₂, fun χ hχ ↦ ?_,
      .mp (uLocalDerives_mono Set.Subset.rfl (Finset.coe_subset.mpr Finset.subset_union_left) d₁)
        (uLocalDerives_mono Set.Subset.rfl (Finset.coe_subset.mpr Finset.subset_union_right) d₂)⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hχ) with h1 | h2
    · exact h₁ h1
    · exact h₂ h2

private lemma uLocalDerives_box_of_box_mem {A Γ Δ : Set (UnimodalFormula ℕ)}
    {φ : UnimodalFormula ℕ} (hΓ : ∀ ψ, ψ ∈ Δ → UnimodalFormula.box ψ ∈ Γ)
    (hd : ULocalDerives A Δ φ) : ULocalDerives A Γ φ.box := by
  induction hd with
  | thm h => exact .thm (.necBox h)
  | hyp h => exact .hyp (hΓ _ h)
  | @mp α β _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.boxK α β)) ih₁) ih₂

private def UConsistent (A Γ : Set (UnimodalFormula ℕ)) : Prop := ¬ ULocalDerives A Γ .bot

private structure UMaxConsistent (A : Set (UnimodalFormula ℕ)) : Type where
  carrier : Set (UnimodalFormula ℕ)
  consistent : UConsistent A carrier
  maximal : ∀ Γ : Set (UnimodalFormula ℕ), carrier ⊆ Γ → UConsistent A Γ → Γ = carrier

private lemma uExists_mem_chain_of_finset {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : Finset β)
    (hΔ : (Δ : Set β) ⊆ ⋃₀ c) : ∃ U ∈ c, (Δ : Set β) ⊆ U := by
  classical
  induction Δ using Finset.induction_on with
  | empty => obtain ⟨U, hU⟩ := hne; exact ⟨U, hU, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨U₁, hU₁, haU₁⟩ := Set.mem_sUnion.mp
      (hΔ (Finset.mem_coe.mpr (Finset.mem_insert_self a s)))
    obtain ⟨U₂, hU₂, hsU₂⟩ := ih fun x hx ↦ hΔ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, h1, h2⟩
    refine ⟨W, hW, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
    · exact h1 haU₁
    · exact h2 (hsU₂ hxs)

private lemma exists_uMaxConsistent_superset {A Γ : Set (UnimodalFormula ℕ)}
    (h : UConsistent A Γ) : ∃ x : UMaxConsistent A, Γ ⊆ x.carrier := by
  let S : Set (Set (UnimodalFormula ℕ)) := {Δ | Γ ⊆ Δ ∧ UConsistent A Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨U, hU⟩ := hne; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hbot
      obtain ⟨Δ, hΔ, d⟩ := uLocalDerives_exists_finset hbot
      obtain ⟨U, hUc, hΔU⟩ := uExists_mem_chain_of_finset hch hne Δ hΔ
      exact (hc hUc).2 (uLocalDerives_mono Set.Subset.rfl hΔU d)
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, h⟩
  exact ⟨⟨M, hmax.prop.2, fun Δ hMΔ hΔ ↦
    Set.Subset.antisymm (hmax.le_of_ge ⟨hmax.prop.1.trans hMΔ, hΔ⟩ hMΔ) hMΔ⟩, hΓM⟩

private lemma uMaxConsistent_mem_of_localDerives {A : Set (UnimodalFormula ℕ)}
    (x : UMaxConsistent A) {φ : UnimodalFormula ℕ} (hd : ULocalDerives A x.carrier φ) :
    φ ∈ x.carrier := by
  have hcons : UConsistent A (insert φ x.carrier) := fun hbot ↦
    x.consistent (.mp (uLocalDerives_insert_iff.mp hbot) hd)
  have heq := x.maximal (insert φ x.carrier) (Set.subset_insert φ x.carrier) hcons
  exact heq ▸ Set.mem_insert φ x.carrier

private lemma uMaxConsistent_neg_mem_iff {A : Set (UnimodalFormula ℕ)} (x : UMaxConsistent A)
    (φ : UnimodalFormula ℕ) : φ.neg ∈ x.carrier ↔ φ ∉ x.carrier := by
  constructor
  · intro hneg hmem
    exact x.consistent (.mp (.hyp hneg) (.hyp hmem))
  · intro hnot
    by_contra hnotNeg
    have hcons : UConsistent A (insert φ x.carrier) := fun hbot ↦
      hnotNeg (uMaxConsistent_mem_of_localDerives x (uLocalDerives_insert_iff.mp hbot))
    exact hnot ((x.maximal _ (Set.subset_insert φ x.carrier) hcons) ▸ Set.mem_insert φ x.carrier)

private lemma uMaxConsistent_imp_mem_iff {A : Set (UnimodalFormula ℕ)} (x : UMaxConsistent A)
    (φ ψ : UnimodalFormula ℕ) : (φ.imp ψ) ∈ x.carrier ↔ (φ ∈ x.carrier → ψ ∈ x.carrier) := by
  constructor
  · intro himp hφ
    exact uMaxConsistent_mem_of_localDerives x (.mp (.hyp himp) (.hyp hφ))
  · intro h
    by_cases hφ : φ ∈ x.carrier
    · exact uMaxConsistent_mem_of_localDerives x (.mp (.thm (.k ψ φ)) (.hyp (h hφ)))
    · have hneg : φ.neg ∈ x.carrier := (uMaxConsistent_neg_mem_iff x φ).mpr hφ
      have hef : UnimodalDerives A (φ.neg.imp (φ.imp ψ)) := uLocalDerives_empty_iff.mp
        (uLocalDerives_insert_iff.mp (uLocalDerives_insert_iff.mp
          (.mp (.thm (UnimodalDerives.imp_trans (.k .bot ψ.neg) (.dne ψ)))
            (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
              (.hyp (Set.mem_insert _ _))))))
      exact uMaxConsistent_mem_of_localDerives x (.mp (.thm hef) (.hyp hneg))

private def uCanonicalFrame (A : Set (UnimodalFormula ℕ)) : KripkeFrame.{0} where
  World := UMaxConsistent A
  rel x y := ∀ φ, UnimodalFormula.box φ ∈ x.carrier → φ ∈ y.carrier

private def uCanonicalVal (A : Set (UnimodalFormula ℕ)) : ℕ → Set (uCanonicalFrame A).World :=
  fun p ↦ {x : UMaxConsistent A | UnimodalFormula.var p ∈ x.carrier}

private lemma uTruthLemma {A : Set (UnimodalFormula ℕ)} (φ : UnimodalFormula ℕ)
    (x : (uCanonicalFrame A).World) :
    UnimodalFormula.satisfies (uCanonicalFrame A).rel (uCanonicalVal A) x φ ↔
      φ ∈ (x : UMaxConsistent A).carrier := by
  induction φ generalizing x with
  | var p => exact Iff.rfl
  | bot => exact ⟨False.elim, fun h ↦ x.consistent (.hyp h)⟩
  | imp φ ψ ih₁ ih₂ =>
    simp only [UnimodalFormula.satisfies_imp, ih₁ x, ih₂ x]
    exact (uMaxConsistent_imp_mem_iff x φ ψ).symm
  | box φ ih =>
    simp only [UnimodalFormula.satisfies_box]
    constructor
    · intro h
      by_contra hnot
      let S : Set (UnimodalFormula ℕ) := {ψ | UnimodalFormula.box ψ ∈ x.carrier}
      have hcons : UConsistent A (insert φ.neg S) := by
        intro hbot
        have hbox : ULocalDerives A x.carrier φ.box :=
          uLocalDerives_box_of_box_mem (fun _ h ↦ h)
            (.mp (.thm (.dne φ)) (uLocalDerives_insert_iff.mp hbot))
        exact hnot (uMaxConsistent_mem_of_localDerives x hbox)
      obtain ⟨y, hy⟩ := exists_uMaxConsistent_superset hcons
      have hxy : (uCanonicalFrame A).rel x y := fun ψ hψ ↦ hy (Set.mem_insert_of_mem _ hψ)
      have hyneg : φ.neg ∈ y.carrier := hy (Set.mem_insert _ _)
      exact (uMaxConsistent_neg_mem_iff y φ).mp hyneg ((ih y).mp (h y hxy))
    · intro h y hxy
      exact (ih y).mpr (hxy φ h)

private theorem uCanonical_validates {A : Set (UnimodalFormula ℕ)}
    (hCan : (uCanonicalFrame A).Validates A) : IsKripkeComplete.{0} (UnimodalLogic A) := by
  intro φ
  constructor
  · intro hφ F hF
    exact hF φ hφ
  · intro hSem
    rw [mem_unimodalLogic_iff]
    by_contra hnot
    have hcons : UConsistent A {φ.neg} := by
      intro hbot
      have hbot' : ULocalDerives A (insert φ.neg ∅) .bot := by
        simpa using hbot
      have hd : UnimodalDerives A φ.neg.neg := by
        rw [UnimodalFormula.neg_def]
        exact uLocalDerives_empty_iff.mp (uLocalDerives_insert_iff.mp hbot')
      exact hnot (.mp (.dne φ) hd)
    obtain ⟨x, hx⟩ := exists_uMaxConsistent_superset hcons
    have hCanLogic : (uCanonicalFrame A).Validates (UnimodalLogic A) :=
      KripkeFrame.validates_unimodalLogic_iff.mpr hCan
    have hvalid := hSem (uCanonicalFrame A) hCanLogic (uCanonicalVal A) x
    have hxneg : φ.neg ∈ x.carrier := hx (Set.mem_singleton _)
    exact (uMaxConsistent_neg_mem_iff x φ).mp hxneg ((uTruthLemma φ x).mp hvalid)

private lemma uCanonical_validates_closed_and_trans {A : Set (UnimodalFormula ℕ)}
    (hClosed : ∀ χ ∈ A, IsClosedUnimodal χ ∨ χ = uAx4 0 ∨ χ = uAxT 0) :
    (uCanonicalFrame A).Validates A := by
  intro χ hχ
  rcases hClosed χ hχ with hcl | rfl | rfl
  · intro v x
    have hxχ : χ ∈ x.carrier := uMaxConsistent_mem_of_localDerives x (.thm (.ax hχ))
    exact (satisfies_closed_iff_of_pMorphism
      (KripkeFrame.isPMorphism_id (uCanonicalFrame A)) v (uCanonicalVal A) x hcl).mpr
      ((uTruthLemma χ x).mpr hxχ)
  · rw [frameValid_uAx4_iff, KripkeFrame.isTrans_iff]
    intro x y z hxy hyz ψ hψ
    have h4 : unimodalSubst (fun _ ↦ ψ) (uAx4 0) ∈ x.carrier :=
      uMaxConsistent_mem_of_localDerives x (.thm (.subst _ (.ax hχ)))
    have hbox : UnimodalFormula.box (UnimodalFormula.box ψ) ∈ x.carrier :=
      (uMaxConsistent_imp_mem_iff x _ _).mp (by simpa [uAx4_def] using h4) hψ
    exact hyz ψ (hxy (UnimodalFormula.box ψ) hbox)
  · rw [frameValid_uAxT_iff, KripkeFrame.isRefl_iff]
    intro x ψ hψ
    have hT : unimodalSubst (fun _ ↦ ψ) (uAxT 0) ∈ x.carrier :=
      uMaxConsistent_mem_of_localDerives x (.thm (.subst _ (.ax hχ)))
    exact (uMaxConsistent_imp_mem_iff x _ _).mp (by simpa [uAxT_def] using hT) hψ

/-- $\mathbf{K4} + \neg\Diamond^n\top$ is Kripke complete for every `n : ℕ`. -/
theorem isKripkeComplete_k4_negDiaIterTop (n : ℕ) :
    IsKripkeComplete.{0} (UnimodalLogic (K4Axioms ∪ {unimodalNegDiaIterTop n})) := by
  refine uCanonical_validates (uCanonical_validates_closed_and_trans fun χ hχ ↦ ?_)
  rcases hχ with h4 | hIter
  · rw [K4Axioms_def, Set.mem_singleton_iff] at h4
    exact Or.inr (Or.inl h4)
  · rw [Set.mem_singleton_iff] at hIter
    subst hIter
    exact Or.inl (IsClosedUnimodal.diamondIter IsClosedUnimodal.top n).neg

/-- $\mathbf{K4} + \neg\Diamond^n\top$ is Horn axiomatizable for every `n : ℕ`. -/
theorem isHornAxiomatizable_k4_negDiaIterTop (n : ℕ) :
    IsHornAxiomatizable (UnimodalLogic (K4Axioms ∪ {unimodalNegDiaIterTop n})) := by
  refine ⟨isKripkeComplete_k4_negDiaIterTop n, {unimodalNegDiaIterTop n}, {uAx4 0}, ?_, ?_, ?_⟩
  · intro χ hχ
    rw [Set.mem_singleton_iff] at hχ
    subst hχ
    exact (IsClosedUnimodal.diamondIter IsClosedUnimodal.top n).neg
  · intro χ hχ
    rw [Set.mem_singleton_iff] at hχ
    subst hχ
    refine ⟨transHornSentence, isHornSentence_transHornSentence, fun F ↦ ?_⟩
    rw [frameValid_uAx4_iff, satisfiesFO_transHornSentence_iff]
  · intro F
    rw [KripkeFrame.validates_unimodalLogic_iff, K4Axioms_def]
    constructor
    · intro h
      exact ⟨fun χ hχ ↦ h χ (Or.inr hχ), fun χ hχ ↦ h χ (Or.inl hχ)⟩
    · rintro ⟨hC, hH⟩ χ (h4 | hIter)
      · exact hH χ h4
      · exact hC χ hIter

/-- $\mathbf{K}$ is Horn axiomatizable. -/
theorem isHornAxiomatizable_k : IsHornAxiomatizable (UnimodalLogic KAxioms) := by
  refine ⟨uCanonical_validates fun _ h ↦ False.elim h, ∅, ∅,
    fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun F ↦ ?_⟩
  rw [KripkeFrame.validates_unimodalLogic_iff, KAxioms_def]
  exact ⟨fun _ ↦ ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩, fun _ _ h ↦ False.elim h⟩

/-- $\mathbf{K4}$ is Horn axiomatizable. -/
theorem isHornAxiomatizable_k4 : IsHornAxiomatizable (UnimodalLogic K4Axioms) := by
  refine ⟨uCanonical_validates (uCanonical_validates_closed_and_trans fun χ hχ ↦ ?_),
    ∅, {uAx4 0}, fun _ h ↦ False.elim h, fun χ hχ ↦ ?_, fun F ↦ ?_⟩
  · rw [K4Axioms_def, Set.mem_singleton_iff] at hχ
    exact Or.inr (Or.inl hχ)
  · rw [Set.mem_singleton_iff] at hχ
    subst hχ
    refine ⟨transHornSentence, isHornSentence_transHornSentence, fun F ↦ ?_⟩
    rw [frameValid_uAx4_iff, satisfiesFO_transHornSentence_iff]
  · rw [KripkeFrame.validates_unimodalLogic_iff, K4Axioms_def]
    exact ⟨fun h ↦ ⟨fun _ h' ↦ False.elim h', fun χ hχ ↦ h χ hχ⟩, fun ⟨_, hH⟩ χ hχ ↦ hH χ hχ⟩

/-- $\mathbf{S4}$ is Horn axiomatizable. -/
theorem isHornAxiomatizable_s4 : IsHornAxiomatizable (UnimodalLogic S4Axioms) := by
  refine ⟨uCanonical_validates (uCanonical_validates_closed_and_trans fun χ hχ ↦ ?_),
    ∅, {uAxT 0, uAx4 0}, fun _ h ↦ False.elim h, fun χ hχ ↦ ?_, fun F ↦ ?_⟩
  · simp only [S4Axioms_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
    exact hχ.elim (fun h ↦ Or.inr (Or.inr h)) (fun h ↦ Or.inr (Or.inl h))
  · rcases hχ with rfl | rfl
    · refine ⟨reflHornSentence, isHornSentence_reflHornSentence, fun F ↦ ?_⟩
      rw [frameValid_uAxT_iff, satisfiesFO_reflHornSentence_iff]
    · refine ⟨transHornSentence, isHornSentence_transHornSentence, fun F ↦ ?_⟩
      rw [frameValid_uAx4_iff, satisfiesFO_transHornSentence_iff]
  · rw [KripkeFrame.validates_unimodalLogic_iff, S4Axioms_def]
    exact ⟨fun h ↦ ⟨fun _ h' ↦ False.elim h', fun χ hχ ↦ h χ hχ⟩, fun ⟨_, hH⟩ χ hχ ↦ hH χ hχ⟩

end UnimodalCompletenessAndHorn

end Papers.arxiv_2512_09381
