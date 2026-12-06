module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00165.Algorithm

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases

/-!
# Ecological Interaction Networks and Fast Bitmask Refutation Certificates

This module formalizes the colored complete-graph encoding of Lotka–Volterra interaction networks
from Figures 1 and 2 (`fig:Pierregraph`, `fig:n4impossible`) of arXiv:2509.00165, together with:
1. All named `n = 3`, `n = 4`, and `n = 5` networks in Sections 2–5 (`fig1Network5`,
   `fig2Boxed1`–`fig2Boxed3`, `fig2Unboxed1`–`fig2Unboxed2`, `fig2Asym0`–`fig2Asym5`, and the
   four impossible `n = 3` ecologies).
2. Bitmask encoding of Plücker bases (`basisMask`, `listMask`, `listInvCount`, `listMaskSign`) and
   exact bridges to `PluckerBasis n` and `tupleBasisSign`.
3. A fast `Nat`-bitmask refutation tree verifier (`MaskTree`, `verifyMaskTree`) proved sound
   against `IsValidSignCompletion` and `IsImpossibleEcology`.
-/

public section

namespace Papers.arxiv_2509_00165

/-! ### 1. Colored Complete Graph Encoding of Ecological Networks (Figures 1 and 2) -/

section Networks

/-- Ecological interaction along an ordered pair `(i, j)` with `i < j`. -/
inductive PairInteraction where
  /-- Competition (red edge): `b_{ij} > 0, b_{ji} > 0`. -/ | competition
  /-- Mutualism (blue edge): `b_{ij} < 0, b_{ji} < 0`. -/ | mutualism
  /-- Forward predation (`i → j`): `b_{ij} < 0, b_{ji} > 0`. -/ | predationFwd
  /-- Backward predation (`j → i`): `b_{ij} > 0, b_{ji} < 0`. -/ | predationBwd
  deriving DecidableEq

/-- Left-to-right sign `sgn(b_{ij})` (`i < j`) of a `PairInteraction`. -/
@[expose] def PairInteraction.leftSign : PairInteraction → ℤˣ
  | .competition => 1 | .mutualism => -1 | .predationFwd => -1 | .predationBwd => 1

/-- Right-to-left sign `sgn(b_{ji})` (`i < j`) of a `PairInteraction`. -/
@[expose] def PairInteraction.rightSign : PairInteraction → ℤˣ
  | .competition => 1 | .mutualism => -1 | .predationFwd => 1 | .predationBwd => -1

/-- Colored complete graph on `n` species encoding vertex growth-rate signs `a_i` and pairwise
interaction types (with positive self-regulation `b_{ii} > 0`). -/
@[ext]
structure EcologicalNetwork (n : ℕ) where
  /-- Intrinsic growth-rate signs `a_i` (`+1` filled, `-1` white). -/
  a : Fin n → ℤˣ
  /-- Pairwise interaction type on `(i, j)` for `i ≠ j` (only used on `i < j`). -/
  inter : Fin n → Fin n → PairInteraction

/-- Convert an `EcologicalNetwork n` to its canonical `EcologySignPattern n` (with `b_{ii} > 0`). -/
@[expose] def EcologicalNetwork.toSignPattern {n : ℕ} (G : EcologicalNetwork n) :
    EcologySignPattern n where
  a := G.a
  B i j :=
    if i = j then 1
    else if i < j then (G.inter i j).leftSign
    else (G.inter j i).rightSign

@[simp]
theorem EcologicalNetwork.toSignPattern_diag {n : ℕ} (G : EcologicalNetwork n) (i : Fin n) :
    G.toSignPattern.B i i = 1 := by simp [EcologicalNetwork.toSignPattern]

/-- Construct an `EcologicalNetwork 3` from `(a₁, a₂, a₃)` and upper-triangular pairs
`(e₁₂, e₁₃, e₂₃)`. -/
@[expose] def mkNetwork3 (a0 a1 a2 : ℤˣ) (e01 e02 e12 : PairInteraction) :
    EcologicalNetwork 3 where
  a | 0 => a0 | 1 => a1 | 2 => a2
  inter
    | 0, 1 => e01 | 0, 2 => e02 | 1, 2 => e12
    | _, _ => .mutualism

/-- Construct an `EcologicalNetwork 4` from `(a_A, a_B, a_C, a_D)` and upper-triangular pairs
`(AB, AC, AD, BC, BD, CD)`. -/
@[expose] def mkNetwork4 (a0 a1 a2 a3 : ℤˣ)
    (e01 e02 e03 e12 e13 e23 : PairInteraction) : EcologicalNetwork 4 where
  a | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
  inter
    | 0, 1 => e01 | 0, 2 => e02 | 0, 3 => e03
    | 1, 2 => e12 | 1, 3 => e13 | 2, 3 => e23
    | _, _ => .mutualism

/-- Construct an `EcologicalNetwork 5` from `(a_1,…,a_5)` and upper-triangular pairs. -/
@[expose] def mkNetwork5 (a0 a1 a2 a3 a4 : ℤˣ)
    (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : PairInteraction) : EcologicalNetwork 5 where
  a | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  inter
    | 0, 1 => e01 | 0, 2 => e02 | 0, 3 => e03 | 0, 4 => e04
    | 1, 2 => e12 | 1, 3 => e13 | 1, 4 => e14
    | 2, 3 => e23 | 2, 4 => e24 | 3, 4 => e34
    | _, _ => .mutualism

/-- Five-species ecological network with `a = (+, +, +, -, -)`, mutualisms `{1,2}` and `{3,4}`,
competitions `{0,3}` and `{0,4}`, and predations `1 → 0`, `2 → 0`, `1 → 3`, `1 → 4`, `2 → 3`,
`2 → 4`. -/
@[expose] def fig1Network5 : EcologicalNetwork 5 :=
  mkNetwork5 1 1 1 (-1) (-1)
    .predationBwd .predationBwd .competition .competition
    .mutualism .predationFwd .predationFwd .predationFwd .predationFwd .mutualism

/-- Four-species all-mutualistic network of dying species (`a_i < 0`, all off-diagonal
`b_{ij} < 0`). -/
@[expose] def fig2Boxed1 : EcologicalNetwork 4 :=
  mkNetwork4 (-1) (-1) (-1) (-1)
    .mutualism .mutualism .mutualism .mutualism .mutualism .mutualism

/-- Four-species symmetric network: species `A` growing and competing with three dying mutualistic
species `B, C, D`. -/
@[expose] def fig2Boxed2 : EcologicalNetwork 4 :=
  mkNetwork4 1 (-1) (-1) (-1)
    .competition .competition .competition .mutualism .mutualism .mutualism

/-- Four-species symmetric network: two growing mutualists `{A, B}` competing with two dying
mutualists `{C, D}`. -/
@[expose] def fig2Boxed3 : EcologicalNetwork 4 :=
  mkNetwork4 1 1 (-1) (-1)
    .mutualism .competition .competition .competition .competition .mutualism

/-- Four-species symmetric network: `A` growing, `B, C, D` dying; mutualisms `{A,B}`, `{C,D}`;
competitions `{A,C}`, `{A,D}`, `{B,C}`, `{B,D}`. -/
@[expose] def fig2Unboxed1 : EcologicalNetwork 4 :=
  mkNetwork4 1 (-1) (-1) (-1)
    .mutualism .competition .competition .competition .competition .mutualism

/-- Four-species symmetric network: all 4 species dying; mutualisms `{A,B}`, `{C,D}`;
competitions `{A,C}`, `{A,D}`, `{B,C}`, `{B,D}`. -/
@[expose] def fig2Unboxed2 : EcologicalNetwork 4 :=
  mkNetwork4 (-1) (-1) (-1) (-1)
    .mutualism .competition .competition .competition .competition .mutualism

/-- First asymmetric four-species interaction network (`a = (+, +, -, -)`). -/
@[expose] def fig2Asym0 : EcologicalNetwork 4 :=
  mkNetwork4 1 1 (-1) (-1)
    .predationBwd .competition .competition .predationFwd .predationFwd .mutualism
/-- Second asymmetric four-species interaction network (`a = (+, +, -, -)`). -/
@[expose] def fig2Asym1 : EcologicalNetwork 4 :=
  mkNetwork4 1 1 (-1) (-1)
    .mutualism .predationFwd .predationFwd .predationFwd .predationFwd .mutualism
/-- Third asymmetric four-species interaction network (`a = (+, -, -, -)`). -/
@[expose] def fig2Asym2 : EcologicalNetwork 4 :=
  mkNetwork4 1 (-1) (-1) (-1)
    .competition .predationBwd .competition .competition .mutualism .competition
/-- Fourth asymmetric four-species interaction network (`a = (+, -, -, -)`). -/
@[expose] def fig2Asym3 : EcologicalNetwork 4 :=
  mkNetwork4 1 (-1) (-1) (-1)
    .competition .competition .competition .predationBwd .predationFwd .predationBwd
/-- Fifth asymmetric four-species interaction network (`a = (+, -, -, -)`). -/
@[expose] def fig2Asym4 : EcologicalNetwork 4 :=
  mkNetwork4 1 (-1) (-1) (-1)
    .predationFwd .predationFwd .predationFwd .predationBwd .predationFwd .predationBwd
/-- Sixth asymmetric four-species interaction network (`a = (-, -, -, -)`). -/
@[expose] def fig2Asym5 : EcologicalNetwork 4 :=
  mkNetwork4 (-1) (-1) (-1) (-1)
    .predationFwd .predationBwd .competition .competition .predationFwd .predationBwd

/-- Three-species obligate mutualism as a colored complete graph. -/
@[expose] def obligateMutualism3Graph : EcologicalNetwork 3 :=
  mkNetwork3 (-1) (-1) (-1) .mutualism .mutualism .mutualism

/-- Competition with two obligate mutualists (`n = 3`):
`σ = (+, -, -, +, +, +, +, +, -, +, -, +)`. -/
@[expose] def compTwoObligateMutualists3 : EcologySignPattern 3 :=
  (mkNetwork3 1 (-1) (-1) .competition .competition .mutualism).toSignPattern

/-- Facultative predation on two obligate mutualists (`n = 3`):
`σ = (+, -, -, +, -, -, +, +, -, +, -, +)`. -/
@[expose] def facultativePredation3 : EcologySignPattern 3 :=
  (mkNetwork3 1 (-1) (-1) .predationFwd .predationFwd .mutualism).toSignPattern

/-- Obligate cyclic predation (`n = 3`):
`σ = (-, -, -, +, -, +, +, +, -, -, +, +)`. -/
@[expose] def obligateCyclicPredation3 : EcologySignPattern 3 :=
  (mkNetwork3 (-1) (-1) (-1) .predationFwd .predationBwd .predationFwd).toSignPattern

theorem obligateMutualism3Graph_toSignPattern :
    obligateMutualism3Graph.toSignPattern = obligateMutualism3 := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

end Networks

/-! ### 2. Bitmask Primitives and Bridge to `PluckerBasis n` -/

section Bitmasks

/-- Bitmask encoding of a `PluckerBasis n` as `∑ x ∈ S, 2 ^ x.val` via `Nat.lor`. -/
@[expose] def basisMask {n : ℕ} (S : PluckerBasis n) : ℕ :=
  ((List.finRange (n + n)).filter (· ∈ S.1)).foldr (fun x acc ↦ acc ||| (1 <<< x.val)) 0

/-- Bitmask encoding of a `List ℕ` of column indices. -/
@[expose] def listMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => listMask xs ||| (1 <<< x)

/-- Inversion count of a `List ℕ`, matching `(Finset.univ.inversions f).card`. -/
@[expose] def listInvCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.countP (· < x) + listInvCount xs

/-- Computable extraction of `(mask, alternatingSign)` from a `List ℕ`. -/
@[expose] def listMaskSign (l : List ℕ) : Option (ℕ × ℤˣ) :=
  if l.Nodup then some (listMask l, (-1 : ℤˣ) ^ listInvCount l) else none

private lemma testBit_one_shiftLeft (x k : ℕ) : (1 <<< x).testBit k = decide (x = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

private lemma testBit_listMask (l : List ℕ) (k : ℕ) :
    (listMask l).testBit k = decide (k ∈ l) := by
  induction l with
  | nil => simp [listMask]
  | cons x xs ih =>
    simp only [listMask, Nat.testBit_lor, ih, testBit_one_shiftLeft, List.mem_cons]
    by_cases hkx : k = x
    · subst hkx; simp
    · have hxk : x ≠ k := Ne.symm hkx
      by_cases hxs : k ∈ xs <;> simp [hkx, hxk, hxs]

private lemma testBit_foldr_fin {m : ℕ} (l : List (Fin m)) (k : ℕ) :
    (l.foldr (fun x acc ↦ acc ||| (1 <<< x.val)) 0).testBit k =
      decide (∃ x ∈ l, x.val = k) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.testBit_lor, ih, testBit_one_shiftLeft, List.mem_cons]
    by_cases hxk : x.val = k <;> by_cases hex : ∃ y ∈ xs, y.val = k <;> simp [hxk, hex]

theorem testBit_basisMask {n : ℕ} (S : PluckerBasis n) (x : Fin (n + n)) :
    (basisMask S).testBit x.val = decide (x ∈ S.1) := by
  rw [basisMask, testBit_foldr_fin]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨y, hy, hval⟩
    rw [List.mem_filter, decide_eq_true_iff] at hy
    exact Fin.ext hval ▸ hy.2
  · intro hx
    exact ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩, rfl⟩

theorem basisMask_injective {n : ℕ} : Function.Injective (basisMask (n := n)) := by
  intro S₁ S₂ h
  refine Subtype.ext (Finset.ext fun x ↦ ?_)
  have hb := congrArg (fun m ↦ m.testBit x.val) h
  rw [testBit_basisMask, testBit_basisMask, decide_eq_decide] at hb
  exact hb

theorem listMask_ofFn_eq_basisMask {n : ℕ} {f : Fin n → Fin (n + n)}
    (hf : Function.Injective f) :
    listMask (List.ofFn fun r ↦ (f r).val) =
      basisMask ⟨Finset.univ.image f, by
        rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_listMask]
  by_cases hk : k < n + n
  · rw [show (basisMask ⟨Finset.univ.image f,
      by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩).testBit k =
      decide ((⟨k, hk⟩ : Fin (n + n)) ∈ Finset.univ.image f) from testBit_basisMask _ ⟨k, hk⟩]
    apply decide_eq_decide.mpr
    simp only [List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Fin.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Fin.val hr⟩⟩
  · have hfalse1 : decide (k ∈ List.ofFn fun r ↦ (f r).val) = false := by
      rw [decide_eq_false_iff_not, List.mem_ofFn]
      rintro ⟨r, hr⟩
      exact hk (hr ▸ (f r).isLt)
    have hfalse2 : (basisMask ⟨Finset.univ.image f,
        by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩).testBit k = false := by
      rw [basisMask, testBit_foldr_fin, decide_eq_false_iff_not]
      rintro ⟨x, _, hxk⟩
      exact hk (hxk ▸ x.isLt)
    rw [hfalse1, hfalse2]

private lemma list_finRange_countP {m : ℕ} (p : Fin m → Bool) :
    (List.finRange m).countP p = (Finset.univ.filter fun x ↦ p x = true).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  congr 1; ext x; simp

private lemma listInvCount_ofFn :
    ∀ {m k : ℕ} (f : Fin m → Fin k),
      listInvCount (List.ofFn fun r ↦ (f r).val) = (Finset.univ.inversions f).card
  | 0, _, f => by
    simp only [List.ofFn_zero, listInvCount]
    symm
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ Fin.elim0 x.1)
  | m + 1, k, f => by
    have hrec := listInvCount_ofFn (f ∘ Fin.succ)
    have hcard := Finset.card_univ_inversions_eq_comp_succAbove f 0
    have hzero_left : (Finset.univ.filter fun i : Fin (m + 1) ↦ i < 0 ∧ f 0 < f i) = ∅ := by
      ext i; simp
    have hcount :
        (List.ofFn fun r : Fin m ↦ (f r.succ).val).countP (· < (f 0).val) =
          (Finset.univ.filter fun j : Fin (m + 1) ↦ 0 < j ∧ f j < f 0).card := by
      rw [List.ofFn_eq_map, List.countP_map, list_finRange_countP]
      refine Finset.card_bij (fun r _ ↦ r.succ)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            decide_eq_true_eq] at hr ⊢
          exact ⟨Fin.succ_pos r, hr⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun j hj ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj.1.ne'
      refine ⟨r, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        decide_eq_true_eq]
      exact hj.2
    rw [List.ofFn_succ, listInvCount]
    change (List.ofFn fun r : Fin m ↦ (f r.succ).val).countP (· < (f 0).val) +
        listInvCount (List.ofFn fun r ↦ ((f ∘ Fin.succ) r).val) = _
    rw [hrec, hcount, hcard, hzero_left, Finset.card_empty, add_zero, Fin.succAbove_zero,
      add_comm]

theorem listMaskSign_ofFn_eq {n : ℕ} (f : Fin n → Fin (n + n)) :
    listMaskSign (List.ofFn fun r ↦ (f r).val) =
      match tupleBasisSign f with
      | some (S, s) => some (basisMask S, s)
      | none => none := by
  have hnodup : (List.ofFn fun r ↦ (f r).val).Nodup ↔ Function.Injective f := by
    rw [List.nodup_ofFn]
    exact ⟨fun h a b hab ↦ h (congrArg Fin.val hab), fun h a b hab ↦ h (Fin.ext hab)⟩
  simp only [listMaskSign, tupleBasisSign_def]
  by_cases hf : Function.Injective f
  · have hcard : ((List.finRange n).map f).toFinset.card = n := by
      rw [show ((List.finRange n).map f).toFinset = Finset.univ.image f by ext x; simp,
        Finset.card_image_of_injective _ hf, Finset.card_fin]
    simp only [hnodup.mpr hf, ↓reduceIte, hcard, ↓reduceDIte]
    have hS : (⟨((List.finRange n).map f).toFinset, hcard⟩ : PluckerBasis n) =
        ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩ := by
      ext x; simp
    rw [listMask_ofFn_eq_basisMask hf, listInvCount_ofFn, hS]
  · have hcard : ((List.finRange n).map f).toFinset.card ≠ n := fun hc ↦ hf fun a b hab ↦
      Finset.injOn_of_card_image_eq
        (by rw [show Finset.univ.image f = ((List.finRange n).map f).toFinset by ext x; simp,
          hc, Finset.card_fin]) (Finset.mem_univ a) (Finset.mem_univ b) hab
    simp [hnodup.not.mpr hf, hcard]

end Bitmasks

/-! ### 3. Fast `Nat`-Bitmask Refutation Tree Verifier -/

section MaskTreeVerifier

/-- Bitmask representation of a `PartialSignMap n`: `(posMask, negMask)`. -/
abbrev MaskEnv := ℕ × ℕ

/-- Disjointness invariant ensuring `posMask` and `negMask` never set the same bit. -/
@[expose] def MaskEnv.Disjoint (e : MaskEnv) : Prop := e.1 &&& e.2 = 0

/-- Lookup a basis mask `m` in `e : MaskEnv`. -/
@[expose] def lookupMask (e : MaskEnv) (m : ℕ) : Option ℤˣ :=
  if e.1.testBit m then some 1 else if e.2.testBit m then some (-1) else none

/-- Clear bit `m` of `x` using only kernel-primitive `testBit`, `xor`, and `shiftLeft`. -/
@[expose] def clearBit (x m : ℕ) : ℕ :=
  if x.testBit m then x ^^^ (1 <<< m) else x

private lemma testBit_clearBit (x m k : ℕ) :
    (clearBit x m).testBit k = (x.testBit k && !decide (m = k)) := by
  unfold clearBit
  split_ifs with h
  · rw [Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hmk : m = k
    · subst hmk; simp [h]
    · simp [hmk]
  · by_cases hmk : m = k
    · subst hmk; simp [h]
    · simp [hmk]

/-- Overwrite basis mask `m` with sign `s ∈ {1, -1}` in `e : MaskEnv`. -/
@[expose] def updateMask (e : MaskEnv) (m : ℕ) (s : ℤˣ) : MaskEnv :=
  if s = 1 then (e.1 ||| (1 <<< m), clearBit e.2 m)
  else (clearBit e.1 m, e.2 ||| (1 <<< m))

private lemma maskEnv_disjoint_empty : MaskEnv.Disjoint (0, 0) := rfl

theorem maskEnv_disjoint_updateMask {e : MaskEnv} (he : e.Disjoint) (m : ℕ) (s : ℤˣ) :
    (updateMask e m s).Disjoint := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk0 : (e.1 &&& e.2).testBit k = false := by rw [he]; simp
  rw [Nat.testBit_land] at hk0
  simp only [Bool.and_eq_false_iff] at hk0
  unfold updateMask
  split_ifs
  · simp only [Nat.testBit_land, Nat.testBit_lor, testBit_clearBit, testBit_one_shiftLeft]
    by_cases hmk : m = k
    · simp [hmk]
    · rcases hk0 with h | h <;> simp [hmk, h]
  · simp only [Nat.testBit_land, Nat.testBit_lor, testBit_clearBit, testBit_one_shiftLeft]
    by_cases hmk : m = k
    · simp [hmk]
    · rcases hk0 with h | h <;> simp [hmk, h]

theorem lookupMask_updateMask {e : MaskEnv} (_he : e.Disjoint) (m k : ℕ) (s : ℤˣ) :
    lookupMask (updateMask e m s) k = if k = m then some s else lookupMask e k := by
  unfold updateMask lookupMask
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [↓reduceIte, Nat.testBit_lor, testBit_clearBit, testBit_one_shiftLeft]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hmk : m ≠ k := Ne.symm hkm; simp [hkm, hmk]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, Nat.testBit_lor, testBit_clearBit, testBit_one_shiftLeft]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hmk : m ≠ k := Ne.symm hkm; simp [hkm, hmk]

/-- Canonical total bitmask lookup `ℕ → ℤˣ` extending `χ : PluckerBasis n → ℤˣ`. -/
noncomputable def evalMask {n : ℕ} (χ : PluckerBasis n → ℤˣ) (m : ℕ) : ℤˣ :=
  if h : ∃ S : PluckerBasis n, basisMask S = m then by classical exact χ h.choose else 1

theorem evalMask_basisMask {n : ℕ} (χ : PluckerBasis n → ℤˣ) (S : PluckerBasis n) :
    evalMask χ (basisMask S) = χ S := by
  have hex : ∃ T : PluckerBasis n, basisMask T = basisMask S := ⟨S, rfl⟩
  simp only [evalMask, hex, ↓reduceDIte]
  congr 1
  exact basisMask_injective hex.choose_spec

/-- Fast `Nat`-mask propagation step. -/
inductive MaskStep where
  /-- Infer `χ(targetMask) = s` from the 3-term GP relation on `(a, b, c, d, g)`. -/
  | gpInfer (a b c d : ℕ) (g : List ℕ) (targetMask : ℕ) (s : ℤˣ)
  /-- Infer `χ(feasMask j i) = s`. -/
  | feasUnit (i j : ℕ) (s : ℤˣ)
  /-- Infer `χ(mixedMask I) = s`. -/
  | stabUnit (i : ℕ) (I : List ℕ) (s : ℤˣ)

/-- Fast `Nat`-mask conflict certificate. -/
inductive MaskConflict where
  /-- All three terms of the 3-term GP relation on `(a, b, c, d, g)` agree in sign. -/
  | gpConflict (a b c d : ℕ) (g : List ℕ)
  /-- All `n` summands of feasibility constraint `i` fail. -/
  | feasConflict (i : ℕ)
  /-- All summands of stability constraint `i` fail. -/
  | stabConflict (i : ℕ)

/-- Compact branching refutation tree operating purely on `Nat` bitmasks. -/
inductive MaskTree where
  /-- Propagate `steps` and close with `conflict`. -/
  | leaf (steps : List MaskStep) (conflict : MaskConflict)
  /-- Propagate `steps`, then split on `χ(bMask) = +1` vs. `-1`. -/
  | branch (steps : List MaskStep) (bMask : ℕ) (posBranch negBranch : MaskTree)

/-- Target basis bitmask of a `MaskStep`. -/
@[expose] def MaskStep.targetMask (n : ℕ) : MaskStep → ℕ
  | .gpInfer _ _ _ _ _ m _ => m
  | .feasUnit i j _ => listMask (j :: ((List.range n).filter (· ≠ i)).map (· + n))
  | .stabUnit _ I _ => listMask (I ++ ((List.range n).filter (· ∉ I)).map (· + n))

/-- Inferred sign of a `MaskStep`. -/
@[expose] def MaskStep.sign : MaskStep → ℤˣ
  | .gpInfer _ _ _ _ _ _ s => s
  | .feasUnit _ _ s => s
  | .stabUnit _ _ s => s

/-- Contradiction certificate refuted if `targetMask` takes `-sign`. -/
@[expose] def MaskStep.cert : MaskStep → MaskConflict
  | .gpInfer a b c d g _ _ => .gpConflict a b c d g
  | .feasUnit i _ _ => .feasConflict i
  | .stabUnit i _ _ => .stabConflict i

/-- Initial `MaskEnv` induced by `σ : EcologySignPattern n`. -/
@[expose] def initMaskEnv (n : ℕ) (σ : EcologySignPattern n) : MaskEnv :=
  let e0 := updateMask (0, 0) (listMask (List.range n)) (∏ i : Fin n, σ.a i)
  (List.finRange n).foldl (fun acc i ↦
    (List.finRange n).foldl (fun acc' k ↦
      let m := listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val])
      let s := (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r
      updateMask acc' m s) acc) e0

/-- Compute the three signed basis-mask pairs of a 3-term GP relation on `(a, b, c, d, g)`. -/
@[expose] def gp3MaskTerms (a b c d : ℕ) (g : List ℕ) :
    Option ((ℕ × ℕ × ℤˣ) × (ℕ × ℕ × ℤˣ) × (ℕ × ℕ × ℤˣ)) :=
  match listMaskSign (a :: d :: g), listMaskSign (b :: c :: g),
        listMaskSign (c :: d :: g), listMaskSign (a :: b :: g),
        listMaskSign (a :: c :: g), listMaskSign (b :: d :: g) with
  | some (b₁, s₁), some (b₂, s₂), some (b₃, s₃), some (b₄, s₄), some (b₅, s₅), some (b₆, s₆) =>
    some ((b₁, b₂, s₁ * s₂), (b₃, b₄, s₃ * s₄), (b₅, b₆, -(s₅ * s₆)))
  | _, _, _, _, _, _ => none

theorem gp3MaskTerms_def (a b c d : ℕ) (g : List ℕ) :
    gp3MaskTerms a b c d g =
      match listMaskSign (a :: d :: g), listMaskSign (b :: c :: g),
            listMaskSign (c :: d :: g), listMaskSign (a :: b :: g),
            listMaskSign (a :: c :: g), listMaskSign (b :: d :: g) with
      | some (b₁, s₁), some (b₂, s₂), some (b₃, s₃), some (b₄, s₄), some (b₅, s₅), some (b₆, s₆) =>
        some ((b₁, b₂, s₁ * s₂), (b₃, b₄, s₃ * s₄), (b₅, b₆, -(s₅ * s₆)))
      | _, _, _, _, _, _ => none := rfl

/-- Check whether all three terms of a GP triple evaluate to the same sign in `e : MaskEnv`. -/
@[expose] def gp3MaskConflicts (e : MaskEnv) (t₁ t₂ t₃ : ℕ × ℕ × ℤˣ) : Bool :=
  match lookupMask e t₁.1, lookupMask e t₁.2.1, lookupMask e t₂.1,
        lookupMask e t₂.2.1, lookupMask e t₃.1, lookupMask e t₃.2.1 with
  | some u₁, some v₁, some u₂, some v₂, some u₃, some v₃ =>
    decide (t₁.2.2 * u₁ * v₁ = t₂.2.2 * u₂ * v₂ ∧ t₁.2.2 * u₁ * v₁ = t₃.2.2 * u₃ * v₃)
  | _, _, _, _, _, _ => false

/-- Check whether `e` assigns `m` to a sign `v` with `c * v ≠ 1`. -/
@[expose] def refutesMaskAt (e : MaskEnv) (m : ℕ) (c : ℤˣ) : Bool :=
  match lookupMask e m with | some v => decide (c * v ≠ 1) | none => false

/-- Verify a `MaskConflict` against `e : MaskEnv` in dimension `n`. -/
@[expose] def verifyMaskConflict (n : ℕ) (σ : EcologySignPattern n) (e : MaskEnv) :
    MaskConflict → Bool
  | .gpConflict a b c d g =>
    if a < n + n ∧ b < n + n ∧ c < n + n ∧ d < n + n ∧ g.length = n - 2 ∧
        (∀ x ∈ g, x < n + n) then
      match gp3MaskTerms a b c d g with
      | some (t₁, t₂, t₃) => gp3MaskConflicts e t₁ t₂ t₃
      | none => false
    else false
  | .feasConflict i =>
    if _hi : i < n then
      (List.range n).all fun j ↦
        refutesMaskAt e (listMask (j :: ((List.range n).filter (· ≠ i)).map (· + n)))
          ((-1 : ℤˣ) ^ i)
    else false
  | .stabConflict i =>
    if _hi : i < n then
      (List.sublistsLen i (List.range n)).all fun l ↦
        let m := listMask (l ++ ((List.range n).filter (· ∉ l)).map (· + n))
        let prodI : ℤˣ := (List.finRange n).foldl
          (fun acc r ↦ if r.val ∈ l then acc * σ.a r else acc) 1
        let shuf : ℤˣ := (-1 : ℤˣ) ^ (l.sum + l.length.choose 2)
        refutesMaskAt e m (shuf * prodI)
    else false

/-- Verify a list of `MaskStep`s starting from `e : MaskEnv`. -/
@[expose] def verifyMaskSteps (n : ℕ) (σ : EcologySignPattern n) :
    MaskEnv → List MaskStep → Option MaskEnv
  | e, [] => some e
  | e, st :: rest =>
    if verifyMaskConflict n σ (updateMask e (st.targetMask n) (-st.sign)) st.cert then
      verifyMaskSteps n σ (updateMask e (st.targetMask n) st.sign) rest
    else none

/-- Recursively verify a `MaskTree` against `e : MaskEnv`. -/
@[expose] def verifyMaskTreeAux (n : ℕ) (σ : EcologySignPattern n) (e : MaskEnv) :
    MaskTree → Bool
  | .leaf steps conflict =>
    match verifyMaskSteps n σ e steps with
    | some e' => verifyMaskConflict n σ e' conflict
    | none => false
  | .branch steps bMask posBranch negBranch =>
    match verifyMaskSteps n σ e steps with
    | some e' =>
      verifyMaskTreeAux n σ (updateMask e' bMask 1) posBranch &&
        verifyMaskTreeAux n σ (updateMask e' bMask (-1)) negBranch
    | none => false

/-- Fast `Nat`-bitmask refutation tree verifier for `IsImpossibleEcology σ`. -/
@[expose] def verifyMaskTree (n : ℕ) (σ : EcologySignPattern n) (t : MaskTree) : Bool :=
  verifyMaskTreeAux n σ (initMaskEnv n σ) t

/-- Environment `e : MaskEnv` agrees with `f : ℕ → ℤˣ` on all assigned bitmasks. -/
@[expose] def ExtendsMask (e : MaskEnv) (f : ℕ → ℤˣ) : Prop :=
  ∀ m s, lookupMask e m = some s → f m = s

private lemma extendsMask_empty (f : ℕ → ℤˣ) : ExtendsMask (0, 0) f := by
  intro m s h; simp [lookupMask] at h

theorem extendsMask_updateMask {e : MaskEnv} (he : e.Disjoint) {f : ℕ → ℤˣ}
    (hf : ExtendsMask e f) {m : ℕ} {s : ℤˣ} (hm : f m = s) :
    ExtendsMask (updateMask e m s) f := by
  intro k v hk
  rw [lookupMask_updateMask he] at hk
  split_ifs at hk with hkm
  · subst hkm; simp only [Option.some.injEq] at hk; exact hm.trans hk
  · exact hf k v hk

/-- Bitmask of `leftBasis n` equals `listMask (List.range n)`. -/
theorem basisMask_leftBasis (n : ℕ) :
    basisMask (leftBasis n) = listMask (List.range n) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_listMask]
  by_cases hk : k < n + n
  · rw [show (basisMask (leftBasis n)).testBit k =
        decide ((⟨k, hk⟩ : Fin (n + n)) ∈ (leftBasis n).1)
      from testBit_basisMask _ ⟨k, hk⟩]
    apply decide_eq_decide.mpr
    simp only [leftBasis_val, Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
      Fin.castAddOrderEmb_apply, true_and, List.mem_range]
    exact ⟨fun ⟨c, hc⟩ ↦ by
        have hck : c.val = k := by simpa using congrArg Fin.val hc
        exact hck ▸ c.isLt,
      fun hkn ↦ ⟨⟨k, hkn⟩, rfl⟩⟩
  · have hf1 : (basisMask (leftBasis n)).testBit k = false := by
      rw [basisMask, testBit_foldr_fin, decide_eq_false_iff_not]
      rintro ⟨x, _, hxk⟩; exact hk (hxk ▸ x.isLt)
    have hf2 : decide (k ∈ List.range n) = false := by
      rw [decide_eq_false_iff_not, List.mem_range]; omega
    rw [hf1, hf2]

/-- Bitmask of `singleReplaceBasis i k`. -/
theorem basisMask_singleReplaceBasis {n : ℕ} (i k : Fin n) :
    basisMask (singleReplaceBasis i k) =
      listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val]) := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [testBit_listMask]
  by_cases hm : m < n + n
  · rw [show (basisMask (singleReplaceBasis i k)).testBit m =
      decide ((⟨m, hm⟩ : Fin (n + n)) ∈ (singleReplaceBasis i k).1)
      from testBit_basisMask _ ⟨m, hm⟩]
    apply decide_eq_decide.mpr
    simp only [singleReplaceBasis_val, leftBasis_val, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, Fin.castAddOrderEmb_apply,
      true_and, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq, ne_eq,
      List.mem_singleton]
    constructor
    · rintro (heq | ⟨hne, c, hc⟩)
      · right; have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega
      · left; have hcm : c.val = m := by simpa using congrArg Fin.val hc
        exact ⟨hcm ▸ c.isLt, fun hval ↦ hne (Fin.ext (by simp [hval]))⟩
    · rintro (⟨hmn, hmi⟩ | hnk)
      · right; refine ⟨fun heq ↦ hmi (congrArg Fin.val heq), ⟨m, hmn⟩, rfl⟩
      · left; exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  · have hf1 : (basisMask (singleReplaceBasis i k)).testBit m = false := by
      rw [basisMask, testBit_foldr_fin, decide_eq_false_iff_not]
      rintro ⟨x, _, hxm⟩; exact hm (hxm ▸ x.isLt)
    have hf2 : decide (m ∈ ((List.range n).filter (· ≠ i.val)) ++ [n + k.val]) = false := by
      rw [decide_eq_false_iff_not, List.mem_append, List.mem_filter, List.mem_range,
        List.mem_singleton]
      have hk := k.isLt; omega
    rw [hf1, hf2]

/-- Bitmask of `feasBasis j i`. -/
theorem basisMask_feasBasis {n : ℕ} (j i : Fin n) :
    basisMask (feasBasis j i) =
      listMask (j.val :: ((List.range n).filter (· ≠ i.val)).map (· + n)) := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [testBit_listMask]
  by_cases hm : m < n + n
  · rw [show (basisMask (feasBasis j i)).testBit m =
      decide ((⟨m, hm⟩ : Fin (n + n)) ∈ (feasBasis j i).1)
      from testBit_basisMask _ ⟨m, hm⟩]
    apply decide_eq_decide.mpr
    simp only [feasBasis_val, rightBasis_val, Finset.mem_insert, Finset.mem_erase, Finset.mem_map,
      Finset.mem_univ, RelEmbedding.coe_toEmbedding, Fin.natAddOrderEmb_apply, true_and,
      List.mem_cons, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, ne_eq]
    constructor
    · rintro (heq | ⟨hne, c, hc⟩)
      · left; simpa using congrArg Fin.val heq
      · right
        have hcm : c.val + n = m := by
          have := congrArg Fin.val hc; simp only [Fin.val_natAdd] at this; omega
        refine ⟨c.val, ⟨c.isLt, fun hval ↦ hne (Fin.ext (by simp only [Fin.val_natAdd]; omega))⟩,
          hcm⟩
    · rintro (hmj | ⟨c, ⟨hcn, hci⟩, hcm⟩)
      · left; exact Fin.ext (by simpa using hmj)
      · right
        refine ⟨fun heq ↦ hci ?_, ⟨c, hcn⟩, Fin.ext ?_⟩
        · have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega
        · simp only [Fin.val_natAdd]; omega
  · have hf1 : (basisMask (feasBasis j i)).testBit m = false := by
      rw [basisMask, testBit_foldr_fin, decide_eq_false_iff_not]
      rintro ⟨x, _, hxm⟩; exact hm (hxm ▸ x.isLt)
    have hf2 : decide (m ∈ j.val :: ((List.range n).filter (· ≠ i.val)).map (· + n)) = false := by
      rw [decide_eq_false_iff_not, List.mem_cons, List.mem_map]
      rintro (rfl | ⟨c, hc, rfl⟩)
      · exact hm (lt_of_lt_of_le j.isLt (Nat.le_add_right n n))
      · rw [List.mem_filter, List.mem_range] at hc; omega
    rw [hf1, hf2]

/-- Bitmask of `mixedBasis I`. -/
theorem basisMask_mixedBasis {n : ℕ} (I : Finset (Fin n)) :
    basisMask (mixedBasis I) =
      listMask (((List.finRange n).filter (· ∈ I)).map Fin.val ++
        (((List.range n).filter (· ∉ ((List.finRange n).filter (· ∈ I)).map Fin.val)).map
          (· + n))) := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [testBit_listMask]
  by_cases hm : m < n + n
  · rw [show (basisMask (mixedBasis I)).testBit m =
      decide ((⟨m, hm⟩ : Fin (n + n)) ∈ (mixedBasis I).1)
      from testBit_basisMask _ ⟨m, hm⟩]
    apply decide_eq_decide.mpr
    simp only [mixedBasis_val, Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.castAddOrderEmb_apply, Fin.natAddOrderEmb_apply, Finset.mem_compl, List.mem_append,
      List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_range, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    constructor
    · rintro (⟨c, hc, hcm⟩ | ⟨c, hc, hcm⟩)
      · left; exact ⟨c, hc, by simpa using congrArg Fin.val hcm⟩
      · right
        have hval : c.val + n = m := by
          have := congrArg Fin.val hcm; simp only [Fin.val_natAdd] at this; omega
        refine ⟨c.val, ⟨c.isLt, fun ⟨a, ha, hac⟩ ↦ hc (Fin.ext hac ▸ ha)⟩, hval⟩
    · rintro (⟨c, hc, hcm⟩ | ⟨c, ⟨hcn, hnot⟩, hcm⟩)
      · left; exact ⟨c, hc, Fin.ext (by simpa using hcm)⟩
      · right
        refine ⟨⟨c, hcn⟩, fun hmem ↦ hnot ⟨⟨c, hcn⟩, hmem, rfl⟩, Fin.ext ?_⟩
        simp only [Fin.val_natAdd]; omega
  · have hf1 : (basisMask (mixedBasis I)).testBit m = false := by
      rw [basisMask, testBit_foldr_fin, decide_eq_false_iff_not]
      rintro ⟨x, _, hxm⟩; exact hm (hxm ▸ x.isLt)
    have hf2 : decide (m ∈ ((List.finRange n).filter (· ∈ I)).map Fin.val ++
        (((List.range n).filter (· ∉ ((List.finRange n).filter (· ∈ I)).map Fin.val)).map
          (· + n))) = false := by
      rw [decide_eq_false_iff_not, List.mem_append, List.mem_map, List.mem_map]
      rintro (⟨c, _, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact hm (lt_of_lt_of_le c.isLt (Nat.le_add_right n n))
      · rw [List.mem_filter, List.mem_range] at hc; omega
    rw [hf1, hf2]

theorem initMaskEnv_spec_partial {n : ℕ} (σ : EcologySignPattern n)
    {χ : PluckerBasis n → ℤˣ} (hχ : ∀ S s, partialSignAssignment σ S = some s → χ S = s) :
    (initMaskEnv n σ).Disjoint ∧ ExtendsMask (initMaskEnv n σ) (evalMask χ) := by
  have hleft : evalMask χ (listMask (List.range n)) = ∏ i : Fin n, σ.a i := by
    rw [← basisMask_leftBasis, evalMask_basisMask]
    exact hχ (leftBasis n) _ (partialSignAssignment_leftBasis σ)
  have he0 : (updateMask (0, 0) (listMask (List.range n)) (∏ i : Fin n, σ.a i)).Disjoint ∧
      ExtendsMask (updateMask (0, 0) (listMask (List.range n)) (∏ i : Fin n, σ.a i))
        (evalMask χ) :=
    ⟨maskEnv_disjoint_updateMask maskEnv_disjoint_empty _ _,
     extendsMask_updateMask maskEnv_disjoint_empty (extendsMask_empty _) hleft⟩
  have hfold_inner : ∀ (i : Fin n) (ks : List (Fin n)) (e : MaskEnv),
      e.Disjoint → ExtendsMask e (evalMask χ) →
      (ks.foldl (fun acc' k ↦
        let m := listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val])
        let s := (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r
        updateMask acc' m s) e).Disjoint ∧
      ExtendsMask (ks.foldl (fun acc' k ↦
        let m := listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val])
        let s := (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r
        updateMask acc' m s) e) (evalMask χ) := by
    intro i ks
    induction ks with
    | nil => intro e hd he; exact ⟨hd, he⟩
    | cons k rest ih =>
      intro e hd he
      dsimp only [List.foldl_cons]
      have hsr : evalMask χ (listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val])) =
          (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r := by
        rw [← basisMask_singleReplaceBasis, evalMask_basisMask]
        exact hχ (singleReplaceBasis i k) _ (partialSignAssignment_singleReplaceBasis σ i k)
      exact ih _ (maskEnv_disjoint_updateMask hd _ _) (extendsMask_updateMask hd he hsr)
  have hfold_outer : ∀ (is : List (Fin n)) (e : MaskEnv),
      e.Disjoint → ExtendsMask e (evalMask χ) →
      (is.foldl (fun acc i ↦
        (List.finRange n).foldl (fun acc' k ↦
          let m := listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val])
          let s := (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r
          updateMask acc' m s) acc) e).Disjoint ∧
      ExtendsMask (is.foldl (fun acc i ↦
        (List.finRange n).foldl (fun acc' k ↦
          let m := listMask (((List.range n).filter (· ≠ i.val)) ++ [n + k.val])
          let s := (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r
          updateMask acc' m s) acc) e) (evalMask χ) := by
    intro is
    induction is with
    | nil => intro e hd he; exact ⟨hd, he⟩
    | cons i rest ih =>
      intro e hd he
      dsimp only [List.foldl_cons]
      obtain ⟨hd1, he1⟩ := hfold_inner i (List.finRange n) e hd he
      exact ih _ hd1 he1
  exact hfold_outer (List.finRange n) _ he0.1 he0.2

private lemma initMaskEnv_spec {n : ℕ} (σ : EcologySignPattern n)
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    (initMaskEnv n σ).Disjoint ∧ ExtendsMask (initMaskEnv n σ) (evalMask χ) :=
  initMaskEnv_spec_partial σ hχ.1

private lemma list_ofFn_prependTwo {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + n))
    (γ : Fin (n - 2) → Fin (n + n)) :
    (List.ofFn fun r : Fin n ↦ (OrientedMatroid.prependTwo x y γ r).val) =
      x.val :: y.val :: List.ofFn fun r : Fin (n - 2) ↦ (γ r).val := by
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  rcases k with _ | _ | k
  · simp [OrientedMatroid.prependTwo_def]
  · simp [OrientedMatroid.prependTwo_def]
  · simp only [List.getElem_ofFn, List.getElem_cons_succ, OrientedMatroid.prependTwo_def,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      show ¬ k + 1 + 1 = 1 by omega]
    apply congrArg (fun idx ↦ (γ idx).val)
    exact Fin.ext (by dsimp; omega)

private lemma gp3MaskTerms_bridge {n : ℕ} (hn : 2 ≤ n)
    {a b c d : ℕ} {g : List ℕ}
    (ha : a < n + n) (hb : b < n + n) (hc : c < n + n) (hd : d < n + n)
    (hlen : g.length = n - 2) (hg : ∀ x ∈ g, x < n + n)
    {t₁ t₂ t₃ : ℕ × ℕ × ℤˣ}
    (h : gp3MaskTerms a b c d g = some (t₁, t₂, t₃)) :
    ∃ (a' b' c' d' : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n))
      (s₁₁ s₁₂ s₂₁ s₂₂ s₃₁ s₃₂ : PluckerBasis n),
      gp3Terms hn a' b' c' d' γ =
        some ((s₁₁, s₁₂, t₁.2.2), (s₂₁, s₂₂, t₂.2.2), (s₃₁, s₃₂, t₃.2.2)) ∧
      t₁.1 = basisMask s₁₁ ∧ t₁.2.1 = basisMask s₁₂ ∧
      t₂.1 = basisMask s₂₁ ∧ t₂.2.1 = basisMask s₂₂ ∧
      t₃.1 = basisMask s₃₁ ∧ t₃.2.1 = basisMask s₃₂ := by
  let a' : Fin (n + n) := ⟨a, ha⟩
  let b' : Fin (n + n) := ⟨b, hb⟩
  let c' : Fin (n + n) := ⟨c, hc⟩
  let d' : Fin (n + n) := ⟨d, hd⟩
  let γ : Fin (n - 2) → Fin (n + n) := fun r ↦ ⟨g[r.val]'(by omega), hg _ (List.getElem_mem _)⟩
  have hof : List.ofFn (fun r : Fin (n - 2) ↦ (γ r).val) = g := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2; simp [γ]
  have hbr : ∀ x y : Fin (n + n),
      listMaskSign (x.val :: y.val :: g) =
        match tupleBasisSign (OrientedMatroid.prependTwo x y γ) with
        | some (S, s) => some (basisMask S, s)
        | none => none := fun x y ↦ by
    rw [← listMaskSign_ofFn_eq (OrientedMatroid.prependTwo x y γ),
      list_ofFn_prependTwo hn x y γ, hof]
  simp only [gp3MaskTerms] at h
  rw [hbr a' d', hbr b' c', hbr c' d', hbr a' b', hbr a' c', hbr b' d'] at h
  cases hm1 : tupleBasisSign (OrientedMatroid.prependTwo a' d' γ) with
  | none => simp [hm1] at h
  | some p1 =>
    rcases p1 with ⟨s11, u1⟩
    cases hm2 : tupleBasisSign (OrientedMatroid.prependTwo b' c' γ) with
    | none => simp [hm1, hm2] at h
    | some p2 =>
      rcases p2 with ⟨s12, u2⟩
      cases hm3 : tupleBasisSign (OrientedMatroid.prependTwo c' d' γ) with
      | none => simp [hm1, hm2, hm3] at h
      | some p3 =>
        rcases p3 with ⟨s21, u3⟩
        cases hm4 : tupleBasisSign (OrientedMatroid.prependTwo a' b' γ) with
        | none => simp [hm1, hm2, hm3, hm4] at h
        | some p4 =>
          rcases p4 with ⟨s22, u4⟩
          cases hm5 : tupleBasisSign (OrientedMatroid.prependTwo a' c' γ) with
          | none => simp [hm1, hm2, hm3, hm4, hm5] at h
          | some p5 =>
            rcases p5 with ⟨s31, u5⟩
            cases hm6 : tupleBasisSign (OrientedMatroid.prependTwo b' d' γ) with
            | none => simp [hm1, hm2, hm3, hm4, hm5, hm6] at h
            | some p6 =>
              rcases p6 with ⟨s32, u6⟩
              simp only [hm1, hm2, hm3, hm4, hm5, hm6, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              refine ⟨a', b', c', d', γ, s11, s12, s21, s22, s31, s32, ?_,
                rfl, rfl, rfl, rfl, rfl, rfl⟩
              simp [gp3Terms_def, hm1, hm2, hm3, hm4, hm5, hm6]

private lemma refutesMaskAt_sound {n : ℕ} {e : MaskEnv} {χ : PluckerBasis n → ℤˣ}
    (he : ExtendsMask e (evalMask χ)) {S : PluckerBasis n} {c : ℤˣ}
    (h : refutesMaskAt e (basisMask S) c = true) : c * χ S ≠ 1 := by
  unfold refutesMaskAt at h
  cases hlu : lookupMask e (basisMask S) with
  | none => simp [hlu] at h
  | some v =>
    simp only [hlu, decide_eq_true_eq] at h
    have hv := he (basisMask S) v hlu
    rw [evalMask_basisMask] at hv
    rwa [hv]

private lemma list_map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma foldl_prod_eq_finset_prod {n : ℕ} (f : Fin n → ℤˣ) (I : Finset (Fin n))
    (l : List ℕ) (hmem_I : ∀ r : Fin n, r.val ∈ l ↔ r ∈ I) :
    (List.finRange n).foldl (fun acc r ↦ if r.val ∈ l then acc * f r else acc) (1 : ℤˣ) =
      ∏ r ∈ I, f r := by
  have hcongr : ∀ acc (xs : List (Fin n)),
      xs.foldl (fun a r ↦ if r.val ∈ l then a * f r else a) acc =
        acc * ((xs.filter (· ∈ I)).map f).prod := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.filter_cons, hmem_I x]
      by_cases hx : x ∈ I
      · simp only [hx, decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
        rw [ih (acc * f x), mul_assoc]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih acc
  rw [hcongr 1 (List.finRange n), one_mul]
  have hperm : ((List.finRange n).filter (· ∈ I)).Perm I.toList :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
      (Finset.nodup_toList I)).mpr fun x ↦ by simp
  rw [(hperm.map f).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma list_sum_filter_finRange_eq {n : ℕ} (I : Finset (Fin n)) :
    (((List.finRange n).filter (· ∈ I)).map Fin.val).sum = ∑ x ∈ I, x.val := by
  have hperm : ((List.finRange n).filter (· ∈ I)).Perm I.toList :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
      (Finset.nodup_toList I)).mpr fun x ↦ by simp
  rw [(hperm.map Fin.val).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Soundness of a GP3 mask conflict under `SatisfiesGrassmannPlucker3 χ` alone. -/
theorem verifyMaskConflict_gp_sound {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n)
    {e : MaskEnv} {a b c d : ℕ} {g : List ℕ} {χ : PluckerBasis n → ℤˣ}
    (hgp_sat : SatisfiesGrassmannPlucker3 χ) (he : ExtendsMask e (evalMask χ))
    (hc : verifyMaskConflict n σ e (.gpConflict a b c d g) = true) : False := by
  simp only [verifyMaskConflict] at hc
  split_ifs at hc with hb
  rcases hb with ⟨ha, hb, hc', hd, hlen, hg⟩
  cases hgp : gp3MaskTerms a b c d g with
  | none => simp [hgp] at hc
  | some triple =>
    rcases triple with ⟨t₁, t₂, t₃⟩
    simp only [hgp] at hc
    obtain ⟨a', b', c', d', γ, s11, s12, s21, s22, s31, s32, hgp',
      hm11, hm12, hm21, hm22, hm31, hm32⟩ := gp3MaskTerms_bridge hn ha hb hc' hd hlen hg hgp
    unfold gp3MaskConflicts at hc
    split at hc
    · rename_i h1 h2 h3 h4 h5 h6
      simp only [decide_eq_true_eq] at hc
      have hu1 := he _ _ h1; rw [hm11, evalMask_basisMask] at hu1
      have hu2 := he _ _ h2; rw [hm12, evalMask_basisMask] at hu2
      have hu3 := he _ _ h3; rw [hm21, evalMask_basisMask] at hu3
      have hu4 := he _ _ h4; rw [hm22, evalMask_basisMask] at hu4
      have hu5 := he _ _ h5; rw [hm31, evalMask_basisMask] at hu5
      have hu6 := he _ _ h6; rw [hm32, evalMask_basisMask] at hu6
      rw [← hu1, ← hu2, ← hu3, ← hu4, ← hu5, ← hu6] at hc
      exact gp3_not_all_same_sign hn hgp_sat hgp' hc
    · cases hc

/-- Soundness of `verifyMaskConflict` under `IsValidSignCompletion σ χ`. -/
theorem verifyMaskConflict_sound {n : ℕ} (hn : 2 ≤ n) {σ : EcologySignPattern n}
    {e : MaskEnv} {c : MaskConflict} {χ : PluckerBasis n → ℤˣ}
    (hχ : IsValidSignCompletion σ χ) (he : ExtendsMask e (evalMask χ))
    (hc : verifyMaskConflict n σ e c = true) : False := by
  cases c with
  | gpConflict a b c d g => exact verifyMaskConflict_gp_sound hn σ hχ.2.2.2 he hc
  | feasConflict i =>
    simp only [verifyMaskConflict] at hc
    split_ifs at hc with hi
    simp only [List.all_eq_true, List.mem_range] at hc
    obtain ⟨j, hj⟩ := hχ.2.1 ⟨i, hi⟩
    have hchk := hc j.val j.isLt
    rw [← basisMask_feasBasis j ⟨i, hi⟩] at hchk
    exact refutesMaskAt_sound he hchk hj
  | stabConflict i =>
    simp only [verifyMaskConflict] at hc
    split_ifs at hc with hi
    simp only [List.all_eq_true] at hc
    obtain ⟨I, hI_mem, hI_pos⟩ := hχ.2.2.1 ⟨i, hi⟩
    have hIc : I.card = i := (Finset.mem_powersetCard.mp hI_mem).2
    let l : List ℕ := ((List.finRange n).filter (· ∈ I)).map Fin.val
    have hl_sub : List.Sublist l (List.range n) := by
      have hsub_fin : List.Sublist ((List.finRange n).filter (· ∈ I)) (List.finRange n) :=
        List.filter_sublist
      have hmap := hsub_fin.map Fin.val
      rwa [list_map_val_finRange] at hmap
    have hl_len : l.length = i := by
      rw [List.length_map, ← List.countP_eq_length_filter, list_finRange_countP]
      have hfil : Finset.univ.filter (fun x : Fin n ↦ decide (x ∈ I) = true) = I := by
        ext x; simp
      rw [hfil, hIc]
    have hl_mem : l ∈ List.sublistsLen i (List.range n) :=
      List.mem_sublistsLen.mpr ⟨hl_sub, hl_len⟩
    have hchk := hc l hl_mem
    have hmem_I : ∀ r : Fin n, r.val ∈ l ↔ r ∈ I := fun r ↦ by
      simp only [l, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨r', hr', hrr'⟩ ↦ Fin.ext hrr' ▸ hr', fun hr ↦ ⟨r, hr, rfl⟩⟩
    have hfold_prod := foldl_prod_eq_finset_prod σ.a I l hmem_I
    have hl_sum : l.sum = ∑ x ∈ I, x.val := list_sum_filter_finRange_eq I
    have hsq : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    have hprod : (∏ j ∈ Iᶜ, σ.a j) * (∏ j : Fin n, σ.a j) = ∏ j ∈ I, σ.a j := by
      rw [← Finset.prod_mul_prod_compl I σ.a, mul_left_comm, hsq, mul_one]
    have hst : ((-1 : ℤˣ) ^ (l.sum + l.length.choose 2) *
        (List.finRange n).foldl (fun acc r ↦ if r.val ∈ l then acc * σ.a r else acc) 1) *
        χ (mixedBasis I) = 1 := by
      rw [hfold_prod, hl_sum, hl_len]
      have hsh : (-1 : ℤˣ) ^ ((∑ x ∈ I, x.val) + i.choose 2) =
          Equiv.Perm.sign (shufflePerm I) := by
        rw [← hIc, ← shuffleSign_eq_sign_shufflePerm]
        rfl
      rw [hsh, ← hI_pos, hχ.1 _ _ (partialSignAssignment_leftBasis σ), ← hprod]
      ac_rfl
    have hmask_eq : listMask (l ++ ((List.range n).filter (· ∉ l)).map (· + n)) =
        basisMask (mixedBasis I) := (basisMask_mixedBasis I).symm
    rw [hmask_eq] at hchk
    exact refutesMaskAt_sound he hchk hst

/-- Predicate checking that a `MaskStep` is a pure Grassmann–Plücker inference step. -/
@[expose] def MaskStep.isGPInfer : MaskStep → Bool
  | .gpInfer _ _ _ _ _ _ _ => true
  | _ => false

/-- Soundness of `verifyMaskSteps` under `IsValidSignCompletion σ χ`. -/
theorem verifyMaskSteps_sound {n : ℕ} (hn : 2 ≤ n) {σ : EcologySignPattern n}
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    ∀ (steps : List MaskStep) (e e' : MaskEnv),
      e.Disjoint → ExtendsMask e (evalMask χ) → verifyMaskSteps n σ e steps = some e' →
      e'.Disjoint ∧ ExtendsMask e' (evalMask χ)
  | [], _, _, hd, he, h => by
    simp only [verifyMaskSteps, Option.some.injEq] at h; subst h; exact ⟨hd, he⟩
  | st :: rest, e, e', hd, he, h => by
    simp only [verifyMaskSteps] at h
    split_ifs at h with hchk
    have hst : evalMask χ (st.targetMask n) = st.sign := by
      by_contra hne
      have hneg : evalMask χ (st.targetMask n) = -st.sign := by
        rcases Int.units_eq_one_or (evalMask χ (st.targetMask n)) with h1 | h1 <;>
          rcases Int.units_eq_one_or st.sign with h2 | h2 <;> simp_all
      exact verifyMaskConflict_sound hn hχ
        (extendsMask_updateMask hd he hneg) hchk
    exact verifyMaskSteps_sound hn hχ rest _ e'
      (maskEnv_disjoint_updateMask hd _ _) (extendsMask_updateMask hd he hst) h

/-- Soundness of GP3-only `verifyMaskSteps` under `SatisfiesGrassmannPlucker3 χ` alone. -/
theorem verifyMaskSteps_gp_sound {n : ℕ} (hn : 2 ≤ n) (σ : EcologySignPattern n)
    {χ : PluckerBasis n → ℤˣ} (hgp : SatisfiesGrassmannPlucker3 χ) :
    ∀ (steps : List MaskStep) (e e' : MaskEnv),
      steps.all MaskStep.isGPInfer = true →
      e.Disjoint → ExtendsMask e (evalMask χ) → verifyMaskSteps n σ e steps = some e' →
      e'.Disjoint ∧ ExtendsMask e' (evalMask χ)
  | [], _, _, _, hd, he, h => by
    simp only [verifyMaskSteps, Option.some.injEq] at h; subst h; exact ⟨hd, he⟩
  | st :: rest, e, e', hsteps, hd, he, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hsteps
    simp only [verifyMaskSteps] at h
    split_ifs at h with hchk
    have hst : evalMask χ (st.targetMask n) = st.sign := by
      cases st with
      | gpInfer a b c d g target s =>
        by_contra hne
        have hneg : evalMask χ ((MaskStep.gpInfer a b c d g target s).targetMask n) =
            -(MaskStep.gpInfer a b c d g target s).sign := by
          rcases Int.units_eq_one_or
              (evalMask χ ((MaskStep.gpInfer a b c d g target s).targetMask n)) with h1 | h1 <;>
            rcases Int.units_eq_one_or s with h2 | h2 <;>
            simp_all [MaskStep.sign]
        exact verifyMaskConflict_gp_sound hn σ hgp (extendsMask_updateMask hd he hneg) hchk
      | feasUnit _ _ _ => simp [MaskStep.isGPInfer] at hsteps
      | stabUnit _ _ _ => simp [MaskStep.isGPInfer] at hsteps
    exact verifyMaskSteps_gp_sound hn σ hgp rest _ e' hsteps.2
      (maskEnv_disjoint_updateMask hd _ _) (extendsMask_updateMask hd he hst) h

private lemma verifyMaskTreeAux_sound {n : ℕ} (hn : 2 ≤ n) {σ : EcologySignPattern n}
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    ∀ (t : MaskTree) (e : MaskEnv),
      e.Disjoint → ExtendsMask e (evalMask χ) → verifyMaskTreeAux n σ e t = true → False
  | .leaf steps conflict, e, hd, he, h => by
    simp only [verifyMaskTreeAux] at h
    cases hs : verifyMaskSteps n σ e steps with
    | none => simp [hs] at h
    | some e' =>
      simp only [hs] at h
      exact verifyMaskConflict_sound hn hχ (verifyMaskSteps_sound hn hχ steps e e' hd he hs).2 h
  | .branch steps bMask posBranch negBranch, e, hd, he, h => by
    simp only [verifyMaskTreeAux] at h
    cases hs : verifyMaskSteps n σ e steps with
    | none => simp [hs] at h
    | some e' =>
      simp only [hs, Bool.and_eq_true] at h
      obtain ⟨hd', he'⟩ := verifyMaskSteps_sound hn hχ steps e e' hd he hs
      rcases Int.units_eq_one_or (evalMask χ bMask) with hb | hb
      · exact verifyMaskTreeAux_sound hn hχ posBranch _ (maskEnv_disjoint_updateMask hd' _ _)
          (extendsMask_updateMask hd' he' hb) h.1
      · exact verifyMaskTreeAux_sound hn hχ negBranch _ (maskEnv_disjoint_updateMask hd' _ _)
          (extendsMask_updateMask hd' he' hb) h.2

/-- Soundness of verified `MaskStep` propagation from `initMaskEnv n σ`: every entry recorded in the
resulting environment `e'` equals `χ S` for any valid sign completion `χ` of `σ`. -/
theorem lookupMask_eq_of_verifyMaskSteps {n : ℕ} (hn : 2 ≤ n) {σ : EcologySignPattern n}
    {steps : List MaskStep} {e' : MaskEnv}
    (h : verifyMaskSteps n σ (initMaskEnv n σ) steps = some e')
    {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ)
    {S : PluckerBasis n} {s : ℤˣ} (hlu : lookupMask e' (basisMask S) = some s) :
    χ S = s := by
  obtain ⟨hd, he⟩ := initMaskEnv_spec σ hχ
  have he' := (verifyMaskSteps_sound hn hχ steps _ e' hd he h).2
  simpa [evalMask_basisMask] using he' (basisMask S) s hlu

/-- Soundness of `verifyMaskTree`: no valid sign completion of `σ` exists. -/
theorem no_validSignCompletion_of_verifyMaskTree {n : ℕ} (hn : 2 ≤ n)
    (σ : EcologySignPattern n) (t : MaskTree) (h : verifyMaskTree n σ t = true) :
    ∀ χ : PluckerBasis n → ℤˣ, ¬ IsValidSignCompletion σ χ := by
  intro χ hχ
  obtain ⟨hd, he⟩ := initMaskEnv_spec σ hχ
  exact verifyMaskTreeAux_sound hn hχ t _ hd he h

/-- Unconditional ecological impossibility from a verified `MaskTree` certificate. -/
theorem isImpossibleEcology_of_verifyMaskTree {n : ℕ} (hn : 2 ≤ n)
    (σ : EcologySignPattern n) (t : MaskTree) (h : verifyMaskTree n σ t = true) :
    IsImpossibleEcology σ :=
  isImpossibleEcology_of_no_validSignCompletion (no_validSignCompletion_of_verifyMaskTree hn σ t h)

end MaskTreeVerifier

end Papers.arxiv_2509_00165
