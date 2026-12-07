module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Finite CSP Instance Encodings and 1-Minimality Polynomial-Time Tractability Bridge

This module bridges the relational CSP structures `RelStructure` of Banakh, Ciardo, Kozik, and
Tułowiecki, *Classical Simulation of Quantum CSP Strategies* (`arXiv:2503.23206v1`), with the
finite-alphabet polynomial-time Turing machine complexity framework (`Computability.InP`,
`Computability.ComputableInPolyTime`):

1. **Canonical finite $\sigma$-structure instances & unary encoding** (`FinCSPInstance`,
   `FinCSPInstance.toRelStructure`, `exists_finCSPInstance_isomorphic`, `finCSPLanguage`,
   `encodeFinCSPInstance`, `encodeFinCSPInstance_injective`).
2. **Polynomial-time accessors** (`computableInPolyTime_finCSP_numVerts`,
   `computableInPolyTime_finCSP_numTuples`, `computableInPolyTime_finCSP_tupleCoord`).
3. **1-Minimality polynomial-time tractability bridge** (`inP_finCSPLanguage_of_cartesian_decomp`),
   proving that any finite template $\mathbf{C}$ whose relations decompose as Cartesian products
   of unary subsets defines a CSP in $\mathrm{P}$.
4. **Non-degenerate concrete witnesses** (`inP_finCSPLanguage_directedEdge`,
   `exists_mem_and_not_mem_finCSPLanguage_directedEdge`).
-/

public section

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Private Prefix-Free Unary Bit-String Helpers -/

section UnaryHelpers

open Computability

/-- Prefix-free unary bit-string encoding of a natural number $k$ as $k$ `true` bits followed by a
terminating `false` delimiter. -/
@[expose] def unaryNatBits (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

private lemma unaryNatBits_def (k : ℕ) : unaryNatBits k = List.replicate k true ++ [false] := rfl

@[simp] private lemma length_unaryNatBits (k : ℕ) : (unaryNatBits k).length = k + 1 := by
  simp [unaryNatBits]

private def delimCount (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q => !(L.getD q false)).length

private lemma delimCount_def (L : List Bool) (p : ℕ) :
    delimCount L p = ((List.range p).filter fun q => !(L.getD q false)).length := rfl

private def unaryTokenAt (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter fun p => L.getD p false && decide (delimCount L p = r)).length

private lemma unaryTokenAt_def (L : List Bool) (r : ℕ) :
    unaryTokenAt L r =
      ((List.range L.length).filter fun p =>
        L.getD p false && decide (delimCount L p = r)).length := rfl

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma delimCount_cons_length (b : Bool) (L : List Bool) :
    delimCount (b :: L) (b :: L).length = (if b then 0 else 1) + delimCount L L.length := by
  simp only [delimCount, List.length_cons, List.range_succ_eq_map, List.filter_cons,
    List.filter_map]
  have hfn : ((fun q => !(b :: L).getD q false) ∘ Nat.succ) = (fun x => !L.getD x false) := by
    funext x; simp
  rw [hfn]
  cases b <;> simp [Nat.add_comm]

private lemma delimCount_append_self (L₁ L₂ : List Bool) :
    delimCount (L₁ ++ L₂) (L₁ ++ L₂).length =
      delimCount L₁ L₁.length + delimCount L₂ L₂.length := by
  induction L₁ with
  | nil =>
    have h0 : delimCount ([] : List Bool) 0 = 0 := by decide
    simpa using h0
  | cons b L₁ ih =>
    rw [List.cons_append, delimCount_cons_length, delimCount_cons_length, ih]; omega

private lemma delimCount_unaryNatBits (k : ℕ) :
    delimCount (unaryNatBits k) (unaryNatBits k).length = 1 := by
  rw [unaryNatBits_def, delimCount_append_self]
  have hrep : delimCount (List.replicate k true) (List.replicate k true).length = 0 := by
    rw [delimCount_def, List.length_replicate, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq; rw [List.mem_range] at hq
    simp [List.getD_eq_getElem?_getD, hq]
  have hsingle : delimCount [false] [false].length = 1 := by decide
  rw [hrep, hsingle]

private lemma delimCount_flatMap_unaryNatBits (ts : List ℕ) :
    delimCount (ts.flatMap unaryNatBits) (ts.flatMap unaryNatBits).length = ts.length := by
  induction ts with
  | nil => decide
  | cons a rest ih =>
    rw [List.flatMap_cons, delimCount_append_self, delimCount_unaryNatBits, ih, List.length_cons]
    omega

private lemma getD_unaryNatBits_append_lt (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (unaryNatBits k ++ rest).getD q false = true := by
  rw [unaryNatBits_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

private lemma getD_unaryNatBits_append_eq (k : ℕ) (rest : List Bool) :
    (unaryNatBits k ++ rest).getD k false = false := by
  rw [unaryNatBits_def, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private lemma getD_unaryNatBits_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    (unaryNatBits k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

private lemma delimCount_unaryNatBits_append_le (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : delimCount (unaryNatBits k ++ rest) p = 0 := by
  rw [delimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqk : q < k := (List.mem_range.mp hq).trans_le hp
  rw [getD_unaryNatBits_append_lt k rest hqk]; simp

private lemma delimCount_unaryNatBits_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    delimCount (unaryNatBits k ++ rest) (k + 1 + q) = delimCount rest q + 1 := by
  rw [delimCount_def, list_range_add (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i => !((unaryNatBits k ++ rest).getD i false)).length =
      0 := delimCount_unaryNatBits_append_le k rest le_rfl
  have h2 : ([k].filter fun i => !((unaryNatBits k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, getD_unaryNatBits_append_eq]; simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i => !((unaryNatBits k ++ rest).getD i false)).length = delimCount rest q := by
    rw [List.filter_map, List.length_map, delimCount_def]
    congr 1; refine List.filter_congr fun i _ => ?_
    dsimp only [Function.comp_def]; rw [getD_unaryNatBits_append_add]
  omega

private lemma unaryTokenAt_unaryNatBits_append (k : ℕ) (rest : List Bool) (r : ℕ) :
    unaryTokenAt (unaryNatBits k ++ rest) r =
      match r with | 0 => k | r' + 1 => unaryTokenAt rest r' := by
  rw [unaryTokenAt_def, List.length_append, length_unaryNatBits, list_range_add (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p => (unaryNatBits k ++ rest).getD p false &&
      decide (delimCount (unaryNatBits k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, getD_unaryNatBits_append_eq]; simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p => (unaryNatBits k ++ rest).getD p false &&
        decide (delimCount (unaryNatBits k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp => ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [getD_unaryNatBits_append_lt k rest hpk, delimCount_unaryNatBits_append_le k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p =>
        (unaryNatBits k ++ rest).getD p false &&
          decide (delimCount (unaryNatBits k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [delimCount_unaryNatBits_append_add]
    dsimp only; omega
  | succ r' =>
    have hpre : ((List.range k).filter fun p => (unaryNatBits k ++ rest).getD p false &&
        decide (delimCount (unaryNatBits k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; have hpk : p < k := List.mem_range.mp hp
      simp [delimCount_unaryNatBits_append_le k rest hpk.le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p =>
        (unaryNatBits k ++ rest).getD p false &&
          decide (delimCount (unaryNatBits k ++ rest) p = r' + 1)).length =
        unaryTokenAt rest r' := by
      rw [List.filter_map, List.length_map, unaryTokenAt_def]
      congr 1; refine List.filter_congr fun q _ => ?_
      dsimp only [Function.comp_def]
      rw [getD_unaryNatBits_append_add, delimCount_unaryNatBits_append_add]; simp
    dsimp only; omega

private lemma unaryTokenAt_flatMap_unaryNatBits (ts : List ℕ) (r : ℕ) :
    unaryTokenAt (ts.flatMap unaryNatBits) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [unaryTokenAt]
  | cons k ts ih =>
    rw [List.flatMap_cons, unaryTokenAt_unaryNatBits_append]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

private lemma computableInPolyTime_delimCount :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p => delimCount p.1 p.2) :=
  (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit).count_lt
    (((computableInPolyTime_fst _ unaryUnit).comp
      (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)).prodMk
      (computableInPolyTime_snd _ unaryUnit) |>.comp computableInPolyTime_list_getD).not

private lemma computableInPolyTime_unaryTokenAt :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p => unaryTokenAt p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ => p.1.length) :=
    (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ => q.1.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp
      (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)
  have hr : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ => q.1.2) :=
    (computableInPolyTime_fst enc unaryUnit).comp
      (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit)
  have hp : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ => q.2) :=
    computableInPolyTime_snd enc unaryUnit
  have hfb : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ => delimCount q.1.1 q.2) :=
    (hL.prodMk hp).comp computableInPolyTime_delimCount
  exact hbound.count_lt
    (((hL.prodMk hp).comp computableInPolyTime_list_getD).and
      ((hfb.prodMk hr).comp computableInPolyTime_eq_unary))

end UnaryHelpers

/-! ## Section 2: Canonical Finite $\sigma$-Structure Instances and Unary Encoding -/

/-- Canonical finite relational $\sigma$-structure instance with vertex domain `Fin numVerts` and
explicit constraint tuple lists for each relation symbol `R : σ.Symbol`. -/
structure FinCSPInstance (σ : RelSignature.{0}) where
  /-- Number of vertices in the instance. -/
  numVerts : ℕ
  /-- List of `σ.arity R`-ary constraint tuples over `Fin numVerts` for each `R : σ.Symbol`. -/
  tuples : (R : σ.Symbol) → List (Fin (σ.arity R) → Fin numVerts)

/-- Extensionality for `FinCSPInstance` (using `HEq` for `tuples` when `numVerts` varies). -/
@[ext] theorem FinCSPInstance.ext {σ : RelSignature.{0}} {I₁ I₂ : FinCSPInstance σ}
    (hn : I₁.numVerts = I₂.numVerts) (ht : HEq I₁.tuples I₂.tuples) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn ht; subst hn; cases ht; rfl

/-- `FinCSPInstance σ` is always nonempty (inhabited by the empty `0`-vertex instance). -/
instance instNonemptyFinCSPInstance (σ : RelSignature.{0}) : Nonempty (FinCSPInstance σ) :=
  ⟨{ numVerts := 0, tuples := fun _ => [] }⟩

/-- Relational $\sigma$-structure on `Fin I.numVerts` determined by `I : FinCSPInstance σ`. -/
@[expose] def FinCSPInstance.toRelStructure {σ : RelSignature.{0}} (I : FinCSPInstance σ) :
    RelStructure.{0, 0} σ where
  Carrier := Fin I.numVerts
  rel R := {t | t ∈ I.tuples R}

@[simp] lemma FinCSPInstance.toRelStructure_carrier {σ : RelSignature.{0}}
    (I : FinCSPInstance σ) : I.toRelStructure.Carrier = Fin I.numVerts := rfl

@[simp, grind =] lemma FinCSPInstance.mem_toRelStructure_rel_iff {σ : RelSignature.{0}}
    (I : FinCSPInstance σ) (R : σ.Symbol) (t : Fin (σ.arity R) → Fin I.numVerts) :
    t ∈ I.toRelStructure.rel R ↔ t ∈ I.tuples R := Iff.rfl

/-- Every finite $\sigma$-structure over a small signature `σ : RelSignature.{0}` is isomorphic
to `I.toRelStructure` for some `I : FinCSPInstance σ`. -/
theorem exists_finCSPInstance_isomorphic.{u} {σ : RelSignature.{0}}
    (X : RelStructure.{u, 0} σ) [Finite X.Carrier] :
    ∃ I : FinCSPInstance σ, Isomorphic X I.toRelStructure := by
  classical
  cases nonempty_fintype X.Carrier
  let n := Fintype.card X.Carrier
  let e : X.Carrier ≃ Fin n := Fintype.equivFin X.Carrier
  let I : FinCSPInstance σ :=
    { numVerts := n
      tuples := fun R =>
        (Finset.univ.filter (fun t : Fin (σ.arity R) → Fin n => (e.symm ∘ t) ∈ X.rel R)).toList }
  refine ⟨I, ⟨e, fun R x hx => ?_⟩, ⟨e.symm, fun R t ht => ?_⟩, ?_, ?_⟩
  · change (e ∘ x) ∈
      (Finset.univ.filter (fun t : Fin (σ.arity R) → Fin n => (e.symm ∘ t) ∈ X.rel R)).toList
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcomp : e.symm ∘ (e ∘ x) = x := funext fun i => e.symm_apply_apply (x i)
    rwa [hcomp]
  · exact (Finset.mem_filter.mp (Finset.mem_toList.mp
      (ht : (t : Fin (σ.arity R) → Fin n) ∈
        (Finset.univ.filter (fun t : Fin (σ.arity R) → Fin n =>
          (e.symm ∘ t) ∈ X.rel R)).toList))).2
  · ext x; exact e.symm_apply_apply x
  · ext v; exact e.apply_symm_apply v

/-- Decision language $\mathrm{CSP}(\mathbf{Y})$ restricted to canonical finite instances
`FinCSPInstance σ`. -/
@[expose] def finCSPLanguage.{u} (σ : RelSignature.{0}) (Y : RelStructure.{u, 0} σ) :
    Set (FinCSPInstance σ) :=
  {I | Homomorphic I.toRelStructure Y}

/-- Definitional unfolding of `finCSPLanguage`. -/
lemma finCSPLanguage_def.{u} (σ : RelSignature.{0}) (Y : RelStructure.{u, 0} σ) :
    finCSPLanguage σ Y = {I | Homomorphic I.toRelStructure Y} := rfl

/-- Membership characterization for `finCSPLanguage`. -/
@[simp, grind =] lemma mem_finCSPLanguage_iff.{u} (σ : RelSignature.{0})
    (Y : RelStructure.{u, 0} σ) (I : FinCSPInstance σ) :
    I ∈ finCSPLanguage σ Y ↔ Homomorphic I.toRelStructure Y := Iff.rfl

/-- Homomorphically equivalent templates induce the exact same `finCSPLanguage`. -/
theorem finCSPLanguage_eq_of_homEquivalent.{u, v} {σ : RelSignature.{0}}
    {Y₁ : RelStructure.{u, 0} σ} {Y₂ : RelStructure.{v, 0} σ} (h : HomEquivalent Y₁ Y₂) :
    finCSPLanguage σ Y₁ = finCSPLanguage σ Y₂ :=
  Set.ext fun _ => ⟨fun hI => hI.trans h.1, fun hI => hI.trans h.2⟩

/-- If every finite $\sigma$-instance maps homomorphically to `Y`, then `finCSPLanguage σ Y` is
`Set.univ`. -/
theorem finCSPLanguage_eq_univ_of_forall_homomorphic.{u} {σ : RelSignature.{0}}
    {Y : RelStructure.{u, 0} σ} (h : ∀ I : FinCSPInstance σ, Homomorphic I.toRelStructure Y) :
    finCSPLanguage σ Y = Set.univ :=
  Set.eq_univ_iff_forall.mpr h

/-- Canonical enumeration of the relation symbols of a finite signature `σ`. -/
@[expose] noncomputable def sigSymbolList (σ : RelSignature.{0}) [Fintype σ.Symbol] :
    List σ.Symbol :=
  (Finset.univ : Finset σ.Symbol).toList

/-- Every relation symbol belongs to `sigSymbolList σ`. -/
@[simp] lemma mem_sigSymbolList (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (R : σ.Symbol) : R ∈ sigSymbolList σ :=
  Finset.mem_toList.mpr (Finset.mem_univ R)

/-- Flattened list of natural-number tokens representing a `FinCSPInstance σ` relative to a symbol
ordering `syms`. -/
def finCSPTokenList (σ : RelSignature.{0}) (syms : List σ.Symbol)
    (I : FinCSPInstance σ) : List ℕ :=
  I.numVerts ::
    (syms.map (fun R => (I.tuples R).length) ++
      syms.flatMap (fun R => (I.tuples R).flatMap fun t =>
        (List.finRange (σ.arity R)).map fun i => (t i).1))

/-- Definitional unfolding of `finCSPTokenList`. -/
lemma finCSPTokenList_def (σ : RelSignature.{0}) (syms : List σ.Symbol)
    (I : FinCSPInstance σ) :
    finCSPTokenList σ syms I =
      I.numVerts ::
        (syms.map (fun R => (I.tuples R).length) ++
          syms.flatMap (fun R => (I.tuples R).flatMap fun t =>
            (List.finRange (σ.arity R)).map fun i => (t i).1)) := by rfl

/-- Prefix-free unary bit-string encoding of `FinCSPInstance σ` for a finite signature `σ`. -/
noncomputable def encodeFinCSPInstance (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (I : FinCSPInstance σ) : List Bool :=
  (finCSPTokenList σ (sigSymbolList σ) I).flatMap unaryNatBits

/-- Definitional unfolding of `encodeFinCSPInstance`. -/
lemma encodeFinCSPInstance_def (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (I : FinCSPInstance σ) :
    encodeFinCSPInstance σ I =
      (finCSPTokenList σ (sigSymbolList σ) I).flatMap unaryNatBits := by rfl

private lemma flatMap_unaryNatBits_injective :
    Function.Injective (fun ts : List ℕ => ts.flatMap unaryNatBits) := by
  intro ts₁ ts₂ h
  have hlen : ts₁.length = ts₂.length := by
    have hfb := congrArg (fun L => delimCount L L.length) h
    rwa [delimCount_flatMap_unaryNatBits, delimCount_flatMap_unaryNatBits] at hfb
  refine List.ext_getElem hlen fun r hr₁ hr₂ => ?_
  have htok := congrArg (fun L => unaryTokenAt L r) h
  rw [unaryTokenAt_flatMap_unaryNatBits, unaryTokenAt_flatMap_unaryNatBits] at htok
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₁,
    List.getElem?_eq_getElem hr₂] using htok

/-- Length of the flattened coordinate block of a tuple list `ts`. -/
lemma length_flatMap_finCSP_tuples {V r : ℕ} (ts : List (Fin r → Fin V)) :
    (ts.flatMap (fun t => (List.finRange r).map (fun i => (t i).1))).length =
      ts.length * r := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private lemma finCSP_tupleBlock_injective {V r : ℕ} {u₁ u₂ : List (Fin r → Fin V)}
    (hlen : u₁.length = u₂.length)
    (hblock : u₁.flatMap (fun t => (List.finRange r).map (fun i => (t i).1)) =
      u₂.flatMap (fun t => (List.finRange r).map (fun i => (t i).1))) :
    u₁ = u₂ := by
  induction u₁ generalizing u₂ with
  | nil => cases u₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons t₁ u₁' ih =>
    cases u₂ with
    | nil => simp at hlen
    | cons t₂ u₂' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.flatMap_cons, List.flatMap_cons] at hblock
      have hplen : ((List.finRange r).map (fun i => (t₁ i).1)).length =
          ((List.finRange r).map (fun i => (t₂ i).1)).length := by simp
      obtain ⟨ht_eq, hb_eq⟩ := List.append_inj hblock hplen
      have ht : t₁ = t₂ := by
        funext i; apply Fin.ext
        have hi := congrArg (fun L => L[i.1]?) ht_eq
        rw [List.getElem?_map, List.getElem?_eq_getElem (by simp),
          List.getElem?_map, List.getElem?_eq_getElem (by simp)] at hi
        simpa using hi
      rw [ht, ih hlen hb_eq]

private lemma finCSP_allBlocks_eq {σ : RelSignature.{0}} {V : ℕ} (L : List σ.Symbol)
    {ts₁ ts₂ : (R : σ.Symbol) → List (Fin (σ.arity R) → Fin V)}
    (hlen : ∀ R ∈ L, (ts₁ R).length = (ts₂ R).length)
    (hflat : L.flatMap (fun R => (ts₁ R).flatMap fun t =>
        (List.finRange (σ.arity R)).map fun i => (t i).1) =
      L.flatMap (fun R => (ts₂ R).flatMap fun t =>
        (List.finRange (σ.arity R)).map fun i => (t i).1)) :
    ∀ R ∈ L, ts₁ R = ts₂ R := by
  induction L with
  | nil => intro R hR; simp at hR
  | cons R₀ L' ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at hflat
    have hR₀_len := hlen R₀ (by simp)
    have hblk_len :
        ((ts₁ R₀).flatMap fun t => (List.finRange (σ.arity R₀)).map fun i => (t i).1).length =
        ((ts₂ R₀).flatMap fun t => (List.finRange (σ.arity R₀)).map fun i => (t i).1).length := by
      rw [length_flatMap_finCSP_tuples, length_flatMap_finCSP_tuples, hR₀_len]
    obtain ⟨hblk_eq, hrest⟩ := List.append_inj hflat hblk_len
    have hR₀ := finCSP_tupleBlock_injective hR₀_len hblk_eq
    have hL' := ih (fun R hR => hlen R (List.mem_cons_of_mem R₀ hR)) hrest
    intro R hR
    rcases List.mem_cons.mp hR with rfl | hR'
    · exact hR₀
    · exact hL' R hR'

/-- Injectivity of the unary prefix-free encoding `encodeFinCSPInstance σ`. -/
theorem encodeFinCSPInstance_injective (σ : RelSignature.{0}) [Fintype σ.Symbol] :
    Function.Injective (encodeFinCSPInstance σ) := by
  rintro ⟨V₁, ts₁⟩ ⟨V₂, ts₂⟩ h
  have htok := flatMap_unaryNatBits_injective h
  rw [finCSPTokenList_def, finCSPTokenList_def] at htok
  have hV : V₁ = V₂ := (List.cons.inj htok).1
  have htail := (List.cons.inj htok).2
  subst hV
  have hmap_len : ((sigSymbolList σ).map (fun R => (ts₁ R).length)).length =
      ((sigSymbolList σ).map (fun R => (ts₂ R).length)).length := by simp
  obtain ⟨hmap_eq, hflat_eq⟩ := List.append_inj htail hmap_len
  have hlen : ∀ R ∈ sigSymbolList σ, (ts₁ R).length = (ts₂ R).length := by
    intro R hR
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hR
    have hk_eq := congrArg (fun L => L[k]?) hmap_eq
    rw [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_map, List.getElem?_eq_getElem hk] at hk_eq
    simpa using hk_eq
  have hts := finCSP_allBlocks_eq (sigSymbolList σ) hlen hflat_eq
  congr 1; funext R; exact hts R (mem_sigSymbolList σ R)

/-! ## Section 3: Polynomial-Time Accessors for `FinCSPInstance` -/

section PolyAccessors

open Computability

/-- Extracting `I.numVerts` from `encodeFinCSPInstance σ I` is computable in polynomial time. -/
theorem computableInPolyTime_finCSP_numVerts (σ : RelSignature.{0}) [Fintype σ.Symbol] :
    ComputableInPolyTime (encodeFinCSPInstance σ) unaryUnit (fun I => I.numVerts) := by
  have henc : ComputableInPolyTime (encodeFinCSPInstance σ) (id : List Bool → List Bool)
      (encodeFinCSPInstance σ) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl
  have h0 := henc.prodMk (computableInPolyTime_const _ unaryUnit 0)
  exact (h0.comp computableInPolyTime_unaryTokenAt).of_eq fun I => by
    dsimp only [Function.comp_apply]
    rw [encodeFinCSPInstance_def, unaryTokenAt_flatMap_unaryNatBits]; rfl

/-- Extracting the tuple count `(I.tuples R).length` from `encodeFinCSPInstance σ I` is
computable in polynomial time for every symbol `R : σ.Symbol`. -/
theorem computableInPolyTime_finCSP_numTuples (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (R : σ.Symbol) :
    ComputableInPolyTime (encodeFinCSPInstance σ) unaryUnit (fun I => (I.tuples R).length) := by
  obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem (mem_sigSymbolList σ R)
  have henc : ComputableInPolyTime (encodeFinCSPInstance σ) (id : List Bool → List Bool)
      (encodeFinCSPInstance σ) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl
  have htok := (henc.prodMk (computableInPolyTime_const _ unaryUnit (1 + k))).comp
    computableInPolyTime_unaryTokenAt
  refine htok.of_eq fun I => ?_
  dsimp only [Function.comp_apply]
  rw [encodeFinCSPInstance_def, unaryTokenAt_flatMap_unaryNatBits, finCSPTokenList_def,
    show 1 + k = k + 1 by omega, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by simp [hk]), List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hk]
  simp [hkEq]

/-- Indexing into a flattened tuple coordinate block retrieves the corresponding coordinate. -/
lemma flatMap_finCSP_tupleCoord_getD {V r : ℕ} (ts : List (Fin r → Fin V))
    (m : ℕ) (i : Fin r) :
    (ts.flatMap (fun t => (List.finRange r).map (fun j => (t j).1))).getD (m * r + i.1) 0 =
      (ts[m]?.map (fun t => (t i).1)).getD 0 := by
  induction ts generalizing m with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons]
    have hchunk_len : ((List.finRange r).map (fun j => (t j).1)).length = r := by simp
    cases m with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.map_some,
        Option.getD_some]
      rw [List.getD_append _ _ _ _ (by rw [hchunk_len]; exact i.2)]
      simp [List.getD_eq_getElem?_getD]
    | succ m' =>
      have hge : r ≤ (m' + 1) * r + i.1 := by rw [Nat.succ_mul]; omega
      rw [List.getD_append_right _ _ _ _ (by rw [hchunk_len]; exact hge), hchunk_len]
      have hidx : (m' + 1) * r + i.1 - r = m' * r + i.1 := by rw [Nat.succ_mul]; omega
      rw [hidx, ih m']; simp

/-- Total coordinate length across a prefix `pre` of relation symbols. -/
lemma length_flatMap_finCSP_syms {σ : RelSignature.{0}} (pre : List σ.Symbol)
    (I : FinCSPInstance σ) :
    (pre.flatMap (fun R' => (I.tuples R').flatMap fun t =>
      (List.finRange (σ.arity R')).map fun j => (t j).1)).length =
      (pre.map fun R' => (I.tuples R').length * σ.arity R').sum := by
  induction pre with
  | nil => simp
  | cons R' pre' ih =>
    rw [List.flatMap_cons, List.length_append, length_flatMap_finCSP_tuples, ih,
      List.map_cons, List.sum_cons]

/-- Splits a list `L` around its `k`-th element. -/
lemma list_split_at_getElem {α : Type*} (L : List α) {k : ℕ} (hk : k < L.length) :
    L = L.take k ++ L[k] :: L.drop (k + 1) := by
  induction k generalizing L with
  | zero => cases L with | nil => simp at hk | cons _ _ => rfl
  | succ k ih =>
    cases L with
    | nil => simp at hk
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons,
        List.cons_append]
      congr 1; exact ih xs hk

private lemma computableInPolyTime_finCSP_prefixLen (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (pre : List σ.Symbol) :
    ComputableInPolyTime (encodeFinCSPInstance σ) unaryUnit
      (fun I => (pre.map fun R' => (I.tuples R').length * σ.arity R').sum) := by
  induction pre with
  | nil => exact (computableInPolyTime_const _ unaryUnit 0).of_eq fun _ => rfl
  | cons R' pre' ih =>
    have hterm := ((computableInPolyTime_finCSP_numTuples σ R').prodMk
      (computableInPolyTime_const _ unaryUnit (σ.arity R'))).comp computableInPolyTime_mul_unary
    exact ((hterm.prodMk ih).comp computableInPolyTime_add_unary).of_eq fun _ => rfl

/-- Extracting coordinate `i : Fin (σ.arity R)` of the `m`-th tuple of relation `R` in `I`
(defaulting to `0` when `m ≥ (I.tuples R).length`) is computable in polynomial time. -/
theorem computableInPolyTime_finCSP_tupleCoord (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (R : σ.Symbol) (i : Fin (σ.arity R)) :
    ComputableInPolyTime (encodeProdList (encodeFinCSPInstance σ) unaryUnit) unaryUnit
      (fun p => (p.1.tuples R)[p.2]?.map (fun t => (t i).1) |>.getD 0) := by
  obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem (mem_sigSymbolList σ R)
  let syms := sigSymbolList σ
  let pre := syms.take k
  let post := syms.drop (k + 1)
  have hsplit : syms = pre ++ R :: post := by
    have h := list_split_at_getElem syms hk; rwa [hkEq] at h
  let enc := encodeProdList (encodeFinCSPInstance σ) unaryUnit
  have hpI := computableInPolyTime_fst (encodeFinCSPInstance σ) unaryUnit
  have hpM := computableInPolyTime_snd (encodeFinCSPInstance σ) unaryUnit
  have hencI : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p => encodeFinCSPInstance σ p.1) :=
    hpI.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl)
  have hbase := ((computableInPolyTime_const enc unaryUnit (1 + syms.length)).prodMk
    (hpI.comp (computableInPolyTime_finCSP_prefixLen σ pre))).comp computableInPolyTime_add_unary
  have hmul := (hpM.prodMk (computableInPolyTime_const enc unaryUnit (σ.arity R))).comp
    computableInPolyTime_mul_unary
  have hidx := (((hbase.prodMk hmul).comp computableInPolyTime_add_unary).prodMk
    (computableInPolyTime_const enc unaryUnit i.1)).comp computableInPolyTime_add_unary
  have htok := (hencI.prodMk hidx).comp computableInPolyTime_unaryTokenAt
  have hcond := (hpM.prodMk (hpI.comp (computableInPolyTime_finCSP_numTuples σ R))).comp
    computableInPolyTime_lt_unary
  refine (ComputableInPolyTime.ite hcond htok
    (computableInPolyTime_const enc unaryUnit 0)).of_eq fun ⟨I, m⟩ => ?_
  dsimp only [Function.comp_apply]
  by_cases hm : m < (I.tuples R).length
  · simp only [hm, decide_true, ↓reduceIte]
    rw [encodeFinCSPInstance_def, unaryTokenAt_flatMap_unaryNatBits, finCSPTokenList_def]
    let preLen := (pre.map fun R' => (I.tuples R').length * σ.arity R').sum
    have hidx_eq : 1 + syms.length + preLen + m * σ.arity R + i.1 =
        (syms.length + (preLen + m * σ.arity R + i.1)) + 1 := by omega
    rw [hidx_eq, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by simp [syms]), List.length_map,
      show syms.length + (preLen + m * σ.arity R + i.1) - syms.length =
        preLen + (m * σ.arity R + i.1) by omega]
    have hflat_split :
        syms.flatMap (fun R' => (I.tuples R').flatMap fun t =>
          (List.finRange (σ.arity R')).map fun j => (t j).1) =
        pre.flatMap (fun R' => (I.tuples R').flatMap fun t =>
          (List.finRange (σ.arity R')).map fun j => (t j).1) ++
        ((I.tuples R).flatMap (fun t => (List.finRange (σ.arity R)).map fun j => (t j).1) ++
         post.flatMap (fun R' => (I.tuples R').flatMap fun t =>
          (List.finRange (σ.arity R')).map fun j => (t j).1)) := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    rw [hflat_split, List.getD_append_right _ _ _ _
      (by rw [length_flatMap_finCSP_syms]; omega),
      length_flatMap_finCSP_syms, Nat.add_sub_cancel_left]
    have hlt_blk : m * σ.arity R + i.1 <
        ((I.tuples R).flatMap fun t =>
          (List.finRange (σ.arity R)).map fun j => (t j).1).length := by
      rw [length_flatMap_finCSP_tuples]
      calc m * σ.arity R + i.1 < m * σ.arity R + σ.arity R := Nat.add_lt_add_left i.2 _
        _ = (m + 1) * σ.arity R := by rw [Nat.succ_mul]
        _ ≤ (I.tuples R).length * σ.arity R := Nat.mul_le_mul_right _ hm
    rw [List.getD_append _ _ _ _ hlt_blk, flatMap_finCSP_tupleCoord_getD]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]; rfl

end PolyAccessors

/-! ## Section 4: 1-Minimality Polynomial-Time Tractability Bridge -/

section Tractability

open Computability

private lemma computableInPolyTime_list_all {α αΓ : Type} {ι : Type*} [Finite αΓ]
    {ea : α → List αΓ} (L : List ι) (f : ι → α → Bool)
    (hf : ∀ b ∈ L, ComputableInPolyTime ea encodeBool (f b)) :
    ComputableInPolyTime ea encodeBool (fun x => L.all fun b => f b x) := by
  induction L with
  | nil => exact computableInPolyTime_const ea encodeBool true
  | cons b L' ih =>
    have hb := hf b (by simp)
    have hL' := ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb')
    exact (hb.and hL').of_eq fun _ => rfl

private lemma computableInPolyTime_list_any {α αΓ : Type} {ι : Type*} [Finite αΓ]
    {ea : α → List αΓ} (L : List ι) (f : ι → α → Bool)
    (hf : ∀ b ∈ L, ComputableInPolyTime ea encodeBool (f b)) :
    ComputableInPolyTime ea encodeBool (fun x => L.any fun b => f b x) := by
  induction L with
  | nil => exact computableInPolyTime_const ea encodeBool false
  | cons b L' ih =>
    have hb := hf b (by simp)
    have hL' := ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb')
    exact (hb.or hL').of_eq fun _ => rfl

/-- Any finite relational template `C` whose relations decompose as Cartesian products of unary
coordinate sets (`C.rel R = {y | ∀ i, y i ∈ P R i}`) has a polynomial-time decidable CSP
`finCSPLanguage σ C ∈ InP (encodeFinCSPInstance σ)`. -/
theorem inP_finCSPLanguage_of_cartesian_decomp.{u} {σ : RelSignature.{0}}
    {C : RelStructure.{u, 0} σ}
    (P : (R : σ.Symbol) → Fin (σ.arity R) → Set C.Carrier)
    (hP : ∀ R : σ.Symbol, C.rel R = {y | ∀ i, y i ∈ P R i})
    [Fintype σ.Symbol] [Finite C.Carrier] :
    InP (encodeFinCSPInstance σ) (finCSPLanguage σ C) := by
  classical
  let _ := Fintype.ofFinite C.Carrier
  let cList : List C.Carrier := Finset.univ.toList
  let dec : FinCSPInstance σ → Bool := fun I =>
    (List.range I.numVerts).all fun v =>
      cList.any fun c =>
        (sigSymbolList σ).all fun R =>
          (List.range (I.tuples R).length).all fun m =>
            (List.finRange (σ.arity R)).all fun i =>
              decide (c ∈ P R i) ||
                !decide (((I.tuples R)[m]?.map fun t => (t i).1).getD 0 = v)
  have hdec_iff : ∀ I : FinCSPInstance σ, I ∈ finCSPLanguage σ C ↔ dec I = true := by
    intro I
    rw [mem_finCSPLanguage_iff, homomorphic_iff]
    simp only [dec, List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_finRange,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, cList,
      Finset.mem_toList, Finset.mem_univ, true_and, mem_sigSymbolList, true_implies]
    constructor
    · rintro ⟨f⟩ v hv
      refine ⟨f ⟨v, hv⟩, fun R m hm i => ?_⟩
      by_cases heqv : ((I.tuples R)[m]?.map fun t => (t i).1).getD 0 = v
      · left
        rw [List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some] at heqv
        have hrel := f.map_rel R (List.getElem_mem hm)
        rw [hP R] at hrel
        rw [congrArg f (Fin.ext heqv.symm)]; exact hrel i
      · exact Or.inr heqv
    · intro hall
      have hv_spec : ∀ v : Fin I.numVerts, ∃ c : C.Carrier,
          ∀ (R : σ.Symbol) (m : ℕ) (hm : m < (I.tuples R).length) (i : Fin (σ.arity R)),
            ((I.tuples R)[m] i).1 = v.1 → c ∈ P R i := by
        intro v
        obtain ⟨c, hc⟩ := hall v.1 v.2
        refine ⟨c, fun R m hm i hti => ?_⟩
        rcases hc R m hm i with hmem | hne
        · exact hmem
        · exfalso; apply hne
          rw [List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some, hti]
      refine ⟨⟨fun v => Classical.choose (hv_spec v), fun R t ht => ?_⟩⟩
      rw [hP R]; intro i
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp
        ((FinCSPInstance.mem_toRelStructure_rel_iff I R t).mp ht)
      exact (Classical.choose_spec (hv_spec ((I.tuples R)[m] i))) R m hm i rfl
  let enc0 := encodeFinCSPInstance σ
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hpI : ComputableInPolyTime enc2 enc0 (fun p₂ : (FinCSPInstance σ × ℕ) × ℕ => p₂.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_fst enc0 unaryUnit)
  have hpV : ComputableInPolyTime enc2 unaryUnit
      (fun p₂ : (FinCSPInstance σ × ℕ) × ℕ => p₂.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_snd enc0 unaryUnit)
  have hpM : ComputableInPolyTime enc2 unaryUnit
      (fun p₂ : (FinCSPInstance σ × ℕ) × ℕ => p₂.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hAnyC : ComputableInPolyTime enc1 encodeBool
      (fun p₁ => cList.any fun c =>
        (sigSymbolList σ).all fun R =>
          (List.range (p₁.1.tuples R).length).all fun m =>
            (List.finRange (σ.arity R)).all fun i =>
              decide (c ∈ P R i) ||
                !decide (((p₁.1.tuples R)[m]?.map fun t => (t i).1).getD 0 = p₁.2)) :=
    computableInPolyTime_list_any cList _ fun c _ =>
      computableInPolyTime_list_all (sigSymbolList σ) _ fun R _ => by
        have hFin := computableInPolyTime_list_all (List.finRange (σ.arity R))
          (fun i (p₂ : (FinCSPInstance σ × ℕ) × ℕ) =>
            decide (c ∈ P R i) ||
              !decide (((p₂.1.1.tuples R)[p₂.2]?.map fun t => (t i).1).getD 0 = p₂.1.2))
          fun i _ =>
            (computableInPolyTime_const enc2 encodeBool (decide (c ∈ P R i))).or
              ((((hpI.prodMk hpM).comp (computableInPolyTime_finCSP_tupleCoord σ R i)).prodMk
                hpV).comp computableInPolyTime_eq_unary).not
        exact (((computableInPolyTime_fst enc0 unaryUnit).comp
          (computableInPolyTime_finCSP_numTuples σ R)).forall_lt hFin).of_eq fun _ => rfl
  exact inP_iff.mpr ⟨dec, hdec_iff,
    ((computableInPolyTime_finCSP_numVerts σ).forall_lt hAnyC).of_eq fun _ => rfl⟩

end Tractability

/-! ## Section 5: Non-Degenerate Concrete Witnesses -/

section DirectedEdgeWitnesses

/-- Local `Fintype` instance for the unique symbol of `binarySig`. -/
local instance instFintypeBinarySigSymbol : Fintype binarySig.Symbol :=
  inferInstanceAs (Fintype Unit)

/-- Concrete tractability witness: `finCSPLanguage binarySig directedEdge` belongs to
`Computability.InP (encodeFinCSPInstance binarySig)`. -/
theorem inP_finCSPLanguage_directedEdge :
    Computability.InP (encodeFinCSPInstance binarySig)
      (finCSPLanguage binarySig directedEdge) := by
  let _ : Finite directedEdge.Carrier := inferInstanceAs (Finite (Fin 2))
  let P : (R : binarySig.Symbol) → Fin (binarySig.arity R) → Set directedEdge.Carrier :=
    fun _ i => {y : directedEdge.Carrier |
      if i.1 = 0 then (y : Fin 2) = (0 : Fin 2) else (y : Fin 2) = (1 : Fin 2)}
  refine inP_finCSPLanguage_of_cartesian_decomp P fun u => Set.ext fun y => ?_
  let y' : Fin 2 → Fin 2 := y
  have hlhs : y ∈ directedEdge.rel u ↔ y' 0 = (0 : Fin 2) ∧ y' 1 = (1 : Fin 2) :=
    mem_directedEdge_rel_iff u y'
  have hrhs : y ∈ {z | ∀ i, z i ∈ P u i} ↔ y' 0 = (0 : Fin 2) ∧ y' 1 = (1 : Fin 2) := by
    change (∀ i : Fin 2, if i.1 = 0 then y' i = (0 : Fin 2) else y' i = (1 : Fin 2)) ↔
      y' 0 = (0 : Fin 2) ∧ y' 1 = (1 : Fin 2)
    rw [Fin.forall_fin_two]
    simp
  exact hlhs.trans hrhs.symm

/-- Non-vacuity and non-tautology witness for `finCSPLanguage binarySig directedEdge`: there exist
finite instances both inside and outside the language. -/
theorem exists_mem_and_not_mem_finCSPLanguage_directedEdge :
    ∃ I₁ I₂ : FinCSPInstance binarySig,
      I₁ ∈ finCSPLanguage binarySig directedEdge ∧
      I₂ ∉ finCSPLanguage binarySig directedEdge := by
  let I₁ : FinCSPInstance binarySig := ⟨2, fun _ => [![0, 1]]⟩
  let I₂ : FinCSPInstance binarySig := ⟨1, fun _ => [![0, 0]]⟩
  refine ⟨I₁, I₂, ?_, ?_⟩
  · refine ⟨⟨(_root_.id : Fin 2 → Fin 2), fun u t ht => ?_⟩⟩
    let t' : Fin 2 → Fin 2 := t
    have ht' : t' ∈ ([![(0 : Fin 2), 1]] : List (Fin 2 → Fin 2)) := ht
    rw [List.mem_singleton] at ht'
    refine (mem_directedEdge_rel_iff u (_root_.id ∘ t')).mpr ?_
    rw [ht']
    simp
  · rintro ⟨f⟩
    let u₀ : binarySig.Symbol := ()
    let x₀ : Fin 2 → Fin 1 := ![0, 0]
    have hx : (x₀ : Fin (binarySig.arity u₀) → Fin I₂.numVerts) ∈
        I₂.toRelStructure.rel u₀ := by
      change x₀ ∈ ([x₀] : List (Fin 2 → Fin 1))
      exact List.mem_singleton_self x₀
    have hrel := (mem_directedEdge_rel_iff u₀ ((f : Fin 1 → Fin 2) ∘ x₀)).mp
      (f.map_rel u₀ hx)
    dsimp only [Function.comp_apply, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at hrel
    exact absurd (hrel.1.symm.trans hrel.2) (by decide)

end DirectedEdgeWitnesses

end Papers.arxiv_2503_23206
