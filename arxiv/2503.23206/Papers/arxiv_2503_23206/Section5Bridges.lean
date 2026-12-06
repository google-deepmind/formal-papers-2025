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

public import Papers.arxiv_2503_23206.CommunicationPowers
public import PaperLib.Computability.Complexity.PromiseCSP.Basic
public import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.Minion
public import PaperLib.Computability.Complexity.KColoring
public import PaperLib.Computability.Complexity.ThreeColoring

import PaperLib.Computability.Complexity.NotAllEqualSAT.Hardness
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import all Papers.arxiv_2503_23206.ComplexityBridge

/-!
# Section 5 PromiseCSP Bridges, FOL Minions, and Retracts (`arXiv:2503.23206v1`)

Bridge infrastructure supporting the Section 5 complexity-theoretic and universal-algebraic
results of Banakh, Ciardo, Kozik, and Tułowiecki (`arXiv:2503.23206v1`) under standard Lean
axioms:
1. Canonical `PromiseCSP` bridges (`nAryFinCSPToFinRel`, `relStructureToRelStruct`,
   `mem_finCSPLanguage_iff_mem_pcspYes`, `promiseInP_finCSPLanguage_of_pcsp`,
   `isPromiseNPHard_finCSPLanguage_of_pcsp`).
2. First-order polymorphism minion correspondence (`SigRel`, `sigLanguage`, `relStructureFOL`,
   `relStructureMinion`, `minionHomEquivFOL`, `ex31_folMinionHom_Y_YPrime`, `ex31_no_folMinionHom`).
3. Generic `InNP` membership (`finCSPLanguage_inNP`), polynomial-time decoding
   (`decodeFinCSPInstance`, `decodeFinCSPInstance_encodeFinCSPInstance`,
   `computableInPolyTime_decodeFinCSPInstance`), shared polynomial-time encoding helpers
   (`computableInPolyTime_finCSP_of_components`, `computableInPolyTime_finGraph_encode`,
   `computableInPolyTime_finGraph_numVerts`, `encodeFinGraph_getD`,
   `getD_encodeFinGraph_eq_decide`), and bit-string retracts
   (`embedBitsToMNAE3`/`retractMNAE3ToBits`, `embedBitsToFinGraph`/`retractFinGraphToBits`).

## Source correspondence
- Section 5 infrastructure supporting Examples 30 & 31 (`arXiv:2503.23206v1`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2503_23206

open Computability

/-- Local `Fintype` instance for the unique symbol of `nArySig r`. -/
local instance instFintypeNArySigSymbol (r : ℕ) : Fintype (nArySig r).Symbol :=
  inferInstanceAs (Fintype Unit)

/-! ## Internal Polynomial-Time Combinators & `FinCSPInstance` Encoding Toolkit -/

private abbrev CPT := @ComputableInPolyTime

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CPT (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CPT (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CPT ea eb (fun _ => b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x => f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x => f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x => f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x => f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x => f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x => decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x => decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x => decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : CPT ea id f) (hg : CPT ea id g) :
    CPT ea (id : List Bool → List Bool) (fun x => f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CPT ea id f)
    (hg : CPT ea unaryUnit g) : CPT ea encodeBool (fun x => (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma plist_all {ι : Type*} [Finite αΓ] (L : List ι) (f : ι → α → Bool)
    (hf : ∀ b ∈ L, CPT ea encodeBool (f b)) : CPT ea encodeBool (fun x => L.all (f · x)) := by
  induction L with | nil => exact pconst true | cons b _ ih =>
    exact ((hf b (by simp)).and (ih fun b' h => hf b' (by simp [h]))).of_eq fun _ => rfl
private lemma plist_any {ι : Type*} [Finite αΓ] (L : List ι) (f : ι → α → Bool)
    (hf : ∀ b ∈ L, CPT ea encodeBool (f b)) : CPT ea encodeBool (fun x => L.any (f · x)) := by
  induction L with | nil => exact pconst false | cons b _ ih =>
    exact ((hf b (by simp)).or (ih fun b' h => hf b' (by simp [h]))).of_eq fun _ => rfl
private lemma plist_flatMap {ι : Type*} [Finite αΓ] (L : List ι) (f : ι → α → List Bool)
    (hf : ∀ b ∈ L, CPT ea (id : List Bool → List Bool) (f b)) :
    CPT ea (id : List Bool → List Bool) (fun x => L.flatMap fun b => f b x) := by
  induction L with | nil => exact pconst [] | cons b _ ih =>
    exact papp (hf b (by simp)) (ih fun b' h => hf b' (by simp [h]))
end LocalCombinators

/-- Flattening indexed option lookups over `List.range L.length` equals `L.flatMap f`. -/
lemma flatMap_range_getElem?_eq {α β : Type*} (L : List α) (f : α → List β)
    (d : List β) :
    (List.range L.length).flatMap (fun m => (L[m]?.map f).getD d) = L.flatMap f := by
  induction L with | nil => simp | cons a _ ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    exact congrArg (f a ++ ·) (by simpa using ih)

/-- Polynomial-time encoding of a `Fin r`-indexed list of unary coordinates. -/
lemma computableInPolyTime_encodeCoordList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {r : ℕ} (t : Fin r → α → ℕ)
    (hcoord : ∀ i : Fin r, ComputableInPolyTime ea unaryUnit (t i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x => (List.finRange r).flatMap fun i => encodeUnaryNat (t i x)) :=
  plist_flatMap (List.finRange r) (fun i x => encodeUnaryNat (t i x))
    fun i _ => (hcoord i).comp computableInPolyTime_encodeUnaryNat

/-- Decomposition of `encodeFinCSPInstance σ I` into vertex count, tuple counts, and
flattened unary coordinates. -/
lemma encodeFinCSPInstance_eq_parts (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (I : FinCSPInstance σ) : encodeFinCSPInstance σ I = encodeUnaryNat I.numVerts ++
      (((Finset.univ : Finset σ.Symbol).toList).flatMap fun R =>
        encodeUnaryNat (I.tuples R).length) ++
      (((Finset.univ : Finset σ.Symbol).toList).flatMap fun R => (I.tuples R).flatMap fun t =>
        (List.finRange (σ.arity R)).flatMap fun i => encodeUnaryNat (t i).1) := by
  rw [encodeFinCSPInstance_def, show ∀ ts : List ℕ, ts.flatMap unaryNatBits =
      ts.flatMap encodeUnaryNat from fun _ => rfl, finCSPTokenList_def, List.flatMap_cons,
    List.flatMap_append, List.flatMap_map, List.flatMap_assoc, List.append_assoc]
  congr 2; exact List.flatMap_congr fun R _ => by
    rw [List.flatMap_assoc]; exact List.flatMap_congr fun t _ => by rw [List.flatMap_map]

/-- Builds a polynomial-time `FinCSPInstance σ` constructor from polynomial-time vertex count,
tuple-count, and tuple-coordinate components. -/
lemma computableInPolyTime_finCSP_of_components {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (σ : RelSignature.{0}) [Fintype σ.Symbol] (F : α → FinCSPInstance σ)
    (hV : ComputableInPolyTime ea unaryUnit (fun x => (F x).numVerts))
    (hLen : ∀ R : σ.Symbol, ComputableInPolyTime ea unaryUnit (fun x => ((F x).tuples R).length))
    (hCoord : ∀ (R : σ.Symbol) (i : Fin (σ.arity R)),
      ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
        (fun p => (((F p.1).tuples R)[p.2]?.map fun t => (t i).1).getD 0)) :
    ComputableInPolyTime ea (encodeFinCSPInstance σ) F := by
  have hp1 := hV.comp computableInPolyTime_encodeUnaryNat
  have hp2 := plist_flatMap (sigSymbolList σ) (fun R x => encodeUnaryNat ((F x).tuples R).length)
    fun R _ => (hLen R).comp computableInPolyTime_encodeUnaryNat
  have hp3 := plist_flatMap (sigSymbolList σ) (fun R x => ((F x).tuples R).flatMap fun t =>
      (List.finRange (σ.arity R)).flatMap fun i => encodeUnaryNat (t i).1) fun R _ => by
    have hrow := computableInPolyTime_encodeCoordList (r := σ.arity R)
      (fun i (p : α × ℕ) => (((F p.1).tuples R)[p.2]?.map fun t => (t i).1).getD 0) (hCoord R)
    refine ((hLen R).build_flatMap_bool hrow).of_eq fun x => ?_
    rw [← flatMap_range_getElem?_eq ((F x).tuples R) (fun t => (List.finRange (σ.arity R)).flatMap
        fun i => encodeUnaryNat (t i).1)
      ((List.finRange (σ.arity R)).flatMap fun _ => encodeUnaryNat 0)]
    exact List.flatMap_congr fun m _ => by cases ((F x).tuples R)[m]? <;> simp
  exact (papp (papp hp1 hp2) hp3).of_encode_eq fun x => by rw [encodeFinCSPInstance_eq_parts]; rfl

/-! ## Section 1: Bridges to Canonical `PromiseCSP` and FOL Minion Carriers -/

section PromiseCSPBridge

/-- Canonical equivalence between `FinCSPInstance (nArySig r)` and `FinRelInstance r`. -/
@[expose] def nAryFinCSPToFinRel (r : ℕ) :
    FinCSPInstance (nArySig r) ≃ Computability.FinRelInstance r where
  toFun I := ⟨I.numVerts, I.tuples ()⟩
  invFun J := ⟨J.numVerts, fun _ => J.tuples⟩
  left_inv _ := FinCSPInstance.ext rfl (heq_of_eq (funext fun () => rfl))
  right_inv _ := rfl

lemma nAryFinCSPToFinRel_def (r : ℕ) :
    nAryFinCSPToFinRel r = ⟨fun I => ⟨I.numVerts, I.tuples ()⟩, fun J => ⟨J.numVerts, fun _ =>
      J.tuples⟩, fun _ => FinCSPInstance.ext rfl (heq_of_eq (funext fun () => rfl)),
      fun _ => rfl⟩ := rfl
@[simp, grind =] lemma nAryFinCSPToFinRel_apply_numVerts (r : ℕ)
    (I : FinCSPInstance (nArySig r)) : (nAryFinCSPToFinRel r I).numVerts = I.numVerts := rfl
@[simp, grind =] lemma nAryFinCSPToFinRel_apply_tuples (r : ℕ)
    (I : FinCSPInstance (nArySig r)) : (nAryFinCSPToFinRel r I).tuples = I.tuples () := rfl
@[simp, grind =] lemma nAryFinCSPToFinRel_symm_numVerts (r : ℕ)
    (J : Computability.FinRelInstance r) :
    ((nAryFinCSPToFinRel r).symm J).numVerts = J.numVerts := rfl
@[simp, grind =] lemma nAryFinCSPToFinRel_symm_tuples (r : ℕ)
    (J : Computability.FinRelInstance r) (u : (nArySig r).Symbol) :
    ((nAryFinCSPToFinRel r).symm J).tuples u = J.tuples := rfl

/-- The forward equivalence `nAryFinCSPToFinRel r` is computable in polynomial time. -/
theorem computableInPolyTime_nAryFinCSPToFinRel (r : ℕ) :
    ComputableInPolyTime (encodeFinCSPInstance (nArySig r)) (encodeFinRelInstance r)
      (nAryFinCSPToFinRel r) := by
  let u0 : (nArySig r).Symbol := ()
  have hV := (computableInPolyTime_finCSP_numVerts (nArySig r)).comp
    computableInPolyTime_encodeUnaryNat
  have hrow := computableInPolyTime_encodeCoordList (r := r) (fun i (p : FinCSPInstance
      (nArySig r) × ℕ) => (((p.1.tuples u0)[p.2]?.map fun t => (t i).1).getD 0))
    (fun i => computableInPolyTime_finCSP_tupleCoord (nArySig r) u0 i)
  refine (papp hV ((computableInPolyTime_finCSP_numTuples (nArySig r)
    u0).build_flatMap_bool hrow)).of_encode_eq fun I => ?_
  dsimp only [Function.comp_apply]; rw [encodeFinRelInstance_def]; congr 1
  rw [← flatMap_range_getElem?_eq (nAryFinCSPToFinRel r I).tuples (fun t =>
      (List.finRange r).flatMap fun i => encodeUnaryNat (t i).1)
    ((List.finRange r).flatMap fun _ => encodeUnaryNat 0)]
  refine List.flatMap_congr fun m _ => ?_
  change _ = (List.finRange r).flatMap fun i =>
    encodeUnaryNat ((((nAryFinCSPToFinRel r I).tuples)[m]?.map fun t => (t i).1).getD 0)
  cases ((nAryFinCSPToFinRel r I).tuples)[m]? with | none => simp | some _ => rfl

/-- The backward equivalence `(nAryFinCSPToFinRel r).symm` (`1 ≤ r`) is polynomial-time. -/
theorem computableInPolyTime_finRelToNAryFinCSP {r : ℕ} (hr : 1 ≤ r) :
    ComputableInPolyTime (encodeFinRelInstance r) (encodeFinCSPInstance (nArySig r))
      (nAryFinCSPToFinRel r).symm :=
  computableInPolyTime_finCSP_of_components (nArySig r) (nAryFinCSPToFinRel r).symm
    (computableInPolyTime_numVerts r) (fun _ => computableInPolyTime_numTuples hr)
    (fun _ i => computableInPolyTime_tupleCoord i)

/-- View a single-$r$-ary `RelStructure (nArySig r)` as a canonical `Computability.RelStruct`. -/
@[expose] def relStructureToRelStruct {r : ℕ} (Y : RelStructure (nArySig r)) :
    Computability.RelStruct Y.Carrier r := ⟨Y.rel ()⟩
lemma relStructureToRelStruct_def {r : ℕ} (Y : RelStructure (nArySig r)) :
    relStructureToRelStruct Y = ⟨Y.rel ()⟩ := rfl
@[simp, grind =] lemma mem_relStructureToRelStruct_rel_iff {r : ℕ} (Y : RelStructure (nArySig r))
    (t : Fin r → Y.Carrier) : t ∈ (relStructureToRelStruct Y).rel ↔ t ∈ Y.rel () := Iff.rfl

/-- Exact language correspondence between `finCSPLanguage (nArySig r) Y` and `pcspYes`. -/
theorem mem_finCSPLanguage_iff_mem_pcspYes {r : ℕ} (Y : RelStructure (nArySig r))
    (I : FinCSPInstance (nArySig r)) :
    I ∈ finCSPLanguage (nArySig r) Y ↔
      nAryFinCSPToFinRel r I ∈ pcspYes (relStructureToRelStruct Y) := by
  rw [mem_finCSPLanguage_iff, homomorphic_iff, mem_pcspYes_iff, hasRelHom_iff]
  exact ⟨fun ⟨f⟩ => ⟨f, isRelHom_iff.mpr fun t ht => f.map_rel () ht⟩,
    fun ⟨h, hh⟩ => ⟨⟨h, fun R t ht => by cases R; exact (isRelHom_iff.mp hh) t ht⟩⟩⟩

/-- Complement correspondence between `(finCSPLanguage (nArySig r) Y)ᶜ` and `pcspNo`. -/
theorem mem_compl_finCSPLanguage_iff_mem_pcspNo {r : ℕ}
    (Y : RelStructure (nArySig r)) (I : FinCSPInstance (nArySig r)) :
    I ∈ (finCSPLanguage (nArySig r) Y)ᶜ ↔
      nAryFinCSPToFinRel r I ∈ pcspNo (relStructureToRelStruct Y) := by
  rw [Set.mem_compl_iff, mem_finCSPLanguage_iff_mem_pcspYes, mem_pcspYes_iff, mem_pcspNo_iff]

/-- Polynomial-time promise decidability transfers from `FinRelInstance r`. -/
theorem promiseInP_finCSPLanguage_of_pcsp {r : ℕ} {Y₁ Y₂ : RelStructure (nArySig r)}
    (hP : PromiseInP (encodeFinRelInstance r) (pcspYes (relStructureToRelStruct Y₁))
      (pcspNo (relStructureToRelStruct Y₂))) :
    PromiseInP (encodeFinCSPInstance (nArySig r)) (finCSPLanguage (nArySig r) Y₁)
      (finCSPLanguage (nArySig r) Y₂)ᶜ :=
  hP.of_reducible (polyTimePromiseReducible_iff.mpr ⟨nAryFinCSPToFinRel r,
    computableInPolyTime_nAryFinCSPToFinRel r,
    fun I hI => (mem_finCSPLanguage_iff_mem_pcspYes Y₁ I).mp hI,
    fun I hI => (mem_compl_finCSPLanguage_iff_mem_pcspNo Y₂ I).mp hI⟩)

/-- Promise $\mathrm{NP}$-hardness transfers from `FinRelInstance r` (`1 ≤ r`). -/
theorem isPromiseNPHard_finCSPLanguage_of_pcsp {r : ℕ} (hr : 1 ≤ r)
    {Y₁ Y₂ : RelStructure (nArySig r)}
    (hHard : IsPromiseNPHard (encodeFinRelInstance r) (pcspYes (relStructureToRelStruct Y₁))
      (pcspNo (relStructureToRelStruct Y₂))) :
    IsPromiseNPHard (encodeFinCSPInstance (nArySig r)) (finCSPLanguage (nArySig r) Y₁)
      (finCSPLanguage (nArySig r) Y₂)ᶜ :=
  hHard.of_retract_reducible (polyTimePromiseReducible_iff.mpr ⟨(nAryFinCSPToFinRel r).symm,
      computableInPolyTime_finRelToNAryFinCSP hr,
      fun _ hJ => (mem_finCSPLanguage_iff_mem_pcspYes Y₁ _).mpr (by simpa using hJ),
      fun _ hJ => (mem_compl_finCSPLanguage_iff_mem_pcspNo Y₂ _).mpr (by simpa using hJ)⟩)
    (nAryFinCSPToFinRel r) (nAryFinCSPToFinRel r).symm
    (computableInPolyTime_nAryFinCSPToFinRel r) (computableInPolyTime_finRelToNAryFinCSP hr)
    (nAryFinCSPToFinRel r).left_inv

end PromiseCSPBridge

section FOLMinionBridge

/-- Graded first-order relation symbol family associated to a relational signature `σ`. -/
inductive SigRel (σ : RelSignature.{0}) : ℕ → Type
  | sym (R : σ.Symbol) : SigRel σ (σ.arity R)

/-- First-order relational language corresponding to `σ : RelSignature.{0}`. -/
@[expose] def sigLanguage (σ : RelSignature.{0}) : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, SigRel σ⟩

/-- Every `sigLanguage σ` has no function symbols and is therefore relational. -/
instance instIsRelationalSigLanguage (σ : RelSignature.{0}) : (sigLanguage σ).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Canonical `sigLanguage σ`-structure on `Y.Carrier` for `Y : RelStructure.{0, 0} σ`. -/
@[instance_reducible, expose] def relStructureFOL {σ : RelSignature.{0}}
    (Y : RelStructure.{0, 0} σ) : (sigLanguage σ).Structure Y.Carrier where
  funMap {_} := isEmptyElim
  RelMap {_} R x := match R with | .sym R₀ => x ∈ Y.rel R₀

@[simp, grind =] lemma relStructureFOL_relMap_iff {σ : RelSignature.{0}}
    (Y : RelStructure.{0, 0} σ) (R : σ.Symbol) (x : Fin (σ.arity R) → Y.Carrier) :
    @FirstOrder.Language.Structure.RelMap (sigLanguage σ) Y.Carrier (relStructureFOL Y)
      (σ.arity R) (.sym R) x ↔ x ∈ Y.rel R := Iff.rfl

/-- Polymorphism minion of `Y : RelStructure.{0, 0} σ` viewed in
`PaperLib.FirstOrder.Language.Minion`. -/
@[reducible, expose] def relStructureMinion {σ : RelSignature.{0}} (Y : RelStructure.{0, 0} σ) :
    PaperLib.FirstOrder.Language.Minion :=
  let _ := relStructureFOL Y
  PaperLib.FirstOrder.Language.polymorphismMinion (sigLanguage σ) Y.Carrier Y.Carrier (.refl _ _)

@[reducible] private def polySubtypeToFOL {σ : RelSignature.{0}} (Y : RelStructure.{0, 0} σ)
    {m : ℕ} (f : {f : (Fin m → Y.Carrier) → Y.Carrier // IsPolymorphism Y f}) :
    (relStructureMinion Y).carrier m :=
  let _ := relStructureFOL Y
  ⟨f.1, fun {_} => isEmptyElim, fun {r} R M hM => match r, R with
    | _, .sym R₀ => f.2 R₀ M fun j => hM j⟩

@[reducible] private def polyFOLToSubtype {σ : RelSignature.{0}} (Y : RelStructure.{0, 0} σ)
    {m : ℕ} (φ : (relStructureMinion Y).carrier m) :
    {f : (Fin m → Y.Carrier) → Y.Carrier // IsPolymorphism Y f} :=
  let _ := relStructureFOL Y
  ⟨φ.toFun, fun R₀ M hM => φ.map_rel (SigRel.sym R₀) M fun j => hM j⟩

/-- Canonical equivalence between `MinionHom Y₁ Y₂` and
`PaperLib.FirstOrder.Language.Minion.Hom (relStructureMinion Y₁) (relStructureMinion Y₂)`. -/
def minionHomEquivFOL {σ₁ σ₂ : RelSignature.{0}} (Y₁ : RelStructure.{0, 0} σ₁)
    (Y₂ : RelStructure.{0, 0} σ₂) :
    MinionHom Y₁ Y₂ ≃
      PaperLib.FirstOrder.Language.Minion.Hom (relStructureMinion Y₁) (relStructureMinion Y₂) where
  toFun ξ :=
    { toFun := fun {_} hL φ => polySubtypeToFOL Y₂ (ξ.map hL (polyFOLToSubtype Y₁ φ))
      map_minor := fun hm hn π φ => by
        let _ := relStructureFOL Y₁; let _ := relStructureFOL Y₂
        exact FirstOrder.Language.Hom.ext fun x => congr_fun
          ((Subtype.ext rfl : polyFOLToSubtype Y₁ ((relStructureMinion Y₁).minor π φ) =
            ⟨polMinor (polyFOLToSubtype Y₁ φ).1 π, (polyFOLToSubtype Y₁ φ).2.minor π⟩).symm ▸
            ξ.map_minor hm hn (polyFOLToSubtype Y₁ φ) π) x }
  invFun η :=
    { map := fun {_} hm f => polyFOLToSubtype Y₂ (η.toFun hm (polySubtypeToFOL Y₁ f))
      map_minor := fun hm hn f π => by
        let _ := relStructureFOL Y₁; let _ := relStructureFOL Y₂
        rw [show polySubtypeToFOL Y₁ ⟨polMinor f.1 π, f.2.minor π⟩ =
          (relStructureMinion Y₁).minor π (polySubtypeToFOL Y₁ f) by ext; rfl]
        exact congr_arg FirstOrder.Language.Hom.toFun
          (η.map_minor hm hn π (polySubtypeToFOL Y₁ f)) }
  left_inv ξ := by cases ξ; rfl
  right_inv η := by ext m hm φ; rfl

/-- First-order minion homomorphism witnessing $\mathrm{Pol}(\mathbf{Y}) \to
\mathrm{Pol}(\mathbf{Y}')$. -/
def ex31_folMinionHom_Y_YPrime :
    PaperLib.FirstOrder.Language.Minion.Hom (relStructureMinion ex31StructureY)
      (relStructureMinion ex31StructureYPrime) :=
  minionHomEquivFOL ex31StructureY ex31StructureYPrime ex31_minionHom_Y_YPrime

/-- Example 30 (`ex_Alice_power_of_hard_csp_is_p`): there is no first-order minion homomorphism
$\mathrm{Pol}(\mathbf{Y}^{\to 2}) \to \mathrm{Pol}((\mathbf{Y}')^{\to 2})$. -/
theorem ex31_no_folMinionHom :
    IsEmpty (PaperLib.FirstOrder.Language.Minion.Hom
      (relStructureMinion (alicePower 2 ex31StructureY))
      (relStructureMinion (alicePower 2 ex31StructureYPrime))) :=
  ⟨fun η => ex31_no_minionHom.false ((minionHomEquivFOL _ _).symm η)⟩

end FOLMinionBridge

/-! ## Section 2: Generic `InNP`, Decoding, and Poly-Time Retract Infrastructure -/

section GenericInNPAndRetracts

private lemma getD_flatMap_const (n k : ℕ) (g : ℕ → List Bool) (hg : ∀ u, (g u).length = k)
    {u r : ℕ} (hu : u < n) (hr : r < k) :
    ((List.range n).flatMap g).getD (k * u + r) false = (g u).getD r false := by
  induction n with | zero => omega | succ n ih =>
    have hlen : ((List.range n).flatMap g).length = k * n := by
      rw [List.length_flatMap, List.map_congr_left (fun a _ => hg a), List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hun : u < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; nlinarith),
        ← List.getD_eq_getElem?_getD]; exact ih hun
    · obtain rfl : u = n := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show k * u + r - k * u = r by omega, ← List.getD_eq_getElem?_getD]

private lemma eq_of_length_one {α : Type*} {L : List α} (hlen : L.length = 1)
    {x y : α} (hx : x ∈ L) (hy : y ∈ L) : x = y := by
  rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩; simp_all

private lemma list_range_filter_eq_singleton (k x : ℕ) (hx : x < k) :
    (List.range k).filter (fun c => decide (x = c)) = [x] := by
  induction k with | zero => omega | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hlt : x < k
    · rw [ih hlt, decide_eq_false (by omega)]; simp
    · obtain rfl : x = k := by omega
      rw [List.filter_eq_nil_iff.mpr fun c hc => by
        rw [List.mem_range] at hc; simp [decide_eq_false (by omega : x ≠ c)]]; simp

/-- Generic $\mathrm{NP}$ membership for finite relational template CSPs `finCSPLanguage σ Y`. -/
theorem finCSPLanguage_inNP.{u} (σ : RelSignature.{0}) (Y : RelStructure.{u, 0} σ)
    [Fintype σ.Symbol] [Finite Y.Carrier] :
    InNP (encodeFinCSPInstance σ) (finCSPLanguage σ Y) := by
  classical
  let _ := Fintype.ofFinite Y.Carrier; let k := Fintype.card Y.Carrier
  let e : Y.Carrier ≃ Fin k := Fintype.equivFin Y.Carrier
  let valid (R : σ.Symbol) : List (Fin (σ.arity R) → Fin k) :=
    (Finset.univ.filter fun t : Fin (σ.arity R) → Fin k => (e.symm ∘ t) ∈ Y.rel R).toList
  let enc := encodeProdList (encodeFinCSPInstance σ) (id : List Bool → List Bool)
  have hI : CPT enc (encodeFinCSPInstance σ) Prod.fst := pfst
  have hw : CPT enc (id : List Bool → List Bool) Prod.snd := psnd
  have hbit := pgetD (pfst.comp (pfst.comp hw)) (padd (pmul (pfst.comp psnd) (pconst k)) psnd)
  have huniq := (hI.comp (computableInPolyTime_finCSP_numVerts σ)).forall_lt
    (peq ((pconst k).count_lt hbit) (pconst 1))
  have hrelSym : ∀ R : σ.Symbol, CPT enc encodeBool (fun p : FinCSPInstance σ × List Bool =>
      (List.range (p.1.tuples R).length).all fun m => (valid R).any fun t =>
        (List.finRange (σ.arity R)).all fun i =>
          p.2.getD (((p.1.tuples R)[m]?.map fun u => (u i).1).getD 0 * k + (t i).1) false) :=
    fun R => (hI.comp (computableInPolyTime_finCSP_numTuples σ R)).forall_lt
      (plist_any (valid R) _ fun t _ => plist_all (List.finRange (σ.arity R)) _ fun i _ =>
        pgetD (pfst.comp hw) (padd (pmul (((pfst.comp hI).prodMk psnd).comp
          (computableInPolyTime_finCSP_tupleCoord σ R i)) (pconst k)) (pconst (t i).1)))
  refine inNP_iff.mpr ⟨Polynomial.C k * Polynomial.X, _,
    huniq.and (plist_all (sigSymbolList σ) _ fun R _ => hrelSym R), fun I => ?_⟩
  simp only [mem_finCSPLanguage_iff, homomorphic_iff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    List.any_eq_true, List.mem_finRange, mem_sigSymbolList, true_implies, Function.comp_apply]
  constructor
  · rintro ⟨f⟩
    let g : ℕ → List Bool := fun v => (List.range k).map fun c =>
      if hv : v < I.numVerts then decide ((e (f ⟨v, hv⟩)).1 = c) else false
    have hg : ∀ v, (g v).length = k := fun v => by simp [g]
    let w := (List.range I.numVerts).flatMap g
    have hwlen : w.length = k * I.numVerts := by
      simp [w, List.length_flatMap, List.map_congr_left (fun v _ => hg v), Nat.mul_comm]
    have hwget : ∀ {v c : ℕ} (hv : v < I.numVerts) (hc : c < k),
        w.getD (v * k + c) false = decide ((e (f ⟨v, hv⟩)).1 = c) := fun {v c} hv hc => by
      rw [Nat.mul_comm v k, getD_flatMap_const I.numVerts k g hg hv hc, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hg]; exact hc), Option.getD_some]; simp [g, hv]
    have hVlen : I.numVerts ≤ (encodeFinCSPInstance σ I).length := by
      rw [encodeFinCSPInstance_eq_parts, List.length_append, List.length_append,
        length_encodeUnaryNat]; omega
    refine ⟨w, hwlen ▸ Nat.mul_le_mul_left k hVlen, fun v hv => ?_, fun R m hm => ?_⟩
    · rw [List.filter_congr fun c hc => hwget hv (List.mem_range.mp hc),
        list_range_filter_eq_singleton k _ (e (f ⟨v, hv⟩)).2]; rfl
    · let u := (I.tuples R)[m]; let t : Fin (σ.arity R) → Fin k := fun i => e (f (u i))
      refine ⟨t, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t, by
        rw [show (e.symm ∘ t) = f ∘ u from funext fun i => e.symm_apply_apply _]
        exact f.map_rel R (List.getElem_mem hm)⟩), fun i => ?_⟩
      rw [List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some, hwget (u i).2 (t i).2]
      simp [t, u]
  · rintro ⟨w, _, huniq_w, hrel_w⟩
    have hv_ex : ∀ v : Fin I.numVerts, ∃ c : ℕ, c < k ∧ w.getD (v.1 * k + c) false = true :=
      fun v => by
        have hlen := huniq_w v.1 v.2
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil ((List.range k).filter fun i =>
          w.getD (v.1 * k + i) false) fun h => by rw [h] at hlen; simp at hlen
        rw [List.mem_filter, List.mem_range] at hc; exact ⟨c, hc⟩
    let col : Fin I.numVerts → Fin k := fun v =>
      ⟨Classical.choose (hv_ex v), (Classical.choose_spec (hv_ex v)).1⟩
    have hcol_uniq : ∀ (v : Fin I.numVerts) (c : Fin k),
        w.getD (v.1 * k + c.1) false = true → c = col v := fun v c hc => Fin.ext
      (eq_of_length_one (huniq_w v.1 v.2) (List.mem_filter.mpr ⟨List.mem_range.mpr c.2, hc⟩)
        (List.mem_filter.mpr ⟨List.mem_range.mpr (col v).2, (Classical.choose_spec (hv_ex v)).2⟩))
    refine ⟨⟨fun v => e.symm (col v), fun R u hu => ?_⟩⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((I.mem_toRelStructure_rel_iff R u).mp hu)
    obtain ⟨t, ht_mem, ht_w⟩ := hrel_w R m hm
    have heq : ((fun v : I.toRelStructure.Carrier => e.symm (col v)) ∘ (I.tuples R)[m]) =
        e.symm ∘ t := funext fun i => by
      have hwi := ht_w i; rw [List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some] at hwi
      exact congrArg e.symm (hcol_uniq ((I.tuples R)[m] i) (t i) hwi).symm
    change (fun v : I.toRelStructure.Carrier => e.symm (col v)) ∘ (I.tuples R)[m] ∈ Y.rel R
    rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_toList.mp ht_mem)).2

private noncomputable def symIdx (σ : RelSignature.{0}) [Fintype σ.Symbol] (R : σ.Symbol) : ℕ :=
  let _ := Classical.decEq σ.Symbol; (sigSymbolList σ).idxOf R
private lemma symIdx_lt_length (σ : RelSignature.{0}) [Fintype σ.Symbol] (R : σ.Symbol) :
    symIdx σ R < (sigSymbolList σ).length :=
  let _ := Classical.decEq σ.Symbol; List.idxOf_lt_length_iff.mpr (mem_sigSymbolList σ R)
private lemma getElem_symIdx (σ : RelSignature.{0}) [Fintype σ.Symbol] (R : σ.Symbol) :
    (sigSymbolList σ)[symIdx σ R]'(symIdx_lt_length σ R) = R :=
  let _ := Classical.decEq σ.Symbol; List.getElem_idxOf (symIdx_lt_length σ R)
private lemma nthUnaryToken_finCSP (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (I : FinCSPInstance σ) (n : ℕ) : nthUnaryToken (encodeFinCSPInstance σ I) n =
      (finCSPTokenList σ (sigSymbolList σ) I).getD n 0 := by
  rw [encodeFinCSPInstance_def, show ∀ ts : List ℕ, ts.flatMap unaryNatBits =
    ts.flatMap encodeUnaryNat from fun _ => rfl, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma nthUnaryToken_encodeFinCSPInstance_coord (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (I : FinCSPInstance σ) (R : σ.Symbol) {m : ℕ} (hm : m < (I.tuples R).length)
    (i : Fin (σ.arity R)) :
    let syms := sigSymbolList σ
    let preLen := ((syms.take (symIdx σ R)).map fun R' => (I.tuples R').length * σ.arity R').sum
    nthUnaryToken (encodeFinCSPInstance σ I) (1 + syms.length + preLen + m * σ.arity R + i.1) =
      (((I.tuples R)[m]'hm) i).1 := by
  intro syms preLen; have hsplit := list_split_at_getElem syms (symIdx_lt_length σ R)
  rw [getElem_symIdx σ R] at hsplit
  rw [nthUnaryToken_finCSP, finCSPTokenList_def, show 1 + syms.length + preLen + m * σ.arity R +
      i.1 = (syms.length + (preLen + m * σ.arity R + i.1)) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by simp [syms]), List.length_map,
    show syms.length + (preLen + m * σ.arity R + i.1) - syms.length =
      preLen + (m * σ.arity R + i.1) by omega]
  let rowFn (R' : σ.Symbol) :=
    (I.tuples R').flatMap fun t => (List.finRange (σ.arity R')).map fun j => (t j).1
  have hflat : syms.flatMap rowFn = (syms.take (symIdx σ R)).flatMap rowFn ++
      (rowFn R ++ (syms.drop (symIdx σ R + 1)).flatMap rowFn) := by
    conv_lhs => rw [hsplit]; rw [List.flatMap_append, List.flatMap_cons]
  rw [hflat, List.getD_append_right _ _ _ _ (by rw [length_flatMap_finCSP_syms]; omega),
    length_flatMap_finCSP_syms, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by rw [length_flatMap_finCSP_tuples]; nlinarith [i.2]),
    flatMap_finCSP_tupleCoord_getD, List.getElem?_eq_getElem hm]; rfl

/-- Total polynomial-time decoder `List Bool → FinCSPInstance σ` inverting
`encodeFinCSPInstance σ` for every finite signature `σ`. -/
noncomputable def decodeFinCSPInstance (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (bs : List Bool) : FinCSPInstance σ where
  numVerts := nthUnaryToken bs 0
  tuples R :=
    let syms := sigSymbolList σ; let V := nthUnaryToken bs 0
    let cnt : σ.Symbol → ℕ := fun R' => nthUnaryToken bs (1 + symIdx σ R')
    let off := 1 + syms.length + ((syms.take (symIdx σ R)).map fun R' => cnt R' * σ.arity R').sum
    if hV : 0 < V then (List.range (cnt R)).map fun m i =>
      ⟨min (nthUnaryToken bs (off + m * σ.arity R + i.1)) (V - 1), by omega⟩ else []

private lemma decodeFinCSPInstance_coord_getD (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (bs : List Bool) (R : σ.Symbol) (m : ℕ) (i : Fin (σ.arity R)) :
    (((decodeFinCSPInstance σ bs).tuples R)[m]?.map fun t => (t i).1).getD 0 =
      let syms := sigSymbolList σ; let V := nthUnaryToken bs 0
      let cnt := fun R' => nthUnaryToken bs (1 + symIdx σ R')
      if 0 < V ∧ m < cnt R then min (nthUnaryToken bs (1 + syms.length +
        ((syms.take (symIdx σ R)).map fun R' => cnt R' * σ.arity R').sum +
        m * σ.arity R + i.1)) (V - 1) else 0 := by
  dsimp only [decodeFinCSPInstance]; by_cases hV : 0 < nthUnaryToken bs 0
  · simp only [hV, ↓reduceDIte, true_and]
    change (Option.map (fun t : Fin (σ.arity R) → Fin (nthUnaryToken bs 0) => (t i).1)
      ((List.map _ (List.range _))[m]?)).getD 0 = _
    by_cases hm : m < nthUnaryToken bs (1 + symIdx σ R)
    · rw [List.getElem?_map, List.getElem?_range hm]; simp [hm]
    · rw [List.getElem?_eq_none (by simp; omega)]; simp [hm]
  · simp only [hV, false_and, ↓reduceIte, ↓reduceDIte]
    change (Option.map (fun t : Fin (σ.arity R) → Fin (nthUnaryToken bs 0) => (t i).1)
      (([] : List (Fin (σ.arity R) → Fin (nthUnaryToken bs 0)))[m]?)).getD 0 = 0
    rw [List.getElem?_eq_none (by simp)]; rfl

/-- Exact left-inverse property `decodeFinCSPInstance σ (encodeFinCSPInstance σ I) = I`. -/
@[simp, grind =] theorem decodeFinCSPInstance_encodeFinCSPInstance (σ : RelSignature.{0})
    [Fintype σ.Symbol] [∀ R : σ.Symbol, NeZero (σ.arity R)] (I : FinCSPInstance σ) :
    decodeFinCSPInstance σ (encodeFinCSPInstance σ I) = I := by
  let bs := encodeFinCSPInstance σ I; let syms := sigSymbolList σ
  have hV : nthUnaryToken bs 0 = I.numVerts := by
    rw [show bs = encodeFinCSPInstance σ I from rfl, nthUnaryToken_finCSP, finCSPTokenList_def]; rfl
  let cnt : σ.Symbol → ℕ := fun R => nthUnaryToken bs (1 + symIdx σ R)
  have hcnt : ∀ R : σ.Symbol, cnt R = (I.tuples R).length := fun R => by
    have hk := symIdx_lt_length σ R; dsimp only [cnt]
    rw [show bs = encodeFinCSPInstance σ I from rfl, nthUnaryToken_finCSP, finCSPTokenList_def,
      show 1 + symIdx σ R = symIdx σ R + 1 by omega, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by simp [hk]), List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, getElem_symIdx σ R]; rfl
  dsimp only [decodeFinCSPInstance]; refine FinCSPInstance.ext hV ?_
  suffices hheq : ∀ (V₀ : ℕ) (_ : V₀ = I.numVerts), (fun R : σ.Symbol => if _ : 0 < V₀ then
      (List.range (cnt R)).map fun m (i : Fin (σ.arity R)) =>
        (⟨min (nthUnaryToken bs (1 + syms.length + ((syms.take (symIdx σ R)).map fun R' =>
          cnt R' * σ.arity R').sum + m * σ.arity R + i.1)) (V₀ - 1), by omega⟩ : Fin V₀)
      else []) ≍ I.tuples from hheq _ hV
  rintro V₀ rfl; rw [heq_eq_eq]; funext R; by_cases hpos : 0 < I.numVerts
  · simp only [hpos, ↓reduceDIte]
    refine List.ext_getElem (by simp [hcnt R]) fun m _ hm2 => ?_
    simp only [List.getElem_map, List.getElem_range]; ext i; simp only
    rw [congrArg List.sum (List.map_congr_left fun R' _ => by rw [hcnt R']),
      nthUnaryToken_encodeFinCSPInstance_coord σ I R hm2 i]
    exact Nat.min_eq_left (by have := (((I.tuples R)[m]'hm2) i).2; omega)
  · simp only [hpos, ↓reduceDIte]; rcases I.tuples R with _ | ⟨t, _⟩
    · rfl
    · exact absurd (t ⟨0, NeZero.pos (σ.arity R)⟩).2 (by omega)

/-- `decodeFinCSPInstance σ` is computable in polynomial time. -/
theorem computableInPolyTime_decodeFinCSPInstance (σ : RelSignature.{0}) [Fintype σ.Symbol] :
    ComputableInPolyTime (id : List Bool → List Bool) (encodeFinCSPInstance σ)
      (decodeFinCSPInstance σ) := by
  let eid := (id : List Bool → List Bool); let syms := sigSymbolList σ
  have hid := computableInPolyTime_id eid
  have hV : CPT eid unaryUnit (fun bs => nthUnaryToken bs 0) :=
    (hid.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken
  have hcond := plt (pconst (ea := eid) (eb := unaryUnit) 0) hV
  have hcnt : ∀ R : σ.Symbol, CPT eid unaryUnit (fun bs => nthUnaryToken bs (1 + symIdx σ R)) :=
    fun R => (hid.prodMk (pconst (1 + symIdx σ R))).comp computableInPolyTime_nthUnaryToken
  have hoff : ∀ pre : List σ.Symbol, CPT eid unaryUnit (fun bs => 1 + syms.length +
      (pre.map fun R' => nthUnaryToken bs (1 + symIdx σ R') * σ.arity R').sum) := by
    intro pre; induction pre with
    | nil => exact (pconst (ea := eid) (1 + syms.length)).of_eq fun _ => by simp
    | cons R' _ ih =>
      exact (padd ih (pmul (hcnt R') (pconst (σ.arity R')))).of_eq fun bs => by
        simp only [List.map_cons, List.sum_cons]; omega
  refine computableInPolyTime_finCSP_of_components σ (decodeFinCSPInstance σ) hV
    (fun R => (ComputableInPolyTime.ite hcond (hcnt R) (pconst 0)).of_eq fun bs => by
      dsimp only [decodeFinCSPInstance]; by_cases h : 0 < nthUnaryToken bs 0 <;> simp [h])
    fun R i => ?_
  have htok_P := ((pfst (eb := unaryUnit)).comp hid |>.prodMk (padd (padd ((pfst
    (eb := unaryUnit)).comp (hoff (syms.take (symIdx σ R)))) (pmul psnd (pconst (σ.arity R))))
    (pconst i.1))).comp computableInPolyTime_nthUnaryToken
  have hV1_P := psub ((pfst (eb := unaryUnit)).comp hV) (pconst 1)
  exact (ComputableInPolyTime.ite ((pfst.comp hcond).and (plt psnd (pfst.comp (hcnt R))))
      (ComputableInPolyTime.ite (ple htok_P hV1_P) htok_P hV1_P) (pconst 0)).of_eq fun ⟨bs, m⟩ => by
    rw [decodeFinCSPInstance_coord_getD]; by_cases hV0 : 0 < nthUnaryToken bs 0 <;>
      by_cases hm : m < nthUnaryToken bs (1 + symIdx σ R) <;> simp [hV0, hm, syms, Nat.min_def]

private lemma isNPHard_finCSP_of_bitRetract {α : Type} {eα : α → List Bool} {K : Set α}
    (hK : IsNPHard eα K) (σ : RelSignature.{0}) [Fintype σ.Symbol]
    [∀ R : σ.Symbol, NeZero (σ.arity R)] {L : Set (FinCSPInstance σ)}
    (hRed : PolyTimeManyOneReducible eα (encodeFinCSPInstance σ) K L)
    (emb : List Bool → α) (ret : α → List Bool)
    (hEmb : CPT (id : List Bool → List Bool) eα emb) (hRet : CPT eα id ret)
    (hInv : ∀ bs, ret (emb bs) = bs) : IsNPHard (encodeFinCSPInstance σ) L :=
  hK.of_retract_manyOneReducible hRed _ _
    (((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl).comp hEmb)
    (hRet.comp (computableInPolyTime_decodeFinCSPInstance σ)) fun I => by
      dsimp only [Function.comp_apply]; rw [hInv, decodeFinCSPInstance_encodeFinCSPInstance]

/-- Embeds any bit string `bs : List Bool` into `MNAE3SATInstance` over 2 variables. -/
@[expose] def embedBitsToMNAE3 (bs : List Bool) : MNAE3SATInstance where
  numVars := 2; clauses := bs.map fun b => (0, 0, if b then 1 else 0)

/-- Retracts `MNAE3SATInstance` back to `List Bool` by reading the third coordinate's `1`-bit. -/
@[expose] def retractMNAE3ToBits (Φ : MNAE3SATInstance) : List Bool :=
  Φ.clauses.map fun c => decide (c.2.2.1 = 1)

@[simp, grind =] theorem retractMNAE3ToBits_embedBitsToMNAE3 (bs : List Bool) :
    retractMNAE3ToBits (embedBitsToMNAE3 bs) = bs := by
  simp only [retractMNAE3ToBits, embedBitsToMNAE3, List.map_map]; conv_rhs => rw [← List.map_id bs]
  exact List.map_congr_left fun b _ => by cases b <;> rfl

/-- `embedBitsToMNAE3` is computable in polynomial time. -/
theorem computableInPolyTime_embedBitsToMNAE3 :
    ComputableInPolyTime (id : List Bool → List Bool) encodeMNAE3 embedBitsToMNAE3 := by
  let eid := (id : List Bool → List Bool)
  have hchunk := ComputableInPolyTime.ite (pgetD pfst psnd)
    (pconst (eb := eid) [false, false, true, false]) (pconst (eb := eid) [false, false, false])
  refine (papp (pconst (eb := eid) (encodeUnaryNat 2))
    ((computableInPolyTime_length eid).build_flatMap_bool hchunk)).of_encode_eq fun bs => ?_
  rw [encodeMNAE3_def, embedBitsToMNAE3]; dsimp only [eid, id_eq]; congr 1; rw [List.flatMap_map]
  have h0 : encodeUnaryNat 0 = [false] := by rw [encodeUnaryNat_def]; rfl
  have h1 : encodeUnaryNat 1 = [true, false] := by rw [encodeUnaryNat_def]; rfl
  trans bs.flatMap fun b => if b then [false, false, true, false] else [false, false, false]
  · exact List.flatMap_congr fun a _ => by cases a <;> simp [h0, h1]
  · rw [← flatMap_range_getElem?_eq bs
      (fun b => if b then [false, false, true, false] else [false, false, false])
      [false, false, false]]
    exact List.flatMap_congr fun m _ => by
      cases h : bs[m]? <;> simp [List.getD_eq_getElem?_getD, h]

/-- `retractMNAE3ToBits` is computable in polynomial time. -/
theorem computableInPolyTime_retractMNAE3ToBits :
    ComputableInPolyTime encodeMNAE3 (id : List Bool → List Bool) retractMNAE3ToBits := by
  refine (computableInPolyTime_numClauses_mnae3.build_bool_list
    (peq computableInPolyTime_clauseVar3_mnae3 (pconst 1))).of_eq fun Φ => ?_
  refine List.ext_getElem (by simp [retractMNAE3ToBits]) fun m hm _ => ?_
  simp only [List.length_map, List.length_range] at hm
  simp [retractMNAE3ToBits, List.getElem?_eq_getElem hm]

/-- Cross-encoding $\mathrm{NP}$-hardness transfer from `mnae3SATLanguage` to `FinCSPInstance σ`. -/
theorem isNPHard_finCSP_of_mnae3_reducible (σ : RelSignature.{0}) [Fintype σ.Symbol]
    [∀ R : σ.Symbol, NeZero (σ.arity R)] {L : Set (FinCSPInstance σ)}
    (hRed : PolyTimeManyOneReducible encodeMNAE3 (encodeFinCSPInstance σ) mnae3SATLanguage L) :
    IsNPHard (encodeFinCSPInstance σ) L :=
  isNPHard_finCSP_of_bitRetract isNPHard_mnae3SATLanguage σ hRed embedBitsToMNAE3
    retractMNAE3ToBits computableInPolyTime_embedBitsToMNAE3 computableInPolyTime_retractMNAE3ToBits
    retractMNAE3ToBits_embedBitsToMNAE3

/-- `SimpleGraph.encodeFinGraph` is computable in polynomial time under its own encoding. -/
lemma computableInPolyTime_finGraph_encode :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl

/-- Extracting the vertex count `I.1` from `SimpleGraph.encodeFinGraph I` is computable in
polynomial time. -/
lemma computableInPolyTime_finGraph_numVerts :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph => I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I => by
      dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Reading bit `i.1 * I.1 + j.1` of `SimpleGraph.encodeFinGraph I` decides `I.2.Adj i j`. -/
lemma encodeFinGraph_getD (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a => (List.finRange I.1).map fun b => decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ => by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (idx : ℕ) (hidx : idx < L.length),
      (L.flatMap f).getD (idx * I.1 + j.1) false = (f (L[idx]'hidx)).getD j.1 false := by
    intro L; induction L with | nil => intro _ hidx; cases hidx | cons a _ ih =>
      intro idx hidx; cases idx with
      | zero => simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
                rw [List.getD_append _ _ _ _ (by rw [hlen]; exact j.2)]
      | succ idx =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen,
          show (idx + 1) * I.1 + j.1 - I.1 = idx * I.1 + j.1 by rw [Nat.add_one_mul]; omega]
        exact ih idx (Nat.lt_of_succ_lt_succ hidx)
  rw [SimpleGraph.encodeFinGraph_def I, haux (List.finRange I.1) i.1 (by simp),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.2),
    Option.getD_some]; simp [f]

/-- Reading bit `idx < I.1 * I.1` of `SimpleGraph.encodeFinGraph I` decides adjacency of
`(idx / I.1, idx % I.1)`. -/
lemma getD_encodeFinGraph_eq_decide (I : SimpleGraph.FinGraph) {idx : ℕ}
    (hidx : idx < I.1 * I.1) : (SimpleGraph.encodeFinGraph I).getD idx false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
        ⟨idx % I.1, Nat.mod_lt idx (Nat.pos_of_ne_zero fun h => by simp [h] at hidx)⟩) := by
  have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
  let i : Fin I.1 := ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
  let j : Fin I.1 := ⟨idx % I.1, Nat.mod_lt idx hpos⟩
  simpa only [show i.1 * I.1 + j.1 = idx by
    dsimp [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx I.1] using encodeFinGraph_getD I i j

/-- Embeds any bit string `bs : List Bool` as a simple graph on `bs.length + 1` vertices. -/
@[expose] def embedBitsToFinGraph (bs : List Bool) : SimpleGraph.FinGraph where
  fst := bs.length + 1
  snd :=
    { Adj := fun u v => (u.1 = 0 ∧ 0 < v.1 ∧ bs.getD (v.1 - 1) false = true) ∨
        (v.1 = 0 ∧ 0 < u.1 ∧ bs.getD (u.1 - 1) false = true)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by rcases h with ⟨h0, hp, _⟩ | ⟨h0, hp, _⟩ <;> omega⟩ }

/-- Retracts `SimpleGraph.FinGraph` back to `List Bool` by reading row `0`. -/
noncomputable def retractFinGraphToBits (I : SimpleGraph.FinGraph) : List Bool :=
  (List.range (I.1 - 1)).map fun k => (SimpleGraph.encodeFinGraph I).getD (k + 1) false

@[simp, grind =] theorem retractFinGraphToBits_embedBitsToFinGraph (bs : List Bool) :
    retractFinGraphToBits (embedBitsToFinGraph bs) = bs := by
  classical
  let I := embedBitsToFinGraph bs
  refine List.ext_getElem (by simp [retractFinGraphToBits, embedBitsToFinGraph]) fun k _ hk2 => ?_
  simp only [retractFinGraphToBits, List.getElem_map, List.getElem_range]
  have hg := encodeFinGraph_getD I ⟨0, by simp [I, embedBitsToFinGraph]⟩
    ⟨k + 1, by simp [I, embedBitsToFinGraph]; omega⟩
  simp only [Nat.zero_mul, Nat.zero_add] at hg; rw [hg]; apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change ((0 = 0 ∧ 0 < k + 1 ∧ bs.getD (k + 1 - 1) false = true) ∨
      (k + 1 = 0 ∧ 0 < 0 ∧ bs.getD (0 - 1) false = true)) ↔ bs[k] = true
  simp [List.getD_eq_getElem?_getD, hk2]

/-- `embedBitsToFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_embedBitsToFinGraph :
    ComputableInPolyTime (id : List Bool → List Bool) SimpleGraph.encodeFinGraph
      embedBitsToFinGraph := by
  let eid := (id : List Bool → List Bool); let encP := encodeProdList eid unaryUnit
  have hN0 := (computableInPolyTime_length eid).comp computableInPolyTime_succ_unary
  have hN : CPT encP unaryUnit (fun p : List Bool × ℕ => p.1.length + 1) := pfst.comp hN0
  have hu := pdiv psnd hN; have hv := pmod psnd hN
  have h0u := (peq hu (pconst 0)).and ((plt (pconst 0) hv).and (pgetD pfst (psub hv (pconst 1))))
  have h0v := (peq hv (pconst 0)).and ((plt (pconst 0) hu).and (pgetD pfst (psub hu (pconst 1))))
  refine ((pmul hN0 hN0).build_bool_list (h0u.or h0v)).of_encode_eq fun bs => ?_
  classical
  let I := embedBitsToFinGraph bs; have hI1 : I.1 = bs.length + 1 := rfl
  refine List.ext_getElem (by simp [SimpleGraph.length_encodeFinGraph]; rfl) fun idx hidx1 _ => ?_
  rw [SimpleGraph.length_encodeFinGraph, hI1] at hidx1
  let u : Fin I.1 := ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx1⟩
  let v : Fin I.1 := ⟨idx % I.1, Nat.mod_lt idx (by rw [hI1]; omega)⟩
  have hget := encodeFinGraph_getD I u v
  rw [show u.1 * I.1 + v.1 = idx by dsimp [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx I.1,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [SimpleGraph.length_encodeFinGraph, hI1]; exact hidx1),
    Option.getD_some] at hget
  rw [hget, List.getElem_map, List.getElem_range]; apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]; rfl

/-- `retractFinGraphToBits` is computable in polynomial time. -/
theorem computableInPolyTime_retractFinGraphToBits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      retractFinGraphToBits :=
  (psub computableInPolyTime_finGraph_numVerts (pconst 1)).build_bool_list
    (pgetD (pfst.comp computableInPolyTime_finGraph_encode) (padd psnd (pconst 1)))

/-- Cross-encoding $\mathrm{NP}$-hardness transfer from `kColorableLanguage k` (`3 ≤ k`). -/
theorem isNPHard_finCSP_of_kColorable_reducible (σ : RelSignature.{0}) [Fintype σ.Symbol]
    [∀ R : σ.Symbol, NeZero (σ.arity R)] {k : ℕ} (hk : 3 ≤ k) {L : Set (FinCSPInstance σ)}
    (hRed : PolyTimeManyOneReducible SimpleGraph.encodeFinGraph (encodeFinCSPInstance σ)
      (kColorableLanguage k) L) :
    IsNPHard (encodeFinCSPInstance σ) L :=
  isNPHard_finCSP_of_bitRetract (kColorableLanguage_isNPHard hk) σ hRed embedBitsToFinGraph
    retractFinGraphToBits computableInPolyTime_embedBitsToFinGraph
    computableInPolyTime_retractFinGraphToBits retractFinGraphToBits_embedBitsToFinGraph

/-- Cross-encoding $\mathrm{NP}$-hardness transfer from `threeColorableLanguage`. -/
theorem isNPHard_finCSP_of_threeColorable_reducible (σ : RelSignature.{0}) [Fintype σ.Symbol]
    [∀ R : σ.Symbol, NeZero (σ.arity R)] {L : Set (FinCSPInstance σ)}
    (hRed : PolyTimeManyOneReducible SimpleGraph.encodeFinGraph (encodeFinCSPInstance σ)
      threeColorableLanguage L) :
    IsNPHard (encodeFinCSPInstance σ) L := by
  rw [← kColorableLanguage_three_eq] at hRed
  exact isNPHard_finCSP_of_kColorable_reducible σ (le_refl 3) hRed

end GenericInNPAndRetracts

end Papers.arxiv_2503_23206
