module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.ThreePartition.Defs
public import Papers.arxiv_2508_05863.ComplexityDefs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.NormNum

/-!
# Unary Encoding and Polynomial-Time List Builders for BFEP Decision Instances

Defines the injective unary encoding `encodeUnaryBFEPDecision` of `BFEPDecisionInstance` together
with the flattening-injectivity helpers and polynomial-time unary list-encoding lemmas used in the
strong NP-hardness reductions.

## Main declarations

- `encodeUnaryBFEPDecision`, `encodeUnaryBFEPDecision_def`, `encodeUnaryBFEPDecision_injective`.
- `computableInPolyTime_of_encode_eq`, `computableInPolyTime_encodeUnaryNat`.
- `computableInPolyTime_encodeUnaryNatList_map`,
  `computableInPolyTime_encodeUnaryNatList_replicate`,
  `computableInPolyTime_append_bool`, `computableInPolyTime_toBFEPDecision`.

## Source correspondence

- `main_revision_arxiv.tex:355-357` (Remark 3.1): polynomial-time
  unary encoding of BFEP decision instances for strong NP-hardness reductions.
-/

public section

namespace Papers.arxiv_2508_05863

open Computability

/-! ### Flattening Injectivity and Unary Encoding of `BFEPDecisionInstance` -/

namespace BFEPDecisionInstance

private lemma map_finRange_injective {n : ℕ} {β : Type*} {f g : Fin n → β}
    (h : (List.finRange n).map f = (List.finRange n).map g) : f = g := by
  funext i
  have hi := congrArg (fun L ↦ L[i.1]?) h
  have hlt1 : i.1 < ((List.finRange n).map f).length := by simp
  have hlt2 : i.1 < ((List.finRange n).map g).length := by simp
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hi
  simpa [List.getElem_map, List.getElem_finRange] using hi

private lemma flatMap_eq_of_length_eq {α β : Type*} {L : List α} {f g : α → List β}
    (hlen : ∀ a ∈ L, (f a).length = (g a).length)
    (heq : L.flatMap f = L.flatMap g) : ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => intro a ha; cases ha
  | cons a t ih =>
    simp only [List.flatMap_cons] at heq
    obtain ⟨hhead, htail⟩ := List.append_inj heq (hlen a (List.mem_cons_self ..))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hhead
    · exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem _ hy)) htail x hxt

private lemma flatMap_finRange_eq {n : ℕ} {β : Type*} {f g : Fin n → List β}
    (hlen : ∀ i, (f i).length = (g i).length)
    (heq : (List.finRange n).flatMap f = (List.finRange n).flatMap g) :
    ∀ i, f i = g i := fun i ↦
  flatMap_eq_of_length_eq (fun a _ ↦ hlen a) heq i (List.mem_finRange i)

private lemma length_flattenStrategicState {R B I J K : ℕ}
    (x : StrategicState (Fin R) (Fin B) (Fin I) (Fin J) (Fin K)) :
    (flattenStrategicState x).length = I * K + J + R * B + R + R := by
  simp [flattenStrategicState_def, List.length_flatMap]; omega

private lemma flattenStrategicState_injective {R B I J K : ℕ} :
    Function.Injective
      (flattenStrategicState (R := R) (B := B) (I := I) (J := J) (K := K)) := by
  intro x y h
  simp only [flattenStrategicState_def] at h
  obtain ⟨h1234, h5⟩ := List.append_inj h (by simp [List.length_flatMap])
  obtain ⟨h123, h4⟩ := List.append_inj h1234 (by simp [List.length_flatMap])
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp [List.length_flatMap])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [List.length_flatMap])
  have hdC := flatMap_finRange_eq (fun _ ↦ by simp) h1
  have hdB := flatMap_finRange_eq (fun _ ↦ by simp) h3
  ext i k
  · exact congrFun (map_finRange_injective (hdC i)) k
  · exact congrFun (map_finRange_injective h2) i
  · exact congrFun (map_finRange_injective (hdB i)) k
  · exact congrFun (map_finRange_injective h4) i
  · exact congrFun (map_finRange_injective h5) i

private lemma length_flattenStrategicIdxFn {R B I J K : ℕ}
    (f : StrategicIdx (Fin R) (Fin B) (Fin I) (Fin J) (Fin K) → ℕ) :
    (flattenStrategicIdxFn f).length = I * K + J + R * B + R + R := by
  simp [flattenStrategicIdxFn_def, List.length_flatMap]; omega

private lemma flattenStrategicIdxFn_injective {R B I J K : ℕ} :
    Function.Injective
      (flattenStrategicIdxFn (R := R) (B := B) (I := I) (J := J) (K := K)) := by
  intro f g h
  simp only [flattenStrategicIdxFn_def] at h
  obtain ⟨h1234, h5⟩ := List.append_inj h (by simp [List.length_flatMap])
  obtain ⟨h123, h4⟩ := List.append_inj h1234 (by simp [List.length_flatMap])
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp [List.length_flatMap])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [List.length_flatMap])
  have h1' := flatMap_finRange_eq (fun _ ↦ by simp) h1
  have h3' := flatMap_finRange_eq (fun _ ↦ by simp) h3
  funext idx
  rcases idx with ⟨i, k⟩ | j | ⟨r, b⟩ | r | r
  · exact congrFun (map_finRange_injective (h1' i)) k
  · exact congrFun (map_finRange_injective h2) j
  · exact congrFun (map_finRange_injective (h3' r)) b
  · exact congrFun (map_finRange_injective h4) r
  · exact congrFun (map_finRange_injective h5) r

end BFEPDecisionInstance

/-- Unary encoding of a `BFEPDecisionInstance` pairing its unary-encoded integer parameter list
with its Boolean terminal-incidence table. -/
def encodeUnaryBFEPDecision (d : BFEPDecisionInstance) : List (Bool ⊕ Bool) :=
  encodeProdList encodeUnaryNatList (id : List Bool → List Bool) (d.toNatList, d.toBits)

lemma encodeUnaryBFEPDecision_def (d : BFEPDecisionInstance) :
    encodeUnaryBFEPDecision d =
      encodeProdList encodeUnaryNatList (id : List Bool → List Bool) (d.toNatList, d.toBits) :=
  by rfl

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [encodeProdList_apply] at h
  have h1 := congrArg (List.filterMap fun s : αΓ ⊕ βΓ ↦
    match s with | .inl x => some x | .inr _ => none) h
  have h2 := congrArg (List.filterMap fun s : αΓ ⊕ βΓ ↦
    match s with | .inl _ => none | .inr y => some y) h
  simp only [List.filterMap_append, List.filterMap_map] at h1 h2
  exact Prod.ext (ha (by simpa using h1)) (hb (by simpa using h2))

/-- `encodeUnaryBFEPDecision` is injective on all `BFEPDecisionInstance` values. -/
theorem encodeUnaryBFEPDecision_injective : Function.Injective encodeUnaryBFEPDecision := by
  intro d₁ d₂ h
  have hpair := encodeProdList_injective encodeUnaryNatList_injective Function.injective_id h
  have hnats : d₁.toNatList = d₂.toNatList := congrArg Prod.fst hpair
  have hbits : d₁.toBits = d₂.toBits := congrArg Prod.snd hpair
  clear h hpair
  cases d₁ with
  | mk P₁ T₁ R₁ B₁ I₁ J₁ K₁ ρ₁ bnd₁ cap₁ term₁ ct₁ dem₁ x0₁ bud₁ beb₁ ret₁ dcap₁ tcap₁ iw₁ mw₁
      sc₁ ic₁ cc₁ orc₁ cvc₁ =>
    cases d₂ with
    | mk P₂ T₂ R₂ B₂ I₂ J₂ K₂ ρ₂ bnd₂ cap₂ term₂ ct₂ dem₂ x0₂ bud₂ beb₂ ret₂ dcap₂ tcap₂ iw₂ mw₂
        sc₂ ic₂ cc₂ orc₂ cvc₂ =>
      simp only [BFEPDecisionInstance.toNatList_def, List.append_assoc, List.cons_append,
        List.nil_append, List.cons.injEq] at hnats
      rcases hnats with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnats⟩
      obtain ⟨hcap, hnats⟩ := List.append_inj hnats (by simp)
      have hcapEq : cap₁ = cap₂ := BFEPDecisionInstance.map_finRange_injective hcap
      subst hcapEq
      obtain ⟨hct, hnats⟩ := List.append_inj hnats (by simp [List.length_flatMap])
      obtain ⟨hdem, hnats⟩ := List.append_inj hnats (by simp [List.length_flatMap])
      obtain ⟨hx0, hnats⟩ := List.append_inj hnats
        (by simp [BFEPDecisionInstance.length_flattenStrategicState])
      obtain ⟨hbud, hnats⟩ := List.append_inj hnats (by simp)
      obtain ⟨hbeb, hnats⟩ := List.append_inj hnats (by simp)
      obtain ⟨hret, hnats⟩ := List.append_inj hnats (by simp)
      obtain ⟨hdcap, hnats⟩ := List.append_inj hnats (by simp)
      obtain ⟨htcap, hnats⟩ := List.append_inj hnats (by simp)
      obtain ⟨hiw, hnats⟩ := List.append_inj hnats
        (by simp [List.length_flatMap, BFEPDecisionInstance.length_flattenStrategicIdxFn])
      obtain ⟨hmw, hnats⟩ := List.append_inj hnats
        (by simp [List.length_flatMap, BFEPDecisionInstance.length_flattenStrategicIdxFn])
      obtain ⟨hsc, hnats⟩ := List.append_inj hnats (by simp [List.length_flatMap])
      obtain ⟨hic, hnats⟩ := List.append_inj hnats (by simp [List.length_flatMap])
      obtain ⟨hcc, hnats⟩ := List.append_inj hnats (by simp [List.length_flatMap])
      obtain ⟨horc, hcvc⟩ := List.append_inj hnats (by simp [List.length_flatMap])
      have htermEq : term₁ = term₂ := by
        simp only [BFEPDecisionInstance.toBits_def] at hbits
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) hbits
        funext r; ext j
        simpa [decide_eq_decide] using
          congrFun (BFEPDecisionInstance.map_finRange_injective (h1 r)) j
      have hctEq : ct₁ = ct₂ := by
        funext r b i k s
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) hct r
        have h2 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h1 b
        have h3 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h2 i
        have h4 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) h3 k
        exact congrFun (BFEPDecisionInstance.map_finRange_injective h4) s
      have hdemEq : dem₁ = dem₂ := by
        funext p r t
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) hdem p
        have h2 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) h1 r
        exact congrFun (BFEPDecisionInstance.map_finRange_injective h2) t
      have hiwEq : iw₁ = iw₂ := funext fun p ↦
        BFEPDecisionInstance.flattenStrategicIdxFn_injective
          (BFEPDecisionInstance.flatMap_finRange_eq
            (fun _ ↦ by simp [BFEPDecisionInstance.length_flattenStrategicIdxFn]) hiw p)
      have hmwEq : mw₁ = mw₂ := funext fun p ↦
        BFEPDecisionInstance.flattenStrategicIdxFn_injective
          (BFEPDecisionInstance.flatMap_finRange_eq
            (fun _ ↦ by simp [BFEPDecisionInstance.length_flattenStrategicIdxFn]) hmw p)
      have hscEq : sc₁ = sc₂ := by
        funext p r b s t
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) hsc p
        have h2 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h1 r
        have h3 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h2 b
        have h4 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) h3 s
        exact congrFun (BFEPDecisionInstance.map_finRange_injective h4) t
      have hicEq : ic₁ = ic₂ := by
        funext p r b s t
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) hic p
        have h2 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h1 r
        have h3 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h2 b
        have h4 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) h3 s
        exact congrFun (BFEPDecisionInstance.map_finRange_injective h4) t
      have hccEq : cc₁ = cc₂ := by
        funext p r b i k s t
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) hcc p
        have h2 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h1 r
        have h3 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h2 b
        have h4 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h3 i
        have h5 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h4 k
        have h6 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) h5 s
        exact congrFun (BFEPDecisionInstance.map_finRange_injective h6) t
      have horcEq : orc₁ = orc₂ := by
        funext p r j t
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) horc p
        have h2 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) h1 r
        have h3 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) h2 j
        exact congrFun (BFEPDecisionInstance.map_finRange_injective h3) t
      have hcvcEq : cvc₁ = cvc₂ := by
        funext p r t
        have h1 := BFEPDecisionInstance.flatMap_finRange_eq
          (fun _ ↦ by simp [List.length_flatMap]) hcvc p
        have h2 := BFEPDecisionInstance.flatMap_finRange_eq (fun _ ↦ by simp) h1 r
        exact congrFun (BFEPDecisionInstance.map_finRange_injective h2) t
      rw [htermEq, hctEq, hdemEq, BFEPDecisionInstance.flattenStrategicState_injective hx0,
        BFEPDecisionInstance.map_finRange_injective hbud,
        BFEPDecisionInstance.map_finRange_injective hbeb,
        BFEPDecisionInstance.map_finRange_injective hret,
        BFEPDecisionInstance.map_finRange_injective hdcap,
        BFEPDecisionInstance.map_finRange_injective htcap, hiwEq, hmwEq, hscEq, hicEq, hccEq,
        horcEq, hcvcEq]

/-! ### Polynomial-Time Unary List Builders -/

/-- Output-encoding transfer: if `g : α → List βΓ` is computable in polynomial time under `(ea, id)`
and agrees pointwise with `eb ∘ f`, then `f` is computable in polynomial time under `(ea, eb)`. -/
lemma computableInPolyTime_of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ} (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

/-- Encoding a unary natural number `k ↦ encodeUnaryNat k = 1^k 0` is in `ComputableInPolyTime`.
-/
lemma computableInPolyTime_encodeUnaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryNat := by
  have hrep : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ List.replicate k true) :=
    ((computableInPolyTime_id unaryUnit).prodMk
      (computableInPolyTime_const unaryUnit encodeBool true)).comp
      computableInPolyTime_list_replicate
  exact ((hrep.prodMk (computableInPolyTime_const unaryUnit (id : List Bool → List Bool)
    [false])).comp computableInPolyTime_list_append).of_eq fun k ↦ (encodeUnaryNat_def k).symm

/-- Polynomial-time construction of the unary encoding of `(List.range (bound a)).map (f (a, ·))`.
-/
theorem computableInPolyTime_encodeUnaryNatList_map {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encodeUnaryNatList ((List.range (bound a)).map fun i ↦ f (a, i))) := by
  have h1 := hbound.build_flatMap_bool (hf.comp computableInPolyTime_encodeUnaryNat)
  exact h1.of_eq fun a ↦ by
    simp only [encodeUnaryNatList_def, List.flatMap_map, Function.comp_apply]

/-- Polynomial-time construction of `encodeUnaryNatList (List.replicate (c a) (v a))`. -/
theorem computableInPolyTime_encodeUnaryNatList_replicate {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {c v : α → ℕ}
    (hc : ComputableInPolyTime ea unaryUnit c)
    (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encodeUnaryNatList (List.replicate (c a) (v a))) := by
  have hfv : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ v p.1) :=
    (computableInPolyTime_fst ea unaryUnit).comp hv
  exact (computableInPolyTime_encodeUnaryNatList_map hc hfv).of_eq fun a ↦ by
    simp [List.map_const']

/-- Polynomial-time append of two `List Bool`-valued polynomial-time functions. -/
theorem computableInPolyTime_append_bool {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun a ↦ f a ++ g a) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

/-- Reduction helper: a function into `BFEPDecisionInstance` is polynomial-time computable in
`encodeUnaryBFEPDecision` whenever both `encodeUnaryNatList ∘ toNatList` and `toBits` are
polynomial-time computable. -/
theorem computableInPolyTime_toBFEPDecision {α αΓ : Type} {ea : α → List αΓ}
    {f : α → BFEPDecisionInstance}
    (hnats : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encodeUnaryNatList (f a).toNatList))
    (hbits : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ (f a).toBits)) :
    ComputableInPolyTime ea encodeUnaryBFEPDecision f := by
  have hprod :
      ComputableInPolyTime (encodeProdList (id : List Bool → List Bool)
        (id : List Bool → List Bool)) (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) :=
    (computableInPolyTime_id (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))).reencode
      (fun _ ↦ rfl)
  exact computableInPolyTime_of_encode_eq ((hnats.prodMk hbits).comp hprod) fun a ↦ by
    simp only [encodeUnaryBFEPDecision_def, encodeProdList_apply, Function.comp_apply, id_eq]

end Papers.arxiv_2508_05863
