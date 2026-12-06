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

public import Papers.arxiv_2503_23206.Section5Bridges
public import PaperLib.Computability.Complexity.PromiseCSP.AffineIntegerTractability
public import PaperLib.Computability.Complexity.PromiseCSP.CliqueColoringHardness

import PaperLib.Computability.Complexity.NotAllEqualSAT.Hardness
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Section 5 Complexity and PCSP Dichotomies for Examples 30 & 31 (`arXiv:2503.23206v1`)

Formalizes the Section 5 complexity-theoretic results of Banakh, Ciardo, Kozik, and Tułowiecki
(`arXiv:2503.23206v1`) on top of `Section5Bridges`:
1. Unconditional $\mathrm{NP}$-completeness & witnesses (`ex31_Y_isNPComplete`,
   `ex31_YPrime_isNPComplete`, `ex31_naeFour_isNPComplete`, `ex31_alicePower_YPrime_isNPComplete`,
   `ex32_oneInThree_isNPComplete`, `ex32_alicePower_oneInThree_isNPComplete`,
   `exists_mem_and_not_mem_*`).
2. Example 31 clique PromiseCSP hardness (`ex32_completeGraph_inNP`,
   `ex32_alicePower_completeGraph_inNP`, `ex32_pcsp_completeGraph_alicePower_isPromiseNPHard`,
   `ex32_pcsp_completeGraph_alicePower_one_isPromiseNPHard`,
   `ex32_pcsp_completeGraph_alicePower_inP_threeSAT_of_promiseInP`) via `CliqueColoringHardness`.
3. Example 31 $\mathbf{1\text{-in-}3}$ vs. $(\mathbf{1\text{-in-}3})^{\to 2}$ tractability
   (`ex32_pcsp_oneInThree_naeTwo_promiseInP`, `ex32_pcsp_oneInThree_alicePower_promiseInP`,
   `ex32_oneInThree_alicePower_dichotomy_summary`) via `AffineIntegerTractability`.

## Source correspondence
- Section 5, Examples 30 & 31 (`arXiv:2503.23206v1`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2503_23206

open Computability

/-- Local `Fintype` instance for the unique symbol of `binarySig`. -/
local instance instFintypeSec5BinarySigSymbol : Fintype binarySig.Symbol :=
  inferInstanceAs (Fintype Unit)
/-- Local `Fintype` instance for the unique symbol of `ternarySig`. -/
local instance instFintypeSec5TernarySigSymbol : Fintype ternarySig.Symbol :=
  inferInstanceAs (Fintype Unit)
local instance instNeZeroTwoTernarySigArity (R : twoTernarySig.Symbol) :
    NeZero (twoTernarySig.arity R) := ⟨Nat.succ_ne_zero 2⟩
local instance instNeZeroThreeTernarySigArity (R : threeTernarySig.Symbol) :
    NeZero (threeTernarySig.arity R) := ⟨Nat.succ_ne_zero 2⟩

/-! ## Internal Polynomial-Time Combinators -/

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
private lemma plt {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x => decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CPT ea id f)
    (hg : CPT ea unaryUnit g) : CPT ea encodeBool (fun x => (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-! ## Section 3: Unconditional $\mathrm{NP}$-Completeness of Examples 30 and 31 -/

section Example30And31NPCompleteness

private def tAt {V : Type*} {R : ternarySig.Symbol} (t : Fin (ternarySig.arity R) → V)
    (j : Fin 3) : V := t ⟨j.1, j.2⟩
private lemma fin3_eq_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (j : Fin 3) :
    P j := by rcases j with ⟨_ | _ | _ | j, hj⟩ <;> [exact h0; exact h1; exact h2; omega]
private lemma comp_vec3 {α β : Type*} (f : α → β) (a b c : α) :
    f ∘ ![a, b, c] = ![f a, f b, f c] := funext fun i => by fin_cases i <;> rfl
private lemma ternary_vec3_eq {α : Type*} (g₁ g₂ : Fin (ternarySig.arity ()) → α)
    (h0 : g₁ ⟨0, by decide⟩ = g₂ ⟨0, by decide⟩)
    (h1 : g₁ ⟨1, by decide⟩ = g₂ ⟨1, by decide⟩)
    (h2 : g₁ ⟨2, by decide⟩ = g₂ ⟨2, by decide⟩) : g₁ = g₂ := by
  funext ⟨k, hk⟩; change k < 3 at hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
private lemma bool_ite_fin2_inj {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : Fin 2) else 0) = if b₂ then 1 else 0) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h (by decide)
private lemma pos_of_lt_mul_self {a b : ℕ} (h : a < b * b) : 0 < b :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
private lemma div_mod_add {u v n : ℕ} (hv : v < n) : (u * n + v) / n = u ∧ (u * n + v) % n = v :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero],
   by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]⟩

private lemma mnae_tuple_iff_twoTernary (y : Fin 3 → Fin 2) :
    (y ≠ fun _ => 0) ∧ (y ≠ fun _ => 1) ↔ ¬ (y 0 = y 1 ∧ y 1 = y 2) := by
  refine ⟨fun ⟨h0, h1⟩ ⟨h01, h12⟩ => ?_,
    fun h => ⟨fun h0 => h ⟨by simp [h0], by simp [h0]⟩, fun h1 => h ⟨by simp [h1], by simp [h1]⟩⟩⟩
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (y 0) with h | h
  · exact h0 (funext fun i => by fin_cases i <;>
      [exact h; exact h01.symm.trans h; exact (h01.trans h12).symm.trans h])
  · exact h1 (funext fun i => by fin_cases i <;>
      [exact h; exact h01.symm.trans h; exact (h01.trans h12).symm.trans h])

private lemma map_range_ternary_getD {V : ℕ} (n : ℕ) (f : ℕ → Fin 3 → Fin V)
    (R : ternarySig.Symbol) (m : ℕ) (i : Fin (ternarySig.arity R)) :
    (((List.range n).map f : List (Fin (ternarySig.arity R) → Fin V))[m]?.map
      fun t => (t i).1).getD 0 =
      if m < n then match i.1 with | 0 => (f m 0).1 | 1 => (f m 1).1 | _ => (f m 2).1 else 0 := by
  change ((List.map (fun m (k : Fin (ternarySig.arity R)) => f m ⟨k.1, k.2⟩)
    (List.range n))[m]?.map fun t => (t i).1).getD 0 = _
  by_cases hm : m < n
  · rw [List.getElem?_map, List.getElem?_range hm]; simp only [hm, ↓reduceIte, Option.map_some,
      Option.getD_some]; have : i.1 < 3 := i.2
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h <;> simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hm]

private lemma computableInPolyTime_rangeTernary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (F : α → FinCSPInstance ternarySig) (len : α → ℕ)
    (g : (x : α) → ℕ → Fin 3 → Fin (F x).numVerts)
    (hV : CPT ea unaryUnit (fun x => (F x).numVerts)) (hLen : CPT ea unaryUnit len)
    (c0 c1 c2 : α × ℕ → ℕ) (hc0 : CPT (encodeProdList ea unaryUnit) unaryUnit c0)
    (hc1 : CPT (encodeProdList ea unaryUnit) unaryUnit c1)
    (hc2 : CPT (encodeProdList ea unaryUnit) unaryUnit c2)
    (hTup : ∀ x (R : ternarySig.Symbol), (F x).tuples R = (List.range (len x)).map (g x))
    (hIn : ∀ x m, m < len x →
      (g x m 0).1 = c0 (x, m) ∧ (g x m 1).1 = c1 (x, m) ∧ (g x m 2).1 = c2 (x, m))
    (hOut : ∀ x m, ¬ m < len x → c0 (x, m) = 0 ∧ c1 (x, m) = 0 ∧ c2 (x, m) = 0) :
    CPT ea (encodeFinCSPInstance ternarySig) F := by
  refine computableInPolyTime_finCSP_of_components ternarySig F hV
    (fun R => hLen.of_eq fun x => by
      rw [hTup x R]; change len x = ((List.range (len x)).map (g x)).length; simp) fun R i => ?_
  have hi3 : i.1 < 3 := i.2
  have hrow (x : α) (m : ℕ) : (((F x).tuples R)[m]?.map fun t => (t i).1).getD 0 =
      if m < len x then
        match i.1 with | 0 => (g x m 0).1 | 1 => (g x m 1).1 | _ => (g x m 2).1
      else 0 := by rw [hTup x R]; exact map_range_ternary_getD (len x) (g x) R m i
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
  · exact hc0.of_eq fun ⟨x, m⟩ =>
      Eq.symm <| (hrow x m).trans <| by by_cases hm : m < len x <;> simp [hm, h, hIn, hOut]
  · exact hc1.of_eq fun ⟨x, m⟩ =>
      Eq.symm <| (hrow x m).trans <| by by_cases hm : m < len x <;> simp [hm, h, hIn, hOut]
  · exact hc2.of_eq fun ⟨x, m⟩ =>
      Eq.symm <| (hrow x m).trans <| by by_cases hm : m < len x <;> simp [hm, h, hIn, hOut]

private lemma mnae3Clause_map_getD (Φ : MNAE3SATInstance) (m : ℕ) (j : Fin 3) :
    ((Φ.clauses.map fun c : Fin Φ.numVars × Fin Φ.numVars × Fin Φ.numVars =>
        ![c.1, c.2.1, c.2.2])[m]?.map fun t => (t j).1).getD 0 =
      match j.1 with
      | 0 => (Φ.clauses[m]?.map fun c => c.1.1).getD 0
      | 1 => (Φ.clauses[m]?.map fun c => c.2.1.1).getD 0
      | _ => (Φ.clauses[m]?.map fun c => c.2.2.1).getD 0 := by
  rw [List.getElem?_map]; cases Φ.clauses[m]? <;> fin_cases j <;> rfl

private lemma computableInPolyTime_mnae3ClauseTuples (σ : RelSignature.{0}) [Fintype σ.Symbol]
    (hAr : ∀ R : σ.Symbol, σ.arity R = 3) (F : MNAE3SATInstance → FinCSPInstance σ)
    (hV : ∀ Φ, (F Φ).numVerts = Φ.numVars)
    (hT : ∀ (Φ : MNAE3SATInstance) (R : σ.Symbol) (m : ℕ) (i : Fin (σ.arity R)),
      (((F Φ).tuples R)[m]?.map fun t => (t i).1).getD 0 = match i.1 with
        | 0 => (Φ.clauses[m]?.map fun c => c.1.1).getD 0
        | 1 => (Φ.clauses[m]?.map fun c => c.2.1.1).getD 0
        | _ => (Φ.clauses[m]?.map fun c => c.2.2.1).getD 0)
    (hL : ∀ Φ R, ((F Φ).tuples R).length = Φ.clauses.length) :
    CPT encodeMNAE3 (encodeFinCSPInstance σ) F :=
  computableInPolyTime_finCSP_of_components σ F
    (computableInPolyTime_numVars_mnae3.of_eq fun Φ => (hV Φ).symm)
    (fun R => computableInPolyTime_numClauses_mnae3.of_eq fun Φ => (hL Φ R).symm) fun R i => by
      have hi3 : i.1 < 3 := (hAr R) ▸ i.2
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
      · exact computableInPolyTime_clauseVar1_mnae3.of_eq fun ⟨Φ, m⟩ => by
          dsimp; rw [hT Φ R m i, h]; rfl
      · exact computableInPolyTime_clauseVar2_mnae3.of_eq fun ⟨Φ, m⟩ => by
          dsimp; rw [hT Φ R m i, h]; rfl
      · exact computableInPolyTime_clauseVar3_mnae3.of_eq fun ⟨Φ, m⟩ => by
          dsimp; rw [hT Φ R m i, h]; rfl

private def mnae3ToEx31Y (Φ : MNAE3SATInstance) : FinCSPInstance twoTernarySig :=
  ⟨Φ.numVars, fun _ => Φ.clauses.map fun c => ![c.1, c.2.1, c.2.2]⟩

private lemma mnae3ToEx31Y_mem_iff (Φ : MNAE3SATInstance) :
    mnae3ToEx31Y Φ ∈ finCSPLanguage twoTernarySig ex31StructureY ↔ Φ ∈ mnae3SATLanguage := by
  rw [mem_finCSPLanguage_iff, homomorphic_iff, mem_mnae3SATLanguage_iff,
    MNAE3SATInstance.isFeasible_iff]
  constructor
  · rintro ⟨f⟩
    refine ⟨fun v => let fv : Fin 2 := f v; decide (fv = 1), fun c hc => ?_⟩
    rw [MNAE3Clause.satisfies_iff]
    have hm : ∀ R : twoTernarySig.Symbol,
        ![c.1, c.2.1, c.2.2] ∈ (mnae3ToEx31Y Φ).toRelStructure.rel R :=
      fun _ => List.mem_map.mpr ⟨c, hc, rfl⟩
    have hnae := (mnae_tuple_iff_twoTernary (f ∘ ![c.1, c.2.1, c.2.2])).mp
      ⟨f.map_rel 0 (hm 0), f.map_rel 1 (hm 1)⟩
    have hfn : ∀ a b : Fin 2, decide (a = 1) = decide (b = 1) → a = b := by decide
    exact fun ⟨h12, h23⟩ => hnae ⟨hfn _ _ h12, hfn _ _ h23⟩
  · rintro ⟨τ, hτ⟩; let g : Fin Φ.numVars → Fin 2 := fun v => if τ v then 1 else 0
    refine ⟨⟨g, fun R t ht => ?_⟩⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((FinCSPInstance.mem_toRelStructure_rel_iff _ R t).mp ht)
    have hpair := (mnae_tuple_iff_twoTernary (g ∘ ![c.1, c.2.1, c.2.2])).mpr fun ⟨h12, h23⟩ =>
      (MNAE3Clause.satisfies_iff.mp (hτ c hc)) ⟨bool_ite_fin2_inj h12, bool_ite_fin2_inj h23⟩
    fin_cases R <;> [exact hpair.1; exact hpair.2]

/-- Example 30: $\mathrm{CSP}(\mathbf{Y})$ is unconditionally $\mathrm{NP}$-complete under
`encodeFinCSPInstance twoTernarySig`. -/
theorem ex31_Y_isNPComplete :
    IsNPComplete (encodeFinCSPInstance twoTernarySig)
      (finCSPLanguage twoTernarySig ex31StructureY) := by
  let _ : Finite ex31StructureY.Carrier := inferInstanceAs (Finite (Fin 2))
  have hcpt := computableInPolyTime_mnae3ClauseTuples twoTernarySig (fun _ => rfl) mnae3ToEx31Y
    (fun _ => rfl) (fun Φ _ m i => mnae3Clause_map_getD Φ m ⟨i.1, i.2⟩)
    (fun Φ _ => by simp [mnae3ToEx31Y])
  exact isNPComplete_iff.mpr ⟨finCSPLanguage_inNP twoTernarySig ex31StructureY,
    isNPHard_finCSP_of_mnae3_reducible twoTernarySig (polyTimeManyOneReducible_iff.mpr
      ⟨mnae3ToEx31Y, hcpt, fun Φ => (mnae3ToEx31Y_mem_iff Φ).symm⟩)⟩

private def mnae3ToEx31YPrime (Φ : MNAE3SATInstance) : FinCSPInstance threeTernarySig :=
  ⟨Φ.numVars, fun _ => Φ.clauses.map fun c => ![c.1, c.2.1, c.2.2]⟩

private lemma mnae3ToEx31YPrime_mem_iff (Φ : MNAE3SATInstance) :
    mnae3ToEx31YPrime Φ ∈ finCSPLanguage threeTernarySig ex31StructureYPrime ↔
      Φ ∈ mnae3SATLanguage := by
  rw [← mnae3ToEx31Y_mem_iff Φ, mem_finCSPLanguage_iff, mem_finCSPLanguage_iff,
    homomorphic_iff, homomorphic_iff]
  refine ⟨fun ⟨f⟩ => ⟨⟨f.toFun, fun R _ ht => by
      fin_cases R <;> [exact f.map_rel (0 : Fin 3) ht; exact f.map_rel (1 : Fin 3) ht]⟩⟩,
    fun ⟨f⟩ => ⟨⟨f.toFun, fun R t ht => by
      fin_cases R <;> [exact f.map_rel (0 : Fin 2) ht; exact f.map_rel (1 : Fin 2) ht;
        exact fun hall => (mnae_tuple_iff_twoTernary (f ∘ t)).mp
          ⟨f.map_rel (0 : Fin 2) ht, f.map_rel (1 : Fin 2) ht⟩ ⟨hall 0 1, hall 1 2⟩]⟩⟩⟩

/-- Example 30: $\mathrm{CSP}(\mathbf{Y}')$ is unconditionally $\mathrm{NP}$-complete under
`encodeFinCSPInstance threeTernarySig`. -/
theorem ex31_YPrime_isNPComplete :
    IsNPComplete (encodeFinCSPInstance threeTernarySig)
      (finCSPLanguage threeTernarySig ex31StructureYPrime) := by
  let _ : Finite ex31StructureYPrime.Carrier := inferInstanceAs (Finite (Fin 2))
  have hcpt := computableInPolyTime_mnae3ClauseTuples threeTernarySig (fun _ => rfl)
    mnae3ToEx31YPrime (fun _ => rfl) (fun Φ _ m i => mnae3Clause_map_getD Φ m ⟨i.1, i.2⟩)
    (fun Φ _ => by simp [mnae3ToEx31YPrime])
  exact isNPComplete_iff.mpr ⟨finCSPLanguage_inNP threeTernarySig ex31StructureYPrime,
    isNPHard_finCSP_of_mnae3_reducible threeTernarySig (polyTimeManyOneReducible_iff.mpr
      ⟨mnae3ToEx31YPrime, hcpt, fun Φ => (mnae3ToEx31YPrime_mem_iff Φ).symm⟩)⟩

private noncomputable def finGraphToNAEFourTuple (I : SimpleGraph.FinGraph) (idx : ℕ) :
    Fin 3 → Fin (I.1 + 2) :=
  let _ := Classical.decRel I.2.Adj
  if h1 : idx < I.1 * I.1 then
    have hpos := pos_of_lt_mul_self h1
    if I.2.Adj ⟨idx / I.1, Nat.div_lt_of_lt_mul h1⟩ ⟨idx % I.1, Nat.mod_lt idx hpos⟩ then
      ![⟨idx / I.1, by have := Nat.div_lt_of_lt_mul h1; omega⟩,
        ⟨idx % I.1, by have := Nat.mod_lt idx hpos; omega⟩,
        ⟨idx / I.1, by have := Nat.div_lt_of_lt_mul h1; omega⟩]
    else ![⟨I.1, by omega⟩, ⟨I.1 + 1, by omega⟩, ⟨I.1, by omega⟩]
  else ![⟨I.1, by omega⟩, ⟨I.1 + 1, by omega⟩, ⟨I.1, by omega⟩]

private noncomputable def finGraphToNAEFour (I : SimpleGraph.FinGraph) :
    FinCSPInstance ternarySig :=
  ⟨I.1 + 2, fun _ => (List.range (I.1 * I.1)).map (finGraphToNAEFourTuple I)⟩

private lemma finGraphToNAEFour_mem_iff (I : SimpleGraph.FinGraph) :
    finGraphToNAEFour I ∈ finCSPLanguage ternarySig (naeStructure 3 4) ↔
      I ∈ kColorableLanguage 4 := by
  rw [mem_finCSPLanguage_iff, homomorphic_iff, mem_kColorableLanguage_iff]; classical
  constructor
  · rintro ⟨f⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => f ⟨v.1, by change v.1 < I.1 + 2; omega⟩)
      fun {u v} hadj => ?_⟩
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
    let idx := u.1 * I.1 + v.1; have hidx : idx < I.1 * I.1 := by dsimp [idx]; nlinarith [u.2, v.2]
    obtain ⟨hdiv, hmod⟩ := div_mod_add (u := u.1) v.2
    change idx / I.1 = u.1 at hdiv; change idx % I.1 = v.1 at hmod
    have hadj' : I.2.Adj ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % I.1, Nat.mod_lt idx hpos⟩ :=
      (Fin.ext hdiv : (⟨idx / I.1, _⟩ : Fin I.1) = u) ▸
      (Fin.ext hmod : (⟨idx % I.1, _⟩ : Fin I.1) = v) ▸ hadj
    have hrel := (mem_naeStructure_rel_iff 3 4 (() : ternarySig.Symbol) _).mp
      (f.map_rel () (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩))
    simp only [finGraphToNAEFourTuple, hidx, ↓reduceDIte] at hrel
    split_ifs at hrel with hadj_if
    · simp only [hdiv, hmod] at hrel
      exact fun heq => hrel fun i j => by
        fin_cases i <;> fin_cases j <;> first | rfl | exact heq | exact heq.symm
    · exact absurd hadj' hadj_if
  · rintro ⟨C⟩
    let gNat : ℕ → Fin 4 := fun z => if hz : z < I.1 then C ⟨z, hz⟩ else if z = I.1 then 0 else 1
    refine ⟨⟨fun z => gNat z.1, fun R t ht => ?_⟩⟩
    obtain ⟨idx, hidx_rng, hmem⟩ := List.mem_map.mp (ht : t ∈ (finGraphToNAEFour I).tuples R)
    rw [List.mem_range] at hidx_rng
    have hmem_val : ∀ j : Fin 3, (tAt t j).1 = (finGraphToNAEFourTuple I idx j).1 :=
      fun j => congrArg Fin.val (congr_fun hmem ⟨j.1, j.2⟩).symm
    refine (mem_naeStructure_rel_iff 3 4 (() : (nArySig 3).Symbol)
      (fun j : Fin 3 => gNat (tAt t j).1)).mpr fun hall => ?_
    have h01 := hall 0 1; rw [hmem_val 0, hmem_val 1] at h01
    have hpos := pos_of_lt_mul_self hidx_rng
    simp only [finGraphToNAEFourTuple, hidx_rng, ↓reduceDIte] at h01
    by_cases hadj : I.2.Adj ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx_rng⟩
        ⟨idx % I.1, Nat.mod_lt idx hpos⟩
    · simp only [hadj, ↓reduceIte] at h01; change gNat (idx / I.1) = gNat (idx % I.1) at h01
      simp only [gNat, Nat.div_lt_of_lt_mul hidx_rng, Nat.mod_lt idx hpos, ↓reduceDIte] at h01
      exact C.valid hadj h01
    · simp only [hadj, ↓reduceIte] at h01; change gNat I.1 = gNat (I.1 + 1) at h01
      simp only [gNat, lt_irrefl, ↓reduceDIte, ↓reduceIte,
        show ¬ I.1 + 1 < I.1 by omega, show I.1 + 1 ≠ I.1 by omega] at h01
      exact absurd h01 (by decide)

private lemma computableInPolyTime_finGraphToNAEFour :
    CPT SimpleGraph.encodeFinGraph (encodeFinCSPInstance ternarySig) finGraphToNAEFour := by
  let encP := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hN : CPT encP unaryUnit (fun p : SimpleGraph.FinGraph × ℕ => p.1.1) :=
    pfst.comp computableInPolyTime_finGraph_numVerts
  have hlt := plt psnd (pmul hN hN)
  have hadj := pgetD (pfst.comp computableInPolyTime_finGraph_encode) psnd
  have hc02 := ComputableInPolyTime.ite hlt (ComputableInPolyTime.ite hadj (pdiv psnd hN) hN)
    (pconst 0)
  have hc1 := ComputableInPolyTime.ite hlt
    (ComputableInPolyTime.ite hadj (pmod psnd hN) (padd hN (pconst 1))) (pconst 0)
  refine computableInPolyTime_rangeTernary finGraphToNAEFour (fun I => I.1 * I.1)
    finGraphToNAEFourTuple (padd computableInPolyTime_finGraph_numVerts (pconst 2))
    (pmul computableInPolyTime_finGraph_numVerts computableInPolyTime_finGraph_numVerts)
    _ _ _ hc02 hc1 hc02 (fun _ _ => rfl)
    (fun I m hm => by
      classical
      have hpos := pos_of_lt_mul_self hm
      simp only [finGraphToNAEFourTuple, hm, ↓reduceDIte, Function.comp_apply]
      rw [getD_encodeFinGraph_eq_decide I hm]
      by_cases hadj' : I.2.Adj ⟨m / I.1, Nat.div_lt_of_lt_mul hm⟩ ⟨m % I.1, Nat.mod_lt m hpos⟩ <;>
        simp [hadj']) (fun I m hm => by simp [hm])

private lemma polyTimeManyOneReducible_k4_naeFour :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph (encodeFinCSPInstance ternarySig)
      (kColorableLanguage 4) (finCSPLanguage ternarySig (naeStructure 3 4)) :=
  polyTimeManyOneReducible_iff.mpr ⟨finGraphToNAEFour, computableInPolyTime_finGraphToNAEFour,
    fun I => (finGraphToNAEFour_mem_iff I).symm⟩

/-- $\mathrm{CSP}(\mathbf{NAE}_4)$ is unconditionally $\mathrm{NP}$-complete under
`encodeFinCSPInstance ternarySig`. -/
theorem ex31_naeFour_isNPComplete :
    IsNPComplete (encodeFinCSPInstance ternarySig)
      (finCSPLanguage ternarySig (naeStructure 3 4)) := by
  let _ : Finite (naeStructure 3 4).Carrier := inferInstanceAs (Finite (Fin 4))
  exact isNPComplete_iff.mpr ⟨finCSPLanguage_inNP ternarySig (naeStructure 3 4),
    isNPHard_finCSP_of_kColorable_reducible ternarySig (by omega : 3 ≤ 4)
      polyTimeManyOneReducible_k4_naeFour⟩

private def naeFourToEx31AliceYPrime (I : FinCSPInstance ternarySig) :
    FinCSPInstance threeTernarySig where
  numVerts := I.numVerts; tuples | 0 => [] | 1 => [] | 2 => I.tuples ()

private lemma naeFourToEx31AliceYPrime_mem_iff (I : FinCSPInstance ternarySig) :
    naeFourToEx31AliceYPrime I ∈
        finCSPLanguage threeTernarySig (alicePower 2 ex31StructureYPrime) ↔
      I ∈ finCSPLanguage ternarySig (naeStructure 3 4) := by
  rw [mem_finCSPLanguage_iff, mem_finCSPLanguage_iff, homomorphic_iff, homomorphic_iff]
  have h1 : Nonempty (Hom (naeFourToEx31AliceYPrime I).toRelStructure
      (alicePower 2 ex31StructureYPrime)) ↔
      Nonempty (Hom I.toRelStructure (alicePower 2 (naeStructure 3 2))) :=
    ⟨fun ⟨f⟩ => ⟨⟨f.toFun, fun R t ht => by cases R; exact f.map_rel (2 : Fin 3) ht⟩⟩,
     fun ⟨g⟩ => ⟨⟨g.toFun, fun R t ht => by
      fin_cases R <;> [exact False.elim (by cases ht); exact False.elim (by cases ht);
        exact g.map_rel () ht]⟩⟩⟩
  have hiso := alicePower_naeStructure_two_iso 3 2; rw [show (2 ^ 2 : ℕ) = 4 by norm_num] at hiso
  obtain ⟨eF, eB, _, _⟩ := hiso; rw [h1]; exact ⟨fun ⟨g⟩ => ⟨eF.comp g⟩, fun ⟨h⟩ => ⟨eB.comp h⟩⟩

private lemma computableInPolyTime_naeFourToEx31AliceYPrime :
    CPT (encodeFinCSPInstance ternarySig) (encodeFinCSPInstance threeTernarySig)
      naeFourToEx31AliceYPrime :=
  computableInPolyTime_finCSP_of_components threeTernarySig naeFourToEx31AliceYPrime
    (computableInPolyTime_finCSP_numVerts ternarySig)
    (fun R => by fin_cases R <;> [exact (pconst 0).of_eq fun _ => rfl;
      exact (pconst 0).of_eq fun _ => rfl;
      exact (computableInPolyTime_finCSP_numTuples ternarySig ()).of_eq fun _ => rfl])
    (fun R i => by
      fin_cases R <;> first
      | exact (pconst 0).of_eq fun ⟨_, _⟩ => rfl
      | exact (computableInPolyTime_finCSP_tupleCoord ternarySig () i).of_eq fun _ => rfl)

/-- Example 30: $\mathrm{CSP}((\mathbf{Y}')^{\to 2})$ is unconditionally $\mathrm{NP}$-complete. -/
theorem ex31_alicePower_YPrime_isNPComplete :
    IsNPComplete (encodeFinCSPInstance threeTernarySig)
      (finCSPLanguage threeTernarySig (alicePower 2 ex31StructureYPrime)) := by
  let _ : Finite (alicePower 2 ex31StructureYPrime).Carrier :=
    inferInstanceAs (Finite (Fin 2 → Fin 2))
  exact isNPComplete_iff.mpr
    ⟨finCSPLanguage_inNP threeTernarySig (alicePower 2 ex31StructureYPrime),
     isNPHard_finCSP_of_kColorable_reducible threeTernarySig (by omega : 3 ≤ 4)
       (polyTimeManyOneReducible_k4_naeFour.trans (polyTimeManyOneReducible_iff.mpr
         ⟨naeFourToEx31AliceYPrime, computableInPolyTime_naeFourToEx31AliceYPrime,
           fun I => (naeFourToEx31AliceYPrime_mem_iff I).symm⟩))⟩

private lemma ternary_oneInThree_of_val {R : ternarySig.Symbol}
    {y : Fin (ternarySig.arity R) → Fin 2} {i : Fin 3} (hi : tAt y i = 1)
    (hne : ∀ j : Fin 3, j ≠ i → tAt y j = 0) : y ∈ oneInThreeStructure.rel R :=
  ⟨⟨i.1, i.2⟩, hi, fun j hj => by_contra fun hn => absurd
    ((hne ⟨j.1, j.2⟩ fun h => hn (Fin.ext (congrArg Fin.val h))).symm.trans hj) (by decide)⟩

private lemma ternary_oneInThree_of_abc {R : ternarySig.Symbol}
    {y : Fin (ternarySig.arity R) → Fin 2} {a b c : Fin 2}
    (h0 : tAt y 0 = a) (h1 : tAt y 1 = b) (h2 : tAt y 2 = c)
    (hsat : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1)) :
    y ∈ oneInThreeStructure.rel R := by
  rcases hsat with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ternary_oneInThree_of_val (i := 0) h0
      (fin3_eq_cases (absurd rfl ·) (fun _ => h1) (fun _ => h2))
  · exact ternary_oneInThree_of_val (i := 1) h1
      (fin3_eq_cases (fun _ => h0) (absurd rfl ·) (fun _ => h2))
  · exact ternary_oneInThree_of_val (i := 2) h2
      (fin3_eq_cases (fun _ => h0) (fun _ => h1) (absurd rfl ·))

private noncomputable def threeColorToOneInThreeTuple (I : SimpleGraph.FinGraph) (m : ℕ) :
    Fin 3 → Fin (3 * I.1 + 3 * (I.1 * I.1) + 2) :=
  let _ := Classical.decRel I.2.Adj
  if hm : m < I.1 then ![⟨3 * m, by omega⟩, ⟨3 * m + 1, by omega⟩, ⟨3 * m + 2, by omega⟩]
  else if hk : m - I.1 < 3 * (I.1 * I.1) then
    let k := m - I.1; let q := k / 3; let c := k % 3
    have hq : q < I.1 * I.1 := Nat.div_lt_of_lt_mul hk; have hn0 := pos_of_lt_mul_self hq
    if I.2.Adj ⟨q / I.1, Nat.div_lt_of_lt_mul hq⟩ ⟨q % I.1, Nat.mod_lt q hn0⟩ then
      have hc : c < 3 := Nat.mod_lt k (by omega)
      ![⟨3 * (q / I.1) + c, by have := Nat.div_lt_of_lt_mul hq; omega⟩,
        ⟨3 * (q % I.1) + c, by have := Nat.mod_lt q hn0; omega⟩, ⟨3 * I.1 + k, by omega⟩]
    else ![⟨3 * I.1 + 3 * (I.1 * I.1) + 1, by omega⟩, ⟨3 * I.1 + 3 * (I.1 * I.1), by omega⟩,
      ⟨3 * I.1 + 3 * (I.1 * I.1), by omega⟩]
  else ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]

private noncomputable def threeColorToOneInThree (I : SimpleGraph.FinGraph) :
    FinCSPInstance ternarySig :=
  ⟨3 * I.1 + 3 * (I.1 * I.1) + 2,
    fun _ => (List.range (I.1 + 3 * (I.1 * I.1))).map (threeColorToOneInThreeTuple I)⟩

private def threeColorToOneInThreeMapNat (I : SimpleGraph.FinGraph) (C : I.2.Coloring (Fin 3))
    (z : ℕ) : Fin 2 :=
  if hz : z < 3 * I.1 then
    if C ⟨z / 3, by omega⟩ = ⟨z % 3, Nat.mod_lt z (by omega)⟩ then 1 else 0
  else if hz2 : z < 3 * I.1 + 3 * (I.1 * I.1) then
    let k := z - 3 * I.1; let q := k / 3; let c := k % 3
    have hq : q < I.1 * I.1 := Nat.div_lt_of_lt_mul (by omega)
    have hn0 := pos_of_lt_mul_self hq
    if C ⟨q / I.1, Nat.div_lt_of_lt_mul hq⟩ ≠ ⟨c, Nat.mod_lt k (by omega)⟩ ∧
        C ⟨q % I.1, Nat.mod_lt q hn0⟩ ≠ ⟨c, Nat.mod_lt k (by omega)⟩ then 1 else 0
  else if z = 3 * I.1 + 3 * (I.1 * I.1) then 0 else 1

private lemma threeColorToOneInThreeMapNat_var {I : SimpleGraph.FinGraph} (C : I.2.Coloring (Fin 3))
    {v : ℕ} (hv : v < I.1) (c : Fin 3) :
    threeColorToOneInThreeMapNat I C (3 * v + c.1) = if C ⟨v, hv⟩ = c then 1 else 0 := by
  dsimp only [threeColorToOneInThreeMapNat]; have hc3 : c.1 < 3 := c.2
  simp [show 3 * v + c.1 < 3 * I.1 by omega, show (3 * v + c.1) / 3 = v by omega,
    show (3 * v + c.1) % 3 = c.1 by omega, Fin.ext_iff]

private lemma threeColorToOneInThreeMapNat_edge {I : SimpleGraph.FinGraph}
    (C : I.2.Coloring (Fin 3)) {k : ℕ} (hk : k < 3 * (I.1 * I.1)) :
    let q := k / 3; have hq : q < I.1 * I.1 := Nat.div_lt_of_lt_mul hk
    have hn0 := pos_of_lt_mul_self hq
    threeColorToOneInThreeMapNat I C (3 * I.1 + k) =
      if C ⟨q / I.1, Nat.div_lt_of_lt_mul hq⟩ ≠ ⟨k % 3, Nat.mod_lt k (by omega)⟩ ∧
         C ⟨q % I.1, Nat.mod_lt q hn0⟩ ≠ ⟨k % 3, Nat.mod_lt k (by omega)⟩ then 1 else 0 := by
  dsimp only [threeColorToOneInThreeMapNat]
  simp [show ¬ 3 * I.1 + k < 3 * I.1 by omega, show 3 * I.1 + k < 3 * I.1 +
    3 * (I.1 * I.1) by omega]

private lemma threeColorToOneInThreeMapNat_off (I : SimpleGraph.FinGraph)
    (C : I.2.Coloring (Fin 3)) :
    threeColorToOneInThreeMapNat I C (3 * I.1 + 3 * (I.1 * I.1)) = 0 := by
  dsimp only [threeColorToOneInThreeMapNat]; split_ifs <;> first | rfl | omega

private lemma threeColorToOneInThreeMapNat_one (I : SimpleGraph.FinGraph)
    (C : I.2.Coloring (Fin 3)) :
    threeColorToOneInThreeMapNat I C (3 * I.1 + 3 * (I.1 * I.1) + 1) = 1 := by
  dsimp only [threeColorToOneInThreeMapNat]; split_ifs <;> first | rfl | omega

private lemma threeColorToOneInThree_mem_iff (I : SimpleGraph.FinGraph) :
    threeColorToOneInThree I ∈ finCSPLanguage ternarySig oneInThreeStructure ↔
      I ∈ threeColorableLanguage := by
  rw [mem_finCSPLanguage_iff, homomorphic_iff, mem_threeColorableLanguage_iff]; classical
  have hnv : (threeColorToOneInThree I).numVerts = 3 * I.1 + 3 * (I.1 * I.1) + 2 := rfl
  constructor
  · rintro ⟨f⟩
    have hv_ex : ∀ v : Fin I.1, ∃! c : Fin 3,
        f ⟨3 * v.1 + c.1, by rw [hnv]; have := c.2; omega⟩ = (1 : Fin 2) := fun v => by
      have hrel := f.map_rel () (List.mem_map.mpr ⟨v.1, List.mem_range.mpr (by omega), rfl⟩)
      simp only [threeColorToOneInThreeTuple, v.2, ↓reduceDIte] at hrel
      rcases (mem_oneInThreeStructure_rel_iff _ _).mp hrel with ⟨i, hi, huniq⟩
      exact ⟨i, by fin_cases i <;> exact hi, fun c hc => huniq c (by fin_cases c <;> exact hc)⟩
    let Cfun : Fin I.1 → Fin 3 := fun v => Classical.choose (hv_ex v)
    have hC : ∀ v : Fin I.1, f ⟨3 * v.1 + (Cfun v).1, by rw [hnv]; have := (Cfun v).2; omega⟩ =
        (1 : Fin 2) := fun v => (Classical.choose_spec (hv_ex v)).1
    refine ⟨SimpleGraph.Coloring.mk Cfun fun {u v} hadj heq => ?_⟩
    let c := Cfun u; let q := u.1 * I.1 + v.1; let k := 3 * q + c.1; let m := I.1 + k
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
    have hq : q < I.1 * I.1 := by dsimp [q]; nlinarith [u.2, v.2]
    have hk : k < 3 * (I.1 * I.1) := by dsimp [k]; omega
    have hdk : k / 3 = q := by omega
    obtain ⟨hdq, hmq⟩ := div_mod_add (u := u.1) v.2
    have hadj' : I.2.Adj ⟨(m - I.1) / 3 / I.1, Nat.div_lt_of_lt_mul (by simpa [m, hdk] using hq)⟩
        ⟨(m - I.1) / 3 % I.1, Nat.mod_lt ((m - I.1) / 3) hpos⟩ :=
      (Fin.ext (by simp [m, hdk, show q / I.1 = u.1 from hdq]) :
          (⟨(m - I.1) / 3 / I.1, _⟩ : Fin I.1) = u) ▸
      (Fin.ext (by simp [m, hdk, show q % I.1 = v.1 from hmq]) :
          (⟨(m - I.1) / 3 % I.1, _⟩ : Fin I.1) = v) ▸ hadj
    have hrel := f.map_rel () (List.mem_map.mpr ⟨m, List.mem_range.mpr (by dsimp [m]; omega), rfl⟩)
    simp only [threeColorToOneInThreeTuple, show ¬ m < I.1 by dsimp [m]; omega, ↓reduceDIte,
      show m - I.1 < 3 * (I.1 * I.1) by dsimp [m]; omega] at hrel
    split_ifs at hrel with hadj_if
    · have hk_eq : m - I.1 = k := by dsimp [m]; omega
      have hdq' : q / I.1 = u.1 := hdq
      have hmq' : q % I.1 = v.1 := hmq
      simp only [hk_eq, hdk, show k % 3 = c.1 by omega, hdq', hmq'] at hrel
      let yrel : Fin 3 → Fin 2 :=
        ![f ⟨3 * u.1 + c.1, by rw [hnv]; have := c.2; omega⟩,
          f ⟨3 * v.1 + c.1, by rw [hnv]; have := c.2; omega⟩,
          f ⟨3 * I.1 + k, by rw [hnv]; omega⟩]
      have hyrel : yrel ∈ oneInThreeStructure.rel () := by
        refine (congrArg (· ∈ oneInThreeStructure.rel ()) ?_).mp hrel
        exact ternary_vec3_eq _ _ rfl rfl rfl
      rcases (mem_oneInThreeStructure_rel_iff () yrel).mp hyrel with ⟨_, _, huniq⟩
      have hu0 : yrel 0 = (1 : Fin 2) := hC u
      have hv1 : yrel 1 = (1 : Fin 2) := by simpa [yrel, c, heq] using hC v
      exact absurd ((huniq 0 hu0).trans (huniq 1 hv1).symm) (by decide)
    · exact absurd hadj' hadj_if
  · rintro ⟨C⟩; refine ⟨⟨fun z => threeColorToOneInThreeMapNat I C z.1, fun R t ht => ?_⟩⟩
    obtain ⟨m, hm_rng, hmem⟩ := List.mem_map.mp (ht : t ∈ (threeColorToOneInThree I).tuples R)
    rw [List.mem_range] at hm_rng
    have hmem_val : ∀ j : Fin 3, (tAt t j).1 = (threeColorToOneInThreeTuple I m j).1 :=
      fun j => congrArg Fin.val (congr_fun hmem ⟨j.1, j.2⟩).symm
    have hmap : ∀ j : Fin 3, tAt (fun k : Fin (ternarySig.arity R) =>
        threeColorToOneInThreeMapNat I C (t k).1) j =
        threeColorToOneInThreeMapNat I C (threeColorToOneInThreeTuple I m j).1 :=
      fun j => congrArg (threeColorToOneInThreeMapNat I C) (hmem_val j)
    change (fun k : Fin (ternarySig.arity R) => threeColorToOneInThreeMapNat I C (t k).1) ∈
      oneInThreeStructure.rel R
    by_cases hm : m < I.1
    · have hval : ∀ j : Fin 3, (tAt t j).1 = 3 * m + j.1 := fun j => by
        rw [hmem_val j]; simp only [threeColorToOneInThreeTuple, hm,
          ↓reduceDIte]; fin_cases j <;> rfl
      refine ternary_oneInThree_of_val (i := C ⟨m, hm⟩)
        (by change threeColorToOneInThreeMapNat I C (tAt t (C ⟨m, hm⟩)).1 = 1
            rw [hval (C ⟨m, hm⟩), threeColorToOneInThreeMapNat_var C hm]; simp) fun j hj => by
          change threeColorToOneInThreeMapNat I C (tAt t j).1 = 0
          rw [hval j, threeColorToOneInThreeMapNat_var C hm]; simp [Ne.symm hj]
    · have hk : m - I.1 < 3 * (I.1 * I.1) := by omega
      let k := m - I.1; let q := k / 3
      have hq : q < I.1 * I.1 := Nat.div_lt_of_lt_mul hk; have hn0 := pos_of_lt_mul_self hq
      let u : Fin I.1 := ⟨q / I.1, Nat.div_lt_of_lt_mul hq⟩
      let v : Fin I.1 := ⟨q % I.1, Nat.mod_lt q hn0⟩
      let cF : Fin 3 := ⟨k % 3, Nat.mod_lt k (by omega)⟩
      by_cases hadj : I.2.Adj u v
      · refine ternary_oneInThree_of_abc (a := if C u = cF then 1 else 0)
          (b := if C v = cF then 1 else 0) (c := if C u ≠ cF ∧ C v ≠ cF then 1 else 0) ?_ ?_ ?_
          (by by_cases huC : C u = cF
              · simp [huC, show C v ≠ cF from fun h => C.valid hadj (huC.trans h.symm)]
              · by_cases hvC : C v = cF <;> simp [huC, hvC])
        all_goals
          first | rw [hmap 0] | rw [hmap 1] | rw [hmap 2]
          simp only [threeColorToOneInThreeTuple, hm, hk, u, v, k, q, ↓reduceDIte, hadj, ↓reduceIte]
          first | exact threeColorToOneInThreeMapNat_var C u.2 cF |
            exact threeColorToOneInThreeMapNat_var C v.2 cF |
            exact threeColorToOneInThreeMapNat_edge C hk
      · refine ternary_oneInThree_of_abc (a := 1) (b := 0) (c := 0) ?_ ?_ ?_
          (Or.inl ⟨rfl, rfl, rfl⟩)
        all_goals
          first | rw [hmap 0] | rw [hmap 1] | rw [hmap 2]
          simp only [threeColorToOneInThreeTuple, hm, hk, u, v, k, q, ↓reduceDIte, hadj, ↓reduceIte]
          first | exact threeColorToOneInThreeMapNat_one I C |
            exact threeColorToOneInThreeMapNat_off I C

private lemma computableInPolyTime_threeColorToOneInThree :
    CPT SimpleGraph.encodeFinGraph (encodeFinCSPInstance ternarySig) threeColorToOneInThree := by
  let encP := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hV0 := computableInPolyTime_finGraph_numVerts
  have hN : CPT encP unaryUnit (fun p : SimpleGraph.FinGraph × ℕ => p.1.1) := pfst.comp hV0
  have h3N := pmul (pconst 3) hN; have h3N2 := pmul (pconst 3) (pmul hN hN)
  have hm_n := plt psnd hN; have hm_tot := plt psnd (padd hN h3N2)
  have hk := psub psnd hN; have hq := pdiv hk (pconst 3); have hc := pmod hk (pconst 3)
  have hadj := pgetD (pfst.comp computableInPolyTime_finGraph_encode) hq; have hd0 := padd h3N h3N2
  let ite3 (a b c : SimpleGraph.FinGraph × ℕ → ℕ) (ha : CPT encP unaryUnit a)
      (hb : CPT encP unaryUnit b) (hc' : CPT encP unaryUnit c) :=
    ComputableInPolyTime.ite hm_tot (ComputableInPolyTime.ite hm_n ha
      (ComputableInPolyTime.ite hadj hb hc')) (pconst 0)
  refine computableInPolyTime_rangeTernary threeColorToOneInThree (fun I => I.1 + 3 * (I.1 * I.1))
    threeColorToOneInThreeTuple
    (padd (padd (pmul (pconst 3) hV0) (pmul (pconst 3) (pmul hV0 hV0))) (pconst 2))
    (padd hV0 (pmul (pconst 3) (pmul hV0 hV0))) _ _ _
    (ite3 _ _ _ (pmul (pconst 3) psnd) (padd (pmul (pconst 3) (pdiv hq hN)) hc)
      (padd hd0 (pconst 1)))
    (ite3 _ _ _ (padd (pmul (pconst 3) psnd) (pconst 1))
      (padd (pmul (pconst 3) (pmod hq hN)) hc) hd0)
    (ite3 _ _ _ (padd (pmul (pconst 3) psnd) (pconst 2)) (padd h3N hk) hd0)
    (fun _ _ => rfl) (fun I m htot => by
      classical
      by_cases hm' : m < I.1
      · simp [threeColorToOneInThreeTuple, htot, hm']
      · have hk' : m - I.1 < 3 * (I.1 * I.1) := by omega
        have hq' : (m - I.1) / 3 < I.1 * I.1 := Nat.div_lt_of_lt_mul hk'
        have hn0 := pos_of_lt_mul_self hq'
        simp only [threeColorToOneInThreeTuple, hm', ↓reduceDIte, hk', Function.comp_apply]
        rw [getD_encodeFinGraph_eq_decide I hq']
        by_cases hadj' : I.2.Adj ⟨(m - I.1) / 3 / I.1, Nat.div_lt_of_lt_mul hq'⟩
            ⟨(m - I.1) / 3 % I.1, Nat.mod_lt ((m - I.1) / 3) hn0⟩ <;> simp [htot, hadj'])
    (fun I m htot => by simp [htot])

/-- $\mathrm{CSP}(\mathbf{1\text{-in-}3})$ is unconditionally $\mathrm{NP}$-complete under
`encodeFinCSPInstance ternarySig`. -/
theorem ex32_oneInThree_isNPComplete :
    IsNPComplete (encodeFinCSPInstance ternarySig)
      (finCSPLanguage ternarySig oneInThreeStructure) := by
  let _ : Finite oneInThreeStructure.Carrier := inferInstanceAs (Finite (Fin 2))
  exact isNPComplete_iff.mpr ⟨finCSPLanguage_inNP ternarySig oneInThreeStructure,
    isNPHard_finCSP_of_threeColorable_reducible ternarySig (polyTimeManyOneReducible_iff.mpr
      ⟨threeColorToOneInThree, computableInPolyTime_threeColorToOneInThree,
        fun I => (threeColorToOneInThree_mem_iff I).symm⟩)⟩

private def mnae3ToAlicePowerOneInThreeTuple (Φ : MNAE3SATInstance) (m : ℕ) :
    Fin 3 → Fin (2 * Φ.numVars + 1) :=
  if h1 : m < Φ.numVars then ![⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩, ⟨2 * m, by omega⟩]
  else if h2 : m < 2 * Φ.numVars then
    ![⟨2 * (m - Φ.numVars) + 1, by omega⟩, ⟨2 * (m - Φ.numVars), by omega⟩,
      ⟨2 * (m - Φ.numVars) + 1, by omega⟩]
  else if h3 : m < 2 * Φ.numVars + Φ.clauses.length then
    let c := Φ.clauses[m - 2 * Φ.numVars]'(by omega)
    ![⟨2 * c.1.1, by have := c.1.2; omega⟩, ⟨2 * c.2.1.1, by have := c.2.1.2; omega⟩,
      ⟨2 * c.2.2.1, by have := c.2.2.2; omega⟩]
  else ![⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩]

private def mnae3ToAlicePowerOneInThree (Φ : MNAE3SATInstance) : FinCSPInstance ternarySig :=
  ⟨2 * Φ.numVars + 1, fun _ =>
    (List.range (2 * Φ.numVars + Φ.clauses.length)).map (mnae3ToAlicePowerOneInThreeTuple Φ)⟩

private lemma alicePower_oneInThree_pair_mem {a b : Fin 2 → Fin 2}
    (h1 : ![a, b, a] ∈ (alicePower 2 oneInThreeStructure).rel ())
    (h2 : ![b, a, b] ∈ (alicePower 2 oneInThreeStructure).rel ()) :
    a = ![0, 1] ∨ a = ![1, 0] := by
  obtain ⟨j, i, hi, hu⟩ := h1; obtain ⟨j', i', hi', hu'⟩ := h2
  have hba : i = 1 := by
    fin_cases i <;> [exact absurd (hu 2 hi) (by decide); rfl; exact absurd (hu 0 hi) (by decide)]
  have hab : i' = 1 := by
    fin_cases i' <;>
      [exact absurd (hu' 2 hi') (by decide); rfl; exact absurd (hu' 0 hi') (by decide)]
  subst hba; subst hab
  have haj0 : a j = 0 := by
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (a j) with h | h
    · exact h
    · exact absurd (hu 0 h) (by decide)
  fin_cases j <;> fin_cases j'
  · exact absurd (haj0.symm.trans hi') (by decide)
  · left; funext k; fin_cases k <;> [exact haj0; exact hi']
  · right; funext k; fin_cases k <;> [exact hi'; exact haj0]
  · exact absurd (haj0.symm.trans hi') (by decide)

private lemma alicePower_oneInThree_alt_mem (b : Bool) :
    ![naeTwoToAlicePowerOneInThreeFun (if b then 1 else 0),
      naeTwoToAlicePowerOneInThreeFun (if b then 0 else 1),
      naeTwoToAlicePowerOneInThreeFun (if b then 1 else 0)] ∈
      (alicePower 2 oneInThreeStructure).rel () := by
  cases b
  · exact ⟨0, 1, rfl, fun k hk => by fin_cases k <;> first | rfl | exact absurd hk (by decide)⟩
  · exact ⟨1, 1, rfl, fun k hk => by fin_cases k <;> first | rfl | exact absurd hk (by decide)⟩

private lemma alicePower_oneInThree_alt_mem' (b : Bool) :
    ![naeTwoToAlicePowerOneInThreeFun (if b then 0 else 1),
      naeTwoToAlicePowerOneInThreeFun (if b then 1 else 0),
      naeTwoToAlicePowerOneInThreeFun (if b then 0 else 1)] ∈
      (alicePower 2 oneInThreeStructure).rel () := by
  cases b <;> [exact alicePower_oneInThree_alt_mem true; exact alicePower_oneInThree_alt_mem false]

private def mnae3AliceMapNat (Φ : MNAE3SATInstance) (τ : Fin Φ.numVars → Bool) (z : ℕ) :
    Fin 2 → Fin 2 :=
  if hz : z < 2 * Φ.numVars then
    if z % 2 = 0 then naeTwoToAlicePowerOneInThreeFun (if τ ⟨z / 2, by omega⟩ then 1 else 0)
    else naeTwoToAlicePowerOneInThreeFun (if τ ⟨z / 2, by omega⟩ then 0 else 1)
  else ![0, 1]

private lemma mnae3AliceMapNat_even (Φ : MNAE3SATInstance) (τ : Fin Φ.numVars → Bool)
    {v : ℕ} (hv : v < Φ.numVars) : mnae3AliceMapNat Φ τ (2 * v) =
      naeTwoToAlicePowerOneInThreeFun (if τ ⟨v, hv⟩ then 1 else 0) := by
  dsimp only [mnae3AliceMapNat]; simp [show 2 * v < 2 * Φ.numVars by omega]

private lemma mnae3AliceMapNat_odd (Φ : MNAE3SATInstance) (τ : Fin Φ.numVars → Bool)
    {v : ℕ} (hv : v < Φ.numVars) : mnae3AliceMapNat Φ τ (2 * v + 1) =
      naeTwoToAlicePowerOneInThreeFun (if τ ⟨v, hv⟩ then 0 else 1) := by
  dsimp only [mnae3AliceMapNat]
  simp [show 2 * v + 1 < 2 * Φ.numVars by omega, show (2 * v + 1) % 2 = 1 by omega,
    show (2 * v + 1) / 2 = v by omega]

private lemma mnae3ToAlicePowerOneInThree_mem_iff (Φ : MNAE3SATInstance) :
    mnae3ToAlicePowerOneInThree Φ ∈
        finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure) ↔
      Φ ∈ mnae3SATLanguage := by
  classical
  rw [mem_finCSPLanguage_iff, homomorphic_iff, mem_mnae3SATLanguage_iff,
    MNAE3SATInstance.isFeasible_iff]
  have hnv : (mnae3ToAlicePowerOneInThree Φ).numVerts = 2 * Φ.numVars + 1 := rfl
  constructor
  · rintro ⟨f⟩
    have hpair : ∀ v : Fin Φ.numVars,
        f ⟨2 * v.1, by rw [hnv]; omega⟩ = (![0, 1] : Fin 2 → Fin 2) ∨
        f ⟨2 * v.1, by rw [hnv]; omega⟩ = (![1, 0] : Fin 2 → Fin 2) := fun v => by
      have h1 := f.map_rel () (List.mem_map.mpr ⟨v.1, List.mem_range.mpr (by omega), rfl⟩)
      have h2 := f.map_rel () (List.mem_map.mpr
        ⟨Φ.numVars + v.1, List.mem_range.mpr (by omega), rfl⟩)
      have h1' : ![f ⟨2 * v.1, by rw [hnv]; omega⟩, f ⟨2 * v.1 + 1, by rw [hnv]; omega⟩,
          f ⟨2 * v.1, by rw [hnv]; omega⟩] ∈ (alicePower 2 oneInThreeStructure).rel () := by
        refine (congrArg (· ∈ _) (ternary_vec3_eq _ _ ?_ ?_ ?_)).mp h1 <;>
          · simp only [mnae3ToAlicePowerOneInThreeTuple, v.2, ↓reduceDIte]; rfl
      have h2' : ![f ⟨2 * v.1 + 1, by rw [hnv]; omega⟩, f ⟨2 * v.1, by rw [hnv]; omega⟩,
          f ⟨2 * v.1 + 1, by rw [hnv]; omega⟩] ∈ (alicePower 2 oneInThreeStructure).rel () := by
        refine (congrArg (· ∈ _) (ternary_vec3_eq _ _ ?_ ?_ ?_)).mp h2 <;>
          · simp only [mnae3ToAlicePowerOneInThreeTuple,
              show ¬ Φ.numVars + v.1 < Φ.numVars by omega,
              show Φ.numVars + v.1 < 2 * Φ.numVars by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left]
            rfl
      exact alicePower_oneInThree_pair_mem h1' h2'
    let τ : Fin Φ.numVars → Bool :=
      fun v => decide (f ⟨2 * v.1, by rw [hnv]; omega⟩ = (![1, 0] : Fin 2 → Fin 2))
    have hf_eq : ∀ v : Fin Φ.numVars,
        f ⟨2 * v.1, by rw [hnv]; omega⟩ = naeTwoToAlicePowerOneInThreeFun (if τ v then 1 else 0) :=
      fun v => by rcases hpair v with h | h <;> simp [τ, h] <;> rfl
    refine ⟨τ, fun c hc => ?_⟩; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    have hrel := f.map_rel () (List.mem_map.mpr
      ⟨2 * Φ.numVars + idx, List.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨hn1, hn2, hn3⟩ : ¬ 2 * Φ.numVars + idx < Φ.numVars ∧
        ¬ 2 * Φ.numVars + idx < 2 * Φ.numVars ∧
        2 * Φ.numVars + idx < 2 * Φ.numVars + Φ.clauses.length := by omega
    have hrel' : (naeTwoToAlicePowerOneInThreeFun ∘
        ![if τ Φ.clauses[idx].1 then 1 else 0, if τ Φ.clauses[idx].2.1 then 1 else 0,
          if τ Φ.clauses[idx].2.2 then 1 else 0]) ∈
        (alicePower 2 oneInThreeStructure).rel () := by
      refine (congrArg (· ∈ _) (ternary_vec3_eq _ _ ?_ ?_ ?_)).mp hrel <;>
        · simp only [mnae3ToAlicePowerOneInThreeTuple, hn1, hn2, hn3, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          exact hf_eq _
    have hnae := (naeTwoToAlicePowerOneInThreeFun_rel_iff _).mp hrel'
    rw [mem_naeStructure_rel_iff 3 2 ()] at hnae; rw [MNAE3Clause.satisfies_iff]
    exact fun ⟨h12, h23⟩ => hnae fun i j => by fin_cases i <;> fin_cases j <;> simp [h12, h23]
  · rintro ⟨τ, hτ⟩; refine ⟨⟨fun z => mnae3AliceMapNat Φ τ z.1, fun R t ht => ?_⟩⟩
    obtain ⟨m, hm_rng, hmem⟩ := List.mem_map.mp (ht : t ∈ (mnae3ToAlicePowerOneInThree Φ).tuples R)
    rw [List.mem_range] at hm_rng
    have hmem_val : ∀ j : Fin 3, (tAt t j).1 = (mnae3ToAlicePowerOneInThreeTuple Φ m j).1 :=
      fun j => congrArg Fin.val (congr_fun hmem ⟨j.1, j.2⟩).symm
    have htuple : (fun j : Fin 3 => mnae3AliceMapNat Φ τ (tAt t j).1) =
        ![mnae3AliceMapNat Φ τ (mnae3ToAlicePowerOneInThreeTuple Φ m 0).1,
          mnae3AliceMapNat Φ τ (mnae3ToAlicePowerOneInThreeTuple Φ m 1).1,
          mnae3AliceMapNat Φ τ (mnae3ToAlicePowerOneInThreeTuple Φ m 2).1] :=
      funext (fin3_eq_cases (congrArg _ (hmem_val 0)) (congrArg _ (hmem_val 1))
        (congrArg _ (hmem_val 2)))
    change (fun j : Fin 3 => mnae3AliceMapNat Φ τ (tAt t j).1) ∈
      (alicePower 2 oneInThreeStructure).rel ()
    rw [htuple]; dsimp only [mnae3ToAlicePowerOneInThreeTuple]
    by_cases h1 : m < Φ.numVars
    · simp only [h1, ↓reduceDIte]
      change ![mnae3AliceMapNat Φ τ (2 * m), mnae3AliceMapNat Φ τ (2 * m + 1),
        mnae3AliceMapNat Φ τ (2 * m)] ∈ _
      rw [mnae3AliceMapNat_even Φ τ h1, mnae3AliceMapNat_odd Φ τ h1]
      exact alicePower_oneInThree_alt_mem (τ ⟨m, h1⟩)
    · by_cases h2 : m < 2 * Φ.numVars
      · have hm' : m - Φ.numVars < Φ.numVars := by omega
        simp only [h1, h2, ↓reduceDIte]
        change ![mnae3AliceMapNat Φ τ (2 * (m - Φ.numVars) + 1),
          mnae3AliceMapNat Φ τ (2 * (m - Φ.numVars)),
          mnae3AliceMapNat Φ τ (2 * (m - Φ.numVars) + 1)] ∈ _
        rw [mnae3AliceMapNat_odd Φ τ hm', mnae3AliceMapNat_even Φ τ hm']
        exact alicePower_oneInThree_alt_mem' (τ ⟨m - Φ.numVars, hm'⟩)
      · let c := Φ.clauses[m - 2 * Φ.numVars]'(by omega)
        let y : Fin 3 → Fin 2 := ![if τ c.1 then 1 else 0, if τ c.2.1 then 1 else 0,
          if τ c.2.2 then 1 else 0]
        have hy_nae : y ∈ (naeStructure 3 2).rel (() : (nArySig 3).Symbol) := by
          rw [mem_naeStructure_rel_iff 3 2 ()]; intro hall
          exact (MNAE3Clause.satisfies_iff.mp (hτ c (List.getElem_mem _)))
            ⟨bool_ite_fin2_inj (hall 0 1), bool_ite_fin2_inj (hall 1 2)⟩
        simp only [h1, h2, hm_rng, ↓reduceDIte]
        change ![mnae3AliceMapNat Φ τ (2 * c.1.1), mnae3AliceMapNat Φ τ (2 * c.2.1.1),
          mnae3AliceMapNat Φ τ (2 * c.2.2.1)] ∈ _
        rw [mnae3AliceMapNat_even Φ τ c.1.2, mnae3AliceMapNat_even Φ τ c.2.1.2,
          mnae3AliceMapNat_even Φ τ c.2.2.2, ← comp_vec3 naeTwoToAlicePowerOneInThreeFun]
        exact (naeTwoToAlicePowerOneInThreeFun_rel_iff y).mpr hy_nae

private lemma computableInPolyTime_mnae3ToAlicePowerOneInThree :
    CPT encodeMNAE3 (encodeFinCSPInstance ternarySig) mnae3ToAlicePowerOneInThree := by
  let encP := encodeProdList encodeMNAE3 unaryUnit
  have hN0 := computableInPolyTime_numVars_mnae3; have hM0 := computableInPolyTime_numClauses_mnae3
  have hN : CPT encP unaryUnit (fun p : MNAE3SATInstance × ℕ => p.1.numVars) := pfst.comp hN0
  have h2N := pmul (pconst 2) hN; have htot := padd h2N (pfst.comp hM0)
  have h1 := plt psnd hN; have h2 := plt psnd h2N; have h3 := plt psnd htot
  have hmN := psub psnd hN; have hm2N := psub psnd h2N
  have hc1 := (pfst.prodMk hm2N).comp computableInPolyTime_clauseVar1_mnae3
  have hc2 := (pfst.prodMk hm2N).comp computableInPolyTime_clauseVar2_mnae3
  have hc3 := (pfst.prodMk hm2N).comp computableInPolyTime_clauseVar3_mnae3
  let ite3 (a b c : MNAE3SATInstance × ℕ → ℕ) (ha : CPT encP unaryUnit a)
      (hb : CPT encP unaryUnit b) (hc : CPT encP unaryUnit c) :=
    ComputableInPolyTime.ite h1 ha (ComputableInPolyTime.ite h2 hb
      (ComputableInPolyTime.ite h3 hc (pconst 0)))
  refine computableInPolyTime_rangeTernary mnae3ToAlicePowerOneInThree
    (fun Φ => 2 * Φ.numVars + Φ.clauses.length) mnae3ToAlicePowerOneInThreeTuple
    (padd (pmul (pconst 2) hN0) (pconst 1)) (padd (pmul (pconst 2) hN0) hM0) _ _ _
    (ite3 _ _ _ (pmul (pconst 2) psnd) (padd (pmul (pconst 2) hmN) (pconst 1))
      (pmul (pconst 2) hc1))
    (ite3 _ _ _ (padd (pmul (pconst 2) psnd) (pconst 1)) (pmul (pconst 2) hmN)
      (pmul (pconst 2) hc2))
    (ite3 _ _ _ (pmul (pconst 2) psnd) (padd (pmul (pconst 2) hmN) (pconst 1))
      (pmul (pconst 2) hc3))
    (fun _ _ => rfl) (fun Φ m htot' => by
      by_cases h1' : m < Φ.numVars
      · simp [mnae3ToAlicePowerOneInThreeTuple, h1']
      · by_cases h2' : m < 2 * Φ.numVars
        · simp [mnae3ToAlicePowerOneInThreeTuple, h1', h2']
        · have hcl : m - 2 * Φ.numVars < Φ.clauses.length := by omega
          simp only [mnae3ToAlicePowerOneInThreeTuple, h1', h2', htot', ↓reduceDIte,
            Function.comp_apply]; simp [List.getElem?_eq_getElem hcl])
    (fun Φ m htot' => by
      have h1' : ¬ m < Φ.numVars := by omega
      have h2' : ¬ m < 2 * Φ.numVars := by omega
      simp [htot', h1', h2'])

/-- Example 31: $\mathrm{CSP}(\mathbf{1\text{-in-}3}^{\to 2})$ is unconditionally
$\mathrm{NP}$-complete under `encodeFinCSPInstance ternarySig`. -/
theorem ex32_alicePower_oneInThree_isNPComplete :
    IsNPComplete (encodeFinCSPInstance ternarySig)
      (finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure)) := by
  let _ : Finite (alicePower 2 oneInThreeStructure).Carrier :=
    inferInstanceAs (Finite (Fin 2 → Fin 2))
  exact isNPComplete_iff.mpr ⟨finCSPLanguage_inNP ternarySig (alicePower 2 oneInThreeStructure),
    isNPHard_finCSP_of_mnae3_reducible ternarySig (polyTimeManyOneReducible_iff.mpr
      ⟨mnae3ToAlicePowerOneInThree, computableInPolyTime_mnae3ToAlicePowerOneInThree,
        fun Φ => (mnae3ToAlicePowerOneInThree_mem_iff Φ).symm⟩)⟩

/-! ### Non-Vacuity Witnesses for All Six Benchmark CSP Languages -/

private lemma fin1_eq (x y : Fin 1) : x = y := Subsingleton.elim x y
private lemma fin1_comp_eq {V : Type*} (f : Fin 1 → V) (t : Fin 3 → Fin 1) :
    f ∘ t = fun _ => f 0 := funext fun _ => congrArg f (fin1_eq _ _)
private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

/-- Non-vacuity witness for `finCSPLanguage twoTernarySig ex31StructureY`. -/
theorem exists_mem_and_not_mem_ex31_Y :
    ∃ I₁ I₂ : FinCSPInstance twoTernarySig,
      I₁ ∈ finCSPLanguage twoTernarySig ex31StructureY ∧
      I₂ ∉ finCSPLanguage twoTernarySig ex31StructureY := by
  let I₁ : FinCSPInstance twoTernarySig := ⟨2, fun _ => [![(0 : Fin 2), 0, 1]]⟩
  refine ⟨I₁, ⟨1, fun _ => [![(0 : Fin 1), 0, 0]]⟩, ⟨⟨id, fun R t ht => ?_⟩⟩, fun ⟨f⟩ => ?_⟩
  · obtain rfl := List.mem_singleton.mp (ht : t ∈ I₁.tuples R)
    fin_cases R <;> [exact (by decide : id ∘ (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2) ≠ fun _ => 0);
      exact (by decide : id ∘ (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2) ≠ fun _ => 1)]
  · exact ex31StructureY_no_constant_hom (f (0 : Fin 1))
      ⟨fin1_comp_eq f _ ▸ f.map_rel 0 (List.mem_singleton.mpr rfl),
       fin1_comp_eq f _ ▸ f.map_rel 1 (List.mem_singleton.mpr rfl)⟩

/-- Non-vacuity witness for `finCSPLanguage threeTernarySig ex31StructureYPrime`. -/
theorem exists_mem_and_not_mem_ex31_YPrime :
    ∃ I₁ I₂ : FinCSPInstance threeTernarySig,
      I₁ ∈ finCSPLanguage threeTernarySig ex31StructureYPrime ∧
      I₂ ∉ finCSPLanguage threeTernarySig ex31StructureYPrime := by
  let I₁ : FinCSPInstance threeTernarySig := ⟨2, fun _ => [![(0 : Fin 2), 0, 1]]⟩
  refine ⟨I₁, ⟨1, fun _ => [![(0 : Fin 1), 0, 0]]⟩, ⟨⟨id, fun R t ht => ?_⟩⟩,
    fun ⟨f⟩ => f.map_rel 2 (List.mem_singleton.mpr rfl) fun _ _ => congrArg f (fin1_eq _ _)⟩
  obtain rfl := List.mem_singleton.mp (ht : t ∈ I₁.tuples R)
  fin_cases R <;>
    [exact (by decide : id ∘ (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2) ≠ fun _ => 0);
     exact (by decide : id ∘ (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2) ≠ fun _ => 1);
     exact (by decide : ¬ ∀ i j : Fin 3, (id ∘ (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2)) i =
       (id ∘ (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2)) j)]

/-- Non-vacuity witness for `finCSPLanguage ternarySig (naeStructure 3 4)`. -/
theorem exists_mem_and_not_mem_ex31_naeFour :
    ∃ I₁ I₂ : FinCSPInstance ternarySig,
      I₁ ∈ finCSPLanguage ternarySig (naeStructure 3 4) ∧
      I₂ ∉ finCSPLanguage ternarySig (naeStructure 3 4) := by
  let I₁ : FinCSPInstance ternarySig := ⟨2, fun _ => [![(0 : Fin 2), 1, 0]]⟩
  let g : Fin 2 → Fin 4 := fun v => if v = 0 then 0 else 1
  refine ⟨I₁, ⟨1, fun _ => [![(0 : Fin 1), 0, 0]]⟩, ⟨⟨g, fun R t ht => ?_⟩⟩,
    fun ⟨f⟩ => f.map_rel () (List.mem_singleton.mpr rfl) fun _ _ => congrArg f (fin1_eq _ _)⟩
  obtain rfl := List.mem_singleton.mp (ht : t ∈ I₁.tuples R)
  exact (mem_naeStructure_rel_iff 3 4 (() : (nArySig 3).Symbol)
    (g ∘ (![(0 : Fin 2), 1, 0] : Fin 3 → Fin 2))).mpr fun h =>
    absurd (congrArg Fin.val (h 0 1)) (by decide)

/-- Non-vacuity witness for `finCSPLanguage threeTernarySig (alicePower 2 ex31StructureYPrime)`. -/
theorem exists_mem_and_not_mem_ex31_alicePower_YPrime :
    ∃ I₁ I₂ : FinCSPInstance threeTernarySig,
      I₁ ∈ finCSPLanguage threeTernarySig (alicePower 2 ex31StructureYPrime) ∧
      I₂ ∉ finCSPLanguage threeTernarySig (alicePower 2 ex31StructureYPrime) := by
  let I₁ : FinCSPInstance threeTernarySig := ⟨2, fun _ => [![(0 : Fin 2), 1, 0]]⟩
  let g : Fin 2 → Fin 2 → Fin 2 := fun v => if v = 0 then ![0, 1] else ![1, 0]
  refine ⟨I₁, ⟨1, fun _ => [![(0 : Fin 1), 0, 0]]⟩, ⟨⟨g, fun R t ht => ?_⟩⟩, fun ⟨f⟩ =>
    ex31_alicePower_two_YPrime_no_constant (f (0 : Fin 1))
      (fin1_comp_eq f _ ▸ f.map_rel 2 (List.mem_singleton.mpr rfl))⟩
  obtain rfl := List.mem_singleton.mp (ht : t ∈ I₁.tuples R); fin_cases R
  · exact ⟨0, fun h => absurd (congrArg Fin.val (congr_fun h 1)) (by decide)⟩
  · exact ⟨0, fun h => absurd (congrArg Fin.val (congr_fun h 0)) (by decide)⟩
  · exact ⟨0, fun h => absurd (congrArg Fin.val (h 0 1)) (by decide)⟩

/-- Non-vacuity witness for `finCSPLanguage ternarySig oneInThreeStructure`. -/
theorem exists_mem_and_not_mem_ex32_oneInThree :
    ∃ I₁ I₂ : FinCSPInstance ternarySig,
      I₁ ∈ finCSPLanguage ternarySig oneInThreeStructure ∧
      I₂ ∉ finCSPLanguage ternarySig oneInThreeStructure := by
  let I₁ : FinCSPInstance ternarySig := ⟨2, fun _ => [![(1 : Fin 2), 0, 0]]⟩
  refine ⟨I₁, ⟨1, fun _ => [![(0 : Fin 1), 0, 0]]⟩, ⟨⟨id, fun R t ht => ?_⟩⟩, fun ⟨f⟩ => ?_⟩
  · cases R; obtain rfl := List.mem_singleton.mp (ht : t ∈ I₁.tuples ())
    exact ⟨0, rfl, fin3_eq_cases (fun _ => rfl)
      (fun h => absurd (show (0 : Fin 2) = 1 from h) fin2_zero_ne_one)
      (fun h => absurd (show (0 : Fin 2) = 1 from h) fin2_zero_ne_one)⟩
  · rcases f.map_rel () (List.mem_singleton.mpr rfl) with ⟨_, hi, hu⟩
    exact absurd ((hu 0 ((congrArg f (fin1_eq _ _)).trans hi)).trans
      (hu 1 ((congrArg f (fin1_eq _ _)).trans hi)).symm) (by decide)

/-- Non-vacuity witness for `finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure)`. -/
theorem exists_mem_and_not_mem_ex32_alicePower_oneInThree :
    ∃ I₁ I₂ : FinCSPInstance ternarySig,
      I₁ ∈ finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure) ∧
      I₂ ∉ finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure) := by
  let I₁ : FinCSPInstance ternarySig := ⟨2, fun _ => [![(1 : Fin 2), 0, 0]]⟩
  let g : Fin 2 → Fin 2 → Fin 2 := ![![(0 : Fin 2), 0], ![(1 : Fin 2), 1]]
  refine ⟨I₁, ⟨1, fun _ => [![(0 : Fin 1), 0, 0]]⟩, ⟨⟨g, fun R t ht => ?_⟩⟩, fun ⟨f⟩ => ?_⟩
  · cases R; obtain rfl := List.mem_singleton.mp (ht : t ∈ I₁.tuples ())
    exact ⟨0, 0, rfl, fin3_eq_cases (fun _ => rfl)
      (fun h => absurd (show (0 : Fin 2) = 1 from h) fin2_zero_ne_one)
      (fun h => absurd (show (0 : Fin 2) = 1 from h) fin2_zero_ne_one)⟩
  · rcases f.map_rel () (List.mem_singleton.mpr rfl) with ⟨j, _, hi, hu⟩
    exact absurd ((hu 0 ((congrArg (f · j) (fin1_eq _ _)).trans hi)).trans
      (hu 1 ((congrArg (f · j) (fin1_eq _ _)).trans hi)).symm) (by decide)

end Example30And31NPCompleteness

/-! ## Section 4: Example 31 PCSP Complexity Completeness & Tractability Dichotomy -/

section Example31PCSPDichotomy

open PaperLib.Computability

/-- $\mathrm{CSP}(\mathbf{K}_n)$ belongs to $\mathrm{NP}$ under
`encodeFinCSPInstance binarySig`. -/
theorem ex32_completeGraph_inNP (n : ℕ) :
    InNP (encodeFinCSPInstance binarySig) (finCSPLanguage binarySig (completeGraph n)) := by
  let _ : Finite (completeGraph n).Carrier := inferInstanceAs (Finite (Fin n))
  exact finCSPLanguage_inNP binarySig (completeGraph n)

/-- $\mathrm{CSP}(\mathbf{K}_n^{\to k})$ belongs to $\mathrm{NP}$ under
`encodeFinCSPInstance binarySig`. -/
theorem ex32_alicePower_completeGraph_inNP (k n : ℕ) :
    InNP (encodeFinCSPInstance binarySig)
      (finCSPLanguage binarySig (alicePower k (completeGraph n))) := by
  let _ : Finite (alicePower k (completeGraph n)).Carrier :=
    inferInstanceAs (Finite (Fin k → Fin n))
  exact finCSPLanguage_inNP binarySig (alicePower k (completeGraph n))

/-- Exact identification of `relStructureToRelStruct (completeGraph n)` with
`completeGraphRelStruct n`. -/
@[simp, grind =] theorem relStructureToRelStruct_completeGraph_eq (n : ℕ) :
    relStructureToRelStruct (completeGraph n) = completeGraphRelStruct n := rfl

/-- Example 31 (PromiseCSP hardness on `FinRelInstance 2`): for every `k ≥ 1`, there exists
`N ≥ 3` such that for all `n ≥ N`, $\mathrm{PCSP}(\mathbf{K}_n, \mathbf{K}_n^{\to k})$ is
promise $\mathrm{NP}$-hard. -/
theorem ex32_pcsp_completeGraph_alicePower_relStruct_isPromiseNPHard {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      IsPromiseNPHard (encodeFinRelInstance 2)
        (pcspYes (relStructureToRelStruct (completeGraph n)))
        (pcspNo (relStructureToRelStruct (alicePower k (completeGraph n)))) := by
  obtain ⟨N, hN3, hHard⟩ := isPromiseNPHard_pcsp_completeGraphRelStruct_pow hk
  refine ⟨N, hN3, fun n hn => ?_⟩
  obtain ⟨f, _⟩ := alicePower_completeGraph_iso k n
  have hhom : HasRelHom (relStructureToRelStruct (alicePower k (completeGraph n)))
      (completeGraphRelStruct (n ^ k)) :=
    hasRelHom_iff.mpr ⟨f.toFun, isRelHom_iff.mpr fun t ht => f.map_rel () ht⟩
  exact (hHard n hn).of_same_reducible
    (polyTimePromiseReducible_of_hom (HasRelHom.refl (completeGraphRelStruct n)) hhom)

/-- Example 31 (PromiseCSP hardness on `FinCSPInstance binarySig`): for every `k ≥ 1`, there
exists `N ≥ 3` such that for all `n ≥ N`,
$\mathrm{PCSP}(\mathbf{K}_n, \mathbf{K}_n^{\to k})$ is promise $\mathrm{NP}$-hard. -/
theorem ex32_pcsp_completeGraph_alicePower_isPromiseNPHard {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      IsPromiseNPHard (encodeFinCSPInstance binarySig)
        (finCSPLanguage binarySig (completeGraph n))
        (finCSPLanguage binarySig (alicePower k (completeGraph n)))ᶜ := by
  obtain ⟨N, hN3, hHard⟩ := ex32_pcsp_completeGraph_alicePower_relStruct_isPromiseNPHard hk
  exact ⟨N, hN3, fun n hn =>
    isPromiseNPHard_finCSPLanguage_of_pcsp (r := 2) (by omega) (hHard n hn)⟩

/-- Unconditional `k = 1` case of Example 31: for every `n ≥ 3`,
$\mathrm{PCSP}(\mathbf{K}_n, \mathbf{K}_n^{\to 1})$ is promise $\mathrm{NP}$-hard. -/
theorem ex32_pcsp_completeGraph_alicePower_one_isPromiseNPHard {n : ℕ} (hn : 3 ≤ n) :
    IsPromiseNPHard (encodeFinCSPInstance binarySig)
      (finCSPLanguage binarySig (completeGraph n))
      (finCSPLanguage binarySig (alicePower 1 (completeGraph n)))ᶜ := by
  have hAA' : HasRelHom (completeGraphRelStruct n)
      (relStructureToRelStruct (completeGraph n)) :=
    HasRelHom.refl (completeGraphRelStruct n)
  obtain ⟨f, _⟩ := alicePower_one_iso (completeGraph n)
  have hhom : HasRelHom (relStructureToRelStruct (alicePower 1 (completeGraph n)))
      (completeGraphRelStruct n) :=
    hasRelHom_iff.mpr ⟨f.toFun, isRelHom_iff.mpr fun t ht => f.map_rel () ht⟩
  exact isPromiseNPHard_finCSPLanguage_of_pcsp (r := 2) (by omega)
    ((isPromiseNPHard_pcsp_completeGraphRelStruct_self hn).of_same_reducible
      (polyTimePromiseReducible_of_hom hAA' hhom))

/-- Conditional collapse to $\mathrm{P} = \mathrm{NP}$ (via `threeSATLanguage ∈ InP`) if
$\mathrm{PCSP}(\mathbf{K}_n, \mathbf{K}_n^{\to k})$ admits a polynomial-time algorithm for
large `n`. -/
theorem ex32_pcsp_completeGraph_alicePower_inP_threeSAT_of_promiseInP {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      PromiseInP (encodeFinCSPInstance binarySig)
        (finCSPLanguage binarySig (completeGraph n))
        (finCSPLanguage binarySig (alicePower k (completeGraph n)))ᶜ →
      InP encodeThreeSAT threeSATLanguage := by
  obtain ⟨N, hN3, hHard⟩ := ex32_pcsp_completeGraph_alicePower_relStruct_isPromiseNPHard hk
  refine ⟨N, hN3, fun n hn hP => ?_⟩
  have hPRel : PromiseInP (encodeFinRelInstance 2)
      (pcspYes (relStructureToRelStruct (completeGraph n)))
      (pcspNo (relStructureToRelStruct (alicePower k (completeGraph n)))) :=
    hP.of_reducible (polyTimePromiseReducible_iff.mpr ⟨(nAryFinCSPToFinRel 2).symm,
      computableInPolyTime_finRelToNAryFinCSP (r := 2) (by omega),
      fun J hJ => (mem_finCSPLanguage_iff_mem_pcspYes (completeGraph n) _).mpr (by simpa using hJ),
      fun J hJ => (mem_compl_finCSPLanguage_iff_mem_pcspNo
        (alicePower k (completeGraph n)) _).mpr (by simpa using hJ)⟩)
  exact inP_threeSATLanguage_of_finRel_isPromiseNPHard_of_promiseInP (r := 2) (by omega)
    (hHard n hn) hPRel

/-- Non-vacuity witness for `finCSPLanguage binarySig (completeGraph n)` (`2 ≤ n`). -/
theorem exists_mem_and_not_mem_ex32_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    ∃ I₁ I₂ : FinCSPInstance binarySig,
      I₁ ∈ finCSPLanguage binarySig (completeGraph n) ∧
      I₂ ∉ finCSPLanguage binarySig (completeGraph n) := by
  let I₁ : FinCSPInstance binarySig := ⟨2, fun _ => [![(0 : Fin 2), 1]]⟩
  let I₂ : FinCSPInstance binarySig := ⟨1, fun _ => [![(0 : Fin 1), 0]]⟩
  let g : Fin 2 → Fin n := fun v => ⟨v.1, by omega⟩
  refine ⟨I₁, I₂, ⟨⟨g, fun R t ht => ?_⟩⟩, fun ⟨f⟩ => ?_⟩
  · cases R; obtain rfl := List.mem_singleton.mp (ht : t ∈ I₁.tuples ())
    refine (mem_completeGraph_rel_iff n () _).mpr fun h => ?_
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  · exact (mem_completeGraph_rel_iff n () _).mp (f.map_rel () (List.mem_singleton.mpr rfl)) rfl

/-- Exact identification of `relStructureToRelStruct oneInThreeStructure` with
`oneInThreeRelStruct`. -/
@[simp, grind =] theorem relStructureToRelStruct_oneInThree_eq :
    relStructureToRelStruct oneInThreeStructure = oneInThreeRelStruct := rfl

/-- Exact identification of `relStructureToRelStruct (naeStructure 3 2)` with
`naeTwoRelStruct`. -/
@[simp, grind =] theorem relStructureToRelStruct_naeTwo_eq :
    relStructureToRelStruct (naeStructure 3 2) = naeTwoRelStruct := rfl

/-- Polynomial-time promise decidability of $\mathrm{PCSP}(\mathbf{1\text{-in-}3},
\mathbf{NAE}_2)$ lifted to `FinCSPInstance ternarySig`. -/
theorem ex32_pcsp_oneInThree_naeTwo_promiseInP :
    PromiseInP (encodeFinCSPInstance ternarySig)
      (finCSPLanguage ternarySig oneInThreeStructure)
      (finCSPLanguage ternarySig (naeStructure 3 2))ᶜ :=
  promiseInP_finCSPLanguage_of_pcsp (Y₁ := oneInThreeStructure) (Y₂ := naeStructure 3 2)
    promiseInP_pcsp_oneInThree_naeTwo

/-- Example 31: $\mathrm{PCSP}(\mathbf{1\text{-in-}3}, (\mathbf{1\text{-in-}3})^{\to 2})$
is in $\mathrm{P}$ via the sandwich reduction to $\mathrm{PCSP}(\mathbf{1\text{-in-}3},
\mathbf{NAE}_2)$. -/
theorem ex32_pcsp_oneInThree_alicePower_promiseInP :
    PromiseInP (encodeFinCSPInstance ternarySig)
      (finCSPLanguage ternarySig oneInThreeStructure)
      (finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure))ᶜ := by
  obtain ⟨f, hf_cpt, hyes, hno⟩ := ex32_pcsp_oneInThree_alicePower_reducible_naeTwo
  exact ex32_pcsp_oneInThree_naeTwo_promiseInP.of_reducible
    (polyTimePromiseReducible_iff.mpr ⟨f, hf_cpt, hyes, fun I hI => hno I hI⟩)

/-- Example 31 dichotomy summary: both $\mathrm{CSP}(\mathbf{1\text{-in-}3})$ and
$\mathrm{CSP}((\mathbf{1\text{-in-}3})^{\to 2})$ are unconditionally $\mathrm{NP}$-complete,
$(\mathbf{1\text{-in-}3})^{\to 2}$ induces $\mathbf{NAE}_2$, and
$\mathrm{PCSP}(\mathbf{1\text{-in-}3}, (\mathbf{1\text{-in-}3})^{\to 2}) \in \mathrm{P}$. -/
theorem ex32_oneInThree_alicePower_dichotomy_summary :
    IsNPComplete (encodeFinCSPInstance ternarySig)
        (finCSPLanguage ternarySig oneInThreeStructure) ∧
      IsNPComplete (encodeFinCSPInstance ternarySig)
        (finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure)) ∧
      Isomorphic (naeStructure 3 2)
        ((alicePower 2 oneInThreeStructure).induce (Set.range naeTwoToAlicePowerOneInThreeFun)) ∧
      PromiseInP (encodeFinCSPInstance ternarySig)
        (finCSPLanguage ternarySig oneInThreeStructure)
        (finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure))ᶜ :=
  ⟨ex32_oneInThree_isNPComplete, ex32_alicePower_oneInThree_isNPComplete,
    naeTwo_iso_induce_alicePower_two_oneInThree, ex32_pcsp_oneInThree_alicePower_promiseInP⟩

end Example31PCSPDichotomy

end Papers.arxiv_2503_23206
