module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Naik, Lorenz Biegler, Russell Bent,
   Robert Parker, "Variable aggregation for nonlinear optimization problems",
   arXiv:2502.13869 (v3), https://arxiv.org/abs/2502.13869. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Data.Finset.Image

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Maximum Aggregation Set Problem and $\mathrm{NP}$ Membership

Formalizes the Maximum Aggregation Set Problem and its Balanced Linear Tearing special case from
Sakshi Naik, Lorenz Biegler, Russell Bent, and Robert Parker, *Variable aggregation for nonlinear
optimization problems* (`arXiv:2502.13869v3`), proving equivalence with ordered elimination
witnesses, polynomial-time instance embedding, and membership of both decision problems in
$\mathrm{NP}$ under standard Lean axioms.

Given a finite set of scalar variables $X$, a finite set of scalar algebraic constraints $C$, and
the corresponding bipartite variable-constraint incidence graph $G$ equipped with a subset of
linear variable-constraint edges, an aggregation set $\mathcal{M}$ is a matching of linear edges
of $G$ whose vertex-induced subgraph $G_{\mathcal{M}}$ admits row and column permutations placing
its incidence matrix in lower-triangular form. Identifying an aggregation set $\mathcal{M}$ of
maximum cardinality is formulated as the decision language
`Papers.«arxiv-2502.13869».maxAggregationLanguage` over
`Papers.«arxiv-2502.13869».MaxAggregationInstance` under the injective finite-alphabet encoding
`Papers.«arxiv-2502.13869».encodeMaxAggregation`.

Following Section 3.1, we also formalize the intermediate balanced, purely-linear,
perfect-matching tearing problem (`Papers.«arxiv-2502.13869».BalancedLinearTearingInstance`,
`Papers.«arxiv-2502.13869».balancedLinearTearingLanguage`), establish the exact equivalence
between unordered matching-plus-permutation aggregation sets and ordered elimination sequences
(`Papers.«arxiv-2502.13869».exists_isValidAggregationSet_card_le_iff_orderedWitness`), construct a
polynomial-time Karp embedding into `Papers.«arxiv-2502.13869».maxAggregationLanguage`, and prove
membership in $\mathrm{NP}$ via polynomial-time multi-stack Turing machine verifiers.

## Main declarations

- **Maximum Aggregation Set carrier, encoding, & witnesses**:
  `Papers.«arxiv-2502.13869».MaxAggregationInstance`,
  `Papers.«arxiv-2502.13869».MaxAggregationInstance.hasLinEdge`,
  `Papers.«arxiv-2502.13869».MaxAggregationInstance.hasEdge`,
  `Papers.«arxiv-2502.13869».MaxAggregationInstance.hasEdge_of_hasLinEdge`,
  `Papers.«arxiv-2502.13869».maxAggregationMatrixBits`,
  `Papers.«arxiv-2502.13869».encodeMaxAggregation`,
  `Papers.«arxiv-2502.13869».encodeMaxAggregation_injective`,
  `Papers.«arxiv-2502.13869».IsValidAggregationSet`,
  `Papers.«arxiv-2502.13869».IsOrderedAggregationWitness`,
  `Papers.«arxiv-2502.13869».exists_isValidAggregationSet_card_le_iff_orderedWitness`,
  `Papers.«arxiv-2502.13869».maxAggregationLanguage`,
  `Papers.«arxiv-2502.13869».mem_maxAggregationLanguage_iff_orderedWitness`,
  `Papers.«arxiv-2502.13869».yesWitnessMaxAggregation`,
  `Papers.«arxiv-2502.13869».noWitnessMaxAggregation`,
  `Papers.«arxiv-2502.13869».exists_mem_and_not_mem_maxAggregationLanguage`.
- **Balanced Linear Tearing subproblem**:
  `Papers.«arxiv-2502.13869».BalancedLinearTearingInstance`,
  `Papers.«arxiv-2502.13869».BalancedLinearTearingInstance.hasEdge`,
  `Papers.«arxiv-2502.13869».BalancedLinearTearingInstance.toMaxAggregation`,
  `Papers.«arxiv-2502.13869».BalancedLinearTearingInstance.diagMatching`,
  `Papers.«arxiv-2502.13869».BalancedLinearTearingInstance.diagMatching_isPerfectLinearMatching`,
  `Papers.«arxiv-2502.13869».balancedTearingOffDiagBits`,
  `Papers.«arxiv-2502.13869».encodeBalancedLinearTearing`,
  `Papers.«arxiv-2502.13869».encodeBalancedLinearTearing_injective`,
  `Papers.«arxiv-2502.13869».balancedLinearTearingLanguage`,
  `Papers.«arxiv-2502.13869».mem_balancedLinearTearingLanguage_iff_orderedWitness`,
  `Papers.«arxiv-2502.13869».yesWitnessBalancedLinearTearing`,
  `Papers.«arxiv-2502.13869».noWitnessBalancedLinearTearing`,
  `Papers.«arxiv-2502.13869».exists_mem_and_not_mem_balancedLinearTearingLanguage`.
- **Polynomial-time extractors, embedding, & $\mathrm{NP}$ membership**:
  `Papers.«arxiv-2502.13869».computableInPolyTime_numVars_maxAggregation`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_numCons_maxAggregation`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_matrixBits_maxAggregation`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_target_maxAggregation`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_size_balancedLinearTearing`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_offDiagBits_balancedLinearTearing`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_target_balancedLinearTearing`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_toMaxAggregation`,
  `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_balancedLinearTearing_maxAggregation`,
  `Papers.«arxiv-2502.13869».maxAggregationLanguage_inNP`,
  `Papers.«arxiv-2502.13869».balancedLinearTearingLanguage_inNP`.

## Source correspondence

- `var-elim.tex` (`arXiv:2502.13869v3`), Section 3
  (`\label{sec:methods}`), Section 3.1, Theorem 1 (`\label{thm:np-complete}`, lines 534–569):
  - Maximum Aggregation Set Problem and lower-triangular induced bipartite subgraphs:
    `Papers.«arxiv-2502.13869».MaxAggregationInstance`,
    `Papers.«arxiv-2502.13869».IsValidAggregationSet`,
    `Papers.«arxiv-2502.13869».IsOrderedAggregationWitness`,
    `Papers.«arxiv-2502.13869».exists_isValidAggregationSet_card_le_iff_orderedWitness`,
    `Papers.«arxiv-2502.13869».maxAggregationLanguage`,
    `Papers.«arxiv-2502.13869».maxAggregationLanguage_inNP`.
  - Balanced purely-linear perfect-matching tearing reduction step (lines 550–568):
    `Papers.«arxiv-2502.13869».BalancedLinearTearingInstance`,
    `Papers.«arxiv-2502.13869».BalancedLinearTearingInstance.toMaxAggregation`,
    `Papers.«arxiv-2502.13869».balancedLinearTearingLanguage`,
    `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_balancedLinearTearing_maxAggregation`,
    `Papers.«arxiv-2502.13869».balancedLinearTearingLanguage_inNP`.

-/

public section

namespace Papers.arxiv_2502_13869

open Computability

/-! ### Section 1: Maximum Aggregation Set Carrier, Encoding, and Semantics -/

/-- Canonical decision-problem instance of the Maximum Aggregation Set Problem: `numVars` scalar
variables, `numCons` scalar constraints, linear variable-constraint incidence `linEdge`,
strictly-nonlinear variable-constraint incidence `nonlinOnlyEdge`, and target cardinality
`target`. -/
structure MaxAggregationInstance where
  /-- Number of scalar variables $|X|$. -/
  numVars : ℕ
  /-- Number of scalar constraints $|C|$. -/
  numCons : ℕ
  /-- Boolean matrix recording whether variable `x` participates linearly in constraint `c`. -/
  linEdge : Fin numCons → Fin numVars → Bool
  /-- Boolean matrix recording additional nonlinear variable-constraint participation. -/
  nonlinOnlyEdge : Fin numCons → Fin numVars → Bool
  /-- Target minimum cardinality $k$ of the aggregation set $\mathcal{M}$. -/
  target : ℕ

/-- Extensionality for `MaxAggregationInstance`. -/
@[ext]
theorem MaxAggregationInstance.ext {I₁ I₂ : MaxAggregationInstance}
    (hv : I₁.numVars = I₂.numVars) (hc : I₁.numCons = I₂.numCons)
    (hl : HEq I₁.linEdge I₂.linEdge) (hn : HEq I₁.nonlinOnlyEdge I₂.nonlinOnlyEdge)
    (ht : I₁.target = I₂.target) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hv hc hl hn ht; subst hv; subst hc; subst ht
  cases hl; cases hn; rfl

namespace MaxAggregationInstance

/-- Variable `x` has a linear incidence edge with constraint `c` in `I`. -/
def hasLinEdge (I : MaxAggregationInstance) (x : Fin I.numVars) (c : Fin I.numCons) : Bool :=
  I.linEdge c x

lemma hasLinEdge_def (I : MaxAggregationInstance) (x : Fin I.numVars) (c : Fin I.numCons) :
    I.hasLinEdge x c = I.linEdge c x := by rfl

@[simp, grind =]
lemma hasLinEdge_apply (numVars numCons : ℕ)
    (linEdge nonlinOnlyEdge : Fin numCons → Fin numVars → Bool) (target : ℕ)
    (x : Fin numVars) (c : Fin numCons) :
    (MaxAggregationInstance.mk numVars numCons linEdge nonlinOnlyEdge target).hasLinEdge x c =
      linEdge c x := by rfl

/-- Variable `x` participates (linearly or nonlinearly) in constraint `c` in the full bipartite
incidence graph $G$ of `I`. -/
def hasEdge (I : MaxAggregationInstance) (x : Fin I.numVars) (c : Fin I.numCons) : Bool :=
  I.linEdge c x || I.nonlinOnlyEdge c x

lemma hasEdge_def (I : MaxAggregationInstance) (x : Fin I.numVars) (c : Fin I.numCons) :
    I.hasEdge x c = (I.linEdge c x || I.nonlinOnlyEdge c x) := by rfl

@[simp, grind =]
lemma hasEdge_apply (numVars numCons : ℕ)
    (linEdge nonlinOnlyEdge : Fin numCons → Fin numVars → Bool) (target : ℕ)
    (x : Fin numVars) (c : Fin numCons) :
    (MaxAggregationInstance.mk numVars numCons linEdge nonlinOnlyEdge target).hasEdge x c =
      (linEdge c x || nonlinOnlyEdge c x) := by rfl

/-- Every linear edge in `I` is an edge of the full bipartite incidence graph `I.hasEdge`. -/
theorem hasEdge_of_hasLinEdge (I : MaxAggregationInstance) (x : Fin I.numVars)
    (c : Fin I.numCons) (h : I.hasLinEdge x c = true) : I.hasEdge x c = true := by
  rw [hasEdge_def, hasLinEdge_def] at *; simp [h]

end MaxAggregationInstance

/-- Flattened bit-string of length `2 * (I.numCons * I.numVars)` concatenating the row-major
entries of `I.linEdge` followed by the row-major entries of `I.nonlinOnlyEdge`. -/
def maxAggregationMatrixBits (I : MaxAggregationInstance) : List Bool :=
  ((List.finRange I.numCons).flatMap fun c ↦
    (List.finRange I.numVars).map fun x ↦ I.linEdge c x) ++
  ((List.finRange I.numCons).flatMap fun c ↦
    (List.finRange I.numVars).map fun x ↦ I.nonlinOnlyEdge c x)

lemma maxAggregationMatrixBits_def (I : MaxAggregationInstance) :
    maxAggregationMatrixBits I =
      ((List.finRange I.numCons).flatMap fun c ↦
        (List.finRange I.numVars).map fun x ↦ I.linEdge c x) ++
      ((List.finRange I.numCons).flatMap fun c ↦
        (List.finRange I.numVars).map fun x ↦ I.nonlinOnlyEdge c x) := by rfl

@[simp, grind =]
lemma length_maxAggregationMatrixBits (I : MaxAggregationInstance) :
    (maxAggregationMatrixBits I).length = I.numCons * I.numVars + I.numCons * I.numVars := by
  simp [maxAggregationMatrixBits, List.length_flatMap, List.sum_replicate]

/-- Canonical finite-alphabet encoding of `I : MaxAggregationInstance`, pairing `(I.numVars,
I.numCons)` in unary with `(maxAggregationMatrixBits I, I.target)`. -/
def encodeMaxAggregation (I : MaxAggregationInstance) :
    List ((Unit ⊕ Unit) ⊕ (Bool ⊕ Unit)) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList (id : List Bool → List Bool) unaryUnit)
    ((I.numVars, I.numCons), (maxAggregationMatrixBits I, I.target))

lemma encodeMaxAggregation_def (I : MaxAggregationInstance) :
    encodeMaxAggregation I =
      encodeProdList (encodeProdList unaryUnit unaryUnit)
        (encodeProdList (id : List Bool → List Bool) unaryUnit)
        ((I.numVars, I.numCons), (maxAggregationMatrixBits I, I.target)) := by rfl

@[simp, grind =]
lemma length_encodeMaxAggregation (I : MaxAggregationInstance) :
    (encodeMaxAggregation I).length =
      I.numVars + I.numCons + (I.numCons * I.numVars + I.numCons * I.numVars + I.target) := by
  simp only [encodeMaxAggregation, length_encodeProdList, length_unaryUnit, id_eq,
    length_maxAggregationMatrixBits]

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma rowMajor_getElem? {m n : ℕ} (M : Fin m → Fin n → Bool) (c : Fin m) (x : Fin n) :
    ((List.finRange m).flatMap fun r ↦ (List.finRange n).map fun col ↦ M r col)[c.1 * n + x.1]? =
      some (M c x) := by
  rw [getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ c.1 x.1 x.2]
  simp [c.2, x.2]

private lemma rowMajor_length {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ((List.finRange m).flatMap fun r ↦ (List.finRange n).map fun col ↦ M r col).length =
      m * n := by
  simp [List.length_flatMap, List.sum_replicate]

private lemma maxAggregationMatrixBits_getD_linEdge (I : MaxAggregationInstance)
    (c : Fin I.numCons) (x : Fin I.numVars) :
    (maxAggregationMatrixBits I).getD (c.1 * I.numVars + x.1) false = I.linEdge c x := by
  have hlt : c.1 * I.numVars + x.1 < I.numCons * I.numVars := by
    have hc1 := Nat.mul_le_mul_right I.numVars c.2
    rw [Nat.add_one_mul] at hc1; omega
  have hlen := rowMajor_length I.linEdge
  rw [List.getD_eq_getElem?_getD, maxAggregationMatrixBits_def,
    List.getElem?_append_left (hlen ▸ hlt), rowMajor_getElem? I.linEdge c x]
  rfl

private lemma maxAggregationMatrixBits_getD_nonlinOnlyEdge (I : MaxAggregationInstance)
    (c : Fin I.numCons) (x : Fin I.numVars) :
    (maxAggregationMatrixBits I).getD (I.numCons * I.numVars + (c.1 * I.numVars + x.1)) false =
      I.nonlinOnlyEdge c x := by
  have hlen := rowMajor_length I.linEdge
  rw [List.getD_eq_getElem?_getD, maxAggregationMatrixBits_def,
    List.getElem?_append_right (by omega),
    show I.numCons * I.numVars + (c.1 * I.numVars + x.1) - _ = c.1 * I.numVars + x.1 by omega,
    rowMajor_getElem? I.nonlinOnlyEdge c x]
  rfl

private lemma unaryUnit_injective : Function.Injective unaryUnit :=
  fun _ _ h ↦ by simpa using congrArg List.length h

private lemma encodeProdList_injective {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : ea a₁ = ea a₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hb : eb b₁ = eb b₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (hea ha) (heb hb)

/-- `encodeMaxAggregation` is injective on `MaxAggregationInstance`. -/
theorem encodeMaxAggregation_injective : Function.Injective encodeMaxAggregation := by
  rintro ⟨nv₁, nc₁, lin₁, nlin₁, t₁⟩ ⟨nv₂, nc₂, lin₂, nlin₂, t₂⟩ h
  have hprod := encodeProdList_injective
    (encodeProdList_injective unaryUnit_injective unaryUnit_injective)
    (encodeProdList_injective Function.injective_id unaryUnit_injective) h
  rcases Prod.mk.inj hprod with ⟨hvc, hbt⟩
  rcases Prod.mk.inj hvc with ⟨hnv, hnc⟩
  rcases Prod.mk.inj hbt with ⟨hbits, ht⟩
  dsimp only at hnv hnc ht; subst hnv; subst hnc; subst ht
  congr 1
  · funext c x
    have h1 := maxAggregationMatrixBits_getD_linEdge ⟨nv₁, nc₁, lin₁, nlin₁, t₁⟩ c x
    have h2 := maxAggregationMatrixBits_getD_linEdge ⟨nv₁, nc₁, lin₂, nlin₂, t₁⟩ c x
    dsimp only at h1 h2 hbits; rw [← h1, ← h2, hbits]
  · funext c x
    have h1 := maxAggregationMatrixBits_getD_nonlinOnlyEdge ⟨nv₁, nc₁, lin₁, nlin₁, t₁⟩ c x
    have h2 := maxAggregationMatrixBits_getD_nonlinOnlyEdge ⟨nv₁, nc₁, lin₂, nlin₂, t₁⟩ c x
    dsimp only at h1 h2 hbits; rw [← h1, ← h2, hbits]

/-- Decidable equality on `MaxAggregationInstance` via `encodeMaxAggregation_injective`. -/
instance MaxAggregationInstance.instDecidableEq : DecidableEq MaxAggregationInstance :=
  fun I₁ I₂ ↦ decidable_of_iff (encodeMaxAggregation I₁ = encodeMaxAggregation I₂)
    encodeMaxAggregation_injective.eq_iff

/-- `M` is a valid aggregation set for `I` if `M` is a matching of linear edges of `I` and the
incidence matrix of the subgraph $G_M$ of $G$ (`I.hasEdge`) induced by `M.image Prod.fst` and
`M.image Prod.snd` can be permuted into lower-triangular form (strictly zero above the
diagonal). -/
def IsValidAggregationSet (I : MaxAggregationInstance)
    (M : Finset (Fin I.numVars × Fin I.numCons)) : Prop :=
  (∀ p ∈ M, I.hasLinEdge p.1 p.2 = true) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  ∃ (eX : Fin M.card ≃ {x // x ∈ M.image Prod.fst})
    (eC : Fin M.card ≃ {c // c ∈ M.image Prod.snd}),
    ∀ i j : Fin M.card, i < j → I.hasEdge (eX j).1 (eC i).1 = false

lemma isValidAggregationSet_def (I : MaxAggregationInstance)
    (M : Finset (Fin I.numVars × Fin I.numCons)) :
    IsValidAggregationSet I M =
      ((∀ p ∈ M, I.hasLinEdge p.1 p.2 = true) ∧
       (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
       ∃ (eX : Fin M.card ≃ {x // x ∈ M.image Prod.fst})
         (eC : Fin M.card ≃ {c // c ∈ M.image Prod.snd}),
         ∀ i j : Fin M.card, i < j → I.hasEdge (eX j).1 (eC i).1 = false) := by rfl

@[simp, grind =]
lemma isValidAggregationSet_iff {I : MaxAggregationInstance}
    {M : Finset (Fin I.numVars × Fin I.numCons)} :
    IsValidAggregationSet I M ↔
      (∀ p ∈ M, I.hasLinEdge p.1 p.2 = true) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∃ (eX : Fin M.card ≃ {x // x ∈ M.image Prod.fst})
        (eC : Fin M.card ≃ {c // c ∈ M.image Prod.snd}),
        ∀ i j : Fin M.card, i < j → I.hasEdge (eX j).1 (eC i).1 = false := Iff.rfl

/-- The empty matching `∅` is a valid aggregation set for every `MaxAggregationInstance`. -/
theorem empty_isValidAggregationSet (I : MaxAggregationInstance) :
    IsValidAggregationSet I ∅ := by
  refine ⟨by simp, by simp, ?_⟩
  let emp : Finset (Fin I.numVars × Fin I.numCons) := ∅
  have hF : IsEmpty (Fin emp.card) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
  have hX : IsEmpty {x // x ∈ emp.image Prod.fst} := ⟨fun ⟨_, hx⟩ ↦ by simp [emp] at hx⟩
  have hC : IsEmpty {c // c ∈ emp.image Prod.snd} := ⟨fun ⟨_, hc⟩ ↦ by simp [emp] at hc⟩
  exact ⟨@Equiv.equivOfIsEmpty _ _ hF hX, @Equiv.equivOfIsEmpty _ _ hF hC,
    fun i ↦ (hF.false i).elim⟩

/-- An ordered aggregation witness of length `k` for `I` consists of injective variable and
constraint sequences `xSeq : Fin k → Fin I.numVars` and `cSeq : Fin k → Fin I.numCons` such that
`(xSeq i, cSeq i)` is a linear edge for every `i` and `I.hasEdge (xSeq j) (cSeq i) = false`
whenever `i < j`. -/
def IsOrderedAggregationWitness (I : MaxAggregationInstance) (k : ℕ)
    (xSeq : Fin k → Fin I.numVars) (cSeq : Fin k → Fin I.numCons) : Prop :=
  Function.Injective xSeq ∧
  Function.Injective cSeq ∧
  (∀ i : Fin k, I.hasLinEdge (xSeq i) (cSeq i) = true) ∧
  (∀ i j : Fin k, i < j → I.hasEdge (xSeq j) (cSeq i) = false)

lemma isOrderedAggregationWitness_def (I : MaxAggregationInstance) (k : ℕ)
    (xSeq : Fin k → Fin I.numVars) (cSeq : Fin k → Fin I.numCons) :
    IsOrderedAggregationWitness I k xSeq cSeq =
      (Function.Injective xSeq ∧
       Function.Injective cSeq ∧
       (∀ i : Fin k, I.hasLinEdge (xSeq i) (cSeq i) = true) ∧
       (∀ i j : Fin k, i < j → I.hasEdge (xSeq j) (cSeq i) = false)) := by rfl

@[simp, grind =]
lemma isOrderedAggregationWitness_iff {I : MaxAggregationInstance} {k : ℕ}
    {xSeq : Fin k → Fin I.numVars} {cSeq : Fin k → Fin I.numCons} :
    IsOrderedAggregationWitness I k xSeq cSeq ↔
      Function.Injective xSeq ∧
      Function.Injective cSeq ∧
      (∀ i : Fin k, I.hasLinEdge (xSeq i) (cSeq i) = true) ∧
      (∀ i j : Fin k, i < j → I.hasEdge (xSeq j) (cSeq i) = false) := Iff.rfl

private lemma eq_id_of_injective_le {m : ℕ} {σ : Fin m → Fin m}
    (hσ : Function.Injective σ) (hle : ∀ i : Fin m, σ i ≤ i) :
    ∀ i : Fin m, σ i = i := by
  let e : Fin m ≃ Fin m := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  have hsum : (∑ i : Fin m, (σ i).1) = ∑ i : Fin m, i.1 := Equiv.sum_comp e Fin.val
  intro i₀
  by_contra hne
  have hlt₀ : (σ i₀).1 < i₀.1 := lt_of_le_of_ne (hle i₀) (Fin.val_ne_of_ne hne)
  have hsum_lt :
      (∑ i ∈ (Finset.univ : Finset (Fin m)), (σ i).1) <
        ∑ i ∈ (Finset.univ : Finset (Fin m)), i.1 :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt₀⟩
  omega

/-- Exact equivalence between valid aggregation sets of cardinality at least `k` and ordered
aggregation witnesses of length `k`: in any lower-triangular permutation of the induced subgraph
of a linear matching `M`, the unique matching partner of the `i`-th constraint must occupy column
`i` on the diagonal. -/
theorem exists_isValidAggregationSet_card_le_iff_orderedWitness (I : MaxAggregationInstance)
    (k : ℕ) :
    (∃ M, IsValidAggregationSet I M ∧ k ≤ M.card) ↔
      ∃ (xSeq : Fin k → Fin I.numVars) (cSeq : Fin k → Fin I.numCons),
        IsOrderedAggregationWitness I k xSeq cSeq := by
  constructor
  · rintro ⟨M, ⟨hlin, hmatch, eX, eC, htri⟩, hk⟩
    have hexP : ∀ i : Fin M.card, ∃ x : Fin I.numVars, (x, (eC i).1) ∈ M := fun i ↦ by
      obtain ⟨p, hpM, hp2⟩ := Finset.mem_image.mp (eC i).2
      exact ⟨p.1, by rwa [← hp2, Prod.mk.eta]⟩
    let partnerX : Fin M.card → {x // x ∈ M.image Prod.fst} := fun i ↦
      ⟨Classical.choose (hexP i),
       Finset.mem_image.mpr ⟨_, Classical.choose_spec (hexP i), rfl⟩⟩
    let σ : Fin M.card → Fin M.card := fun i ↦ eX.symm (partnerX i)
    have hmem_σ : ∀ i : Fin M.card, ((eX (σ i)).1, (eC i).1) ∈ M := fun i ↦ by
      simpa only [σ, Equiv.apply_symm_apply, partnerX] using Classical.choose_spec (hexP i)
    have hσ_inj : Function.Injective σ := fun i j hij ↦ by
      have hx_eq : (eX (σ i)).1 = (eX (σ j)).1 := by rw [hij]
      have hp_eq : ((eX (σ i)).1, (eC i).1) = ((eX (σ j)).1, (eC j).1) := by
        by_contra hne; exact (hmatch _ (hmem_σ i) _ (hmem_σ j) hne).1 hx_eq
      exact eC.injective (Subtype.ext (Prod.mk.inj hp_eq).2)
    have hσ_le : ∀ i : Fin M.card, σ i ≤ i := fun i ↦ by
      by_contra hnotle
      have hfalse := htri i (σ i) (lt_of_not_ge hnotle)
      have htrue := I.hasEdge_of_hasLinEdge _ _ (hlin _ (hmem_σ i))
      exact Bool.noConfusion (hfalse.symm.trans htrue)
    have hdiag_mem : ∀ i : Fin M.card, ((eX i).1, (eC i).1) ∈ M := fun i ↦ by
      simpa [eq_id_of_injective_le hσ_inj hσ_le i] using hmem_σ i
    let emb : Fin k → Fin M.card := Fin.castLE hk
    refine ⟨fun i ↦ (eX (emb i)).1, fun i ↦ (eC (emb i)).1,
      fun _ _ h ↦ Fin.castLE_injective hk (eX.injective (Subtype.ext h)),
      fun _ _ h ↦ Fin.castLE_injective hk (eC.injective (Subtype.ext h)),
      fun i ↦ hlin _ (hdiag_mem (emb i)), fun i j hij ↦ htri (emb i) (emb j) hij⟩
  · rintro ⟨xSeq, cSeq, hx, hc, hlin, htri⟩
    let pair : Fin k → Fin I.numVars × Fin I.numCons := fun i ↦ (xSeq i, cSeq i)
    have hpair_inj : Function.Injective pair := fun _ _ h ↦ hx (Prod.mk.inj h).1
    let M : Finset (Fin I.numVars × Fin I.numCons) := Finset.univ.image pair
    have hcard : M.card = k := by
      rw [Finset.card_image_of_injective Finset.univ hpair_inj, Finset.card_univ,
        Fintype.card_fin]
    let toX : Fin k → {x // x ∈ M.image Prod.fst} := fun i ↦
      ⟨xSeq i, Finset.mem_image.mpr ⟨pair i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩⟩
    let toC : Fin k → {c // c ∈ M.image Prod.snd} := fun i ↦
      ⟨cSeq i, Finset.mem_image.mpr ⟨pair i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩⟩
    have hbijX : Function.Bijective toX :=
      ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun ⟨_, hxM⟩ ↦ by
        obtain ⟨_, hpM, rfl⟩ := Finset.mem_image.mp hxM
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpM; exact ⟨i, rfl⟩⟩
    have hbijC : Function.Bijective toC :=
      ⟨fun _ _ h ↦ hc (congrArg Subtype.val h), fun ⟨_, hcM⟩ ↦ by
        obtain ⟨_, hpM, rfl⟩ := Finset.mem_image.mp hcM
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpM; exact ⟨i, rfl⟩⟩
    refine ⟨M, ⟨?_, ?_, ?_⟩, hcard.ge⟩
    · intro p hpM; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpM; exact hlin i
    · intro p hpM q hqM hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpM
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqM
      have hij : i ≠ j := fun h ↦ hne (congrArg pair h)
      exact ⟨fun h ↦ hij (hx h), fun h ↦ hij (hc h)⟩
    · exact ⟨(finCongr hcard).trans (Equiv.ofBijective toX hbijX),
        (finCongr hcard).trans (Equiv.ofBijective toC hbijC),
        fun i j hij ↦ htri (finCongr hcard i) (finCongr hcard j) hij⟩

/-- Decision language of the Maximum Aggregation Set Problem: instances `I` admitting a valid
aggregation set `M` of cardinality at least `I.target`. -/
def maxAggregationLanguage : Set MaxAggregationInstance :=
  {I | ∃ M, IsValidAggregationSet I M ∧ I.target ≤ M.card}

lemma maxAggregationLanguage_def :
    maxAggregationLanguage =
      {I : MaxAggregationInstance | ∃ M, IsValidAggregationSet I M ∧ I.target ≤ M.card} := by rfl

@[simp, grind =]
lemma mem_maxAggregationLanguage_iff {I : MaxAggregationInstance} :
    I ∈ maxAggregationLanguage ↔ ∃ M, IsValidAggregationSet I M ∧ I.target ≤ M.card := Iff.rfl

/-- Characterization of `maxAggregationLanguage` via ordered aggregation witnesses of length
`I.target`. -/
theorem mem_maxAggregationLanguage_iff_orderedWitness (I : MaxAggregationInstance) :
    I ∈ maxAggregationLanguage ↔
      ∃ (xSeq : Fin I.target → Fin I.numVars) (cSeq : Fin I.target → Fin I.numCons),
        IsOrderedAggregationWitness I I.target xSeq cSeq :=
  exists_isValidAggregationSet_card_le_iff_orderedWitness I I.target

/-- Every `I ∈ maxAggregationLanguage` satisfies `I.target ≤ I.numVars` and
`I.target ≤ I.numCons`. -/
theorem target_le_of_mem_maxAggregationLanguage {I : MaxAggregationInstance}
    (hI : I ∈ maxAggregationLanguage) :
    I.target ≤ I.numVars ∧ I.target ≤ I.numCons := by
  obtain ⟨xSeq, cSeq, hx, hc, _, _⟩ := (mem_maxAggregationLanguage_iff_orderedWitness I).mp hI
  exact ⟨by simpa using Fintype.card_le_of_injective xSeq hx,
         by simpa using Fintype.card_le_of_injective cSeq hc⟩

/-- Every `MaxAggregationInstance` with `I.target = 0` belongs to `maxAggregationLanguage`. -/
theorem zero_target_mem_maxAggregationLanguage {I : MaxAggregationInstance} (h : I.target = 0) :
    I ∈ maxAggregationLanguage :=
  ⟨∅, empty_isValidAggregationSet I, by simp [h]⟩

/-- Concrete positive witness for `maxAggregationLanguage`: a 2-variable, 2-constraint nonlinear
system where constraint `0` is linear in `x₀` only and constraint `1` contains `x₀` nonlinearly
and `x₁` linearly, with target `2`. -/
def yesWitnessMaxAggregation : MaxAggregationInstance where
  numVars := 2
  numCons := 2
  linEdge c x := (c == 0 && x == 0) || (c == 1 && x == 1)
  nonlinOnlyEdge c x := c == 1 && x == 0
  target := 2

lemma yesWitnessMaxAggregation_def :
    yesWitnessMaxAggregation =
      { numVars := 2
        numCons := 2
        linEdge := fun c x ↦ (c == 0 && x == 0) || (c == 1 && x == 1)
        nonlinOnlyEdge := fun c x ↦ c == 1 && x == 0
        target := 2 } := by rfl

/-- Concrete negative witness for `maxAggregationLanguage`: a 2-variable, 2-constraint coupled
system where every variable participates linearly in every constraint, with target `2` (admitting
a perfect linear matching of size `2`, yet no size-`2` lower-triangular induced submatrix). -/
def noWitnessMaxAggregation : MaxAggregationInstance where
  numVars := 2
  numCons := 2
  linEdge _ _ := true
  nonlinOnlyEdge _ _ := false
  target := 2

lemma noWitnessMaxAggregation_def :
    noWitnessMaxAggregation =
      { numVars := 2
        numCons := 2
        linEdge := fun _ _ ↦ true
        nonlinOnlyEdge := fun _ _ ↦ false
        target := 2 } := by rfl

/-- `yesWitnessMaxAggregation` belongs to `maxAggregationLanguage`. -/
theorem yesWitnessMaxAggregation_mem : yesWitnessMaxAggregation ∈ maxAggregationLanguage := by
  rw [mem_maxAggregationLanguage_iff_orderedWitness]
  refine ⟨id, id, Function.injective_id, Function.injective_id, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [yesWitnessMaxAggregation]

/-- `noWitnessMaxAggregation` does not belong to `maxAggregationLanguage`. -/
theorem noWitnessMaxAggregation_not_mem : noWitnessMaxAggregation ∉ maxAggregationLanguage := by
  rw [mem_maxAggregationLanguage_iff_orderedWitness]
  rintro ⟨xSeq, cSeq, _, _, _, htri⟩
  have h01 := htri ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  rw [MaxAggregationInstance.hasEdge_def] at h01
  simp [noWitnessMaxAggregation] at h01

/-- Non-vacuity: `maxAggregationLanguage` contains both positive and negative instances. -/
theorem exists_mem_and_not_mem_maxAggregationLanguage :
    ∃ I₁ I₂ : MaxAggregationInstance,
      I₁ ∈ maxAggregationLanguage ∧ I₂ ∉ maxAggregationLanguage :=
  ⟨yesWitnessMaxAggregation, noWitnessMaxAggregation,
    yesWitnessMaxAggregation_mem, noWitnessMaxAggregation_not_mem⟩

/-! ### Section 2: Balanced Purely-Linear Perfect-Matching Tearing Subproblem -/

/-- Canonical instance of the Balanced Linear Tearing subproblem: `n` scalar variables and `n`
purely linear scalar constraints normalized with a canonical perfect matching along the diagonal
`c = x` and off-diagonal linear incidence `offDiag`, paired with target cardinality `target`. -/
structure BalancedLinearTearingInstance where
  /-- Common cardinality `n = |X| = |C|` of variables and linear constraints. -/
  n : ℕ
  /-- Off-diagonal linear variable-constraint incidence matrix on `Fin n × Fin n`. -/
  offDiag : Fin n → Fin n → Bool
  /-- Target cardinality `target` of the lower-triangular principal/matched submatrix. -/
  target : ℕ

/-- Extensionality for `BalancedLinearTearingInstance`. -/
@[ext]
theorem BalancedLinearTearingInstance.ext {J₁ J₂ : BalancedLinearTearingInstance}
    (hn : J₁.n = J₂.n) (ho : HEq J₁.offDiag J₂.offDiag) (ht : J₁.target = J₂.target) :
    J₁ = J₂ := by
  cases J₁; cases J₂; simp only at hn ho ht; subst hn; subst ht; cases ho; rfl

namespace BalancedLinearTearingInstance

/-- Full linear incidence predicate of `J : BalancedLinearTearingInstance`: variable `x`
participates in constraint `c` whenever `c = x` (the diagonal perfect matching) or
`J.offDiag c x = true`. -/
def hasEdge (J : BalancedLinearTearingInstance) (x c : Fin J.n) : Bool :=
  decide (c = x) || J.offDiag c x

lemma hasEdge_def (J : BalancedLinearTearingInstance) (x c : Fin J.n) :
    J.hasEdge x c = (decide (c = x) || J.offDiag c x) := by rfl

@[simp, grind =]
lemma hasEdge_apply (n : ℕ) (offDiag : Fin n → Fin n → Bool) (target : ℕ) (x c : Fin n) :
    (BalancedLinearTearingInstance.mk n offDiag target).hasEdge x c =
      (decide (c = x) || offDiag c x) := by rfl

@[simp, grind =]
lemma hasEdge_diag (J : BalancedLinearTearingInstance) (i : Fin J.n) :
    J.hasEdge i i = true := by simp [hasEdge_def]

/-- Canonical embedding of a `BalancedLinearTearingInstance` as a balanced, purely-linear
`MaxAggregationInstance` admitting the diagonal perfect matching. -/
@[expose]
def toMaxAggregation (J : BalancedLinearTearingInstance) : MaxAggregationInstance where
  numVars := J.n
  numCons := J.n
  linEdge c x := decide (c = x) || J.offDiag c x
  nonlinOnlyEdge _ _ := false
  target := J.target

lemma toMaxAggregation_def (J : BalancedLinearTearingInstance) :
    J.toMaxAggregation =
      { numVars := J.n
        numCons := J.n
        linEdge := fun c x ↦ decide (c = x) || J.offDiag c x
        nonlinOnlyEdge := fun _ _ ↦ false
        target := J.target } := by rfl

@[simp, grind =]
lemma toMaxAggregation_numVars (J : BalancedLinearTearingInstance) :
    J.toMaxAggregation.numVars = J.n := rfl

@[simp, grind =]
lemma toMaxAggregation_numCons (J : BalancedLinearTearingInstance) :
    J.toMaxAggregation.numCons = J.n := rfl

@[simp, grind =]
lemma toMaxAggregation_target (J : BalancedLinearTearingInstance) :
    J.toMaxAggregation.target = J.target := rfl

@[simp, grind =]
lemma toMaxAggregation_nonlinOnlyEdge (J : BalancedLinearTearingInstance) (c x : Fin J.n) :
    J.toMaxAggregation.nonlinOnlyEdge c x = false := rfl

@[simp, grind =]
lemma toMaxAggregation_hasLinEdge (J : BalancedLinearTearingInstance) (x c : Fin J.n) :
    J.toMaxAggregation.hasLinEdge x c = J.hasEdge x c := by rfl

@[simp, grind =]
lemma toMaxAggregation_hasEdge (J : BalancedLinearTearingInstance) (x c : Fin J.n) :
    J.toMaxAggregation.hasEdge x c = J.hasEdge x c := by
  simp [toMaxAggregation, MaxAggregationInstance.hasEdge_def, hasEdge_def]

/-- Every embedded `J.toMaxAggregation` has equal numbers of variables and constraints. -/
theorem toMaxAggregation_balanced (J : BalancedLinearTearingInstance) :
    J.toMaxAggregation.numVars = J.toMaxAggregation.numCons := rfl

/-- Canonical diagonal perfect matching `{(i, i) | i : Fin J.n}` of `J.toMaxAggregation`. -/
def diagMatching (J : BalancedLinearTearingInstance) : Finset (Fin J.n × Fin J.n) :=
  Finset.univ.image fun i : Fin J.n ↦ (i, i)

lemma diagMatching_def (J : BalancedLinearTearingInstance) :
    J.diagMatching = Finset.univ.image fun i : Fin J.n ↦ (i, i) := by rfl

/-- `J.diagMatching` is a perfect matching of linear edges of `J.toMaxAggregation` covering all
`J.n` variables and all `J.n` constraints. -/
theorem diagMatching_isPerfectLinearMatching (J : BalancedLinearTearingInstance) :
    (∀ p ∈ J.diagMatching, J.toMaxAggregation.hasLinEdge p.1 p.2 = true) ∧
    (∀ p ∈ J.diagMatching, ∀ q ∈ J.diagMatching, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    J.diagMatching.image Prod.fst = Finset.univ ∧
    J.diagMatching.image Prod.snd = Finset.univ ∧
    J.diagMatching.card = J.n := by
  refine ⟨?_, ?_, by ext x; simp [diagMatching], by ext c; simp [diagMatching], ?_⟩
  · intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; simp
  · intro p hp q hq hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨fun h ↦ hne (Prod.ext h h), fun h ↦ hne (Prod.ext h h)⟩
  · rw [diagMatching, Finset.card_image_of_injective Finset.univ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]

end BalancedLinearTearingInstance

/-- Row-major `J.n * J.n` bit-string encoding of `J.offDiag`. -/
def balancedTearingOffDiagBits (J : BalancedLinearTearingInstance) : List Bool :=
  (List.finRange J.n).flatMap fun c ↦ (List.finRange J.n).map fun x ↦ J.offDiag c x

lemma balancedTearingOffDiagBits_def (J : BalancedLinearTearingInstance) :
    balancedTearingOffDiagBits J =
      (List.finRange J.n).flatMap fun c ↦ (List.finRange J.n).map fun x ↦ J.offDiag c x := by rfl

@[simp, grind =]
lemma length_balancedTearingOffDiagBits (J : BalancedLinearTearingInstance) :
    (balancedTearingOffDiagBits J).length = J.n * J.n := by
  simp [balancedTearingOffDiagBits, List.length_flatMap, List.sum_replicate]

private lemma balancedTearingOffDiagBits_getD (J : BalancedLinearTearingInstance)
    (c x : Fin J.n) :
    (balancedTearingOffDiagBits J).getD (c.1 * J.n + x.1) false = J.offDiag c x := by
  rw [List.getD_eq_getElem?_getD, balancedTearingOffDiagBits_def, rowMajor_getElem? J.offDiag c x]
  rfl

/-- Canonical finite-alphabet encoding of `J : BalancedLinearTearingInstance`, pairing `J.n` in
unary with `(balancedTearingOffDiagBits J, J.target)`. -/
def encodeBalancedLinearTearing (J : BalancedLinearTearingInstance) :
    List (Unit ⊕ (Bool ⊕ Unit)) :=
  encodeProdList unaryUnit (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (J.n, (balancedTearingOffDiagBits J, J.target))

lemma encodeBalancedLinearTearing_def (J : BalancedLinearTearingInstance) :
    encodeBalancedLinearTearing J =
      encodeProdList unaryUnit (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (J.n, (balancedTearingOffDiagBits J, J.target)) := by rfl

@[simp, grind =]
lemma length_encodeBalancedLinearTearing (J : BalancedLinearTearingInstance) :
    (encodeBalancedLinearTearing J).length = J.n + (J.n * J.n + J.target) := by
  simp [encodeBalancedLinearTearing]

/-- `encodeBalancedLinearTearing` is injective on `BalancedLinearTearingInstance`. -/
theorem encodeBalancedLinearTearing_injective :
    Function.Injective encodeBalancedLinearTearing := by
  rintro ⟨n₁, off₁, t₁⟩ ⟨n₂, off₂, t₂⟩ h
  have hprod := encodeProdList_injective unaryUnit_injective
    (encodeProdList_injective Function.injective_id unaryUnit_injective) h
  rcases Prod.mk.inj hprod with ⟨hn, hbt⟩
  rcases Prod.mk.inj hbt with ⟨hbits, ht⟩
  dsimp only at hn ht; subst hn; subst ht; congr 1
  funext c x
  have h1 := balancedTearingOffDiagBits_getD ⟨n₁, off₁, t₁⟩ c x
  have h2 := balancedTearingOffDiagBits_getD ⟨n₁, off₂, t₁⟩ c x
  dsimp only at h1 h2 hbits; rw [← h1, ← h2, hbits]

/-- Decidable equality on `BalancedLinearTearingInstance`, induced via
`encodeBalancedLinearTearing_injective`. -/
instance BalancedLinearTearingInstance.instDecidableEq :
    DecidableEq BalancedLinearTearingInstance :=
  fun J₁ J₂ ↦ decidable_of_iff
    (encodeBalancedLinearTearing J₁ = encodeBalancedLinearTearing J₂)
    encodeBalancedLinearTearing_injective.eq_iff

/-- Decision language of the Balanced Linear Tearing subproblem: instances `J` whose canonical
embedding `J.toMaxAggregation` belongs to `maxAggregationLanguage`. -/
def balancedLinearTearingLanguage : Set BalancedLinearTearingInstance :=
  {J | J.toMaxAggregation ∈ maxAggregationLanguage}

lemma balancedLinearTearingLanguage_def :
    balancedLinearTearingLanguage =
      {J : BalancedLinearTearingInstance | J.toMaxAggregation ∈ maxAggregationLanguage} := by rfl

@[simp, grind =]
lemma mem_balancedLinearTearingLanguage_iff {J : BalancedLinearTearingInstance} :
    J ∈ balancedLinearTearingLanguage ↔ J.toMaxAggregation ∈ maxAggregationLanguage := Iff.rfl

/-- Characterization of `balancedLinearTearingLanguage` via ordered aggregation witnesses. -/
theorem mem_balancedLinearTearingLanguage_iff_orderedWitness (J : BalancedLinearTearingInstance) :
    J ∈ balancedLinearTearingLanguage ↔
      ∃ xSeq cSeq : Fin J.target → Fin J.n,
        Function.Injective xSeq ∧
        Function.Injective cSeq ∧
        (∀ i : Fin J.target, J.hasEdge (xSeq i) (cSeq i) = true) ∧
        (∀ i j : Fin J.target, i < j → J.hasEdge (xSeq j) (cSeq i) = false) := by
  rw [mem_balancedLinearTearingLanguage_iff, mem_maxAggregationLanguage_iff_orderedWitness]
  dsimp only [IsOrderedAggregationWitness,
    BalancedLinearTearingInstance.toMaxAggregation_numVars,
    BalancedLinearTearingInstance.toMaxAggregation_numCons,
    BalancedLinearTearingInstance.toMaxAggregation_target]
  simp only [BalancedLinearTearingInstance.toMaxAggregation_hasLinEdge,
    BalancedLinearTearingInstance.toMaxAggregation_hasEdge]

/-- Concrete positive witness for `balancedLinearTearingLanguage`: a 2-by-2 lower-triangular
linear system (`offDiag 1 0 = true`, all other off-diagonal entries `false`) with target `2`. -/
def yesWitnessBalancedLinearTearing : BalancedLinearTearingInstance where
  n := 2
  offDiag c x := c == 1 && x == 0
  target := 2

lemma yesWitnessBalancedLinearTearing_def :
    yesWitnessBalancedLinearTearing =
      { n := 2
        offDiag := fun c x ↦ c == 1 && x == 0
        target := 2 } := by rfl

/-- Concrete negative witness for `balancedLinearTearingLanguage`: a 2-by-2 fully coupled linear
system (`offDiag = true`) with target `2`. -/
def noWitnessBalancedLinearTearing : BalancedLinearTearingInstance where
  n := 2
  offDiag _ _ := true
  target := 2

lemma noWitnessBalancedLinearTearing_def :
    noWitnessBalancedLinearTearing =
      { n := 2
        offDiag := fun _ _ ↦ true
        target := 2 } := by rfl

/-- `yesWitnessBalancedLinearTearing` belongs to `balancedLinearTearingLanguage`. -/
theorem yesWitnessBalancedLinearTearing_mem :
    yesWitnessBalancedLinearTearing ∈ balancedLinearTearingLanguage := by
  rw [mem_balancedLinearTearingLanguage_iff_orderedWitness]
  refine ⟨id, id, Function.injective_id, Function.injective_id, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [yesWitnessBalancedLinearTearing]

/-- `noWitnessBalancedLinearTearing` does not belong to `balancedLinearTearingLanguage`. -/
theorem noWitnessBalancedLinearTearing_not_mem :
    noWitnessBalancedLinearTearing ∉ balancedLinearTearingLanguage := by
  rw [mem_balancedLinearTearingLanguage_iff_orderedWitness]
  rintro ⟨xSeq, cSeq, _, _, _, htri⟩
  have h01 := htri ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  rw [BalancedLinearTearingInstance.hasEdge_def] at h01
  simp [noWitnessBalancedLinearTearing] at h01

/-- Non-vacuity: `balancedLinearTearingLanguage` contains both positive and negative instances. -/
theorem exists_mem_and_not_mem_balancedLinearTearingLanguage :
    ∃ J₁ J₂ : BalancedLinearTearingInstance,
      J₁ ∈ balancedLinearTearingLanguage ∧ J₂ ∉ balancedLinearTearingLanguage :=
  ⟨yesWitnessBalancedLinearTearing, noWitnessBalancedLinearTearing,
    yesWitnessBalancedLinearTearing_mem, noWitnessBalancedLinearTearing_not_mem⟩

/-! ### Section 3: Polynomial-Time Token Extractors, Embedding, and $\mathrm{NP}$ Membership -/

section PolyTimeHelpers

private lemma pullback_poly {α α' β αΓ βΓ : Type}
    {ea' : α' → List αΓ} {eb : β → List βΓ} (π : α → α') {g : α' → β}
    (hg : ComputableInPolyTime ea' eb g) :
    ComputableInPolyTime (fun x ↦ ea' (π x)) eb (fun x ↦ g (π x)) := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun (π a) }⟩

private lemma of_encode_eq_poly {α β β' αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {eb' : β' → List βΓ}
    {f : α → β} {f' : α → β'}
    (hf' : ComputableInPolyTime ea eb' f') (heq : ∀ x, eb (f x) = eb' (f' x)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf' with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalCombinators

/-- Extracting `I.numVars` in unary from `encodeMaxAggregation` is computable in polynomial
time. -/
theorem computableInPolyTime_numVars_maxAggregation :
    ComputableInPolyTime encodeMaxAggregation unaryUnit MaxAggregationInstance.numVars :=
  pullback_poly (fun I : MaxAggregationInstance ↦
    ((I.numVars, I.numCons), (maxAggregationMatrixBits I, I.target))) (pfst.comp pfst)

/-- Extracting `I.numCons` in unary from `encodeMaxAggregation` is computable in polynomial
time. -/
theorem computableInPolyTime_numCons_maxAggregation :
    ComputableInPolyTime encodeMaxAggregation unaryUnit MaxAggregationInstance.numCons :=
  pullback_poly (fun I : MaxAggregationInstance ↦
    ((I.numVars, I.numCons), (maxAggregationMatrixBits I, I.target))) (pfst.comp psnd)

/-- Extracting `maxAggregationMatrixBits I` from `encodeMaxAggregation` is computable in
polynomial time. -/
theorem computableInPolyTime_matrixBits_maxAggregation :
    ComputableInPolyTime encodeMaxAggregation (id : List Bool → List Bool)
      maxAggregationMatrixBits :=
  pullback_poly (fun I : MaxAggregationInstance ↦
    ((I.numVars, I.numCons), (maxAggregationMatrixBits I, I.target))) (psnd.comp pfst)

/-- Extracting `I.target` in unary from `encodeMaxAggregation` is computable in polynomial
time. -/
theorem computableInPolyTime_target_maxAggregation :
    ComputableInPolyTime encodeMaxAggregation unaryUnit MaxAggregationInstance.target :=
  pullback_poly (fun I : MaxAggregationInstance ↦
    ((I.numVars, I.numCons), (maxAggregationMatrixBits I, I.target))) (psnd.comp psnd)

/-- Extracting `J.n` in unary from `encodeBalancedLinearTearing` is computable in polynomial
time. -/
theorem computableInPolyTime_size_balancedLinearTearing :
    ComputableInPolyTime encodeBalancedLinearTearing unaryUnit BalancedLinearTearingInstance.n :=
  pullback_poly (fun J : BalancedLinearTearingInstance ↦
    (J.n, (balancedTearingOffDiagBits J, J.target))) pfst

/-- Extracting `balancedTearingOffDiagBits J` from `encodeBalancedLinearTearing` is computable in
polynomial time. -/
theorem computableInPolyTime_offDiagBits_balancedLinearTearing :
    ComputableInPolyTime encodeBalancedLinearTearing (id : List Bool → List Bool)
      balancedTearingOffDiagBits :=
  pullback_poly (fun J : BalancedLinearTearingInstance ↦
    (J.n, (balancedTearingOffDiagBits J, J.target))) (psnd.comp pfst)

/-- Extracting `J.target` in unary from `encodeBalancedLinearTearing` is computable in polynomial
time. -/
theorem computableInPolyTime_target_balancedLinearTearing :
    ComputableInPolyTime encodeBalancedLinearTearing unaryUnit
      BalancedLinearTearingInstance.target :=
  pullback_poly (fun J : BalancedLinearTearingInstance ↦
    (J.n, (balancedTearingOffDiagBits J, J.target))) (psnd.comp psnd)

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- Embedding `BalancedLinearTearingInstance.toMaxAggregation` is computable in polynomial time
from `encodeBalancedLinearTearing` to `encodeMaxAggregation`. -/
theorem computableInPolyTime_toMaxAggregation :
    ComputableInPolyTime encodeBalancedLinearTearing encodeMaxAggregation
      BalancedLinearTearingInstance.toMaxAggregation := by
  let enc1 := encodeProdList encodeBalancedLinearTearing unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_size_balancedLinearTearing
  have hob0 := computableInPolyTime_offDiagBits_balancedLinearTearing
  have ht0 := computableInPolyTime_target_balancedLinearTearing
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (BalancedLinearTearingInstance × ℕ) × ℕ ↦ q.1.1.n) := (pfst.comp pfst).comp hn0
  have hob2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (BalancedLinearTearingInstance × ℕ) × ℕ ↦ balancedTearingOffDiagBits q.1.1) :=
    (pfst.comp pfst).comp hob0
  have hc2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (BalancedLinearTearingInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hx2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (BalancedLinearTearingInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hlinEntry := (peq hc2 hx2).or (pgetD hob2 (padd (pmul hc2 hn2) hx2))
  have hlinBits := hn0.build_flatMap_bool ((pfst.comp hn0).build_bool_list hlinEntry)
  have hnlinBits : ComputableInPolyTime encodeBalancedLinearTearing (id : List Bool → List Bool)
      (fun J ↦ List.replicate (J.n * J.n) false) :=
    ((pmul hn0 hn0).prodMk (pconst false)).comp computableInPolyTime_list_replicate
  refine of_encode_eq_poly ((hn0.prodMk hn0).prodMk ((papp hlinBits hnlinBits).prodMk ht0))
    fun J ↦ ?_
  rw [encodeMaxAggregation_def]
  congr 1; congr 1; congr 1
  rw [maxAggregationMatrixBits_def]
  congr 1
  · refine flatMap_finRange_eq_range J.n _ _ fun c ↦ map_finRange_eq_range J.n _ _ fun x ↦ ?_
    rw [balancedTearingOffDiagBits_getD J c x]
    simp [BalancedLinearTearingInstance.toMaxAggregation, Fin.ext_iff]
  · exact List.eq_replicate_iff.mpr
      ⟨by simp [List.length_flatMap, List.sum_replicate], fun b hb ↦ by
        simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hb
        rcases hb with ⟨_, ⟨_, rfl⟩⟩; rfl⟩

/-- Polynomial-time many-one (Karp) reduction from `balancedLinearTearingLanguage` to
`maxAggregationLanguage` via `BalancedLinearTearingInstance.toMaxAggregation`. -/
theorem polyTimeManyOneReducible_balancedLinearTearing_maxAggregation :
    PolyTimeManyOneReducible encodeBalancedLinearTearing encodeMaxAggregation
      balancedLinearTearingLanguage maxAggregationLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨BalancedLinearTearingInstance.toMaxAggregation, computableInPolyTime_toMaxAggregation,
      fun _ ↦ Iff.rfl⟩

private def witnessXVal (p : MaxAggregationInstance × List Bool) (i : ℕ) : ℕ :=
  ((List.range p.1.numVars).filter fun t ↦ p.2.getD (i * p.1.numVars + t) false).length

private def witnessCVal (p : MaxAggregationInstance × List Bool) (i : ℕ) : ℕ :=
  ((List.range p.1.numCons).filter fun t ↦
    p.2.getD (p.1.target * p.1.numVars + (i * p.1.numCons + t)) false).length

private def maxAggregationVerifier (p : MaxAggregationInstance × List Bool) : Bool :=
  let I := p.1
  let k := I.target
  let nX := I.numVars
  let nC := I.numCons
  let bits := maxAggregationMatrixBits I
  let chkBounds := (List.range k).all fun i ↦
    decide (witnessXVal p i < nX) && decide (witnessCVal p i < nC)
  let chkDiag := (List.range k).all fun i ↦
    bits.getD (witnessCVal p i * nX + witnessXVal p i) false
  let chkInj := (List.range k).all fun i ↦ (List.range k).all fun j ↦
    decide (i = j) ||
      (!(decide (witnessXVal p i = witnessXVal p j)) &&
       !(decide (witnessCVal p i = witnessCVal p j)))
  let chkTri := (List.range k).all fun i ↦ (List.range k).all fun j ↦
    !(decide (i < j)) ||
      !(bits.getD (witnessCVal p i * nX + witnessXVal p j) false ||
        bits.getD (nC * nX + (witnessCVal p i * nX + witnessXVal p j)) false)
  ((chkBounds && chkDiag) && chkInj) && chkTri

private lemma computableInPolyTime_maxAggregationVerifier :
    ComputableInPolyTime (encodeProdList encodeMaxAggregation (id : List Bool → List Bool))
      encodeBool maxAggregationVerifier := by
  let enc := encodeProdList encodeMaxAggregation (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  let encIT := encodeProdList encI unaryUnit
  have hnX : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numVars) :=
    pfst.comp computableInPolyTime_numVars_maxAggregation
  have hnC : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numCons) :=
    pfst.comp computableInPolyTime_numCons_maxAggregation
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ maxAggregationMatrixBits p.1) :=
    pfst.comp computableInPolyTime_matrixBits_maxAggregation
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.target) :=
    pfst.comp computableInPolyTime_target_maxAggregation
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hwIT : ComputableInPolyTime encIT (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp hw
  have hkIT : ComputableInPolyTime encIT unaryUnit (fun r ↦ r.1.1.1.target) :=
    (pfst.comp pfst).comp hk
  have hnXIT : ComputableInPolyTime encIT unaryUnit (fun r ↦ r.1.1.1.numVars) :=
    (pfst.comp pfst).comp hnX
  have hnCIT : ComputableInPolyTime encIT unaryUnit (fun r ↦ r.1.1.1.numCons) :=
    (pfst.comp pfst).comp hnC
  have hiIT : ComputableInPolyTime encIT unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hjIT : ComputableInPolyTime encIT unaryUnit (fun r ↦ r.2) := psnd
  have hxValI : ComputableInPolyTime encI unaryUnit (fun q ↦ witnessXVal q.1 q.2) :=
    (pfst.comp hnX).count_lt (pgetD hwIT (padd (pmul hiIT hnXIT) hjIT))
  have hcValI : ComputableInPolyTime encI unaryUnit (fun q ↦ witnessCVal q.1 q.2) :=
    (pfst.comp hnC).count_lt (pgetD hwIT (padd (pmul hkIT hnXIT) (padd (pmul hiIT hnCIT) hjIT)))
  have hchkBounds := hk.forall_lt
    ((plt hxValI (pfst.comp hnX)).and (plt hcValI (pfst.comp hnC)))
  have hchkDiag := hk.forall_lt
    (pgetD (pfst.comp hbits) (padd (pmul hcValI (pfst.comp hnX)) hxValI))
  have hxiIJ : ComputableInPolyTime encIT unaryUnit (fun r ↦ witnessXVal r.1.1 r.1.2) :=
    pfst.comp hxValI
  have hxjIJ : ComputableInPolyTime encIT unaryUnit (fun r ↦ witnessXVal r.1.1 r.2) :=
    ((pfst.comp pfst).prodMk psnd).comp hxValI
  have hciIJ : ComputableInPolyTime encIT unaryUnit (fun r ↦ witnessCVal r.1.1 r.1.2) :=
    pfst.comp hcValI
  have hcjIJ : ComputableInPolyTime encIT unaryUnit (fun r ↦ witnessCVal r.1.1 r.2) :=
    ((pfst.comp pfst).prodMk psnd).comp hcValI
  have hchkInj := hk.forall_lt ((pfst.comp hk).forall_lt
    ((peq hiIT hjIT).or (((peq hxiIJ hxjIJ).not).and ((peq hciIJ hcjIJ).not))))
  have hbitsIJ : ComputableInPolyTime encIT (id : List Bool → List Bool)
      (fun r ↦ maxAggregationMatrixBits r.1.1.1) := (pfst.comp pfst).comp hbits
  have hidxIJ := padd (pmul hciIJ hnXIT) hxjIJ
  have hedgeIJ := (pgetD hbitsIJ hidxIJ).or (pgetD hbitsIJ (padd (pmul hnCIT hnXIT) hidxIJ))
  have hchkTri := hk.forall_lt ((pfst.comp hk).forall_lt (((plt hiIT hjIT).not).or hedgeIJ.not))
  exact (((hchkBounds.and hchkDiag).and hchkInj).and hchkTri).of_eq fun _ ↦ rfl

private lemma count_range_lt_self (n a : ℕ) (ha : a < n) :
    ((List.range n).filter fun t ↦ decide (t < a)).length = a := by
  have hle : a ≤ n := ha.le; clear ha
  induction n with
  | zero => simp [show a = 0 by omega]
  | succ n ih =>
    by_cases h : a ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < a) = false by simp; omega]
      simpa using ih h
    · obtain rfl : a = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun t ht ↦ by simp only [List.mem_range] at ht; simp [ht],
        List.length_range]

/-- The Maximum Aggregation Set decision language `maxAggregationLanguage` belongs to
`InNP encodeMaxAggregation`. -/
theorem maxAggregationLanguage_inNP : InNP encodeMaxAggregation maxAggregationLanguage := by
  let qPoly : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X * Polynomial.X)
  refine inNP_iff.mpr
    ⟨qPoly, maxAggregationVerifier, computableInPolyTime_maxAggregationVerifier, fun I ↦ ?_⟩
  rw [mem_maxAggregationLanguage_iff_orderedWitness]
  simp only [qPoly, maxAggregationVerifier, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨xSeq, cSeq, hx, hc, hlin, htri⟩
    let wX : List Bool := (List.finRange I.target).flatMap fun i ↦
      (List.range I.numVars).map fun t ↦ decide (t < (xSeq i).1)
    let wC : List Bool := (List.finRange I.target).flatMap fun i ↦
      (List.range I.numCons).map fun t ↦ decide (t < (cSeq i).1)
    let w : List Bool := wX ++ wC
    have hwX_len : wX.length = I.target * I.numVars := by
      simp [wX, List.length_flatMap, List.sum_replicate]
    have hwC_len : wC.length = I.target * I.numCons := by
      simp [wC, List.length_flatMap, List.sum_replicate]
    have hw_bound : w.length ≤ 2 * ((encodeMaxAggregation I).length *
        (encodeMaxAggregation I).length) := by
      have hlen : w.length = I.target * I.numVars + I.target * I.numCons := by
        simp [w, hwX_len, hwC_len]
      have hL := length_encodeMaxAggregation I
      have hm1 := Nat.mul_le_mul (show I.target ≤ (encodeMaxAggregation I).length by omega)
        (show I.numVars ≤ (encodeMaxAggregation I).length by omega)
      have hm2 := Nat.mul_le_mul (show I.target ≤ (encodeMaxAggregation I).length by omega)
        (show I.numCons ≤ (encodeMaxAggregation I).length by omega)
      omega
    have hxVal_eq : ∀ i : Fin I.target, witnessXVal (I, w) i.1 = (xSeq i).1 := fun i ↦ by
      have hflt : ((List.range I.numVars).filter fun t ↦ w.getD (i.1 * I.numVars + t) false) =
          ((List.range I.numVars).filter fun t ↦ decide (t < (xSeq i).1)) := by
        refine List.filter_congr fun t ht ↦ ?_
        have hlt_t : t < I.numVars := List.mem_range.mp ht
        have hi1 := Nat.mul_le_mul_right I.numVars i.2
        rw [Nat.add_one_mul] at hi1
        rw [List.getD_eq_getElem?_getD]
        change (wX ++ wC)[i.1 * I.numVars + t]?.getD false = _
        rw [List.getElem?_append_left (by omega)]
        dsimp only [wX]
        rw [getElem?_flatMap_const (m := I.numVars) (fun _ ↦ by simp) _ i.1 t hlt_t]
        simp [i.2, hlt_t]
      dsimp only [witnessXVal]; rw [hflt]
      exact count_range_lt_self I.numVars (xSeq i).1 (xSeq i).2
    have hcVal_eq : ∀ i : Fin I.target, witnessCVal (I, w) i.1 = (cSeq i).1 := fun i ↦ by
      have hflt : ((List.range I.numCons).filter fun t ↦
            w.getD (I.target * I.numVars + (i.1 * I.numCons + t)) false) =
          ((List.range I.numCons).filter fun t ↦ decide (t < (cSeq i).1)) := by
        refine List.filter_congr fun t ht ↦ ?_
        have hlt_t : t < I.numCons := List.mem_range.mp ht
        rw [List.getD_eq_getElem?_getD]
        change (wX ++ wC)[I.target * I.numVars + (i.1 * I.numCons + t)]?.getD false = _
        rw [List.getElem?_append_right (by omega),
          show I.target * I.numVars + (i.1 * I.numCons + t) - wX.length =
            i.1 * I.numCons + t by omega]
        dsimp only [wC]
        rw [getElem?_flatMap_const (m := I.numCons) (fun _ ↦ by simp) _ i.1 t hlt_t]
        simp [i.2, hlt_t]
      dsimp only [witnessCVal]; rw [hflt]
      exact count_range_lt_self I.numCons (cSeq i).1 (cSeq i).2
    refine ⟨w, hw_bound, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i hi; rw [hxVal_eq ⟨i, hi⟩, hcVal_eq ⟨i, hi⟩]
      exact ⟨(xSeq ⟨i, hi⟩).2, (cSeq ⟨i, hi⟩).2⟩
    · intro i hi
      rw [hxVal_eq ⟨i, hi⟩, hcVal_eq ⟨i, hi⟩,
        maxAggregationMatrixBits_getD_linEdge I (cSeq ⟨i, hi⟩) (xSeq ⟨i, hi⟩)]
      exact hlin ⟨i, hi⟩
    · intro i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · right; rw [hxVal_eq ⟨i, hi⟩, hxVal_eq ⟨j, hj⟩, hcVal_eq ⟨i, hi⟩, hcVal_eq ⟨j, hj⟩]
        have hne : (⟨i, hi⟩ : Fin I.target) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
        exact ⟨fun h ↦ hne (hx (Fin.ext h)), fun h ↦ hne (hc (Fin.ext h))⟩
    · intro i hi j hj
      by_cases hlt : i < j
      · right
        rw [hcVal_eq ⟨i, hi⟩, hxVal_eq ⟨j, hj⟩,
          maxAggregationMatrixBits_getD_linEdge I (cSeq ⟨i, hi⟩) (xSeq ⟨j, hj⟩),
          maxAggregationMatrixBits_getD_nonlinOnlyEdge I (cSeq ⟨i, hi⟩) (xSeq ⟨j, hj⟩)]
        simpa [MaxAggregationInstance.hasEdge_def] using htri ⟨i, hi⟩ ⟨j, hj⟩ hlt
      · exact Or.inl hlt
  · rintro ⟨w, _, ⟨⟨hbounds, hdiag⟩, hinj⟩, htri⟩
    let xSeq : Fin I.target → Fin I.numVars :=
      fun i ↦ ⟨witnessXVal (I, w) i.1, (hbounds i.1 i.2).1⟩
    let cSeq : Fin I.target → Fin I.numCons :=
      fun i ↦ ⟨witnessCVal (I, w) i.1, (hbounds i.1 i.2).2⟩
    refine ⟨xSeq, cSeq, ?_, ?_, ?_, ?_⟩
    · intro i j h
      rcases hinj i.1 i.2 j.1 j.2 with hij | ⟨hx_ne, _⟩
      · exact Fin.ext hij
      · exact (hx_ne (congrArg Fin.val h)).elim
    · intro i j h
      rcases hinj i.1 i.2 j.1 j.2 with hij | ⟨_, hc_ne⟩
      · exact Fin.ext hij
      · exact (hc_ne (congrArg Fin.val h)).elim
    · intro i
      have hd := hdiag i.1 i.2
      have hg := maxAggregationMatrixBits_getD_linEdge I (cSeq i) (xSeq i)
      dsimp only [xSeq, cSeq] at hg; rwa [hg] at hd
    · intro i j hij
      rcases htri i.1 i.2 j.1 j.2 with hnotlt | hfalse
      · exact (hnotlt hij).elim
      · have hg1 := maxAggregationMatrixBits_getD_linEdge I (cSeq i) (xSeq j)
        have hg2 := maxAggregationMatrixBits_getD_nonlinOnlyEdge I (cSeq i) (xSeq j)
        dsimp only [xSeq, cSeq] at hg1 hg2
        rw [hg1, hg2] at hfalse
        rwa [MaxAggregationInstance.hasEdge_def]

/-- The Balanced Linear Tearing decision language `balancedLinearTearingLanguage` belongs to
`InNP encodeBalancedLinearTearing`. -/
theorem balancedLinearTearingLanguage_inNP :
    InNP encodeBalancedLinearTearing balancedLinearTearingLanguage :=
  InNP.of_manyOneReducible polyTimeManyOneReducible_balancedLinearTearing_maxAggregation
    maxAggregationLanguage_inNP

end PolyTimeHelpers

end Papers.arxiv_2502_13869
