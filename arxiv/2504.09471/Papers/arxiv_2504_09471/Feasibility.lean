module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09471.OIE
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Order.Defs.LinearOrder

/-!
# Index Permutations, Feasible Tuples, and Independence

This module formalizes index tuples, right permutation-matrix action on interval lists,
natural-isomorphic Cartesian products of interval-2-tuple sets, infeasible and feasible interval
allocations, mutual independence, and the conflict/void operand predicates used by sequential
operations.

## Main declarations

- `IdxTuple`, `permuteList`, `idxTuple_permMatrix_exists`: index permutations and right
  permutation-matrix action matching `v ᵥ* σ.permMatrix ℝ = v ∘ σ.symm`.
- `natIsoCP`, `natIsoCPFinset_card`: natural-isomorphic Cartesian product of interval sets and
  its finite product cardinality formula.
- `infeasibleTuples`, `feasibleTuples`, `IsMutuallyIndependent`: feasibility filtering and
  permutational-isomorphism invariance across index orders.
- `HasAtomConflict`, `HasVoidOperand`: pairwise atom-disjointness and void-operand predicates.

## Source correspondence

- `sections/4OPs/4_1cpOfDis.tex` (arXiv:2504.09471v8): `def:OPs.indexTuple`, `def:OPs.idxT.Permu`,
  `def:OPs.fNItCPo2TplSS`.
- `sections/4OPs/4_2_1infDef.tex`, `sections/4OPs/4_2_2infIso.tex`,
  `sections/4OPs/4_2_3infInde.tex` (arXiv:2504.09471v8): `def:OPs.infsbleDI`,
  `def:OPs.feasibleCP`, `prop:oieOP.infsble.isom`, `prop:oieOP.fsble.isom`,
  `def:OPs.feasibleCP.independentOIES`.
-/

public section

namespace Papers.arxiv_2504_09471

universe u v

section IndexTupleAndPerm

/-- An index tuple specifying an ordering of a finite `n`-element set, modeled as a permutation
of `Fin n`. -/
abbrev IdxTuple (n : ℕ) : Type := Equiv.Perm (Fin n)

/-- Right action of a permutation `σ : Equiv.Perm (Fin n)` on a list `l` of length `n`, matching
row-vector right multiplication `v ᵥ* σ.permMatrix ℝ = v ∘ σ.symm`. Lists of length different from
`n` are left unchanged. -/
def permuteList {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List α) : List α :=
  if h : l.length = n then
    List.ofFn (fun i : Fin n ↦ l[(σ.symm i).1]'(h ▸ (σ.symm i).2))
  else l

/-- Definitional unfolding of `permuteList` when `l.length = n`. -/
lemma permuteList_of_length {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) {l : List α}
    (h : l.length = n) :
    permuteList σ l = List.ofFn (fun i : Fin n ↦ l[(σ.symm i).1]'(h ▸ (σ.symm i).2)) := by
  simp [permuteList, h]

/-- `permuteList` leaves lists of length `≠ n` unchanged. -/
lemma permuteList_of_length_ne {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) {l : List α}
    (h : l.length ≠ n) : permuteList σ l = l := by
  simp [permuteList, h]

@[simp] lemma permuteList_length {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List α) :
    (permuteList σ l).length = l.length := by
  by_cases h : l.length = n
  · simp [permuteList_of_length σ h, h]
  · simp [permuteList_of_length_ne σ h]

@[simp] lemma permuteList_one {α : Type*} {n : ℕ} (l : List α) :
    permuteList (1 : Equiv.Perm (Fin n)) l = l := by
  by_cases h : l.length = n
  · rw [permuteList_of_length _ h]
    apply List.ext_getElem
    · simp [h]
    · intro i hi₁ hi₂
      simp [Equiv.Perm.one_def]
  · exact permuteList_of_length_ne _ h

lemma permuteList_ofFn {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → α) :
    permuteList σ (List.ofFn f) = List.ofFn (fun i : Fin n ↦ f (σ.symm i)) := by
  rw [permuteList_of_length _ List.length_ofFn]
  apply congrArg List.ofFn
  funext i
  simp

lemma permuteList_getElem {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) {l : List α}
    (h : l.length = n) (i : Fin n) :
    (permuteList σ l)[i.1]'(by simp [permuteList_length, h]) =
      l[(σ.symm i).1]'(h ▸ (σ.symm i).2) := by
  simp [permuteList_of_length σ h]

lemma permuteList_mul {α : Type*} {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (l : List α) :
    permuteList τ (permuteList σ l) = permuteList (τ * σ) l := by
  by_cases h : l.length = n
  · have hσ : (permuteList σ l).length = n := by simp [h]
    rw [permuteList_of_length τ hσ, permuteList_of_length (τ * σ) h]
    apply congrArg List.ofFn
    funext i
    simp [permuteList_getElem σ h, Equiv.Perm.mul_def]
  · have hσ : (permuteList σ l).length ≠ n := by simp [h]
    rw [permuteList_of_length_ne τ hσ, permuteList_of_length_ne σ h,
      permuteList_of_length_ne (τ * σ) h]

@[simp] lemma permuteList_symm_self {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List α) :
    permuteList σ.symm (permuteList σ l) = l := by
  have h1 : σ.symm * σ = 1 := by
    ext i
    simp
  rw [permuteList_mul, h1, permuteList_one]

@[simp] lemma permuteList_self_symm {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List α) :
    permuteList σ (permuteList σ.symm l) = l := by
  have h1 : σ * σ.symm = 1 := by
    ext i
    simp
  rw [permuteList_mul, h1, permuteList_one]

lemma permuteList_injective {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permuteList (α := α) σ) := by
  intro l₁ l₂ h
  have := congrArg (permuteList σ.symm) h
  simpa using this

lemma permuteList_mem_iff {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List α) (x : α) :
    x ∈ permuteList σ l ↔ x ∈ l := by
  by_cases h : l.length = n
  · rw [permuteList_of_length σ h, List.mem_ofFn, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(σ.symm i).1, h ▸ (σ.symm i).2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨σ ⟨k, h ▸ hk⟩, ?_⟩
      simp
  · rw [permuteList_of_length_ne σ h]

lemma permuteList_ne_nil {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) {l : List α}
    (hl : l ≠ []) : permuteList σ l ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, permuteList_length, List.length_pos_iff_ne_nil]
  exact hl

private lemma perm_symm_mul_apply {n : ℕ} (π₁ π₂ : IdxTuple n) (k : Fin n) :
    π₁ ((π₂.symm * π₁).symm k) = π₂ k := by
  change π₁ ((π₁.symm * π₂) k) = π₂ k
  simp [Equiv.Perm.mul_def]

/-- Permutation equivalence between any two index tuples `π₁, π₂ : IdxTuple n`, witnessed
explicitly by the permutation matrix of `σ = π₂.symm * π₁`. -/
theorem idxTuple_permMatrix_exists {n : ℕ} (π₁ π₂ : IdxTuple n) (v : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, σ.permMatrix ℝ i j = if σ i = j then (1 : ℝ) else 0) ∧
      Matrix.vecMul (fun k ↦ v (π₁ k)) (σ.permMatrix ℝ) = (fun k ↦ v (π₂ k)) ∧
      permuteList σ (List.ofFn π₁) = List.ofFn π₂ := by
  refine ⟨π₂.symm * π₁, fun i j ↦ ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
  · ext k
    rw [Matrix.vecMul_permMatrix]
    exact congrArg v (perm_symm_mul_apply π₁ π₂ k)
  · rw [permuteList_ofFn]
    apply congrArg List.ofFn
    funext k
    exact perm_symm_mul_apply π₁ π₂ k

/-- Permutation invariance of `listMinFirst` under `permuteList`. -/
theorem listMinFirst_permuteList {T : Type u} [LinearOrder T] {n : ℕ} (σ : Equiv.Perm (Fin n))
    {l : List (T × T)} (hl : l ≠ []) :
    listMinFirst (permuteList σ l) (permuteList_ne_nil σ hl) = listMinFirst l hl :=
  listMinFirst_eq_of_mem_iff _ hl (fun p ↦ permuteList_mem_iff σ l p)

/-- Permutation invariance of `listMaxSecond` under `permuteList`. -/
theorem listMaxSecond_permuteList {T : Type u} [LinearOrder T] {n : ℕ} (σ : Equiv.Perm (Fin n))
    {l : List (T × T)} (hl : l ≠ []) :
    listMaxSecond (permuteList σ l) (permuteList_ne_nil σ hl) = listMaxSecond l hl :=
  listMaxSecond_eq_of_mem_iff _ hl (fun p ↦ permuteList_mem_iff σ l p)

/-- Permutation invariance of `bound2tuple` under `permuteList`. -/
theorem bound2tuple_permuteList {T : Type u} [LinearOrder T] {n : ℕ} (σ : Equiv.Perm (Fin n))
    {l : List (T × T)} (hl : l ≠ []) :
    bound2tuple (permuteList σ l) (permuteList_ne_nil σ hl) = bound2tuple l hl := by
  simp only [bound2tuple_def]
  ext
  · exact listMinFirst_permuteList σ hl
  · exact listMaxSecond_permuteList σ hl

end IndexTupleAndPerm

section NatIsoCP

/-- The set naturally isomorphic to the Cartesian product `∏ k, S (π k)` of `2TupleS` sets under
index ordering `π`, stipulated to be `∅` when `n = 0`. -/
def natIsoCP {T : Type u} {n : ℕ} (S : Fin n → Set (T × T)) (π : IdxTuple n) :
    Set (List (T × T)) :=
  if 0 < n then
    { l | ∃ h : l.length = n, ∀ k : Fin n, l[k.1]'(h ▸ k.2) ∈ S (π k) }
  else ∅

@[simp] lemma natIsoCP_zero {T : Type u} (S : Fin 0 → Set (T × T)) (π : IdxTuple 0) :
    natIsoCP S π = ∅ := by
  simp [natIsoCP]

lemma natIsoCP_mem_iff {T : Type u} {n : ℕ} (S : Fin n → Set (T × T)) (π : IdxTuple n)
    (l : List (T × T)) :
    l ∈ natIsoCP S π ↔ 0 < n ∧ ∃ h : l.length = n, ∀ k : Fin n, l[k.1]'(h ▸ k.2) ∈ S (π k) := by
  by_cases hn : 0 < n
  · simp [natIsoCP, hn]
  · simp [natIsoCP, hn]

lemma natIsoCP_length {T : Type u} {n : ℕ} {S : Fin n → Set (T × T)} {π : IdxTuple n}
    {l : List (T × T)} (hl : l ∈ natIsoCP S π) : l.length = n := by
  rw [natIsoCP_mem_iff] at hl
  exact hl.2.1

lemma natIsoCP_ne_nil {T : Type u} {n : ℕ} {S : Fin n → Set (T × T)} {π : IdxTuple n}
    {l : List (T × T)} (hl : l ∈ natIsoCP S π) : l ≠ [] := by
  rw [natIsoCP_mem_iff] at hl
  exact List.ne_nil_of_length_pos (hl.2.1 ▸ hl.1)

/-- Transporting `natIsoCP` between two index tuples `π₁, π₂` via the permutation
`σ = π₂.symm * π₁`. -/
theorem natIsoCP_isom {T : Type u} {n : ℕ} (S : Fin n → Set (T × T)) (π₁ π₂ : IdxTuple n) :
    permuteList (π₂.symm * π₁) '' natIsoCP S π₁ = natIsoCP S π₂ := by
  ext l
  constructor
  · rintro ⟨l₁, hl₁, rfl⟩
    rw [natIsoCP_mem_iff] at hl₁ ⊢
    obtain ⟨hn, hlen, hmem⟩ := hl₁
    refine ⟨hn, by simp [hlen], fun k ↦ ?_⟩
    rw [permuteList_getElem _ hlen k]
    rw [← perm_symm_mul_apply π₁ π₂ k]
    exact hmem ((π₂.symm * π₁).symm k)
  · intro hl
    rw [natIsoCP_mem_iff] at hl
    obtain ⟨hn, hlen, hmem⟩ := hl
    refine ⟨permuteList (π₁.symm * π₂) l, ?_, ?_⟩
    · rw [natIsoCP_mem_iff]
      refine ⟨hn, by simp [hlen], fun k ↦ ?_⟩
      rw [permuteList_getElem _ hlen k]
      rw [← perm_symm_mul_apply π₂ π₁ k]
      exact hmem ((π₁.symm * π₂).symm k)
    · rw [permuteList_mul]
      have hprod : π₂.symm * π₁ * (π₁.symm * π₂) = 1 := by
        ext i
        simp
      rw [hprod, permuteList_one]

/-- Finite version of `natIsoCP` as a `Finset` when `0 < n` and each `S i` is a `Finset`. -/
noncomputable def natIsoCPFinset {T : Type u} {n : ℕ} (_hn : 0 < n)
    (S : Fin n → Finset (T × T)) (π : IdxTuple n) : Finset (List (T × T)) :=
  by
    classical
    exact (Fintype.piFinset (fun k : Fin n ↦ S (π k))).image List.ofFn

/-- Cardinality of `natIsoCPFinset` equals the product of the component cardinalities. -/
theorem natIsoCPFinset_card {T : Type u} {n : ℕ} (hn : 0 < n)
    (S : Fin n → Finset (T × T)) (π : IdxTuple n) :
    (natIsoCPFinset hn S π).card = ∏ i : Fin n, (S i).card := by
  classical
  unfold natIsoCPFinset
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Fintype.card_piFinset]
  exact Fintype.prod_equiv π (fun k ↦ (S (π k)).card) (fun i ↦ (S i).card) (fun _ ↦ rfl)

end NatIsoCP

section InfeasibleAndFeasible

/-- Set of infeasible interval 2-tuple lists under index ordering `π`, induced by an intrinsic
set `infeas : Set (Fin n → T × T)` of infeasible allocations indexed by `Fin n`. -/
@[expose] def infeasibleTuples {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) : Set (List (T × T)) :=
  { l ∈ natIsoCP (intervalSets oies) π |
    ∃ h : l.length = n, (fun j : Fin n ↦ l[(π.symm j).1]'(h ▸ (π.symm j).2)) ∈ infeas }

/-- Maximum feasible subset of `natIsoCP (intervalSets oies) π`, obtained by removing
`infeasibleTuples`. -/
@[expose] def feasibleTuples {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) : Set (List (T × T)) :=
  natIsoCP (intervalSets oies) π \ infeasibleTuples oies infeas π

lemma infeasibleTuples_subset {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) :
    infeasibleTuples oies infeas π ⊆ natIsoCP (intervalSets oies) π :=
  fun _ hl ↦ hl.1

lemma feasibleTuples_subset {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) :
    feasibleTuples oies infeas π ⊆ natIsoCP (intervalSets oies) π :=
  Set.sdiff_subset

lemma feasibleTuples_length {T : Type u} {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    {infeas : Set (Fin n → T × T)} {π : IdxTuple n} {l : List (T × T)}
    (hl : l ∈ feasibleTuples oies infeas π) : l.length = n :=
  natIsoCP_length (feasibleTuples_subset oies infeas π hl)

lemma feasibleTuples_ne_nil {T : Type u} {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    {infeas : Set (Fin n → T × T)} {π : IdxTuple n} {l : List (T × T)}
    (hl : l ∈ feasibleTuples oies infeas π) : l ≠ [] :=
  natIsoCP_ne_nil (feasibleTuples_subset oies infeas π hl)

/-- Structure-preserving permutational isomorphism of `infeasibleTuples` across any two index
orders `π₁, π₂`. -/
theorem infeasibleTuples_isom {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) :
    permuteList (π₂.symm * π₁) '' infeasibleTuples oies infeas π₁ =
      infeasibleTuples oies infeas π₂ := by
  let σ := π₂.symm * π₁
  ext l
  constructor
  · rintro ⟨l₁, ⟨hl₁_cp, hlen₁, hinf₁⟩, rfl⟩
    refine ⟨?_, by simp [hlen₁], ?_⟩
    · rw [← natIsoCP_isom (intervalSets oies) π₁ π₂]
      exact ⟨l₁, hl₁_cp, rfl⟩
    · have hfun :
          (fun j : Fin n ↦
              (permuteList σ l₁)[(π₂.symm j).1]'(by simp [hlen₁])) =
            (fun j : Fin n ↦ l₁[(π₁.symm j).1]'(hlen₁ ▸ (π₁.symm j).2)) := by
        funext j
        rw [permuteList_getElem σ hlen₁ (π₂.symm j)]
        congr 1
        simp [σ, Equiv.Perm.mul_def]
      rw [hfun]
      exact hinf₁
  · rintro ⟨hl_cp, hlen, hinf⟩
    have hl₁_cp : permuteList σ.symm l ∈ natIsoCP (intervalSets oies) π₁ := by
      have hm : l ∈ permuteList σ '' natIsoCP (intervalSets oies) π₁ := by
        simpa [σ, natIsoCP_isom] using hl_cp
      obtain ⟨l₀, hl₀, rfl⟩ := hm
      simpa using hl₀
    refine ⟨permuteList σ.symm l, ⟨hl₁_cp, by simp [hlen], ?_⟩, permuteList_self_symm σ l⟩
    have hfun :
        (fun j : Fin n ↦
            (permuteList σ.symm l)[(π₁.symm j).1]'(by simp [hlen])) =
          (fun j : Fin n ↦ l[(π₂.symm j).1]'(hlen ▸ (π₂.symm j).2)) := by
      funext j
      rw [permuteList_getElem σ.symm hlen (π₁.symm j)]
      congr 1
      simp [σ, Equiv.Perm.mul_def]
    rw [hfun]
    exact hinf

/-- Structure-preserving permutational isomorphism of `feasibleTuples` across any two index
orders `π₁, π₂`. -/
theorem feasibleTuples_isom {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) :
    permuteList (π₂.symm * π₁) '' feasibleTuples oies infeas π₁ =
      feasibleTuples oies infeas π₂ := by
  let σ := π₂.symm * π₁
  have hcp := natIsoCP_isom (intervalSets oies) π₁ π₂
  have hinf := infeasibleTuples_isom oies infeas π₁ π₂
  ext l
  constructor
  · rintro ⟨l₁, ⟨hl₁_cp, hl₁_nf⟩, rfl⟩
    refine ⟨hcp ▸ ⟨l₁, hl₁_cp, rfl⟩, ?_⟩
    intro hl_inf
    rw [← hinf] at hl_inf
    obtain ⟨l₀, hl₀, hl₀_eq⟩ := hl_inf
    have heq := permuteList_injective σ hl₀_eq
    subst heq
    exact hl₁_nf hl₀
  · rintro ⟨hl_cp, hl_nf⟩
    have hl_im : l ∈ permuteList σ '' natIsoCP (intervalSets oies) π₁ := hcp ▸ hl_cp
    obtain ⟨l₁, hl₁_cp, rfl⟩ := hl_im
    refine ⟨l₁, ⟨hl₁_cp, ?_⟩, rfl⟩
    intro hl₁_inf
    exact hl_nf (hinf ▸ ⟨l₁, hl₁_inf, rfl⟩)

/-- A finite `OIE` family is mutually independent when `0 < n`, every member is non-void, and
its infeasible tuple set in canonical ascending index order is empty. -/
@[expose] def IsMutuallyIndependent {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) : Prop :=
  0 < n ∧ (∀ i : Fin n, oies i ≠ OIE.oieVoid) ∧
    infeasibleTuples oies infeas 1 = ∅

lemma infeasibleTuples_eq_empty_of_independent {T : Type u} {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {infeas : Set (Fin n → T × T)}
    (hind : IsMutuallyIndependent oies infeas) (π : IdxTuple n) :
    infeasibleTuples oies infeas π = ∅ := by
  rw [← infeasibleTuples_isom oies infeas 1 π, hind.2.2, Set.image_empty]

end InfeasibleAndFeasible

section AtomAndVoidPredicates

/-- Predicate expressing that at least two distinct operands in `oies` share an atomic event. -/
@[expose] def HasAtomConflict {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A) : Prop :=
  ¬ Set.univ.PairwiseDisjoint (fun i ↦ (oies i).atoms)

lemma hasAtomConflict_iff {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A) :
    HasAtomConflict oies ↔ ∃ i j : Fin n, i ≠ j ∧ ¬ Disjoint (oies i).atoms (oies j).atoms := by
  unfold HasAtomConflict Set.PairwiseDisjoint Set.Pairwise
  push Not
  simp only [Set.mem_univ, true_and]

/-- Predicate expressing that some operand in `oies` equals `OIE.oieVoid`. -/
@[expose] def HasVoidOperand {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A) : Prop :=
  ∃ k : Fin n, oies k = OIE.oieVoid

end AtomAndVoidPredicates

end Papers.arxiv_2504_09471
