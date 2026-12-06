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

public import Papers.arxiv_2504_09471.AlgebraicProps
public import Papers.arxiv_2504_09471.Event
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

/-!
# OIE Implementations, Ending-Timestamp Projection, and Operation-Set Fit Rules

This module formalizes the two types of `OIE` implementation, the projection from an `OIE`'s
detail schedule `details` (`F`) by ascending ending timestamps onto admissible operand orderings
of an `n`-ary finitary operation, the cardinality bounds `[n, n!]` for complete sequential
addition and `{π}` for complete sequential multiplication, orbit invariance, and the fit rules
linking permutation-invariant and general `n`-ary operations to the orbit space.

## Main declarations

- `ImplementsOIE1`, `ImplementsOIE2`, `implementsOIE2_implies_implementsOIE1`: first and second
  types of `OIE` implementation and consistency reduction to composite events.
- `detailEndTs`, `detailAdmissiblePerms`, `projectedOrderSet`, `projectedOrderFinset`,
  `projectedOpTuples`, `projectedOpSet`: ending-timestamp projection and induced operation sets.
- `projectedOrderFinset_add_bounds`, `projectedOrderFinset_mul_eq_singleton`: cardinality bounds
  `[n, n!]` for `completeSeqAdd` and singleton `{π}` for `completeSeqMul`.
- `projectedOrderSet_eq_of_permEquiv`, `projectedOpSet_eq_of_permEquiv`: invariance under
  permutational equivalence and orbit invariance across index permutations.
- `IsPermInvariantOp`, `fit_add_of_permInvariant`, `fit_add_not_invariant_counterexample`,
  `fit_mul_unique`, `uniquenessOperationSetOrbit_add`, `uniquenessOperationSetOrbit_mul`: fit
  rules and orbit-space uniqueness of projected operation sets.

## Source correspondence

- `sections/6implement/6_1implement.tex` (arXiv:2504.09471v8):
  `def:implementAndProps.implement1`, `def:implementAndProps.implement2`.
- `sections/6implement/6_2projection.tex` (arXiv:2504.09471v8):
  `def:implementAndProps.endTsProjection`, `prop:addOpNumber`, `prop:multiOpNumber`,
  `cor:uniqueOpSet`.
- `sections/6implement/6_3constraint.tex` (arXiv:2504.09471v8):
  `thm:implementAndProps.fit.add`, `thm:implementAndProps.fit.mul`,
  `cor:uniquenessOperationSetOrbit`.
-/

public section

namespace Papers.arxiv_2504_09471

universe u v

section Implementations

/-- First type of implementation of an `OIE` instance (`def:implementAndProps.implement1`): `o`
is non-void and `(e.startTimestamp, e.endTimestamp)` belongs to `o.intervals`. -/
def ImplementsOIE1 {α : Type*} {A : Type v} (o : OIE ℝ A) (e : Event α) : Prop :=
  o ≠ OIE.oieVoid ∧ (e.startTimestamp, e.endTimestamp) ∈ o.intervals

/-- Definitional unfolding of `ImplementsOIE1`. -/
lemma implementsOIE1_def {α : Type*} {A : Type v} (o : OIE ℝ A) (e : Event α) :
    ImplementsOIE1 o e ↔ o ≠ OIE.oieVoid ∧ (e.startTimestamp, e.endTimestamp) ∈ o.intervals :=
  by rfl

/-- Characterization of `ImplementsOIE1` via `IsStartTimestamp` and `IsEndTimestamp`
witnesses selected from `o.intervals`. -/
theorem implementsOIE1_iff {α : Type*} {A : Type v} (o : OIE ℝ A) (e : Event α) :
    ImplementsOIE1 o e ↔
      o ≠ OIE.oieVoid ∧
        ∃ p ∈ o.intervals, IsStartTimestamp e.status p.1 ∧ IsEndTimestamp e.status p.2 := by
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨hne, (e.startTimestamp, e.endTimestamp), hmem,
      e.startTimestamp_spec, e.endTimestamp_spec⟩
  · rintro ⟨hne, p, hmem, hs, he⟩
    have hp : (e.startTimestamp, e.endTimestamp) = p :=
      Prod.ext (e.startTimestamp_eq_of_isStart hs).symm (e.endTimestamp_eq_of_isEnd he).symm
    exact ⟨hne, hp ▸ hmem⟩

/-- Second type of implementation of an `OIE` instance (`def:implementAndProps.implement2`):
`o_res` is non-void with `n` components and some `l ∈ o_res.details` prescribes the running
intervals of `subEvents`. -/
def ImplementsOIE2 {α : Type*} {A : Type v} {n : ℕ} (o_res : OIE ℝ A)
    (subEvents : Fin n → Event α) : Prop :=
  o_res ≠ OIE.oieVoid ∧ o_res.components.length = n ∧
    ∃ l ∈ o_res.details, ∃ h : l.length = n, ∀ k : Fin n,
      (subEvents k).startTimestamp = (l[k.1]'(h ▸ k.2)).1 ∧
        (subEvents k).endTimestamp = (l[k.1]'(h ▸ k.2)).2

/-- Definitional unfolding of `ImplementsOIE2`. -/
lemma implementsOIE2_def {α : Type*} {A : Type v} {n : ℕ} (o_res : OIE ℝ A)
    (subEvents : Fin n → Event α) :
    ImplementsOIE2 o_res subEvents ↔
      o_res ≠ OIE.oieVoid ∧ o_res.components.length = n ∧
        ∃ l ∈ o_res.details, ∃ h : l.length = n, ∀ k : Fin n,
          (subEvents k).startTimestamp = (l[k.1]'(h ▸ k.2)).1 ∧
            (subEvents k).endTimestamp = (l[k.1]'(h ▸ k.2)).2 := Iff.rfl

/-- The minimum starting timestamp of a composite event agrees with `listMinFirst` on any
matching length-`n` interval list. -/
theorem compStartTimestamp_eq_listMinFirst {α : Type*} {n : ℕ} (ce : CompEvent α n)
    (l : List (ℝ × ℝ)) (h : l.length = n)
    (hmatch : ∀ k : Fin n, (ce.subEvents k).startTimestamp = (l[k.1]'(h ▸ k.2)).1) :
    ce.compStartTimestamp = listMinFirst l (List.ne_nil_of_length_pos (h ▸ ce.pos)) := by
  have hl : l ≠ [] := List.ne_nil_of_length_pos (h ▸ ce.pos)
  apply le_antisymm
  · obtain ⟨p, hp_mem, hp_eq⟩ := exists_mem_fst_eq_listMinFirst l hl
    rw [List.mem_iff_getElem] at hp_mem
    obtain ⟨k, hk, rfl⟩ := hp_mem
    have hle := Finset.inf'_le (fun i ↦ (ce.subEvents i).startTimestamp)
      (Finset.mem_univ ⟨k, h ▸ hk⟩)
    rw [hmatch ⟨k, h ▸ hk⟩] at hle
    exact hle.trans (le_of_eq hp_eq)
  · refine Finset.le_inf' _ _ fun k _ ↦ ?_
    rw [hmatch k]
    exact listMinFirst_le_of_mem l hl (List.getElem_mem _)

/-- The maximum ending timestamp of a composite event agrees with `listMaxSecond` on any
matching length-`n` interval list. -/
theorem compEndTimestamp_eq_listMaxSecond {α : Type*} {n : ℕ} (ce : CompEvent α n)
    (l : List (ℝ × ℝ)) (h : l.length = n)
    (hmatch : ∀ k : Fin n, (ce.subEvents k).endTimestamp = (l[k.1]'(h ▸ k.2)).2) :
    ce.compEndTimestamp = listMaxSecond l (List.ne_nil_of_length_pos (h ▸ ce.pos)) := by
  have hl : l ≠ [] := List.ne_nil_of_length_pos (h ▸ ce.pos)
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [hmatch k]
    exact le_listMaxSecond_of_mem l hl (List.getElem_mem _)
  · obtain ⟨p, hp_mem, hp_eq⟩ := exists_mem_snd_eq_listMaxSecond l hl
    rw [List.mem_iff_getElem] at hp_mem
    obtain ⟨k, hk, rfl⟩ := hp_mem
    have hle := Finset.le_sup' (fun i ↦ (ce.subEvents i).endTimestamp)
      (Finset.mem_univ ⟨k, h ▸ hk⟩)
    rw [hmatch ⟨k, h ▸ hk⟩] at hle
    exact (le_of_eq hp_eq.symm).trans hle

/-- A type-2 implementation of `ce` together with an event `e` having matching composite start
and end timestamps induces a type-1 implementation of `o_res` for `e`. -/
theorem implementsOIE2_implies_implementsOIE1_of_event {α β : Type*} {A : Type v} {n : ℕ}
    {o_res : OIE ℝ A} (ce : CompEvent α n) (e : Event β)
    (hc : HasIntervalConsistency o_res) (h2 : ImplementsOIE2 o_res ce.subEvents)
    (hs : e.startTimestamp = ce.compStartTimestamp)
    (he : e.endTimestamp = ce.compEndTimestamp) : ImplementsOIE1 o_res e := by
  obtain ⟨hne, _, l, hl_det, hlen, hmatch⟩ := h2
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (hlen ▸ ce.pos)
  have hmin := compStartTimestamp_eq_listMinFirst ce l hlen (fun k ↦ (hmatch k).1)
  have hmax := compEndTimestamp_eq_listMaxSecond ce l hlen (fun k ↦ (hmatch k).2)
  refine ⟨hne, hc ▸ ⟨l, hl_det, hl_ne, ?_⟩⟩
  rw [bound2tuple_def, ← hmin, ← hmax, ← hs, ← he]

/-- A type-2 implementation of `ce` induces a type-1 implementation of `o_res` for
`ce.toEvent`. -/
theorem implementsOIE2_implies_implementsOIE1 {α : Type*} {A : Type v} {n : ℕ}
    {o_res : OIE ℝ A} (ce : CompEvent α n)
    (hc : HasIntervalConsistency o_res) (h2 : ImplementsOIE2 o_res ce.subEvents) :
    ImplementsOIE1 o_res ce.toEvent :=
  implementsOIE2_implies_implementsOIE1_of_event ce ce.toEvent hc h2
    ce.toEvent_startTimestamp ce.toEvent_endTimestamp

/-- Under a type-2 implementation of a `completeSeqAdd` result, every sub-event implements its
corresponding operand `oies (π k)` under type 1. -/
theorem implementsOIE2_completeSeqAdd_components {α : Type*} {A : Type v} {n : ℕ}
    {oies : Fin n → OIE ℝ A} {infeas : Set (Fin n → ℝ × ℝ)} {π : IdxTuple n} {α₀ β₀ : ℝ}
    {subEvents : Fin n → Event α}
    (h2 : ImplementsOIE2 (completeSeqAdd oies infeas π α₀ β₀) subEvents) :
    ∀ k : Fin n, ImplementsOIE1 (oies (π k)) (subEvents k) := by
  obtain ⟨hne, _, l, hl_det, _, hmatch⟩ := h2
  have hcond := (completeSeqAdd_eq_void_iff oies infeas π α₀ β₀).not.mp hne
  rw [not_or, not_or, not_or, not_or] at hcond
  obtain ⟨hnn, hc, hv, hfs, hdom⟩ := hcond
  rw [completeSeqAdd_eq_mk oies infeas π α₀ β₀ (not_not.mp hnn) (not_or.mpr ⟨hc, hv⟩)
    (not_or.mpr ⟨hfs, hdom⟩), OIE.details_mk] at hl_det
  have hcp := feasibleTuples_subset oies infeas π (domainFilteredSubset_subset n α₀ β₀ _ hl_det)
  rw [natIsoCP_mem_iff] at hcp
  obtain ⟨_, hlen', hmem⟩ := hcp
  intro k
  refine ⟨fun hvoid ↦ hv ⟨π k, hvoid⟩, ?_⟩
  have hpair : ((subEvents k).startTimestamp, (subEvents k).endTimestamp) =
      l[k.1]'(hlen' ▸ k.2) := Prod.ext (hmatch k).1 (hmatch k).2
  exact hpair ▸ hmem k

/-- Under a type-2 implementation of a `completeSeqMul` result, every sub-event implements its
corresponding operand `oies (π k)` under type 1. -/
theorem implementsOIE2_completeSeqMul_components {α : Type*} {A : Type v} {n : ℕ}
    {oies : Fin n → OIE ℝ A} {infeas : Set (Fin n → ℝ × ℝ)} {π : IdxTuple n}
    {subEvents : Fin n → Event α}
    (h2 : ImplementsOIE2 (completeSeqMul oies infeas π) subEvents) :
    ∀ k : Fin n, ImplementsOIE1 (oies (π k)) (subEvents k) := by
  obtain ⟨hne, _, l, hl_det, _, hmatch⟩ := h2
  have hcond := (completeSeqMul_eq_void_iff oies infeas π).not.mp hne
  rw [not_or, not_or, not_or, not_or] at hcond
  obtain ⟨hnn, hc, hv, hfs, hasc⟩ := hcond
  rw [completeSeqMul_eq_mk oies infeas π (not_not.mp hnn) (not_or.mpr ⟨hc, hv⟩)
    (not_or.mpr ⟨hfs, hasc⟩), OIE.details_mk] at hl_det
  have hcp := feasibleTuples_subset oies infeas π (ascOrderFilteredSubset_subset _ hl_det)
  rw [natIsoCP_mem_iff] at hcp
  obtain ⟨_, hlen', hmem⟩ := hcp
  intro k
  refine ⟨fun hvoid ↦ hv ⟨π k, hvoid⟩, ?_⟩
  have hpair : ((subEvents k).startTimestamp, (subEvents k).endTimestamp) =
      l[k.1]'(hlen' ▸ k.2) := Prod.ext (hmatch k).1 (hmatch k).2
  exact hpair ▸ hmem k

end Implementations

section EndTimestampProjection

/-- Intrinsic operand ending timestamp map extracted from a detail tuple `l` ordered under `π`:
evaluates at `j : Fin n` to the second coordinate of `l[π.symm j]`. -/
def detailEndTs {T : Type u} {n : ℕ} (π : IdxTuple n) (l : List (T × T))
    (h : l.length = n) (j : Fin n) : T :=
  (l[(π.symm j).1]'(h ▸ (π.symm j).2)).2

lemma detailEndTs_def {T : Type u} {n : ℕ} (π : IdxTuple n) (l : List (T × T))
    (h : l.length = n) :
    detailEndTs π l h = fun j : Fin n ↦ (l[(π.symm j).1]'(h ▸ (π.symm j).2)).2 := by rfl

@[simp] lemma detailEndTs_apply {T : Type u} {n : ℕ} (π : IdxTuple n) (l : List (T × T))
    (h : l.length = n) (j : Fin n) :
    detailEndTs π l h j = (l[(π.symm j).1]'(h ▸ (π.symm j).2)).2 := by rfl

lemma detailEndTs_comp_perm {T : Type u} {n : ℕ} (π : IdxTuple n) (l : List (T × T))
    (h : l.length = n) (k : Fin n) :
    detailEndTs π l h (π k) = (l[k.1]'(h ▸ k.2)).2 := by simp [detailEndTs]

/-- Admissible global operand permutations `τ` for a detail tuple `l`, i.e., those `τ` sorting
`detailEndTs π l h` in nondecreasing order (`def:implementAndProps.endTsProjection`). -/
def detailAdmissiblePerms {T : Type u} [LinearOrder T] {n : ℕ} (π : IdxTuple n)
    (l : List (T × T)) (h : l.length = n) : Set (Equiv.Perm (Fin n)) :=
  { τ | Monotone (detailEndTs π l h ∘ τ) }

@[simp] lemma mem_detailAdmissiblePerms {T : Type u} [LinearOrder T] {n : ℕ} (π : IdxTuple n)
    (l : List (T × T)) (h : l.length = n) (τ : Equiv.Perm (Fin n)) :
    τ ∈ detailAdmissiblePerms π l h ↔ Monotone (detailEndTs π l h ∘ τ) := Iff.rfl

/-- `Tuple.sort` always produces an admissible permutation for `detailEndTs π l h`. -/
theorem sort_mem_detailAdmissiblePerms {T : Type u} [LinearOrder T] {n : ℕ} (π : IdxTuple n)
    (l : List (T × T)) (h : l.length = n) :
    Tuple.sort (detailEndTs π l h) ∈ detailAdmissiblePerms π l h :=
  Tuple.monotone_sort (detailEndTs π l h)

/-- Permuting a detail tuple by `π₂.symm * π₁` preserves `detailEndTs` when changing index order
from `π₁` to `π₂`. -/
theorem detailEndTs_permuteList {T : Type u} {n : ℕ} (π₁ π₂ : IdxTuple n) (l₁ : List (T × T))
    (h₁ : l₁.length = n) (h₂ : (permuteList (π₂.symm * π₁) l₁).length = n) :
    detailEndTs π₂ (permuteList (π₂.symm * π₁) l₁) h₂ = detailEndTs π₁ l₁ h₁ := by
  funext j
  simp only [detailEndTs_apply]
  rw [permuteList_getElem (π₂.symm * π₁) h₁ (π₂.symm j)]
  congr 1
  simp [Equiv.Perm.mul_def]

/-- Permuting a detail tuple by `π₂.symm * π₁` preserves `detailAdmissiblePerms`. -/
theorem detailAdmissiblePerms_permuteList {T : Type u} [LinearOrder T] {n : ℕ}
    (π₁ π₂ : IdxTuple n) (l₁ : List (T × T)) (h₁ : l₁.length = n)
    (h₂ : (permuteList (π₂.symm * π₁) l₁).length = n) :
    detailAdmissiblePerms π₂ (permuteList (π₂.symm * π₁) l₁) h₂ =
      detailAdmissiblePerms π₁ l₁ h₁ := by
  ext τ
  simp [detailAdmissiblePerms, detailEndTs_permuteList π₁ π₂ l₁ h₁ h₂]

/-- Projected set of admissible operand permutations induced by `o_res.details` under index
order `π` (`def:implementAndProps.endTsProjection`). -/
def projectedOrderSet {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ} (π : IdxTuple n)
    (o_res : OIE T A) : Set (Equiv.Perm (Fin n)) :=
  { τ | ∃ l ∈ o_res.details, ∃ h : l.length = n, Monotone (detailEndTs π l h ∘ τ) }

lemma mem_projectedOrderSet {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (π : IdxTuple n) (o_res : OIE T A) (τ : Equiv.Perm (Fin n)) :
    τ ∈ projectedOrderSet π o_res ↔
      ∃ l ∈ o_res.details, ∃ h : l.length = n, Monotone (detailEndTs π l h ∘ τ) := Iff.rfl

@[simp] lemma projectedOrderSet_void {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (π : IdxTuple n) : projectedOrderSet π (OIE.oieVoid : OIE T A) = ∅ := by
  ext τ; simp [projectedOrderSet]

/-- Finite-set version of `projectedOrderSet`. -/
noncomputable def projectedOrderFinset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (π : IdxTuple n) (o_res : OIE T A) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun τ ↦ τ ∈ projectedOrderSet π o_res)

@[simp] lemma mem_projectedOrderFinset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (π : IdxTuple n) (o_res : OIE T A) (τ : Equiv.Perm (Fin n)) :
    τ ∈ projectedOrderFinset π o_res ↔ τ ∈ projectedOrderSet π o_res := by
  classical
  simp [projectedOrderFinset]

@[simp] lemma projectedOrderFinset_void {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (π : IdxTuple n) : projectedOrderFinset π (OIE.oieVoid : OIE T A) = ∅ := by
  ext τ; simp

/-- Projected set of ordered operand tuples `(opr (τ 0), ..., opr (τ (n - 1)))` induced by
`projectedOrderSet π o_res` (`def:implementAndProps.endTsProjection`). -/
def projectedOpTuples {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*} {n : ℕ}
    (π : IdxTuple n) (o_res : OIE T A) (opr : Fin n → Ω) : Set (Fin n → Ω) :=
  { fun k : Fin n ↦ opr (τ k) | τ ∈ projectedOrderSet π o_res }

@[simp] lemma mem_projectedOpTuples {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*} {n : ℕ}
    (π : IdxTuple n) (o_res : OIE T A) (opr : Fin n → Ω) (x : Fin n → Ω) :
    x ∈ projectedOpTuples π o_res opr ↔
      ∃ τ ∈ projectedOrderSet π o_res, (fun k : Fin n ↦ opr (τ k)) = x := Iff.rfl

@[simp] lemma projectedOpTuples_void {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*}
    {n : ℕ} (π : IdxTuple n) (opr : Fin n → Ω) :
    projectedOpTuples π (OIE.oieVoid : OIE T A) opr = ∅ := by ext x; simp

/-- Projected set of `n`-ary operation values `{ op (opr ∘ τ) | τ ∈ projectedOrderSet π o_res }`
(`def:implementAndProps.endTsProjection`). -/
def projectedOpSet {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*} {R : Type*} {n : ℕ}
    (π : IdxTuple n) (o_res : OIE T A) (op : (Fin n → Ω) → R) (opr : Fin n → Ω) : Set R :=
  { op (fun k : Fin n ↦ opr (τ k)) | τ ∈ projectedOrderSet π o_res }

@[simp] lemma mem_projectedOpSet {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*}
    {R : Type*} {n : ℕ} (π : IdxTuple n) (o_res : OIE T A)
    (op : (Fin n → Ω) → R) (opr : Fin n → Ω) (r : R) :
    r ∈ projectedOpSet π o_res op opr ↔
      ∃ τ ∈ projectedOrderSet π o_res, op (fun k : Fin n ↦ opr (τ k)) = r := Iff.rfl

@[simp] lemma projectedOpSet_void {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*}
    {R : Type*} {n : ℕ} (π : IdxTuple n) (op : (Fin n → Ω) → R) (opr : Fin n → Ω) :
    projectedOpSet π (OIE.oieVoid : OIE T A) op opr = ∅ := by ext r; simp

end EndTimestampProjection

section OperationNumberBounds

variable {T : Type u} [LinearOrder T]

/-- Cardinality bounds `[n, n!]` for the projected operand order set under a non-void
`completeSeqAdd` result (`prop:addOpNumber`). -/
theorem projectedOrderFinset_add_bounds {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (hne : completeSeqAdd oies infeas π α β ≠ OIE.oieVoid) :
    n ≤ (projectedOrderFinset π (completeSeqAdd oies infeas π α β)).card ∧
      (projectedOrderFinset π (completeSeqAdd oies infeas π α β)).card ≤ Nat.factorial n := by
  refine ⟨?_, ?_⟩
  · have hcond := (completeSeqAdd_eq_void_iff oies infeas π α β).not.mp hne
    rw [not_or, not_or, not_or, not_or] at hcond
    obtain ⟨hnn, hc, hv, hfs, hdom⟩ := hcond
    have hn : 0 < n := not_not.mp hnn
    have hne_dom : (domainFilteredSubset n α β (feasibleTuples oies infeas π)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hdom
    obtain ⟨_, hbd, _, hwit₂⟩ := domainFilteredSubset_bounds_and_witnesses hne_dom
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hle_last : ∀ x : Fin n, x ≤ last := fun x ↦ by
      change x.1 ≤ n - 1; have := x.2; omega
    have hex_perm : ∀ j₀ : Fin n,
        ∃ τ ∈ projectedOrderFinset π (completeSeqAdd oies infeas π α β), τ last = j₀ := by
      intro j₀
      obtain ⟨l, hl_dom, hlen, heq⟩ := hwit₂ (π.symm j₀)
      let g : Fin n → T := detailEndTs π l hlen
      have hg_j0 : g j₀ = β := heq
      have hg_le : ∀ j : Fin n, g j ≤ β := fun j ↦ (hbd l hl_dom _ (List.getElem_mem _)).2
      let τ₀ : Equiv.Perm (Fin n) := Tuple.sort g
      have hmono₀ : Monotone (g ∘ τ₀) := Tuple.monotone_sort g
      have hlast_eq : g (τ₀ last) = β := by
        apply le_antisymm (hg_le _)
        have h1 : g (τ₀ (τ₀.symm j₀)) ≤ g (τ₀ last) := hmono₀ (hle_last (τ₀.symm j₀))
        simpa [hg_j0] using h1
      let τ : Equiv.Perm (Fin n) := τ₀ * Equiv.swap (τ₀.symm j₀) last
      have hcomp_eq : g ∘ τ = g ∘ τ₀ := by
        funext x
        simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply]
        by_cases hx1 : x = τ₀.symm j₀
        · subst hx1; simp [Equiv.swap_apply_left, hlast_eq, hg_j0]
        · by_cases hx2 : x = last
          · subst hx2; simp [Equiv.swap_apply_right, hlast_eq, hg_j0]
          · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      refine ⟨τ, ?_, by simp [τ, Equiv.Perm.mul_apply]⟩
      rw [mem_projectedOrderFinset, mem_projectedOrderSet]
      refine ⟨l, ?_, hlen, ?_⟩
      · rw [completeSeqAdd_eq_mk oies infeas π α β hn (not_or.mpr ⟨hc, hv⟩)
          (not_or.mpr ⟨hfs, hdom⟩)]
        exact hl_dom
      · rw [show detailEndTs π l hlen ∘ τ = g ∘ τ from rfl, hcomp_eq]; exact hmono₀
    choose f hf_mem hf_last using hex_perm
    have hcard : (Finset.univ : Finset (Fin n)).card ≤
        (projectedOrderFinset π (completeSeqAdd oies infeas π α β)).card := by
      refine Finset.card_le_card_of_injOn f (fun j _ ↦ hf_mem j) fun j₁ _ j₂ _ heq ↦ ?_
      simpa [hf_last j₁, hf_last j₂] using congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ last) heq
    simpa [Finset.card_fin] using hcard
  · simpa [Fintype.card_perm, Fintype.card_fin] using
      Finset.card_le_univ (projectedOrderFinset π (completeSeqAdd oies infeas π α β))

/-- Every coordinate tuple `τ ↦ opr ∘ τ` in `projectedOpTuples` determines `τ` uniquely when
`opr` is injective (`prop:addOpNumber`, distinct-operands bridge). -/
theorem opTuple_injective_of_injective {Ω : Type*} {n : ℕ} {opr : Fin n → Ω}
    (hinj : Function.Injective opr) :
    Function.Injective (fun τ : Equiv.Perm (Fin n) ↦ fun k : Fin n ↦ opr (τ k)) := by
  intro τ₁ τ₂ h; ext k; exact congrArg Fin.val (hinj (congrFun h k))

/-- For a non-void `completeSeqMul` result on strict-interval operands, the projected operand
order set is the singleton `{π}` and has cardinality `1` (`prop:multiOpNumber`). -/
theorem projectedOrderFinset_mul_eq_singleton {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    (hne : completeSeqMul oies infeas π ≠ OIE.oieVoid)
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2) :
    projectedOrderSet π (completeSeqMul oies infeas π) = {π} ∧
      (projectedOrderFinset π (completeSeqMul oies infeas π)).card = 1 := by
  have hcond := (completeSeqMul_eq_void_iff oies infeas π).not.mp hne
  rw [not_or, not_or, not_or, not_or] at hcond
  obtain ⟨hnn, hc, hv, hfs, hasc⟩ := hcond
  have hn : 0 < n := not_not.mp hnn
  have hset : projectedOrderSet π (completeSeqMul oies infeas π) = {π} := by
    ext τ
    simp only [mem_projectedOrderSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, hl, hlen, hmono⟩
      have hstrict_raw := completeSeqMul_strictMono_snd hvalid hl
      have hstrict : StrictMono (detailEndTs π l hlen ∘ π) := fun i j hij ↦ by
        have := hstrict_raw (a := ⟨i.1, hlen ▸ i.2⟩) (b := ⟨j.1, hlen ▸ j.2⟩) hij
        simpa [List.get_eq_getElem] using this
      have hcomp : detailEndTs π l hlen ∘ τ = (detailEndTs π l hlen ∘ π) ∘ (π.symm * τ) := by
        funext k; simp
      have hmono' : Monotone (π.symm * τ) := fun i j hij ↦ by
        rw [← hstrict.le_iff_le]; simpa [hcomp] using hmono hij
      have hone : π.symm * τ = 1 := (Equiv.Perm.monotone_iff (π.symm * τ)).mp hmono'
      ext k
      exact congrArg Fin.val (π.symm_apply_eq.mp (by
        simpa using congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ k) hone))
    · intro hτ
      subst τ
      obtain ⟨l, hl_asc⟩ := Set.nonempty_iff_ne_empty.mpr hasc
      have hl_det : l ∈ (completeSeqMul oies infeas π).details := by
        rw [completeSeqMul_eq_mk oies infeas π hn (not_or.mpr ⟨hc, hv⟩)
          (not_or.mpr ⟨hfs, hasc⟩)]
        exact hl_asc
      have hlen : l.length = n := feasibleTuples_length (ascOrderFilteredSubset_subset _ hl_asc)
      have hstrict_raw := completeSeqMul_strictMono_snd hvalid hl_det
      refine ⟨l, hl_det, hlen, fun i j hij ↦ ?_⟩
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have := hstrict_raw (a := ⟨i.1, hlen ▸ i.2⟩) (b := ⟨j.1, hlen ▸ j.2⟩) hlt
        simpa [List.get_eq_getElem] using this.le
  refine ⟨hset, ?_⟩
  have hfin : projectedOrderFinset π (completeSeqMul oies infeas π) = {π} := by
    ext τ; simp [hset]
  rw [hfin, Finset.card_singleton]

/-- Witnessed permutational equivalence via `π₂.symm * π₁` preserves `projectedOrderSet`. -/
theorem projectedOrderSet_eq_of_permEquiv {A : Type v} {n : ℕ} {π₁ π₂ : IdxTuple n}
    {o₁ o₂ : OIE T A} (hp : PermEquivWith (π₂.symm * π₁) o₁ o₂) :
    projectedOrderSet π₁ o₁ = projectedOrderSet π₂ o₂ := by
  have hdet := hp.2.2.2.2.1
  ext τ
  simp only [mem_projectedOrderSet]
  constructor
  · rintro ⟨l₁, hl₁, hlen₁, hmono₁⟩
    let l₂ := permuteList (π₂.symm * π₁) l₁
    have hlen₂ : l₂.length = n := by simp [l₂, hlen₁]
    refine ⟨l₂, hdet ▸ ⟨l₁, hl₁, rfl⟩, hlen₂, ?_⟩
    rw [detailEndTs_permuteList π₁ π₂ l₁ hlen₁ hlen₂]; exact hmono₁
  · rintro ⟨l₂, hl₂, hlen₂, hmono₂⟩
    obtain ⟨l₁, hl₁, rfl⟩ := (hdet.symm ▸ hl₂ : l₂ ∈ permuteList (π₂.symm * π₁) '' o₁.details)
    have hlen₁ : l₁.length = n := by simpa using hlen₂
    refine ⟨l₁, hl₁, hlen₁, ?_⟩
    rw [← detailEndTs_permuteList π₁ π₂ l₁ hlen₁ hlen₂]; exact hmono₂

/-- Witnessed permutational equivalence via `π₂.symm * π₁` preserves `projectedOrderFinset`. -/
theorem projectedOrderFinset_eq_of_permEquiv {A : Type v} {n : ℕ} {π₁ π₂ : IdxTuple n}
    {o₁ o₂ : OIE T A} (hp : PermEquivWith (π₂.symm * π₁) o₁ o₂) :
    projectedOrderFinset π₁ o₁ = projectedOrderFinset π₂ o₂ := by
  ext τ; simp [projectedOrderSet_eq_of_permEquiv hp]

/-- Witnessed permutational equivalence via `π₂.symm * π₁` preserves `projectedOpTuples`
(`cor:uniqueOpSet`). -/
theorem projectedOpTuples_eq_of_permEquiv {A : Type v} {Ω : Type*} {n : ℕ} {π₁ π₂ : IdxTuple n}
    {o₁ o₂ : OIE T A} (hp : PermEquivWith (π₂.symm * π₁) o₁ o₂) (opr : Fin n → Ω) :
    projectedOpTuples π₁ o₁ opr = projectedOpTuples π₂ o₂ opr := by
  simp only [projectedOpTuples, projectedOrderSet_eq_of_permEquiv hp]

/-- Witnessed permutational equivalence via `π₂.symm * π₁` preserves `projectedOpSet`
(`cor:uniqueOpSet`). -/
theorem projectedOpSet_eq_of_permEquiv {A : Type v} {Ω : Type*} {R : Type*} {n : ℕ}
    {π₁ π₂ : IdxTuple n} {o₁ o₂ : OIE T A} (hp : PermEquivWith (π₂.symm * π₁) o₁ o₂)
    (op : (Fin n → Ω) → R) (opr : Fin n → Ω) :
    projectedOpSet π₁ o₁ op opr = projectedOpSet π₂ o₂ op opr := by
  simp only [projectedOpSet, projectedOrderSet_eq_of_permEquiv hp]

/-- Orbit invariance of `projectedOrderSet` across arbitrary index permutations for
`completeSeqAdd` (`cor:uniqueOpSet`). -/
theorem projectedOrderSet_completeSeqAdd_perm {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) (α β : T) :
    projectedOrderSet π₁ (completeSeqAdd oies infeas π₁ α β) =
      projectedOrderSet π₂ (completeSeqAdd oies infeas π₂ α β) := by
  by_cases hv : completeSeqAdd oies infeas π₁ α β = OIE.oieVoid
  · have hv₂ := (completeSeqAdd_eq_void_iff_of_perm oies infeas π₁ π₂ α β).mp hv
    rw [hv, hv₂, projectedOrderSet_void, projectedOrderSet_void]
  · exact projectedOrderSet_eq_of_permEquiv
      (completeSeqAdd_permEquivWith oies infeas π₁ π₂ α β hv)

/-- Orbit invariance of `projectedOrderFinset` across arbitrary index permutations for
`completeSeqAdd` (`cor:uniqueOpSet`). -/
theorem projectedOrderFinset_completeSeqAdd_perm {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) (α β : T) :
    projectedOrderFinset π₁ (completeSeqAdd oies infeas π₁ α β) =
      projectedOrderFinset π₂ (completeSeqAdd oies infeas π₂ α β) := by
  ext τ; simp [projectedOrderSet_completeSeqAdd_perm oies infeas π₁ π₂ α β]

/-- Orbit invariance of `projectedOpTuples` across arbitrary index permutations for
`completeSeqAdd`. -/
theorem projectedOpTuples_completeSeqAdd_perm {A : Type v} {Ω : Type*} {n : ℕ}
    (oies : Fin n → OIE T A) (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n)
    (α β : T) (opr : Fin n → Ω) :
    projectedOpTuples π₁ (completeSeqAdd oies infeas π₁ α β) opr =
      projectedOpTuples π₂ (completeSeqAdd oies infeas π₂ α β) opr := by
  rw [projectedOpTuples, projectedOrderSet_completeSeqAdd_perm oies infeas π₁ π₂ α β]; rfl

/-- Orbit invariance of `projectedOpSet` across arbitrary index permutations for
`completeSeqAdd` (`cor:uniqueOpSet`). -/
theorem projectedOpSet_completeSeqAdd_perm {A : Type v} {Ω : Type*} {R : Type*} {n : ℕ}
    (oies : Fin n → OIE T A) (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n)
    (α β : T) (op : (Fin n → Ω) → R) (opr : Fin n → Ω) :
    projectedOpSet π₁ (completeSeqAdd oies infeas π₁ α β) op opr =
      projectedOpSet π₂ (completeSeqAdd oies infeas π₂ α β) op opr := by
  rw [projectedOpSet, projectedOrderSet_completeSeqAdd_perm oies infeas π₁ π₂ α β]; rfl

omit [LinearOrder T] in
private lemma injective_of_not_hasAtomConflict {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    (hc : ¬ HasAtomConflict oies) (hat : ∀ i : Fin n, (oies i).atoms.Nonempty) :
    Function.Injective oies := by
  intro i j heq
  by_contra hij
  rw [hasAtomConflict_iff] at hc
  obtain ⟨a, ha⟩ := hat i
  exact hc ⟨i, j, hij, Set.not_disjoint_iff.mpr ⟨a, ha, heq ▸ ha⟩⟩

/-- Any two permutationally equivalent non-void `completeSeqMul` results from an injective
operand family are witnessed equivalent via `π₂.symm * π₁`. -/
theorem completeSeqMul_permEquivWith_of_permEquiv {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} (hinj : Function.Injective oies) (infeas : Set (Fin n → T × T))
    {π₁ π₂ : IdxTuple n} (hne₁ : completeSeqMul oies infeas π₁ ≠ OIE.oieVoid)
    (hpe : PermEquiv (completeSeqMul oies infeas π₁) (completeSeqMul oies infeas π₂)) :
    PermEquivWith (π₂.symm * π₁)
      (completeSeqMul oies infeas π₁) (completeSeqMul oies infeas π₂) := by
  have hne₂ : completeSeqMul oies infeas π₂ ≠ OIE.oieVoid := fun h2 ↦
    hne₁ (by rwa [h2, permEquiv_void_right_iff] at hpe)
  have hcond₁ := (completeSeqMul_eq_void_iff oies infeas π₁).not.mp hne₁
  have hcond₂ := (completeSeqMul_eq_void_iff oies infeas π₂).not.mp hne₂
  rw [not_or, not_or, not_or, not_or] at hcond₁ hcond₂
  obtain ⟨hnn, hc₁, hv₁, hfs₁, hasc₁⟩ := hcond₁
  obtain ⟨_, _, _, hfs₂, hasc₂⟩ := hcond₂
  have hn : 0 < n := not_not.mp hnn
  have h1 : ¬ (HasAtomConflict oies ∨ HasVoidOperand oies) := not_or.mpr ⟨hc₁, hv₁⟩
  rcases hpe with ⟨hvoid, _⟩ | ⟨m, σ, hp⟩
  · exact absurd hvoid hne₁
  · have hc_len₁ : (completeSeqMul oies infeas π₁).components.length = n := by
      rw [completeSeqMul_eq_mk oies infeas π₁ hn h1 (not_or.mpr ⟨hfs₁, hasc₁⟩)]; simp
    have hmn : m = n := by
      rcases hp.2.2.1 with ⟨hc1, _, _⟩ | ⟨_, hlen1, _⟩
      · have := List.length_eq_zero_iff.mpr hc1; omega
      · omega
    subst hmn
    have hcomp := hp.2.2.2.1
    rw [completeSeqMul_eq_mk oies infeas π₁ hn h1 (not_or.mpr ⟨hfs₁, hasc₁⟩),
      completeSeqMul_eq_mk oies infeas π₂ hn h1 (not_or.mpr ⟨hfs₂, hasc₂⟩)] at hcomp
    simp only [OIE.components_mk, permuteList_ofFn, List.ofFn_inj] at hcomp
    have hσ : σ = π₂.symm * π₁ := by
      ext k
      have hk := hinj (congrFun hcomp (σ k))
      change π₁ (σ.symm (σ k)) = π₂ (σ k) at hk
      simp only [Equiv.symm_apply_apply] at hk
      have h2 := congrArg π₂.symm hk
      simp only [Equiv.symm_apply_apply] at h2
      exact congrArg Fin.val h2.symm
    exact hσ ▸ hp

end OperationNumberBounds

section FitRulesAndOrbitUniqueness

/-- Permutation invariance of an `n`-ary operation `op` (`thm:implementAndProps.fit.add`). -/
@[expose] def IsPermInvariantOp {Ω : Type*} {R : Type*} {n : ℕ} (op : (Fin n → Ω) → R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Ω), op (x ∘ σ) = op x

lemma isPermInvariantOp_def {Ω : Type*} {R : Type*} {n : ℕ} (op : (Fin n → Ω) → R) :
    IsPermInvariantOp op ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Ω), op (x ∘ σ) = op x :=
  Iff.rfl

/-- For any `OIE` and permutation-invariant `n`-ary operation `op`, `projectedOpSet` is a
subsingleton. -/
theorem projectedOpSet_subsingleton_of_permInvariant {T : Type u} [LinearOrder T] {A : Type v}
    {Ω : Type*} {R : Type*} {n : ℕ} (π : IdxTuple n) (o_res : OIE T A)
    {op : (Fin n → Ω) → R} (hop : IsPermInvariantOp op) (opr : Fin n → Ω) :
    (projectedOpSet π o_res op opr).Subsingleton := by
  rintro v₁ ⟨τ₁, _, rfl⟩ v₂ ⟨τ₂, _, rfl⟩
  change op (opr ∘ τ₁) = op (opr ∘ τ₂)
  rw [hop τ₁ opr, hop τ₂ opr]

/-- Fit rule for complete sequential addition (`thm:implementAndProps.fit.add`): if `op` is
permutation-invariant, all elements of `projectedOpSet` coincide (and equal `{op opr}` when
`completeSeqAdd` is non-void). -/
theorem fit_add_of_permInvariant {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*}
    {R : Type*} {n : ℕ} (oies : Fin n → OIE T A) (infeas : Set (Fin n → T × T))
    (π : IdxTuple n) (α β : T) {op : (Fin n → Ω) → R} (hop : IsPermInvariantOp op)
    (opr : Fin n → Ω) :
    (∀ v₁ ∈ projectedOpSet π (completeSeqAdd oies infeas π α β) op opr,
      ∀ v₂ ∈ projectedOpSet π (completeSeqAdd oies infeas π α β) op opr, v₁ = v₂) ∧
      (completeSeqAdd oies infeas π α β ≠ OIE.oieVoid →
        projectedOpSet π (completeSeqAdd oies infeas π α β) op opr = {op opr}) := by
  have hsub := projectedOpSet_subsingleton_of_permInvariant
    π (completeSeqAdd oies infeas π α β) hop opr
  refine ⟨fun v₁ hv₁ v₂ hv₂ ↦ hsub hv₁ hv₂, fun hne ↦ ?_⟩
  have hne_fin : (projectedOrderFinset π (completeSeqAdd oies infeas π α β)).Nonempty := by
    rw [← Finset.card_pos]
    have hb := (projectedOrderFinset_add_bounds oies infeas π α β hne).1
    have hcond := (completeSeqAdd_eq_void_iff oies infeas π α β).not.mp hne
    rw [not_or, not_or, not_or, not_or] at hcond
    have hn : 0 < n := not_not.mp hcond.1
    omega
  obtain ⟨τ, hτ_fin⟩ := hne_fin
  have hτ := (mem_projectedOrderFinset _ _ _).mp hτ_fin
  ext r; constructor
  · rintro ⟨σ, _, rfl⟩; exact hop σ opr
  · rintro rfl; exact ⟨τ, hτ, hop τ opr⟩

/-- Counterexample showing that when `op` is not permutation-invariant, `projectedOpSet` under
`completeSeqAdd` can contain two distinct values (`thm:implementAndProps.fit.add`). -/
theorem fit_add_not_invariant_counterexample :
    ∃ (n : ℕ) (oies : Fin n → OIE ℝ String) (infeas : Set (Fin n → ℝ × ℝ))
      (π : IdxTuple n) (α β : ℝ) (op : (Fin n → ℝ) → ℝ) (opr : Fin n → ℝ) (v₁ v₂ : ℝ),
      ¬ IsPermInvariantOp op ∧ completeSeqAdd oies infeas π α β ≠ OIE.oieVoid ∧
        v₁ ∈ projectedOpSet π (completeSeqAdd oies infeas π α β) op opr ∧
        v₂ ∈ projectedOpSet π (completeSeqAdd oies infeas π α β) op opr ∧ v₁ ≠ v₂ := by
  let o₁ : OIE ℝ String := OIE.mk [] {[(0, 1)]} {(0, 1)} {"E1"}
  let o₂ : OIE ℝ String := OIE.mk [] {[(0, 1)]} {(0, 1)} {"E2"}
  let oies : Fin 2 → OIE ℝ String := ![o₁, o₂]
  let π : IdxTuple 2 := 1
  let op : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 - x 1
  let opr : Fin 2 → ℝ := ![1, 2]
  have hc : ¬ HasAtomConflict oies := by
    rw [hasAtomConflict_iff]; rintro ⟨i, j, hij, hnd⟩
    exact hnd (by fin_cases i <;> fin_cases j <;> simp [oies, o₁, o₂] at hij ⊢)
  have hv : ¬ HasVoidOperand oies := by
    rintro ⟨k, hk⟩; have ha := congrArg OIE.atoms hk
    fin_cases k <;> simp [oies, o₁, o₂] at ha
  let l₀ : List (ℝ × ℝ) := [(0, 1), (0, 1)]
  have hl₀_fs : l₀ ∈ feasibleTuples oies ∅ π := by
    refine ⟨?_, by rintro ⟨_, _, hinf⟩; exact hinf⟩
    rw [natIsoCP_mem_iff]; refine ⟨by decide, rfl, fun k ↦ ?_⟩
    fin_cases k <;> simp [oies, o₁, o₂, π, l₀]
  have hbd : ∀ p ∈ l₀, (0 : ℝ) ≤ p.1 ∧ p.2 ≤ 1 := fun p hp ↦ by
    rcases (by simpa [l₀] using hp : p = (0, 1)) with rfl; norm_num
  have hl₀_dom : l₀ ∈ domainFilteredSubset 2 (0 : ℝ) 1 (feasibleTuples oies ∅ π) := by
    rw [domainFilteredSubset_mem_iff]
    exact ⟨by decide, hl₀_fs, rfl, hbd,
      fun k ↦ ⟨l₀, ⟨hl₀_fs, rfl, hbd⟩, rfl, by fin_cases k <;> rfl⟩,
      fun k ↦ ⟨l₀, ⟨hl₀_fs, rfl, hbd⟩, rfl, by fin_cases k <;> rfl⟩⟩
  have h1 : ¬ (HasAtomConflict oies ∨ HasVoidOperand oies) := not_or.mpr ⟨hc, hv⟩
  have h2 : ¬ (feasibleTuples oies ∅ π = ∅ ∨
      domainFilteredSubset 2 (0 : ℝ) 1 (feasibleTuples oies ∅ π) = ∅) := by
    push Not; exact ⟨⟨l₀, hl₀_fs⟩, ⟨l₀, hl₀_dom⟩⟩
  have hne : completeSeqAdd oies ∅ π 0 1 ≠ OIE.oieVoid := by
    rw [ne_eq, completeSeqAdd_eq_void_iff]; push Not
    exact ⟨by decide, hc, hv, ⟨l₀, hl₀_fs⟩, ⟨l₀, hl₀_dom⟩⟩
  have hl₀_det : l₀ ∈ (completeSeqAdd oies ∅ π 0 1).details := by
    rw [completeSeqAdd_eq_mk oies ∅ π 0 1 (by decide) h1 h2]; exact hl₀_dom
  have hconst : ∀ τ : Equiv.Perm (Fin 2), Monotone (detailEndTs π l₀ rfl ∘ τ) := fun τ i j _ ↦ by
    have hval : ∀ k : Fin 2, detailEndTs π l₀ rfl k = 1 := fun k ↦ by fin_cases k <;> rfl
    rw [Function.comp_apply, Function.comp_apply, hval (τ i), hval (τ j)]
  let τ₁ : Equiv.Perm (Fin 2) := 1
  let τ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hnot : ¬ IsPermInvariantOp op := fun hop ↦ by
    have h := hop τ₂ opr; simp [op, opr, τ₂] at h; norm_num at h
  refine ⟨2, oies, ∅, π, 0, 1, op, opr, (-1), 1, hnot, hne, ?_, ?_, by norm_num⟩
  · refine ⟨τ₁, ⟨l₀, hl₀_det, rfl, hconst τ₁⟩, ?_⟩; simp [op, opr, τ₁]; norm_num
  · refine ⟨τ₂, ⟨l₀, hl₀_det, rfl, hconst τ₂⟩, ?_⟩; simp [op, opr, τ₂]; norm_num

/-- Fit rule for complete sequential multiplication (`thm:implementAndProps.fit.mul`): without
assuming permutation invariance of `op`, any non-void `completeSeqMul` result on strict-interval
operands produces the singleton `{op (fun k ↦ opr (π k))}`. -/
theorem fit_mul_unique {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*} {R : Type*}
    {n : ℕ} (oies : Fin n → OIE T A) (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    (hne : completeSeqMul oies infeas π ≠ OIE.oieVoid)
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2)
    (op : (Fin n → Ω) → R) (opr : Fin n → Ω) :
    projectedOpSet π (completeSeqMul oies infeas π) op opr =
      {op (fun k : Fin n ↦ opr (π k))} := by
  have hsing := (projectedOrderFinset_mul_eq_singleton oies infeas π hne hvalid).1
  ext r; simp [projectedOpSet, hsing, eq_comm]

/-- Orbit uniqueness of projected operation tuples and values for complete sequential addition
(`cor:uniquenessOperationSetOrbit`, part 1). -/
theorem uniquenessOperationSetOrbit_add {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*}
    {R : Type*} {n : ℕ} (oies : Fin n → OIE T A) (infeas : Set (Fin n → T × T))
    (α β : T) (op : (Fin n → Ω) → R) (opr : Fin n → Ω) :
    ∃ (q₀ : OIEPermQuot T A) (S_tup : Set (Fin n → Ω)) (S_op : Set R),
      orbitSpaceAdd oies infeas α β = {q₀} ∧
      (∀ π : IdxTuple n,
        Quotient.mk (oiePermSetoid T A) (completeSeqAdd oies infeas π α β) = q₀ ∧
        projectedOpTuples π (completeSeqAdd oies infeas π α β) opr = S_tup ∧
        projectedOpSet π (completeSeqAdd oies infeas π α β) op opr = S_op) ∧
      (IsPermInvariantOp op → S_op.Subsingleton) := by
  obtain ⟨q₀, hq₀⟩ := orbitSpaceAdd_eq_singleton oies infeas α β
  refine ⟨q₀, projectedOpTuples 1 (completeSeqAdd oies infeas 1 α β) opr,
    projectedOpSet 1 (completeSeqAdd oies infeas 1 α β) op opr,
    hq₀, fun π ↦ ⟨?_, ?_, ?_⟩, fun hop ↦ projectedOpSet_subsingleton_of_permInvariant 1 _ hop opr⟩
  · have hmem : Quotient.mk (oiePermSetoid T A) (completeSeqAdd oies infeas π α β) ∈
        orbitSpaceAdd oies infeas α β := ⟨π, rfl⟩
    simpa [hq₀] using hmem
  · exact projectedOpTuples_completeSeqAdd_perm oies infeas π 1 α β opr
  · exact projectedOpSet_completeSeqAdd_perm oies infeas π 1 α β op opr

/-- Orbit uniqueness of projected operation tuples and values for complete sequential
multiplication on an injective operand family (`cor:uniquenessOperationSetOrbit`, part 2). -/
theorem uniquenessOperationSetOrbit_mul {T : Type u} [LinearOrder T] {A : Type v} {Ω : Type*}
    {R : Type*} {n : ℕ} {oies : Fin n → OIE T A} (hinj : Function.Injective oies)
    (infeas : Set (Fin n → T × T))
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2)
    (op : (Fin n → Ω) → R) (opr : Fin n → Ω) :
    (orbitSpaceMul oies infeas).Nonempty ∧
    ∀ q ∈ orbitSpaceMul oies infeas,
      ∃ (S_tup : Set (Fin n → Ω)) (S_op : Set R),
        ∀ π : IdxTuple n,
          Quotient.mk (oiePermSetoid T A) (completeSeqMul oies infeas π) = q →
          projectedOpTuples π (completeSeqMul oies infeas π) opr = S_tup ∧
          projectedOpSet π (completeSeqMul oies infeas π) op opr = S_op ∧
          (q ≠ Quotient.mk (oiePermSetoid T A) OIE.oieVoid →
            S_op = {op (fun k : Fin n ↦ opr (π k))}) := by
  refine ⟨orbitSpaceMul_nonempty oies infeas, fun q hq ↦ ?_⟩
  obtain ⟨π₀, rfl⟩ := hq
  refine ⟨projectedOpTuples π₀ (completeSeqMul oies infeas π₀) opr,
    projectedOpSet π₀ (completeSeqMul oies infeas π₀) op opr, fun π hqeq ↦ ?_⟩
  rw [oiePermQuot_eq_iff] at hqeq
  by_cases hv : completeSeqMul oies infeas π = OIE.oieVoid
  · have hv₀ : completeSeqMul oies infeas π₀ = OIE.oieVoid := by
      rwa [hv, permEquiv_void_left_iff] at hqeq
    refine ⟨by simp [hv, hv₀], by simp [hv, hv₀], fun hne ↦ absurd (by simp [hv₀]) hne⟩
  · have hp := completeSeqMul_permEquivWith_of_permEquiv hinj infeas hv hqeq
    refine ⟨projectedOpTuples_eq_of_permEquiv hp opr,
      projectedOpSet_eq_of_permEquiv hp op opr, fun _ ↦ ?_⟩
    rw [← projectedOpSet_eq_of_permEquiv hp op opr]
    exact fit_mul_unique oies infeas π hv hvalid op opr

/-- Orbit uniqueness of projected operation tuples and values for complete sequential
multiplication whenever every operand has nonempty `atoms` (`cor:uniquenessOperationSetOrbit`,
part 2). -/
theorem uniquenessOperationSetOrbit_mul_of_atoms_nonempty {T : Type u} [LinearOrder T]
    {A : Type v} {Ω : Type*} {R : Type*} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (hat : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2)
    (op : (Fin n → Ω) → R) (opr : Fin n → Ω) :
    (orbitSpaceMul oies infeas).Nonempty ∧
    ∀ q ∈ orbitSpaceMul oies infeas,
      ∃ (S_tup : Set (Fin n → Ω)) (S_op : Set R),
        ∀ π : IdxTuple n,
          Quotient.mk (oiePermSetoid T A) (completeSeqMul oies infeas π) = q →
          projectedOpTuples π (completeSeqMul oies infeas π) opr = S_tup ∧
          projectedOpSet π (completeSeqMul oies infeas π) op opr = S_op ∧
          (q ≠ Quotient.mk (oiePermSetoid T A) OIE.oieVoid →
            S_op = {op (fun k : Fin n ↦ opr (π k))}) := by
  refine ⟨orbitSpaceMul_nonempty oies infeas, fun q hq ↦ ?_⟩
  obtain ⟨π₀, rfl⟩ := hq
  by_cases hv₀ : completeSeqMul oies infeas π₀ = OIE.oieVoid
  · refine ⟨∅, ∅, fun π hqeq ↦ ?_⟩
    rw [oiePermQuot_eq_iff, hv₀, permEquiv_void_right_iff] at hqeq
    exact ⟨by simp [hqeq], by simp [hqeq], fun hne ↦ absurd (by simp [hv₀]) hne⟩
  · have hcond₀ := (completeSeqMul_eq_void_iff oies infeas π₀).not.mp hv₀
    rw [not_or, not_or, not_or, not_or] at hcond₀
    have hinj := injective_of_not_hasAtomConflict hcond₀.2.1 hat
    exact (uniquenessOperationSetOrbit_mul hinj infeas hvalid op opr).2
      (Quotient.mk (oiePermSetoid T A) (completeSeqMul oies infeas π₀)) ⟨π₀, rfl⟩

end FitRulesAndOrbitUniqueness

end Papers.arxiv_2504_09471
