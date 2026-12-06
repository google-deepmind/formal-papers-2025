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

public import Papers.arxiv_2504_09471.Operations
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.NormNum

/-!
# Void Results, Permutational Equivalence, and Natural Sequential Addition

This module formalizes void-result criteria for sequential operations, the permutational
equivalence relation on `OIE` instances (`PermEquivWith` and `PermEquiv`), permutational
equivalence of complete sequential addition across index permutations, non-invariance under
complete sequential multiplication, and natural complete sequential addition.

## Main declarations

- `completeSeqAdd_sameOIE_eq_void`, `completeSeqMul_sameOIE_eq_void`,
  `completeSeqAdd_eq_void_iff`, `completeSeqMul_eq_void_iff`: void-result criteria for repeated
  operands, void operands, and empty feasible/filtered sets.
- `PermEquivWith`, `PermEquiv`, `permEquiv_equivalence`, `permEquivWith_atom`: permutational
  equivalence of `OIE` instances, equivalence relation properties, and atomic collapse to equality.
- `completeSeqAdd_permEquivWith`, `completeSeqAdd_permEquiv`: permutational equivalence of
  complete sequential addition results under arbitrary index permutations.
- `completeSeqMul_permEquiv_of_void_cases`, `completeSeqMul_not_always_permEquiv`: void-case
  equivalence and explicit non-equivalence counterexample for complete sequential multiplication.
- `HasNaturalBounds`, `HasCommonNaturalDomain`, `natCompleteSeqAdd`: natural boundary extraction
  and natural complete sequential addition.

## Source correspondence

- `sections/4OPs/4_5errorResultOps.tex` (arXiv:2504.09471v8): `pty:OPs.ErrorOIE.sameOIE`,
  `pty:OPs.ErrorOIE.involved`.
- `sections/4OPs/4_6_1oiePermu.tex` (arXiv:2504.09471v8): `def:OPs.Permu`,
  `def:OPs.Permu.atom`, `prop:OPs.Permu.void`.
- `sections/4OPs/4_6_2addPermu.tex` (arXiv:2504.09471v8): `def:OPs.Add.Permu`.
- `sections/4OPs/4_6_3multiPermu.tex` (arXiv:2504.09471v8): `def:OPs.Multi.Permu`.
- `sections/4OPs/4_7natAdd.tex` (arXiv:2504.09471v8): `def:OPs.Add.Nat`.
-/

public section

namespace Papers.arxiv_2504_09471

universe u v

section VoidResults

variable {T : Type u} [LinearOrder T]

omit [LinearOrder T] in
/-- Identical non-void-atom operands in `oies` force `HasAtomConflict`. -/
lemma hasAtomConflict_of_sameOIE {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    {i j : Fin n} (hij : i ≠ j) (heq : oies i = oies j) (hat : (oies i).atoms.Nonempty) :
    HasAtomConflict oies := by
  rw [hasAtomConflict_iff]
  refine ⟨i, j, hij, ?_⟩
  rw [Set.not_disjoint_iff]
  obtain ⟨a, ha⟩ := hat
  exact ⟨a, ha, heq ▸ ha⟩

/-- Complete sequential addition involving two identical operands (`oies i = OIE.oieVoid` or
`(oies i).atoms.Nonempty`) yields `OIE.oieVoid` (`pty:OPs.ErrorOIE.sameOIE`). -/
theorem completeSeqAdd_sameOIE_eq_void {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    {i j : Fin n} (hij : i ≠ j) (heq : oies i = oies j)
    (ho : oies i = OIE.oieVoid ∨ (oies i).atoms.Nonempty) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid := by
  rcases ho with hvoid | hat
  · exact completeSeqAdd_eq_void_of_void_mem oies infeas π α β ⟨i, hvoid⟩
  · exact completeSeqAdd_eq_void_of_conflict oies infeas π α β
      (hasAtomConflict_of_sameOIE hij heq hat)

/-- Complete sequential multiplication involving two identical operands (`oies i = OIE.oieVoid` or
`(oies i).atoms.Nonempty`) yields `OIE.oieVoid` (`pty:OPs.ErrorOIE.sameOIE`). -/
theorem completeSeqMul_sameOIE_eq_void {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    {i j : Fin n} (hij : i ≠ j) (heq : oies i = oies j)
    (ho : oies i = OIE.oieVoid ∨ (oies i).atoms.Nonempty) :
    completeSeqMul oies infeas π = OIE.oieVoid := by
  rcases ho with hvoid | hat
  · exact completeSeqMul_eq_void_of_void_mem oies infeas π ⟨i, hvoid⟩
  · exact completeSeqMul_eq_void_of_conflict oies infeas π
      (hasAtomConflict_of_sameOIE hij heq hat)

/-- Sequential addition and multiplication both yield `OIE.oieVoid` whenever an operand equals
`OIE.oieVoid` (`pty:OPs.ErrorOIE.involved`). -/
theorem void_operand_seq_ops_eq_void {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (hv : HasVoidOperand oies) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid ∧
      completeSeqMul oies infeas π = OIE.oieVoid :=
  ⟨completeSeqAdd_eq_void_of_void_mem oies infeas π α β hv,
    completeSeqMul_eq_void_of_void_mem oies infeas π hv⟩

/-- Exact characterization of when `completeSeqAdd` equals `OIE.oieVoid`. -/
theorem completeSeqAdd_eq_void_iff {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid ↔
      ¬ 0 < n ∨ HasAtomConflict oies ∨ HasVoidOperand oies ∨
        feasibleTuples oies infeas π = ∅ ∨
        domainFilteredSubset n α β (feasibleTuples oies infeas π) = ∅ := by
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · rcases h1 with hc | hv
      · have hvoid := completeSeqAdd_eq_void_of_conflict oies infeas π α β hc
        simp [hvoid, hc]
      · have hvoid := completeSeqAdd_eq_void_of_void_mem oies infeas π α β hv
        simp [hvoid, hv]
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          domainFilteredSubset n α β (feasibleTuples oies infeas π) = ∅
      · have hvoid := completeSeqAdd_eq_void_of_empty oies infeas π α β h2
        rcases h2 with hf | hd
        · simp [hvoid, hf]
        · simp [hvoid, hd]
      · rw [completeSeqAdd_eq_mk oies infeas π α β hn h1 h2]
        have hne :
            OIE.mk (List.ofFn fun k : Fin n ↦ oies (π k))
              (domainFilteredSubset n α β (feasibleTuples oies infeas π))
              {p | ∃ l ∈ domainFilteredSubset n α β (feasibleTuples oies infeas π),
                ∃ hl : l ≠ [], bound2tuple l hl = p}
              (⋃ i : Fin n, (oies (π i)).atoms) ≠ OIE.oieVoid := by
          intro heq
          have hlen := congrArg (fun o : OIE T A ↦ o.components.length) heq
          simp at hlen
          omega
        rw [not_or] at h1 h2
        simp [hne, hn, h1.1, h1.2, h2.1, h2.2]
  · have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simp

/-- Exact characterization of when `completeSeqMul` equals `OIE.oieVoid`. -/
theorem completeSeqMul_eq_void_iff {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) :
    completeSeqMul oies infeas π = OIE.oieVoid ↔
      ¬ 0 < n ∨ HasAtomConflict oies ∨ HasVoidOperand oies ∨
        feasibleTuples oies infeas π = ∅ ∨
        ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅ := by
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · rcases h1 with hc | hv
      · have hvoid := completeSeqMul_eq_void_of_conflict oies infeas π hc
        simp [hvoid, hc]
      · have hvoid := completeSeqMul_eq_void_of_void_mem oies infeas π hv
        simp [hvoid, hv]
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅
      · have hvoid := completeSeqMul_eq_void_of_empty oies infeas π h2
        rcases h2 with hf | hd
        · simp [hvoid, hf]
        · simp [hvoid, hd]
      · rw [completeSeqMul_eq_mk oies infeas π hn h1 h2]
        have hne :
            OIE.mk (List.ofFn fun k : Fin n ↦ oies (π k))
              (ascOrderFilteredSubset (feasibleTuples oies infeas π))
              {p | ∃ l ∈ ascOrderFilteredSubset (feasibleTuples oies infeas π),
                ∃ hl : l ≠ [], bound2tuple l hl = p}
              (⋃ i : Fin n, (oies (π i)).atoms) ≠ OIE.oieVoid := by
          intro heq
          have hlen := congrArg (fun o : OIE T A ↦ o.components.length) heq
          simp at hlen
          omega
        rw [not_or] at h1 h2
        simp [hne, hn, h1.1, h1.2, h2.1, h2.2]
  · have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simp

end VoidResults

section OIEPermEquiv

/-- Witnessed permutational equivalence between two non-void `OIE` instances via a permutation
`σ : Equiv.Perm (Fin n)` (`def:OPs.Permu`). When `components = []` (`AtomOIE`), `n = 1` and `σ = 1`.
When `components ≠ []` (`CombOIE`), `n = components.length > 0` and `σ` permutes `components`
and every interval tuple in `details` while preserving `intervals` and `atoms`. -/
@[expose] def PermEquivWith {T : Type u} {A : Type v} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o₁ o₂ : OIE T A) : Prop :=
  o₁ ≠ OIE.oieVoid ∧ o₂ ≠ OIE.oieVoid ∧
    ((o₁.components = [] ∧ o₂.components = [] ∧ n = 1) ∨
      (0 < n ∧ o₁.components.length = n ∧ o₂.components.length = n)) ∧
    permuteList σ o₁.components = o₂.components ∧
    permuteList σ '' o₁.details = o₂.details ∧
    o₁.intervals = o₂.intervals ∧
    o₁.atoms = o₂.atoms

/-- Permutational equivalence on `OIE T A`, including `oieVoid ~ oieVoid` (`def:OPs.Permu` and
`prop:OPs.Permu.void`). -/
@[expose] def PermEquiv {T : Type u} {A : Type v} (o₁ o₂ : OIE T A) : Prop :=
  (o₁ = OIE.oieVoid ∧ o₂ = OIE.oieVoid) ∨
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)), PermEquivWith σ o₁ o₂

lemma permEquivWith_def {T : Type u} {A : Type v} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o₁ o₂ : OIE T A) :
    PermEquivWith σ o₁ o₂ ↔
      o₁ ≠ OIE.oieVoid ∧ o₂ ≠ OIE.oieVoid ∧
        ((o₁.components = [] ∧ o₂.components = [] ∧ n = 1) ∨
          (0 < n ∧ o₁.components.length = n ∧ o₂.components.length = n)) ∧
        permuteList σ o₁.components = o₂.components ∧
        permuteList σ '' o₁.details = o₂.details ∧
        o₁.intervals = o₂.intervals ∧
        o₁.atoms = o₂.atoms := Iff.rfl

lemma permEquiv_iff {T : Type u} {A : Type v} (o₁ o₂ : OIE T A) :
    PermEquiv o₁ o₂ ↔
      (o₁ = OIE.oieVoid ∧ o₂ = OIE.oieVoid) ∨
        ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)), PermEquivWith σ o₁ o₂ := Iff.rfl

/-- `OIE.oieVoid` is permutationally equivalent to itself (`prop:OPs.Permu.void`). -/
theorem permEquiv_void {T : Type u} {A : Type v} :
    PermEquiv (OIE.oieVoid : OIE T A) OIE.oieVoid :=
  Or.inl ⟨rfl, rfl⟩

@[simp] theorem permEquiv_void_left_iff {T : Type u} {A : Type v} (o : OIE T A) :
    PermEquiv OIE.oieVoid o ↔ o = OIE.oieVoid := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩)
    · exact h
    · exact absurd rfl h.1
  · rintro rfl
    exact permEquiv_void

@[simp] theorem permEquiv_void_right_iff {T : Type u} {A : Type v} (o : OIE T A) :
    PermEquiv o OIE.oieVoid ↔ o = OIE.oieVoid := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
    · exact h
    · exact absurd rfl h.2.1
  · rintro rfl
    exact permEquiv_void

/-- For two atomic `OIE` instances, permutational equivalence implies equality and the identity
permutation matrix (`def:OPs.Permu.atom`). -/
theorem permEquivWith_atom {T : Type u} {A : Type v} {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {o₁ o₂ : OIE T A} (ha₁ : IsAtomOIE o₁) (ha₂ : IsAtomOIE o₂)
    (hp : PermEquivWith σ o₁ o₂) :
    o₁ = o₂ ∧ σ.permMatrix ℝ = 1 := by
  obtain ⟨_, _, hdim, _, hdet, hint, hat⟩ := hp
  have hn : n = 1 := by
    rcases hdim with ⟨_, _, rfl⟩ | ⟨_, hlen₁, _⟩
    · rfl
    · have : o₁.components.length = 0 := List.length_eq_zero_iff.mpr ha₁.1
      omega
  subst hn
  have hσ : σ = 1 := Subsingleton.elim σ 1
  subst hσ
  have hdet' : o₁.details = o₂.details := by simpa using hdet
  refine ⟨?_, ?_⟩
  · ext : 1
    · rw [ha₁.1, ha₂.1]
    · exact hdet'
    · exact hint
    · exact hat
  · exact Matrix.permMatrix_refl (R := ℝ)

/-- Every witnessed permutational equivalence produces a permutation matrix realizing the
component and detail isomorphism (`def:OPs.Permu`). -/
theorem permEquivWith_permMatrix {T : Type u} {A : Type v} {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {o₁ o₂ : OIE T A} (hp : PermEquivWith σ o₁ o₂) :
    (∀ i j : Fin n, σ.permMatrix ℝ i j = if σ i = j then (1 : ℝ) else 0) ∧
      permuteList σ o₁.components = o₂.components ∧
      permuteList σ '' o₁.details = o₂.details ∧
      o₁.intervals = o₂.intervals ∧
      o₁.atoms = o₂.atoms := by
  refine ⟨fun i j ↦ ?_, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]

/-- Reflexivity of `PermEquiv`. -/
theorem permEquiv_refl {T : Type u} {A : Type v} (o : OIE T A) : PermEquiv o o := by
  by_cases hv : o = OIE.oieVoid
  · subst hv
    exact permEquiv_void
  · right
    by_cases hc : o.components = []
    · refine ⟨1, 1, hv, hv, Or.inl ⟨hc, hc, rfl⟩, ?_, ?_, rfl, rfl⟩ <;> simp
    · refine ⟨o.components.length, 1, hv, hv,
        Or.inr ⟨List.length_pos_iff.mpr hc, rfl, rfl⟩, ?_, ?_, rfl, rfl⟩ <;> simp

/-- Symmetry of `PermEquivWith` via `σ.symm`. -/
theorem permEquivWith_symm {T : Type u} {A : Type v} {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {o₁ o₂ : OIE T A} (hp : PermEquivWith σ o₁ o₂) :
    PermEquivWith σ.symm o₂ o₁ := by
  obtain ⟨hv₁, hv₂, hdim, hc, hdet, hint, hat⟩ := hp
  refine ⟨hv₂, hv₁, ?_, ?_, ?_, hint.symm, hat.symm⟩
  · rcases hdim with ⟨hc₁, hc₂, rfl⟩ | ⟨hn, hlen₁, hlen₂⟩
    · exact Or.inl ⟨hc₂, hc₁, rfl⟩
    · exact Or.inr ⟨hn, hlen₂, hlen₁⟩
  · rw [← hc, permuteList_symm_self]
  · rw [← hdet, ← Set.image_comp]
    ext l
    simp

/-- Symmetry of `PermEquiv`. -/
theorem permEquiv_symm {T : Type u} {A : Type v} {o₁ o₂ : OIE T A}
    (hp : PermEquiv o₁ o₂) : PermEquiv o₂ o₁ := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨n, σ, h⟩
  · exact permEquiv_void
  · exact Or.inr ⟨n, σ.symm, permEquivWith_symm h⟩

/-- Transitivity of `PermEquiv`. -/
theorem permEquiv_trans {T : Type u} {A : Type v} {o₁ o₂ o₃ : OIE T A}
    (h₁₂ : PermEquiv o₁ o₂) (h₂₃ : PermEquiv o₂ o₃) : PermEquiv o₁ o₃ := by
  rcases h₁₂ with ⟨rfl, rfl⟩ | ⟨n₁, σ₁, hp₁₂⟩
  · simpa using h₂₃
  · rcases h₂₃ with ⟨rfl, rfl⟩ | ⟨n₂, σ₂, hp₂₃⟩
    · exact absurd rfl hp₁₂.2.1
    · obtain ⟨hv₁, _, hdim₁, hc₁, hdet₁, hint₁, hat₁⟩ := hp₁₂
      obtain ⟨_, hv₃, hdim₂, hc₂, hdet₂, hint₂, hat₂⟩ := hp₂₃
      have hneq : n₂ = n₁ := by
        rcases hdim₁ with ⟨hc1, hc2, rfl⟩ | ⟨hn1, hlen1, hlen2⟩
        · rcases hdim₂ with ⟨_, _, rfl⟩ | ⟨_, hlen2', _⟩
          · rfl
          · have : o₂.components.length = 0 := List.length_eq_zero_iff.mpr hc2
            omega
        · rcases hdim₂ with ⟨hc2', _, rfl⟩ | ⟨_, hlen2', _⟩
          · have : o₂.components.length = 0 := List.length_eq_zero_iff.mpr hc2'
            omega
          · omega
      subst hneq
      refine Or.inr ⟨n₂, σ₂ * σ₁, hv₁, hv₃, ?_, ?_, ?_, hint₁.trans hint₂, hat₁.trans hat₂⟩
      · rcases hdim₁ with ⟨hc1, hc2, h1⟩ | ⟨hn1, hlen1, hlen2⟩
        · rcases hdim₂ with ⟨_, hc3, _⟩ | ⟨_, hlen2', _⟩
          · exact Or.inl ⟨hc1, hc3, h1⟩
          · have : o₂.components.length = 0 := List.length_eq_zero_iff.mpr hc2
            omega
        · rcases hdim₂ with ⟨hc2', _, _⟩ | ⟨_, _, hlen3⟩
          · have : o₂.components.length = 0 := List.length_eq_zero_iff.mpr hc2'
            omega
          · exact Or.inr ⟨hn1, hlen1, hlen3⟩
      · rw [← hc₂, ← hc₁, permuteList_mul]
      · rw [← hdet₂, ← hdet₁, ← Set.image_comp]
        ext l
        simp [permuteList_mul]

/-- `PermEquiv` is an equivalence relation on `OIE T A`. -/
theorem permEquiv_equivalence {T : Type u} {A : Type v} :
    Equivalence (PermEquiv (T := T) (A := A)) :=
  ⟨permEquiv_refl, permEquiv_symm, permEquiv_trans⟩

/-- Permutationally equivalent `OIE` instances share the same `intervals`, `atoms`,
component length, and void status. -/
theorem permEquiv_invariants {T : Type u} {A : Type v} {o₁ o₂ : OIE T A}
    (hp : PermEquiv o₁ o₂) :
    (o₁ = OIE.oieVoid ↔ o₂ = OIE.oieVoid) ∧
      o₁.components.length = o₂.components.length ∧
      o₁.intervals = o₂.intervals ∧
      o₁.atoms = o₂.atoms := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨n, σ, hv₁, hv₂, _, hc, _, hint, hat⟩
  · exact ⟨Iff.rfl, rfl, rfl, rfl⟩
  · refine ⟨⟨fun h ↦ absurd h hv₁, fun h ↦ absurd h hv₂⟩, ?_, hint, hat⟩
    rw [← hc, permuteList_length]

end OIEPermEquiv

section AddAndMulPermEquiv

variable {T : Type u} [LinearOrder T]

/-- Whether `completeSeqAdd oies infeas π α β = OIE.oieVoid` is independent of `π`. -/
theorem completeSeqAdd_eq_void_iff_of_perm {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) (α β : T) :
    completeSeqAdd oies infeas π₁ α β = OIE.oieVoid ↔
      completeSeqAdd oies infeas π₂ α β = OIE.oieVoid := by
  rw [completeSeqAdd_eq_void_iff, completeSeqAdd_eq_void_iff]
  have hfs_empty :
      feasibleTuples oies infeas π₁ = ∅ ↔ feasibleTuples oies infeas π₂ = ∅ := by
    rw [← feasibleTuples_isom oies infeas π₁ π₂]
    constructor
    · intro h; rw [h, Set.image_empty]
    · intro h
      ext l
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hl
      have : permuteList (π₂.symm * π₁) l ∈ (∅ : Set _) := h ▸ ⟨l, hl, rfl⟩
      exact this
  have hdom_empty :
      domainFilteredSubset n α β (feasibleTuples oies infeas π₁) = ∅ ↔
        domainFilteredSubset n α β (feasibleTuples oies infeas π₂) = ∅ := by
    rw [← feasibleTuples_isom oies infeas π₁ π₂, domainFilteredSubset_perm_isom]
    constructor
    · intro h; rw [h, Set.image_empty]
    · intro h
      ext l
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hl
      have : permuteList (π₂.symm * π₁) l ∈ (∅ : Set _) := h ▸ ⟨l, hl, rfl⟩
      exact this
  simp [hfs_empty, hdom_empty]

omit [LinearOrder T] in
private lemma iUnion_perm_eq {A : Type v} {n : ℕ} (oies : Fin n → OIE T A) (π : IdxTuple n) :
    (⋃ i : Fin n, (oies (π i)).atoms) = ⋃ j : Fin n, (oies j).atoms := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨π i, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨π.symm j, by simpa using hj⟩

/-- Non-void results of `completeSeqAdd` under two index permutations `π₁, π₂` are witnessed
permutationally equivalent via `σ = π₂.symm * π₁` (`def:OPs.Add.Permu`, Case 2). -/
theorem completeSeqAdd_permEquivWith {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) (α β : T)
    (hne₁ : completeSeqAdd oies infeas π₁ α β ≠ OIE.oieVoid) :
    PermEquivWith (π₂.symm * π₁)
      (completeSeqAdd oies infeas π₁ α β)
      (completeSeqAdd oies infeas π₂ α β) := by
  have hne₂ : completeSeqAdd oies infeas π₂ α β ≠ OIE.oieVoid := by
    intro h2
    exact hne₁ ((completeSeqAdd_eq_void_iff_of_perm oies infeas π₁ π₂ α β).mpr h2)
  have hcond₁ := (completeSeqAdd_eq_void_iff oies infeas π₁ α β).not.mp hne₁
  have hcond₂ := (completeSeqAdd_eq_void_iff oies infeas π₂ α β).not.mp hne₂
  rw [not_or, not_or, not_or, not_or] at hcond₁ hcond₂
  obtain ⟨hnn, hc₁, hv₁, hfs₁, hdom₁⟩ := hcond₁
  obtain ⟨_, hc₂, hv₂, hfs₂, hdom₂⟩ := hcond₂
  have hn : 0 < n := not_not.mp hnn
  have h1 : ¬ (HasAtomConflict oies ∨ HasVoidOperand oies) := not_or.mpr ⟨hc₁, hv₁⟩
  have h2_1 : ¬ (feasibleTuples oies infeas π₁ = ∅ ∨
      domainFilteredSubset n α β (feasibleTuples oies infeas π₁) = ∅) := not_or.mpr ⟨hfs₁, hdom₁⟩
  have h2_2 : ¬ (feasibleTuples oies infeas π₂ = ∅ ∨
      domainFilteredSubset n α β (feasibleTuples oies infeas π₂) = ∅) := not_or.mpr ⟨hfs₂, hdom₂⟩
  rw [completeSeqAdd_eq_mk oies infeas π₁ α β hn h1 h2_1,
    completeSeqAdd_eq_mk oies infeas π₂ α β hn h1 h2_2]
  have hne₁' :
      OIE.mk (List.ofFn fun k : Fin n ↦ oies (π₁ k))
        (domainFilteredSubset n α β (feasibleTuples oies infeas π₁))
        {p | ∃ l ∈ domainFilteredSubset n α β (feasibleTuples oies infeas π₁),
          ∃ hl : l ≠ [], bound2tuple l hl = p}
        (⋃ i : Fin n, (oies (π₁ i)).atoms) ≠ OIE.oieVoid := by
    simpa [completeSeqAdd_eq_mk oies infeas π₁ α β hn h1 h2_1] using hne₁
  have hne₂' :
      OIE.mk (List.ofFn fun k : Fin n ↦ oies (π₂ k))
        (domainFilteredSubset n α β (feasibleTuples oies infeas π₂))
        {p | ∃ l ∈ domainFilteredSubset n α β (feasibleTuples oies infeas π₂),
          ∃ hl : l ≠ [], bound2tuple l hl = p}
        (⋃ i : Fin n, (oies (π₂ i)).atoms) ≠ OIE.oieVoid := by
    simpa [completeSeqAdd_eq_mk oies infeas π₂ α β hn h1 h2_2] using hne₂
  have hdet_eq :
      permuteList (π₂.symm * π₁) ''
          domainFilteredSubset n α β (feasibleTuples oies infeas π₁) =
        domainFilteredSubset n α β (feasibleTuples oies infeas π₂) := by
    rw [← feasibleTuples_isom oies infeas π₁ π₂, domainFilteredSubset_perm_isom]
  refine ⟨hne₁', hne₂', Or.inr ⟨hn, by simp, by simp⟩, ?_, hdet_eq, ?_, ?_⟩
  · simp only [OIE.components_mk]
    rw [permuteList_ofFn]
    apply congrArg List.ofFn
    funext k
    change oies (π₁ ((π₁.symm * π₂) k)) = oies (π₂ k)
    simp [Equiv.Perm.mul_def]
  · ext p
    simp only [OIE.intervals_mk, Set.mem_ofPred_eq]
    rw [← hdet_eq]
    constructor
    · rintro ⟨l, hl, hl_ne, rfl⟩
      refine ⟨permuteList (π₂.symm * π₁) l, ⟨l, hl, rfl⟩,
        permuteList_ne_nil (π₂.symm * π₁) hl_ne, ?_⟩
      exact bound2tuple_permuteList (π₂.symm * π₁) hl_ne
    · rintro ⟨_, ⟨l, hl, rfl⟩, hpl_ne, rfl⟩
      have hl_ne : l ≠ [] := domainFilteredSubset_ne_nil hl
      exact ⟨l, hl, hl_ne, (bound2tuple_permuteList (π₂.symm * π₁) hl_ne).symm⟩
  · simp only [OIE.atoms_mk, iUnion_perm_eq]

/-- Results of complete sequential addition under any two index permutations `π₁, π₂` are
permutationally equivalent (`def:OPs.Add.Permu`). -/
theorem completeSeqAdd_permEquiv {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) (α β : T) :
    PermEquiv (completeSeqAdd oies infeas π₁ α β) (completeSeqAdd oies infeas π₂ α β) := by
  by_cases hv : completeSeqAdd oies infeas π₁ α β = OIE.oieVoid
  · have hv₂ : completeSeqAdd oies infeas π₂ α β = OIE.oieVoid :=
      (completeSeqAdd_eq_void_iff_of_perm oies infeas π₁ π₂ α β).mp hv
    rw [hv, hv₂]
    exact permEquiv_void
  · exact Or.inr ⟨n, π₂.symm * π₁, completeSeqAdd_permEquivWith oies infeas π₁ π₂ α β hv⟩

/-- In void cases (void operand, atom conflict, or both feasible sets empty), complete sequential
multiplication results under `π₁` and `π₂` are permutationally equivalent (`def:OPs.Multi.Permu`,
Case 1 and Case 2a). -/
theorem completeSeqMul_permEquiv_of_void_cases {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n)
    (hcase : HasAtomConflict oies ∨ HasVoidOperand oies ∨
      (feasibleTuples oies infeas π₁ = ∅ ∧ feasibleTuples oies infeas π₂ = ∅)) :
    PermEquiv (completeSeqMul oies infeas π₁) (completeSeqMul oies infeas π₂) := by
  have hv₁ : completeSeqMul oies infeas π₁ = OIE.oieVoid := by
    rw [completeSeqMul_eq_void_iff]
    rcases hcase with hc | hv | ⟨hf₁, _⟩
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hf₁)))
  have hv₂ : completeSeqMul oies infeas π₂ = OIE.oieVoid := by
    rw [completeSeqMul_eq_void_iff]
    rcases hcase with hc | hv | ⟨_, hf₂⟩
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hf₂)))
  rw [hv₁, hv₂]
  exact permEquiv_void

/-- Counterexample showing complete sequential multiplication need not preserve permutational
equivalence across index permutations (`def:OPs.Multi.Permu`, Case 2b). -/
theorem completeSeqMul_not_always_permEquiv :
    ∃ (n : ℕ) (oies : Fin n → OIE ℝ String) (infeas : Set (Fin n → ℝ × ℝ))
      (π₁ π₂ : IdxTuple n),
      ¬ PermEquiv (completeSeqMul oies infeas π₁) (completeSeqMul oies infeas π₂) := by
  let o₁ : OIE ℝ String := OIE.mk [] {[(0, 1)]} {(0, 1)} {"E1"}
  let o₂ : OIE ℝ String := OIE.mk [] {[(2, 3)]} {(2, 3)} {"E2"}
  let oies : Fin 2 → OIE ℝ String := ![o₁, o₂]
  let π₁ : IdxTuple 2 := 1
  let π₂ : IdxTuple 2 := Equiv.swap 0 1
  refine ⟨2, oies, ∅, π₁, π₂, ?_⟩
  have hc : ¬ HasAtomConflict oies := by
    rw [hasAtomConflict_iff]
    rintro ⟨i, j, hij, hnd⟩
    apply hnd
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · intro s hs₁ hs₂ x hx
      have hx₁ : x = "E1" := by simpa [oies, o₁] using hs₁ hx
      have hx₂ : x = "E2" := by simpa [oies, o₂] using hs₂ hx
      exact absurd (hx₁.symm.trans hx₂) (by decide)
    · intro s hs₁ hs₂ x hx
      have hx₁ : x = "E2" := by simpa [oies, o₂] using hs₁ hx
      have hx₂ : x = "E1" := by simpa [oies, o₁] using hs₂ hx
      exact absurd (hx₁.symm.trans hx₂) (by decide)
    · exact absurd rfl hij
  have hv : ¬ HasVoidOperand oies := by
    rintro ⟨k, hk⟩
    fin_cases k
    · have : ("E1" : String) ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
        rw [← hk]
        simp [oies, o₁]
      simp at this
    · have : ("E2" : String) ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
        rw [← hk]
        simp [oies, o₂]
      simp at this
  let l₀ : List (ℝ × ℝ) := [(0, 1), (2, 3)]
  have hl₀_fs : l₀ ∈ feasibleTuples oies ∅ π₁ := by
    refine ⟨?_, ?_⟩
    · rw [natIsoCP_mem_iff]
      refine ⟨by decide, rfl, fun k ↦ ?_⟩
      fin_cases k <;> simp [oies, o₁, o₂, π₁, l₀]
    · rintro ⟨_, _, hinf⟩
      exact hinf
  have hl₀_asc : l₀ ∈ ascOrderFilteredSubset (feasibleTuples oies ∅ π₁) := by
    refine ⟨hl₀_fs, List.cons_ne_nil _ _, ?_⟩
    simp only [l₀, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hne₁ : completeSeqMul oies ∅ π₁ ≠ OIE.oieVoid := by
    rw [ne_eq, completeSeqMul_eq_void_iff]
    push Not
    refine ⟨by decide, hc, hv, ⟨l₀, hl₀_fs⟩, ⟨l₀, hl₀_asc⟩⟩
  have hasc₂ : ascOrderFilteredSubset (feasibleTuples oies ∅ π₂) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro l ⟨⟨hcp, _⟩, _, hpw⟩
    rw [natIsoCP_mem_iff] at hcp
    obtain ⟨_, hlen, hmem⟩ := hcp
    have h0 := hmem 0
    have h1 := hmem 1
    have hp0 : l[0] = ((2, 3) : ℝ × ℝ) := by
      simpa [oies, o₂, π₂] using h0
    have hp1 : l[1] = ((0, 1) : ℝ × ℝ) := by
      simpa [oies, o₁, π₂] using h1
    have hrel : (l.get ⟨0, hlen ▸ by decide⟩).2 ≤ (l.get ⟨1, hlen ▸ by decide⟩).1 :=
      hpw.rel_get_of_lt (a := ⟨0, hlen ▸ by decide⟩) (b := ⟨1, hlen ▸ by decide⟩)
        (Fin.mk_lt_mk.mpr (by decide))
    simp only [List.get_eq_getElem] at hrel
    rw [hp0, hp1] at hrel
    norm_num at hrel
  have heq₂ : completeSeqMul oies ∅ π₂ = OIE.oieVoid := by
    rw [completeSeqMul_eq_void_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr hasc₂)))
  intro hpe
  rw [heq₂, permEquiv_void_right_iff] at hpe
  exact hne₁ hpe

end AddAndMulPermEquiv

section NaturalSeqAdd

variable {T : Type u} [LinearOrder T]

/-- `α` and `β` are respectively the least starting timestamp and greatest ending timestamp
among the intervals of a non-void `OIE` instance (`def:OPs.Add.Nat`). -/
@[expose] def HasNaturalBounds {A : Type v} (o : OIE T A) (α β : T) : Prop :=
  o ≠ OIE.oieVoid ∧ IsLeast (Prod.fst '' o.intervals) α ∧ IsGreatest (Prod.snd '' o.intervals) β

/-- A finite `OIE` family shares a common natural time domain `[α, β]` when every member is
non-void and has least start `α` and greatest end `β` (`def:OPs.Add.Nat`). -/
@[expose] def HasCommonNaturalDomain {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (α β : T) : Prop :=
  ∀ i : Fin n, HasNaturalBounds (oies i) α β

lemma hasNaturalBounds_unique {A : Type v} {o : OIE T A} {α₁ β₁ α₂ β₂ : T}
    (h₁ : HasNaturalBounds o α₁ β₁) (h₂ : HasNaturalBounds o α₂ β₂) :
    α₁ = α₂ ∧ β₁ = β₂ :=
  ⟨h₁.2.1.unique h₂.2.1, h₁.2.2.unique h₂.2.2⟩

/-- Uniqueness of the common natural domain `(α, β)` whenever `0 < n`. -/
theorem hasCommonNaturalDomain_unique {A : Type v} {n : ℕ} (hn : 0 < n)
    {oies : Fin n → OIE T A} {α₁ β₁ α₂ β₂ : T}
    (h₁ : HasCommonNaturalDomain oies α₁ β₁) (h₂ : HasCommonNaturalDomain oies α₂ β₂) :
    α₁ = α₂ ∧ β₁ = β₂ :=
  hasNaturalBounds_unique (h₁ ⟨0, hn⟩) (h₂ ⟨0, hn⟩)

/-- Natural complete sequential addition `⊕`: when `0 < n` and all operands share a common
natural domain `(α, β)`, evaluates `completeSeqAdd oies infeas π α β`; otherwise returns
`OIE.oieVoid` (`def:OPs.Add.Nat`). -/
noncomputable def natCompleteSeqAdd {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) : OIE T A := by
  classical
  exact if h : 0 < n ∧ ∃ α β : T, HasCommonNaturalDomain oies α β then
    let α := Classical.choose h.2
    let β := Classical.choose (Classical.choose_spec h.2)
    completeSeqAdd oies infeas π α β
  else OIE.oieVoid

/-- Definitional evaluation of `natCompleteSeqAdd` when a common natural domain `(α, β)` exists
and `0 < n`. -/
theorem natCompleteSeqAdd_eq_completeSeqAdd {A : Type v} {n : ℕ} (hn : 0 < n)
    {oies : Fin n → OIE T A} (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    {α β : T} (hdom : HasCommonNaturalDomain oies α β) :
    natCompleteSeqAdd oies infeas π = completeSeqAdd oies infeas π α β := by
  classical
  have hex : 0 < n ∧ ∃ α' β' : T, HasCommonNaturalDomain oies α' β' := ⟨hn, α, β, hdom⟩
  unfold natCompleteSeqAdd
  split_ifs
  have hspec := Classical.choose_spec (Classical.choose_spec hex.2)
  obtain ⟨hα, hβ⟩ := hasCommonNaturalDomain_unique hn hspec hdom
  exact congrArg₂ (fun a b ↦ completeSeqAdd oies infeas π a b) hα hβ

/-- Natural complete sequential addition is permutationally equivalent across any two index
permutations `π₁, π₂`. -/
theorem natCompleteSeqAdd_permEquiv {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) :
    PermEquiv (natCompleteSeqAdd oies infeas π₁) (natCompleteSeqAdd oies infeas π₂) := by
  classical
  by_cases h : 0 < n ∧ ∃ α β : T, HasCommonNaturalDomain oies α β
  · obtain ⟨α, β, hdom⟩ := h.2
    rw [natCompleteSeqAdd_eq_completeSeqAdd h.1 infeas π₁ hdom,
      natCompleteSeqAdd_eq_completeSeqAdd h.1 infeas π₂ hdom]
    exact completeSeqAdd_permEquiv oies infeas π₁ π₂ α β
  · have h1 : natCompleteSeqAdd oies infeas π₁ = OIE.oieVoid := by
      unfold natCompleteSeqAdd
      split_ifs
      rfl
    have h2 : natCompleteSeqAdd oies infeas π₂ = OIE.oieVoid := by
      unfold natCompleteSeqAdd
      split_ifs
      rfl
    rw [h1, h2]
    exact permEquiv_void

end NaturalSeqAdd

end Papers.arxiv_2504_09471
