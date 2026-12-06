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

public import Papers.arxiv_2504_09471.PermEquiv
import Mathlib.Tactic.NormNum

/-!
# Algebraic Properties and Orbit Spaces of Sequential Operations

This module formalizes the closure, non-commutativity, and quotient orbit spaces of complete
sequential addition (`⊕|_{α}^{β}`) and complete sequential multiplication (`⊗`) modulo
permutational equivalence (`PermEquiv`).

## Main declarations

- `oiePermSetoid`, `OIEPermQuot`: the quotient of `OIE T A` by permutational equivalence.
- `completeSeqAdd_closure`, `completeSeqMul_closure`: closure trichotomy (`oieVoid` or non-void
  with nonempty `components`, `details`, `intervals`, and `atoms`).
- `completeSeqAdd_ne_of_perm_ne`, `completeSeqAdd_not_commutative`,
  `completeSeqMul_not_commutative`: non-commutativity of both sequential operations in general.
- `orbitSpaceAdd`, `orbitSpaceAdd_eq_singleton`: the orbit space under `⊕|_{α}^{β}` always
  consists of a single equivalence class.
- `orbitSpaceMul`, `orbitSpaceMul_nonempty`, `orbitSpaceMul_nontrivial_example`: the orbit space
  under `⊗` always has at least one element and may contain multiple distinct non-void classes.

## Source correspondence

- `sections/5algebraProps/5_1closedness.tex` (arXiv:2504.09471v8): `prop:closedness`.
- `sections/5algebraProps/5_2commutative.tex` (arXiv:2504.09471v8): `prop:OPs.Commutativity`.
- `sections/5algebraProps/5_3_1add.tex` (arXiv:2504.09471v8): `defi:OPS.orbitSpace.add`,
  `pty:OPS.orbitSpace.add.oneElem`.
- `sections/5algebraProps/5_3_2multi.tex` (arXiv:2504.09471v8): `defi:OPS.orbitSpace.mul`,
  `pty:OPS.orbitSpace.multi.oneElem`.
-/

public section

namespace Papers.arxiv_2504_09471

universe u v

section QuotientAndClosure

/-- Setoid induced on `OIE T A` by permutational equivalence `PermEquiv`. -/
@[expose] def oiePermSetoid (T : Type u) (A : Type v) : Setoid (OIE T A) where
  r := PermEquiv
  iseqv := permEquiv_equivalence

/-- Quotient of `OIE T A` by permutational equivalence. -/
abbrev OIEPermQuot (T : Type u) (A : Type v) : Type (max u v) :=
  Quotient (oiePermSetoid T A)

@[simp] lemma oiePermSetoid_r {T : Type u} {A : Type v} (o₁ o₂ : OIE T A) :
    (oiePermSetoid T A).r o₁ o₂ ↔ PermEquiv o₁ o₂ :=
  Iff.rfl

@[simp] lemma oiePermQuot_eq_iff {T : Type u} {A : Type v} (o₁ o₂ : OIE T A) :
    Quotient.mk (oiePermSetoid T A) o₁ = Quotient.mk (oiePermSetoid T A) o₂ ↔
      PermEquiv o₁ o₂ :=
  Quotient.eq

variable {T : Type u} [LinearOrder T]

/-- Closure of complete sequential addition (`prop:closedness`): every result is an `OIE` that
is either `OIE.oieVoid` or non-void with positive component count and nonempty `details`,
`intervals`, and `atoms` (for operands that are `OIE.oieVoid` or have nonempty `atoms`). -/
theorem completeSeqAdd_closure {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (ho : ∀ i : Fin n, oies i = OIE.oieVoid ∨ (oies i).atoms.Nonempty) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid ∨
      (0 < (completeSeqAdd oies infeas π α β).components.length ∧
        (completeSeqAdd oies infeas π α β).details.Nonempty ∧
        (completeSeqAdd oies infeas π α β).intervals.Nonempty ∧
        (completeSeqAdd oies infeas π α β).atoms.Nonempty) := by
  by_cases hv : completeSeqAdd oies infeas π α β = OIE.oieVoid
  · exact Or.inl hv
  · refine Or.inr (completeSeqAdd_nonvoid_sizes hv fun i ↦ ?_)
    rcases ho i with hvoid | hat
    · exact False.elim (hv (completeSeqAdd_eq_void_of_void_mem oies infeas π α β ⟨i, hvoid⟩))
    · exact hat

/-- Closure of complete sequential multiplication (`prop:closedness`): every result is an `OIE`
that is either `OIE.oieVoid` or non-void with positive component count and nonempty `details`,
`intervals`, and `atoms` (for operands that are `OIE.oieVoid` or have nonempty `atoms`). -/
theorem completeSeqMul_closure {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    (ho : ∀ i : Fin n, oies i = OIE.oieVoid ∨ (oies i).atoms.Nonempty) :
    completeSeqMul oies infeas π = OIE.oieVoid ∨
      (0 < (completeSeqMul oies infeas π).components.length ∧
        (completeSeqMul oies infeas π).details.Nonempty ∧
        (completeSeqMul oies infeas π).intervals.Nonempty ∧
        (completeSeqMul oies infeas π).atoms.Nonempty) := by
  by_cases hv : completeSeqMul oies infeas π = OIE.oieVoid
  · exact Or.inl hv
  · refine Or.inr (completeSeqMul_nonvoid_sizes hv fun i ↦ ?_)
    rcases ho i with hvoid | hat
    · exact False.elim (hv (completeSeqMul_eq_void_of_void_mem oies infeas π ⟨i, hvoid⟩))
    · exact hat

end QuotientAndClosure

section NonCommutativity

variable {T : Type u} [LinearOrder T]

/-- When `completeSeqAdd` returns `OIE.oieVoid` for `π₁`, it also returns `OIE.oieVoid` for `π₂`
and the two results coincide (`prop:OPs.Commutativity`, void branch). -/
theorem completeSeqAdd_eq_of_perm_void {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π₁ π₂ : IdxTuple n) (α β : T)
    (hv : completeSeqAdd oies infeas π₁ α β = OIE.oieVoid) :
    completeSeqAdd oies infeas π₁ α β = completeSeqAdd oies infeas π₂ α β := by
  have hv₂ := (completeSeqAdd_eq_void_iff_of_perm oies infeas π₁ π₂ α β).mp hv
  exact hv.trans hv₂.symm

/-- For distinct index permutations `π₁ ≠ π₂` on an injective `OIE` family yielding a non-void
result under `completeSeqAdd`, the resulting `OIE` instances are strictly distinct because their
`components` lists differ (`prop:OPs.Commutativity`). -/
theorem completeSeqAdd_ne_of_perm_ne {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    (hinj : Function.Injective oies) (infeas : Set (Fin n → T × T)) {π₁ π₂ : IdxTuple n}
    (hπ : π₁ ≠ π₂) (α β : T)
    (hne : completeSeqAdd oies infeas π₁ α β ≠ OIE.oieVoid) :
    completeSeqAdd oies infeas π₁ α β ≠ completeSeqAdd oies infeas π₂ α β := by
  have hp := completeSeqAdd_permEquivWith oies infeas π₁ π₂ α β hne
  have hcond₁ := (completeSeqAdd_eq_void_iff oies infeas π₁ α β).not.mp hne
  have hne₂ : completeSeqAdd oies infeas π₂ α β ≠ OIE.oieVoid := hp.2.1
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
  intro heq
  have hcomp := congrArg OIE.components heq
  rw [completeSeqAdd_eq_mk oies infeas π₁ α β hn h1 h2_1,
    completeSeqAdd_eq_mk oies infeas π₂ α β hn h1 h2_2] at hcomp
  simp only [OIE.components_mk, List.ofFn_inj] at hcomp
  apply hπ
  ext k
  exact congrArg Fin.val (hinj (congrFun hcomp k))

/-- Concrete counterexample showing complete sequential addition is non-commutative in general
(`prop:OPs.Commutativity`). -/
theorem completeSeqAdd_not_commutative :
    ∃ (n : ℕ) (oies : Fin n → OIE ℝ String) (infeas : Set (Fin n → ℝ × ℝ))
      (π₁ π₂ : IdxTuple n) (α β : ℝ),
      completeSeqAdd oies infeas π₁ α β ≠ completeSeqAdd oies infeas π₂ α β := by
  let o₁ : OIE ℝ String := OIE.mk [] {[(0, 1)]} {(0, 1)} {"E1"}
  let o₂ : OIE ℝ String := OIE.mk [] {[(0, 1)]} {(0, 1)} {"E2"}
  let oies : Fin 2 → OIE ℝ String := ![o₁, o₂]
  let π₁ : IdxTuple 2 := 1
  let π₂ : IdxTuple 2 := Equiv.swap 0 1
  refine ⟨2, oies, ∅, π₁, π₂, 0, 1, ?_⟩
  have hinj : Function.Injective oies := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij
    · rfl
    · exfalso
      have ha : ("E1" : String) ∈ (oies 1).atoms := hij ▸ (by simp [oies, o₁])
      simp [oies, o₂] at ha
    · exfalso
      have ha : ("E2" : String) ∈ (oies 0).atoms := hij ▸ (by simp [oies, o₂])
      simp [oies, o₁] at ha
    · rfl
  have hπ : π₁ ≠ π₂ := by
    intro h
    have : π₁ 0 = π₂ 0 := congrFun (congrArg DFunLike.coe h) 0
    simp [π₁, π₂] at this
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
  let l₀ : List (ℝ × ℝ) := [(0, 1), (0, 1)]
  have hl₀_fs : l₀ ∈ feasibleTuples oies ∅ π₁ := by
    refine ⟨?_, ?_⟩
    · rw [natIsoCP_mem_iff]
      refine ⟨by decide, rfl, fun k ↦ ?_⟩
      fin_cases k <;> simp [oies, o₁, o₂, π₁, l₀]
    · rintro ⟨_, _, hinf⟩
      exact hinf
  have hl₀_dom : l₀ ∈ domainFilteredSubset 2 (0 : ℝ) 1 (feasibleTuples oies ∅ π₁) := by
    rw [domainFilteredSubset_mem_iff]
    refine ⟨by decide, hl₀_fs, rfl, fun p hp ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> constructor <;> norm_num
    · refine ⟨l₀, ⟨hl₀_fs, rfl, fun p hp ↦ ?_⟩, rfl, ?_⟩
      · simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> constructor <;> norm_num
      · fin_cases k <;> rfl
    · refine ⟨l₀, ⟨hl₀_fs, rfl, fun p hp ↦ ?_⟩, rfl, ?_⟩
      · simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> constructor <;> norm_num
      · fin_cases k <;> rfl
  have hne : completeSeqAdd oies ∅ π₁ 0 1 ≠ OIE.oieVoid := by
    rw [ne_eq, completeSeqAdd_eq_void_iff]
    push Not
    exact ⟨by decide, hc, hv, ⟨l₀, hl₀_fs⟩, ⟨l₀, hl₀_dom⟩⟩
  exact completeSeqAdd_ne_of_perm_ne hinj ∅ hπ 0 1 hne

/-- Counterexample showing complete sequential multiplication is non-commutative in general
(`prop:OPs.Commutativity`). -/
theorem completeSeqMul_not_commutative :
    ∃ (n : ℕ) (oies : Fin n → OIE ℝ String) (infeas : Set (Fin n → ℝ × ℝ))
      (π₁ π₂ : IdxTuple n),
      completeSeqMul oies infeas π₁ ≠ completeSeqMul oies infeas π₂ := by
  obtain ⟨n, oies, infeas, π₁, π₂, hnp⟩ := completeSeqMul_not_always_permEquiv
  refine ⟨n, oies, infeas, π₁, π₂, fun heq ↦ hnp ?_⟩
  rw [heq]
  exact permEquiv_refl _

end NonCommutativity

section OrbitSpaces

variable {T : Type u} [LinearOrder T]

/-- Orbit space of complete sequential addition for a finite `OIE` family
(`defi:OPS.orbitSpace.add`). -/
@[expose] def orbitSpaceAdd {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (α β : T) : Set (OIEPermQuot T A) :=
  { q | ∃ π : IdxTuple n, Quotient.mk (oiePermSetoid T A) (completeSeqAdd oies infeas π α β) = q }

/-- Orbit space of complete sequential multiplication for a finite `OIE` family
(`defi:OPS.orbitSpace.mul`). -/
@[expose] def orbitSpaceMul {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) : Set (OIEPermQuot T A) :=
  { q | ∃ π : IdxTuple n, Quotient.mk (oiePermSetoid T A) (completeSeqMul oies infeas π) = q }

lemma orbitSpaceAdd_nonempty {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (α β : T) :
    (orbitSpaceAdd oies infeas α β).Nonempty :=
  ⟨Quotient.mk (oiePermSetoid T A) (completeSeqAdd oies infeas 1 α β), 1, rfl⟩

/-- Any two elements of `orbitSpaceAdd` are equal. -/
theorem orbitSpaceAdd_subsingleton {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (α β : T) :
    (orbitSpaceAdd oies infeas α β).Subsingleton := by
  rintro q₁ ⟨π₁, rfl⟩ q₂ ⟨π₂, rfl⟩
  exact Quotient.sound (completeSeqAdd_permEquiv oies infeas π₁ π₂ α β)

/-- The orbit space of complete sequential addition always consists of a single equivalence class
(`pty:OPS.orbitSpace.add.oneElem`). -/
theorem orbitSpaceAdd_eq_singleton {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (α β : T) :
    ∃ q₀ : OIEPermQuot T A, orbitSpaceAdd oies infeas α β = {q₀} := by
  refine ⟨Quotient.mk (oiePermSetoid T A) (completeSeqAdd oies infeas 1 α β), ?_⟩
  ext q
  constructor
  · rintro ⟨π, rfl⟩
    exact Quotient.sound (completeSeqAdd_permEquiv oies infeas π 1 α β)
  · rintro rfl
    exact ⟨1, rfl⟩

/-- The orbit space of complete sequential multiplication always has at least one element
(`pty:OPS.orbitSpace.multi.oneElem`). -/
theorem orbitSpaceMul_nonempty {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) :
    (orbitSpaceMul oies infeas).Nonempty :=
  ⟨Quotient.mk (oiePermSetoid T A) (completeSeqMul oies infeas 1), 1, rfl⟩

/-- When every index order produces `OIE.oieVoid`, `orbitSpaceMul` is the singleton
`{⟦oieVoid⟧}`. -/
theorem orbitSpaceMul_eq_singleton_void {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T))
    (hvoid : ∀ π : IdxTuple n, completeSeqMul oies infeas π = OIE.oieVoid) :
    orbitSpaceMul oies infeas = {Quotient.mk (oiePermSetoid T A) OIE.oieVoid} := by
  ext q
  constructor
  · rintro ⟨π, rfl⟩
    simp [hvoid π]
  · rintro rfl
    exact ⟨1, by simp [hvoid 1]⟩

/-- Witness showing `orbitSpaceMul` can contain at least two distinct non-void equivalence
classes (`pty:OPS.orbitSpace.multi.oneElem`, strict multiplicity case). -/
theorem orbitSpaceMul_nontrivial_example :
    ∃ (n : ℕ) (oies : Fin n → OIE ℝ String) (infeas : Set (Fin n → ℝ × ℝ))
      (q₁ q₂ : OIEPermQuot ℝ String),
      q₁ ∈ orbitSpaceMul oies infeas ∧ q₂ ∈ orbitSpaceMul oies infeas ∧ q₁ ≠ q₂ ∧
        q₁ ≠ Quotient.mk (oiePermSetoid ℝ String) OIE.oieVoid ∧
        q₂ ≠ Quotient.mk (oiePermSetoid ℝ String) OIE.oieVoid := by
  let o₁ : OIE ℝ String := OIE.mk [] {[(0, 1)], [(4, 5)]} {(0, 1), (4, 5)} {"E1"}
  let o₂ : OIE ℝ String := OIE.mk [] {[(2, 3)]} {(2, 3)} {"E2"}
  let oies : Fin 2 → OIE ℝ String := ![o₁, o₂]
  let π₁ : IdxTuple 2 := 1
  let π₂ : IdxTuple 2 := Equiv.swap 0 1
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
        rw [← hk]; simp [oies, o₁]
      simp at this
    · have : ("E2" : String) ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
        rw [← hk]; simp [oies, o₂]
      simp at this
  let l₁ : List (ℝ × ℝ) := [(0, 1), (2, 3)]
  have hl₁_fs : l₁ ∈ feasibleTuples oies ∅ π₁ := by
    refine ⟨?_, by rintro ⟨_, _, hinf⟩; exact hinf⟩
    rw [natIsoCP_mem_iff]
    refine ⟨by decide, rfl, fun k ↦ ?_⟩
    fin_cases k <;> simp [oies, o₁, o₂, π₁, l₁]
  have hl₁_asc : l₁ ∈ ascOrderFilteredSubset (feasibleTuples oies ∅ π₁) := by
    refine ⟨hl₁_fs, List.cons_ne_nil _ _, ?_⟩
    simp only [l₁, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have h₁ : ¬ (feasibleTuples oies ∅ π₁ = ∅ ∨
      ascOrderFilteredSubset (feasibleTuples oies ∅ π₁) = ∅) := by
    push Not
    exact ⟨⟨l₁, hl₁_fs⟩, ⟨l₁, hl₁_asc⟩⟩
  let l₂ : List (ℝ × ℝ) := [(2, 3), (4, 5)]
  have hl₂_fs : l₂ ∈ feasibleTuples oies ∅ π₂ := by
    refine ⟨?_, by rintro ⟨_, _, hinf⟩; exact hinf⟩
    rw [natIsoCP_mem_iff]
    refine ⟨by decide, rfl, fun k ↦ ?_⟩
    fin_cases k <;> simp [oies, o₁, o₂, π₂, l₂]
  have hl₂_asc : l₂ ∈ ascOrderFilteredSubset (feasibleTuples oies ∅ π₂) := by
    refine ⟨hl₂_fs, List.cons_ne_nil _ _, ?_⟩
    simp only [l₂, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have h₂ : ¬ (feasibleTuples oies ∅ π₂ = ∅ ∨
      ascOrderFilteredSubset (feasibleTuples oies ∅ π₂) = ∅) := by
    push Not
    exact ⟨⟨l₂, hl₂_fs⟩, ⟨l₂, hl₂_asc⟩⟩
  have hne₁ : completeSeqMul oies ∅ π₁ ≠ OIE.oieVoid := by
    rw [completeSeqMul_eq_mk oies ∅ π₁ (by decide) (not_or.mpr ⟨hc, hv⟩) h₁]
    intro heq
    have hlen := congrArg (fun o : OIE ℝ String ↦ o.components.length) heq
    simp at hlen
  have hne₂ : completeSeqMul oies ∅ π₂ ≠ OIE.oieVoid := by
    rw [completeSeqMul_eq_mk oies ∅ π₂ (by decide) (not_or.mpr ⟨hc, hv⟩) h₂]
    intro heq
    have hlen := congrArg (fun o : OIE ℝ String ↦ o.components.length) heq
    simp at hlen
  let q₁ := Quotient.mk (oiePermSetoid ℝ String) (completeSeqMul oies ∅ π₁)
  let q₂ := Quotient.mk (oiePermSetoid ℝ String) (completeSeqMul oies ∅ π₂)
  refine ⟨2, oies, ∅, q₁, q₂, ⟨π₁, rfl⟩, ⟨π₂, rfl⟩, ?_, ?_, ?_⟩
  · intro hq
    rw [oiePermQuot_eq_iff] at hq
    have hint := (permEquiv_invariants hq).2.2.1
    have hl₁_ne : l₁ ≠ [] := List.cons_ne_nil _ _
    have hbd₁ : bound2tuple l₁ hl₁_ne = (0, 3) := by
      have hmin : listMinFirst l₁ hl₁_ne = 0 := by
        apply le_antisymm
        · exact listMinFirst_le_of_mem l₁ hl₁_ne (p := (0, 1)) (by simp [l₁])
        · obtain ⟨p, hp, hpeq⟩ := exists_mem_fst_eq_listMinFirst l₁ hl₁_ne
          rw [← hpeq]
          simp only [l₁, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> norm_num
      have hmax : listMaxSecond l₁ hl₁_ne = 3 := by
        apply le_antisymm
        · obtain ⟨p, hp, hpeq⟩ := exists_mem_snd_eq_listMaxSecond l₁ hl₁_ne
          rw [← hpeq]
          simp only [l₁, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> norm_num
        · exact le_listMaxSecond_of_mem l₁ hl₁_ne (p := (2, 3)) (by simp [l₁])
      rw [bound2tuple_def, hmin, hmax]
    have h03_1 : ((0 : ℝ), (3 : ℝ)) ∈ (completeSeqMul oies ∅ π₁).intervals := by
      rw [completeSeqMul_eq_mk oies ∅ π₁ (by decide) (not_or.mpr ⟨hc, hv⟩) h₁]
      exact ⟨l₁, hl₁_asc, hl₁_ne, hbd₁⟩
    have h03_2 : ((0 : ℝ), (3 : ℝ)) ∈ (completeSeqMul oies ∅ π₂).intervals := hint ▸ h03_1
    rw [completeSeqMul_eq_mk oies ∅ π₂ (by decide) (not_or.mpr ⟨hc, hv⟩) h₂] at h03_2
    obtain ⟨l, hl_asc, hl_ne, hbd⟩ := h03_2
    have hcp := feasibleTuples_subset oies ∅ π₂ (ascOrderFilteredSubset_subset _ hl_asc)
    rw [natIsoCP_mem_iff] at hcp
    obtain ⟨_, hlen, hmem⟩ := hcp
    have h0 : l[0] = (2, 3) := by simpa [oies, o₂, π₂] using hmem 0
    have hrel : (l.get ⟨0, hlen ▸ by decide⟩).2 ≤ (l.get ⟨1, hlen ▸ by decide⟩).1 :=
      hl_asc.2.2.rel_get_of_lt (a := ⟨0, hlen ▸ by decide⟩) (b := ⟨1, hlen ▸ by decide⟩)
        (Fin.mk_lt_mk.mpr (by decide))
    simp only [List.get_eq_getElem] at hrel
    rw [h0] at hrel
    obtain ⟨p, hp_mem, hp_eq⟩ := exists_mem_fst_eq_listMinFirst l hl_ne
    have hfst : p.1 = 0 := hp_eq.trans (congrArg Prod.fst hbd)
    rw [List.mem_iff_getElem] at hp_mem
    obtain ⟨k, hk, rfl⟩ := hp_mem
    have hk2 : k < 2 := hlen ▸ hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [h0] at hfst
      norm_num at hfst
    · norm_num at hrel hfst
      linarith
  · intro hq
    rw [oiePermQuot_eq_iff, permEquiv_void_right_iff] at hq
    exact hne₁ hq
  · intro hq
    rw [oiePermQuot_eq_iff, permEquiv_void_right_iff] at hq
    exact hne₂ hq

end OrbitSpaces

end Papers.arxiv_2504_09471
