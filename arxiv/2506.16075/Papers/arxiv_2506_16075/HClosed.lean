module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, M. C. Sharma, Amit
   Ujlayan, "H*-Normal Spaces and Some Related Functions", arXiv:2506.16075,
   https://arxiv.org/abs/2506.16075. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen
public import Papers.arxiv_2506_16075.SemiAndAlphaOpen

/-!
# $h$-Closed, $gh$-Closed, Regular-$h$-Open, $rgh$-Closed, and $hCg$-Closed Sets

This module formalizes Definition 1.1(7)–(11) and the corresponding Remark 1.4 hierarchy
implications of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan, *H\*-Normal Spaces and Some
Related Functions* (`arXiv:2506.16075v2`):

1. **$h$-closed and $h$-open sets, $h$-closure, and $h$-interior**: `IsHClosed`, `IsHOpen`,
   `hClosure`, `hInterior`, complement duality, comparison with semi-closure and closure, and
   singleton structural theorems (`isHClosed_compl_singleton_of_not_isWClosed`,
   `IsHClosed.closure_singleton_subset_of_wClosed`).
2. **$gh$-closed, regular-$h$-open, $rgh$-closed, and $hCg$-closed sets**: `IsGHClosed`,
   `IsGHOpen`, `IsRegularHOpen`, `IsRegularHClosed`, `isRegularHOpen_iff_isRegularOpen`,
   `IsRGHClosed`, `IsRGHOpen`, `isRGHClosed_of_subset`, `IsHCgClosed`, and `IsHCgOpen`.

## Main declarations

- `Papers.arxiv_2506_16075.IsHClosed`, `Papers.arxiv_2506_16075.IsHOpen`,
  `Papers.arxiv_2506_16075.hClosure`, `Papers.arxiv_2506_16075.hInterior`
- `Papers.arxiv_2506_16075.IsGHClosed`, `Papers.arxiv_2506_16075.IsGHOpen`,
  `Papers.arxiv_2506_16075.IsRegularHOpen`, `Papers.arxiv_2506_16075.IsRegularHClosed`,
  `Papers.arxiv_2506_16075.isRegularHOpen_iff_isRegularOpen`,
  `Papers.arxiv_2506_16075.IsRGHClosed`, `Papers.arxiv_2506_16075.IsRGHOpen`,
  `Papers.arxiv_2506_16075.isRGHClosed_of_subset`,
  `Papers.arxiv_2506_16075.isRGHClosed_iff_true`,
  `Papers.arxiv_2506_16075.isRGHOpen_of_subset`,
  `Papers.arxiv_2506_16075.IsHCgClosed`, `Papers.arxiv_2506_16075.IsHCgOpen`

## Source correspondence

- `arXiv:2506.16075v2`, Section 1, Definition 1.1(7)–(11) (`main.tex` lines 124–150):
  `IsHClosed`, `IsHOpen`, `hClosure`, `hInterior`, `IsGHClosed`, `IsGHOpen`,
  `IsRegularHOpen`, `IsRegularHClosed`, `IsRGHClosed`, `IsRGHOpen`, `IsHCgClosed`, `IsHCgOpen`.
- `arXiv:2506.16075v2`, Section 1, Remark 1.4 (`main.tex` lines 192–209):
  `IsClosed.isHClosed`, `IsAlphaClosed.isHClosed`, `IsHClosed.isGHClosed`,
  `IsGHClosed.isRGHClosed`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section Helpers

/-- De Morgan complement duality between interior-type unions and closure-type intersections. -/
lemma compl_sUnion_dual {X : Type*} {P : Set X → Prop} {A : Set X} :
    (⋃₀ {U : Set X | P Uᶜ ∧ U ⊆ A})ᶜ = ⋂₀ {F : Set X | P F ∧ Aᶜ ⊆ F} := by
  rw [compl_sUnion]
  congr 1
  ext F
  refine ⟨fun ⟨U, ⟨hU, hUA⟩, hEq⟩ ↦ hEq ▸ ⟨hU, compl_subset_compl.mpr hUA⟩, fun ⟨hF, hAF⟩ ↦ ?_⟩
  exact ⟨Fᶜ, ⟨(compl_compl F).symm ▸ hF, compl_subset_comm.mp hAF⟩, compl_compl F⟩

/-- A subset meeting every nonempty open set is dense. -/
lemma closure_eq_univ_of_forall_isOpen {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : ∀ O : Set X, IsOpen O → O.Nonempty → (O ∩ S).Nonempty) : closure S = Set.univ :=
  eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun O hO hxO ↦ h O hO ⟨x, hxO⟩

end Helpers

section HClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$h$-closed** if
$s\text{-}\mathrm{cl}(s) \subseteq U$ whenever $s \subseteq U$ and $U$ is $w$-open. -/
def IsHClosed (s : Set X) : Prop := ∀ U : Set X, s ⊆ U → IsWOpen U → semiClosure s ⊆ U
lemma isHClosed_def (s : Set X) :
    IsHClosed s = (∀ U : Set X, s ⊆ U → IsWOpen U → semiClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isHClosed_iff {s : Set X} :
    IsHClosed s ↔ ∀ U : Set X, s ⊆ U → IsWOpen U → semiClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$h$-open** if its complement $s^c$ is $h$-closed. -/
def IsHOpen (s : Set X) : Prop := IsHClosed sᶜ
lemma isHOpen_def (s : Set X) : IsHOpen s = IsHClosed sᶜ := by rfl
@[simp, grind =] lemma isHOpen_iff {s : Set X} : IsHOpen s ↔ IsHClosed sᶜ := by rfl
lemma isHOpen_compl_iff {s : Set X} : IsHOpen sᶜ ↔ IsHClosed s := by rw [isHOpen_iff, compl_compl]
lemma isHClosed_compl_iff {s : Set X} : IsHClosed sᶜ ↔ IsHOpen s := by rfl

/-- Every semi-closed subset of a topological space is $h$-closed. -/
theorem IsSemiClosed.isHClosed {s : Set X} (hs : IsSemiClosed s) : IsHClosed s :=
  isHClosed_iff.mpr fun _ hsU _ ↦ (semiClosure_eq_of_isSemiClosed hs).subset.trans hsU

/-- Every semi-open subset of a topological space is $h$-open. -/
theorem IsSemiOpen.isHOpen {s : Set X} (hs : IsSemiOpen s) : IsHOpen s :=
  isHOpen_iff.mpr (IsSemiClosed.isHClosed (isSemiClosed_compl_iff.mpr hs))

/-- Every $\alpha$-closed subset of a topological space is $h$-closed. -/
theorem IsAlphaClosed.isHClosed {s : Set X} (hs : IsAlphaClosed s) : IsHClosed s :=
  IsSemiClosed.isHClosed hs.isSemiClosed

/-- Every $\alpha$-open subset of a topological space is $h$-open. -/
theorem IsAlphaOpen.isHOpen {s : Set X} (hs : IsAlphaOpen s) : IsHOpen s :=
  IsSemiOpen.isHOpen hs.isSemiOpen

/-- Every closed subset of a topological space is $h$-closed. -/
theorem IsClosed.isHClosed {s : Set X} (hs : IsClosed s) : IsHClosed s :=
  IsSemiClosed.isHClosed (IsClosed.isSemiClosed hs)

/-- Every open subset of a topological space is $h$-open. -/
theorem IsOpen.isHOpen {s : Set X} (hs : IsOpen s) : IsHOpen s :=
  IsSemiOpen.isHOpen (IsOpen.isSemiOpen hs)

/-- The empty subset of a topological space is $h$-closed. -/
theorem isHClosed_empty : IsHClosed (∅ : Set X) := IsClosed.isHClosed isClosed_empty
/-- The whole space `Set.univ` is $h$-closed. -/
theorem isHClosed_univ : IsHClosed (Set.univ : Set X) := IsClosed.isHClosed isClosed_univ
/-- The empty subset of a topological space is $h$-open. -/
theorem isHOpen_empty : IsHOpen (∅ : Set X) := IsOpen.isHOpen isOpen_empty
/-- The whole space `Set.univ` is $h$-open. -/
theorem isHOpen_univ : IsHOpen (Set.univ : Set X) := IsOpen.isHOpen isOpen_univ
/-- In a discrete topological space, every subset is $h$-closed. -/
theorem isHClosed_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsHClosed s :=
  IsClosed.isHClosed (isClosed_discrete s)
/-- In a discrete topological space, every subset is $h$-open. -/
theorem isHOpen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsHOpen s :=
  IsOpen.isHOpen (isOpen_discrete s)

/-- If a singleton `{x}` is not $w$-closed, then its complement `{x}ᶜ` is $h$-closed. -/
theorem isHClosed_compl_singleton_of_not_isWClosed {x : X}
    (hnw : ¬ IsWClosed ({x} : Set X)) : IsHClosed ({x} : Set X)ᶜ :=
  isHClosed_iff.mpr fun _ hsub hU ↦
    (eq_univ_of_compl_singleton_subset_of_not_isWClosed hnw hsub hU).symm ▸ subset_univ _

/-- If `{x}` is $w$-closed and not closed, and $F$ is an $h$-closed set containing $x$, then
$\overline{\{x\}} \subseteq F$. -/
theorem IsHClosed.closure_singleton_subset_of_wClosed {F : Set X} {x : X}
    (hF : IsHClosed F) (hx : IsWClosed ({x} : Set X)) (hnc : ¬ IsClosed ({x} : Set X))
    (hxF : x ∈ F) : closure ({x} : Set X) ⊆ F := by
  intro y hy
  by_contra hyF
  have hy_wcl : IsWClosed ({y} : Set X) := hx.isWClosed_singleton_of_mem_closure hnc hy
  have hsemi_sub : semiClosure F ⊆ ({y} : Set X)ᶜ :=
    isHClosed_iff.mp hF ({y} : Set X)ᶜ (fun z hzF hzy ↦ hyF (hzy ▸ hzF))
      (isWOpen_compl_iff.mpr hy_wcl)
  have hcl_open : IsOpen (closure ({x} : Set X)) := (hx.isClopen_closure_singleton hnc).isOpen
  have hcl_semi : closure ({x} : Set X) ⊆ semiClosure ({x} : Set X) := by
    rw [semiClosure_eq_union_interior_closure, hcl_open.interior_eq]
    exact subset_union_right
  exact hsemi_sub (semiClosure_mono (singleton_subset_iff.mpr hxF) (hcl_semi hy)) rfl

/-- The **$h$-closure** $h\text{-}\mathrm{cl}(A)$ of $A \subseteq X$ is the intersection of all
$h$-closed subsets of $X$ containing $A$. -/
def hClosure (A : Set X) : Set X := ⋂₀ {F : Set X | IsHClosed F ∧ A ⊆ F}
lemma hClosure_def (A : Set X) : hClosure A = ⋂₀ {F : Set X | IsHClosed F ∧ A ⊆ F} := by rfl
/-- Every subset $A \subseteq X$ is contained in its $h$-closure. -/
theorem subset_hClosure {A : Set X} : A ⊆ hClosure A := subset_sInter fun _ ↦ And.right
/-- The $h$-closure of $A$ is contained in its semi-closure $s\text{-}\mathrm{cl}(A)$. -/
theorem hClosure_subset_semiClosure {A : Set X} : hClosure A ⊆ semiClosure A :=
  sInter_subset_of_mem ⟨IsSemiClosed.isHClosed isSemiClosed_semiClosure, subset_semiClosure⟩
/-- The $h$-closure of $A$ is contained in its topological closure $\overline{A}$. -/
theorem hClosure_subset_closure {A : Set X} : hClosure A ⊆ closure A :=
  hClosure_subset_semiClosure.trans semiClosure_subset_closure
/-- Monotonicity of $h\text{-}\mathrm{cl}$ with respect to set inclusion. -/
@[mono, gcongr] theorem hClosure_mono {A B : Set X} (h : A ⊆ B) : hClosure A ⊆ hClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩
/-- If $A \subseteq X$ is $h$-closed, then $h\text{-}\mathrm{cl}(A) = A$. -/
theorem IsHClosed.hClosure_eq {A : Set X} (hA : IsHClosed A) : hClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_hClosure
/-- Every $h$-closed superset of $A$ contains $h\text{-}\mathrm{cl}(A)$. -/
theorem hClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsHClosed F) : hClosure A ⊆ F :=
  sInter_subset_of_mem ⟨hF, hAF⟩
@[simp, grind =] lemma hClosure_empty : hClosure (∅ : Set X) = ∅ := isHClosed_empty.hClosure_eq
@[simp, grind =] lemma hClosure_univ : hClosure (Set.univ : Set X) = Set.univ :=
  isHClosed_univ.hClosure_eq

/-- The **$h$-interior** $h\text{-}\mathrm{int}(A)$ of $A \subseteq X$ is the union of all $h$-open
subsets of $X$ contained in $A$. -/
def hInterior (A : Set X) : Set X := ⋃₀ {U : Set X | IsHOpen U ∧ U ⊆ A}
lemma hInterior_def (A : Set X) : hInterior A = ⋃₀ {U : Set X | IsHOpen U ∧ U ⊆ A} := by rfl
/-- The $h$-interior $h\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem hInterior_subset {A : Set X} : hInterior A ⊆ A := sUnion_subset fun _ ↦ And.right
/-- The semi-interior $s\text{-}\mathrm{int}(A)$ is contained in $h\text{-}\mathrm{int}(A)$. -/
theorem semiInterior_subset_hInterior {A : Set X} : semiInterior A ⊆ hInterior A :=
  subset_sUnion_of_mem ⟨IsSemiOpen.isHOpen isSemiOpen_semiInterior, semiInterior_subset⟩
/-- The topological interior $\mathrm{int}(A)$ is contained in $h\text{-}\mathrm{int}(A)$. -/
theorem interior_subset_hInterior {A : Set X} : interior A ⊆ hInterior A :=
  interior_subset_semiInterior.trans semiInterior_subset_hInterior
/-- Monotonicity of $h\text{-}\mathrm{int}$ with respect to set inclusion. -/
@[mono, gcongr] theorem hInterior_mono {A B : Set X} (h : A ⊆ B) : hInterior A ⊆ hInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩
/-- If $A \subseteq X$ is $h$-open, then $h\text{-}\mathrm{int}(A) = A$. -/
theorem IsHOpen.hInterior_eq {A : Set X} (hA : IsHOpen A) : hInterior A = A :=
  Subset.antisymm hInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)
/-- Every $h$-open subset of $A$ is contained in $h\text{-}\mathrm{int}(A)$. -/
theorem hInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsHOpen U) : U ⊆ hInterior A :=
  subset_sUnion_of_mem ⟨hU, hUA⟩
@[simp, grind =] lemma hInterior_empty : hInterior (∅ : Set X) = ∅ := isHOpen_empty.hInterior_eq
@[simp, grind =] lemma hInterior_univ : hInterior (Set.univ : Set X) = Set.univ :=
  isHOpen_univ.hInterior_eq
/-- Complement duality: $(h\text{-}\mathrm{int}(A))^c = h\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_hInterior {A : Set X} : (hInterior A)ᶜ = hClosure Aᶜ := compl_sUnion_dual
/-- Complement duality: $(h\text{-}\mathrm{cl}(A))^c = h\text{-}\mathrm{int}(A^c)$. -/
theorem compl_hClosure {A : Set X} : (hClosure A)ᶜ = hInterior Aᶜ := by
  simpa only [compl_compl] using (congrArg compl (compl_hInterior (A := Aᶜ))).symm
/-- Complement duality: $h\text{-}\mathrm{int}(A^c) = (h\text{-}\mathrm{cl}(A))^c$. -/
theorem hInterior_compl {A : Set X} : hInterior Aᶜ = (hClosure A)ᶜ := compl_hClosure.symm
/-- Complement duality: $h\text{-}\mathrm{cl}(A^c) = (h\text{-}\mathrm{int}(A))^c$. -/
theorem hClosure_compl {A : Set X} : hClosure Aᶜ = (hInterior A)ᶜ := compl_hInterior.symm

end HClosed

section GHClosedAndHCgClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ is **$gh$-closed** if $h\text{-}\mathrm{cl}(s) \subseteq U$ whenever
$s \subseteq U$ and $U$ is $h$-open. -/
def IsGHClosed (s : Set X) : Prop := ∀ U : Set X, s ⊆ U → IsHOpen U → hClosure s ⊆ U
lemma isGHClosed_def (s : Set X) :
    IsGHClosed s = (∀ U : Set X, s ⊆ U → IsHOpen U → hClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isGHClosed_iff {s : Set X} :
    IsGHClosed s ↔ ∀ U : Set X, s ⊆ U → IsHOpen U → hClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$gh$-open** if its complement $s^c$ is $gh$-closed. -/
def IsGHOpen (s : Set X) : Prop := IsGHClosed sᶜ
lemma isGHOpen_def (s : Set X) : IsGHOpen s = IsGHClosed sᶜ := by rfl
@[simp, grind =] lemma isGHOpen_iff {s : Set X} : IsGHOpen s ↔ IsGHClosed sᶜ := by rfl
lemma isGHOpen_compl_iff {s : Set X} : IsGHOpen sᶜ ↔ IsGHClosed s := by
  rw [isGHOpen_iff, compl_compl]
lemma isGHClosed_compl_iff {s : Set X} : IsGHClosed sᶜ ↔ IsGHOpen s := by rfl

/-- A subset $s \subseteq X$ is **regular-$h$-open** if
$U \subseteq s \subseteq h\text{-}\mathrm{cl}(U)$ for some regular open set $U$. -/
def IsRegularHOpen (s : Set X) : Prop := ∃ U : Set X, IsRegularOpen U ∧ U ⊆ s ∧ s ⊆ hClosure U
lemma isRegularHOpen_def (s : Set X) :
    IsRegularHOpen s = (∃ U : Set X, IsRegularOpen U ∧ U ⊆ s ∧ s ⊆ hClosure U) := by rfl
@[simp, grind =] lemma isRegularHOpen_iff {s : Set X} :
    IsRegularHOpen s ↔ ∃ U : Set X, IsRegularOpen U ∧ U ⊆ s ∧ s ⊆ hClosure U := by rfl

/-- A subset $s \subseteq X$ is **regular-$h$-closed** if its complement $s^c$ is
regular-$h$-open. -/
def IsRegularHClosed (s : Set X) : Prop := IsRegularHOpen sᶜ
lemma isRegularHClosed_def (s : Set X) : IsRegularHClosed s = IsRegularHOpen sᶜ := by rfl
@[simp, grind =] lemma isRegularHClosed_iff {s : Set X} :
    IsRegularHClosed s ↔ IsRegularHOpen sᶜ := by rfl
lemma isRegularHOpen_compl_iff {s : Set X} : IsRegularHOpen sᶜ ↔ IsRegularHClosed s := by rfl
lemma isRegularHClosed_compl_iff {s : Set X} : IsRegularHClosed sᶜ ↔ IsRegularHOpen s := by
  rw [isRegularHClosed_iff, compl_compl]

/-- Because every regular open set is semi-closed and hence $h$-closed, a subset $s \subseteq X$ is
regular-$h$-open if and only if it is regular open. -/
theorem isRegularHOpen_iff_isRegularOpen {s : Set X} : IsRegularHOpen s ↔ IsRegularOpen s := by
  rw [isRegularHOpen_iff]
  refine ⟨fun ⟨U, hU, hUs, hsU⟩ ↦ ?_, fun hs ↦ ⟨s, hs, Subset.rfl, subset_hClosure⟩⟩
  rw [(IsSemiClosed.isHClosed (isSemiClosed_of_isRegularOpen hU)).hClosure_eq] at hsU
  exact Subset.antisymm hsU hUs ▸ hU

/-- A subset $s \subseteq X$ is regular-$h$-closed if and only if it is regular closed. -/
theorem isRegularHClosed_iff_isRegularClosed {s : Set X} :
    IsRegularHClosed s ↔ IsRegularClosed s := by
  rw [isRegularHClosed_iff, isRegularHOpen_iff_isRegularOpen,
    isRegularOpen_compl_iff_isRegularClosed]

/-- A subset $s \subseteq X$ is **$rgh$-closed** if $h\text{-}\mathrm{cl}(s) \subseteq U$ whenever
$s \subseteq U$ and $U$ is regular-$h$-open. -/
def IsRGHClosed (s : Set X) : Prop := ∀ U : Set X, s ⊆ U → IsRegularHOpen U → hClosure s ⊆ U
lemma isRGHClosed_def (s : Set X) :
    IsRGHClosed s = (∀ U : Set X, s ⊆ U → IsRegularHOpen U → hClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isRGHClosed_iff {s : Set X} :
    IsRGHClosed s ↔ ∀ U : Set X, s ⊆ U → IsRegularHOpen U → hClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$rgh$-open** if its complement $s^c$ is $rgh$-closed. -/
def IsRGHOpen (s : Set X) : Prop := IsRGHClosed sᶜ
lemma isRGHOpen_def (s : Set X) : IsRGHOpen s = IsRGHClosed sᶜ := by rfl
@[simp, grind =] lemma isRGHOpen_iff {s : Set X} : IsRGHOpen s ↔ IsRGHClosed sᶜ := by rfl
lemma isRGHOpen_compl_iff {s : Set X} : IsRGHOpen sᶜ ↔ IsRGHClosed s := by
  rw [isRGHOpen_iff, compl_compl]
lemma isRGHClosed_compl_iff {s : Set X} : IsRGHClosed sᶜ ↔ IsRGHOpen s := by rfl

/-- Every subset of an arbitrary topological space is $rgh$-closed, because every regular-$h$-open
superset is regular open, hence semi-closed and $h$-closed. -/
theorem isRGHClosed_of_subset (s : Set X) : IsRGHClosed s :=
  isRGHClosed_iff.mpr fun _ hsU hU ↦
    hClosure_minimal hsU
      (IsSemiClosed.isHClosed (isSemiClosed_of_isRegularOpen
        (isRegularHOpen_iff_isRegularOpen.mp hU)))

/-- In an arbitrary topological space, `IsRGHClosed s` holds universally for every subset $s$. -/
theorem isRGHClosed_iff_true {s : Set X} : IsRGHClosed s ↔ True :=
  iff_true_intro (isRGHClosed_of_subset s)

/-- Every subset of an arbitrary topological space is $rgh$-open. -/
theorem isRGHOpen_of_subset (s : Set X) : IsRGHOpen s :=
  isRGHOpen_iff.mpr (isRGHClosed_of_subset sᶜ)

/-- A subset $s \subseteq X$ is **$hCg$-closed** if $h\text{-}\mathrm{cl}(s) \subseteq U$ whenever
$s \subseteq U$ and $U$ is a $C$-set. -/
def IsHCgClosed (s : Set X) : Prop := ∀ U : Set X, s ⊆ U → IsCSet U → hClosure s ⊆ U
lemma isHCgClosed_def (s : Set X) :
    IsHCgClosed s = (∀ U : Set X, s ⊆ U → IsCSet U → hClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isHCgClosed_iff {s : Set X} :
    IsHCgClosed s ↔ ∀ U : Set X, s ⊆ U → IsCSet U → hClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$hCg$-open** if its complement $s^c$ is $hCg$-closed. -/
def IsHCgOpen (s : Set X) : Prop := IsHCgClosed sᶜ
lemma isHCgOpen_def (s : Set X) : IsHCgOpen s = IsHCgClosed sᶜ := by rfl
@[simp, grind =] lemma isHCgOpen_iff {s : Set X} : IsHCgOpen s ↔ IsHCgClosed sᶜ := by rfl
lemma isHCgOpen_compl_iff {s : Set X} : IsHCgOpen sᶜ ↔ IsHCgClosed s := by
  rw [isHCgOpen_iff, compl_compl]
lemma isHCgClosed_compl_iff {s : Set X} : IsHCgClosed sᶜ ↔ IsHCgOpen s := by rfl

/-- Every $h$-closed subset of a topological space is $hCg$-closed. -/
theorem IsHClosed.isHCgClosed {s : Set X} (hs : IsHClosed s) : IsHCgClosed s :=
  isHCgClosed_iff.mpr fun _ hsU _ ↦ hs.hClosure_eq.subset.trans hsU

/-- Every $h$-open subset of a topological space is $hCg$-open. -/
theorem IsHOpen.isHCgOpen {s : Set X} (hs : IsHOpen s) : IsHCgOpen s :=
  isHCgOpen_iff.mpr (isHOpen_iff.mp hs).isHCgClosed

/-- Every closed subset of a topological space is $hCg$-closed. -/
theorem IsClosed.isHCgClosed {s : Set X} (hs : IsClosed s) : IsHCgClosed s :=
  (IsClosed.isHClosed hs).isHCgClosed

/-- Every open subset of a topological space is $hCg$-open. -/
theorem IsOpen.isHCgOpen {s : Set X} (hs : IsOpen s) : IsHCgOpen s :=
  (IsOpen.isHOpen hs).isHCgOpen

/-- Every $h$-closed subset of a topological space is $gh$-closed. -/
theorem IsHClosed.isGHClosed {s : Set X} (hs : IsHClosed s) : IsGHClosed s :=
  isGHClosed_iff.mpr fun _ hsU _ ↦ hs.hClosure_eq.subset.trans hsU

/-- Every $h$-open subset of a topological space is $gh$-open. -/
theorem IsHOpen.isGHOpen {s : Set X} (hs : IsHOpen s) : IsGHOpen s :=
  isGHOpen_iff.mpr (isHOpen_iff.mp hs).isGHClosed

/-- Every $gh$-closed subset of a topological space is $rgh$-closed. -/
theorem IsGHClosed.isRGHClosed {s : Set X} (hs : IsGHClosed s) : IsRGHClosed s :=
  isRGHClosed_iff.mpr fun U hsU hU ↦
    isGHClosed_iff.mp hs U hsU (IsOpen.isHOpen (isRegularHOpen_iff_isRegularOpen.mp hU).isOpen)

/-- Every $gh$-open subset of a topological space is $rgh$-open. -/
theorem IsGHOpen.isRGHOpen {s : Set X} (hs : IsGHOpen s) : IsRGHOpen s :=
  isRGHOpen_iff.mpr (isGHOpen_iff.mp hs).isRGHClosed

end GHClosedAndHCgClosed

end Papers.arxiv_2506_16075
