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

public import Papers.arxiv_2506_16075.HClosed

/-!
# $H^*$-Closed Sets, Generalized $H^*$-Closed Sets, and Structural Equivalences

This module formalizes Definitions 1.2–1.3, the $H^*$-level hierarchy implications in Remark 1.4,
and Lemma 4.2 of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan, *H\*-Normal Spaces and Some
Related Functions* (`arXiv:2506.16075v2`):

1. **$H^*$-closed and $H^*$-open sets, $H^*$-closure, and $H^*$-interior**: `IsHStarClosed`,
   `IsHStarOpen`, `hStarClosure`, `hStarInterior`, stability under arbitrary intersections and
   unions, idempotence, neighborhood characterizations, and the singleton dichotomy
   `isClosed_singleton_or_isHStarClosed_compl_singleton`.
2. **$gH^*$-closed, $H^*g$-closed, regular-$H^*$-open, and $rgH^*$-closed sets**:
   `IsGHStarClosed`, `IsHStarGClosed`, `IsRegularHStarOpen`, `IsRGHStarClosed`, their open duals,
   `gHStarClosure`, `gHStarInterior`, the collapse equivalences `isGHClosed_iff_isHStarClosed`,
   `isGHStarClosed_iff_isHStarClosed`, `isHStarGClosed_iff_isHStarClosed`,
   `isRegularHStarOpen_iff_isRegularOpen`, the universal collapse `isRGHStarClosed_of_subset` /
   `isRGHClosed_iff_isRGHStarClosed`, and Lemma 4.2 (`isGHStarOpen_iff_forall_isClosed_subset`).

## Main declarations

- `Papers.arxiv_2506_16075.IsHStarClosed`, `Papers.arxiv_2506_16075.IsHStarOpen`,
  `Papers.arxiv_2506_16075.hStarClosure`, `Papers.arxiv_2506_16075.hStarInterior`
- `Papers.arxiv_2506_16075.IsGHStarClosed`, `Papers.arxiv_2506_16075.IsGHStarOpen`,
  `Papers.arxiv_2506_16075.gHStarClosure`, `Papers.arxiv_2506_16075.gHStarInterior`,
  `Papers.arxiv_2506_16075.IsHStarGClosed`, `Papers.arxiv_2506_16075.IsHStarGOpen`
- `Papers.arxiv_2506_16075.isGHClosed_iff_isHStarClosed`,
  `Papers.arxiv_2506_16075.isGHStarClosed_iff_isHStarClosed`,
  `Papers.arxiv_2506_16075.isHStarGClosed_iff_isHStarClosed`,
  `Papers.arxiv_2506_16075.isGHStarOpen_iff_forall_isClosed_subset`
- `Papers.arxiv_2506_16075.IsRegularHStarOpen`, `Papers.arxiv_2506_16075.IsRegularHStarClosed`,
  `Papers.arxiv_2506_16075.IsRGHStarClosed`, `Papers.arxiv_2506_16075.IsRGHStarOpen`,
  `Papers.arxiv_2506_16075.isRGHStarClosed_of_subset`,
  `Papers.arxiv_2506_16075.isRGHClosed_iff_isRGHStarClosed`

## Source correspondence

- `arXiv:2506.16075v2`, Section 1, Definition 1.2 (`main.tex` lines 154–169):
  `IsHStarClosed`, `IsHStarOpen`, `hStarClosure`, `hStarInterior`.
- `arXiv:2506.16075v2`, Section 1, Definition 1.3(2)–(4) (`main.tex` lines 182–191):
  `IsGHStarClosed`, `IsGHStarOpen`, `gHStarClosure`, `gHStarInterior`, `IsHStarGClosed`,
  `IsHStarGOpen`, `IsRegularHStarOpen`, `IsRegularHStarClosed`.
- `arXiv:2506.16075v2`, Section 1, Remark 1.4 (`main.tex` lines 192–209):
  `IsHClosed.isHStarClosed`, `IsHStarClosed.isGHClosed`, `IsHStarClosed.isGHStarClosed`,
  `IsGHStarClosed.isRGHStarClosed`, `IsGHClosed.isRGHStarClosed`, `IsRGHClosed.isRGHStarClosed`.
- `arXiv:2506.16075v2`, Section 4, Lemma 4.2 (`main.tex` lines 669–671):
  `isGHStarOpen_iff_forall_isClosed_subset`, `isHStarOpen_iff_forall_isClosed_subset`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section HStarClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ is **$H^*$-closed** if $h\text{-}\mathrm{cl}(s) \subseteq U$ whenever
$s \subseteq U$ and $U$ is $hCg$-open. -/
def IsHStarClosed (s : Set X) : Prop := ∀ U : Set X, s ⊆ U → IsHCgOpen U → hClosure s ⊆ U
lemma isHStarClosed_def (s : Set X) :
    IsHStarClosed s = (∀ U : Set X, s ⊆ U → IsHCgOpen U → hClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isHStarClosed_iff {s : Set X} :
    IsHStarClosed s ↔ ∀ U : Set X, s ⊆ U → IsHCgOpen U → hClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$H^*$-open** if its complement $s^c$ is $H^*$-closed. -/
def IsHStarOpen (s : Set X) : Prop := IsHStarClosed sᶜ
lemma isHStarOpen_def (s : Set X) : IsHStarOpen s = IsHStarClosed sᶜ := by rfl
@[simp, grind =] lemma isHStarOpen_iff {s : Set X} : IsHStarOpen s ↔ IsHStarClosed sᶜ := by rfl
lemma isHStarOpen_compl_iff {s : Set X} : IsHStarOpen sᶜ ↔ IsHStarClosed s := by
  rw [isHStarOpen_iff, compl_compl]
lemma isHStarClosed_compl_iff {s : Set X} : IsHStarClosed sᶜ ↔ IsHStarOpen s := by rfl

/-- Every $h$-closed subset of a topological space is $H^*$-closed. -/
theorem IsHClosed.isHStarClosed {s : Set X} (hs : IsHClosed s) : IsHStarClosed s :=
  isHStarClosed_iff.mpr fun _ hsU _ ↦ hs.hClosure_eq.subset.trans hsU
/-- Every $h$-open subset of a topological space is $H^*$-open. -/
theorem IsHOpen.isHStarOpen {s : Set X} (hs : IsHOpen s) : IsHStarOpen s :=
  isHStarOpen_iff.mpr (isHOpen_iff.mp hs).isHStarClosed
/-- Every closed subset of a topological space is $H^*$-closed. -/
theorem IsClosed.isHStarClosed {s : Set X} (hs : IsClosed s) : IsHStarClosed s :=
  (IsClosed.isHClosed hs).isHStarClosed
/-- Every open subset of a topological space is $H^*$-open. -/
theorem IsOpen.isHStarOpen {s : Set X} (hs : IsOpen s) : IsHStarOpen s :=
  (IsOpen.isHOpen hs).isHStarOpen
/-- The empty subset of a topological space is $H^*$-closed. -/
theorem isHStarClosed_empty : IsHStarClosed (∅ : Set X) := IsClosed.isHStarClosed isClosed_empty
/-- The whole space `Set.univ` is $H^*$-closed. -/
theorem isHStarClosed_univ : IsHStarClosed (Set.univ : Set X) :=
  IsClosed.isHStarClosed isClosed_univ
/-- The empty subset of a topological space is $H^*$-open. -/
theorem isHStarOpen_empty : IsHStarOpen (∅ : Set X) := IsOpen.isHStarOpen isOpen_empty
/-- The whole space `Set.univ` is $H^*$-open. -/
theorem isHStarOpen_univ : IsHStarOpen (Set.univ : Set X) := IsOpen.isHStarOpen isOpen_univ
/-- In a discrete topological space, every subset is $H^*$-closed. -/
theorem isHStarClosed_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsHStarClosed s :=
  IsClosed.isHStarClosed (isClosed_discrete s)
/-- In a discrete topological space, every subset is $H^*$-open. -/
theorem isHStarOpen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsHStarOpen s :=
  IsOpen.isHStarOpen (isOpen_discrete s)
/-- Every $H^*$-closed subset of a topological space is $gh$-closed. -/
theorem IsHStarClosed.isGHClosed {s : Set X} (hs : IsHStarClosed s) : IsGHClosed s :=
  isGHClosed_iff.mpr fun U hsU hU ↦ isHStarClosed_iff.mp hs U hsU hU.isHCgOpen
/-- Every $H^*$-open subset of a topological space is $gh$-open. -/
theorem IsHStarOpen.isGHOpen {s : Set X} (hs : IsHStarOpen s) : IsGHOpen s :=
  isGHOpen_iff.mpr (isHStarOpen_iff.mp hs).isGHClosed

private lemma closure_singleton_subset_of_isHCgClosed {K : Set X} {x : X}
    (hK : IsHCgClosed K) (hx : IsWClosed ({x} : Set X)) (hnc : ¬ IsClosed ({x} : Set X))
    (hxK : x ∈ K) : closure ({x} : Set X) ⊆ K := by
  have hcl_hcl : closure ({x} : Set X) ⊆ hClosure K := by
    rw [hClosure_def]
    exact subset_sInter fun F ⟨hF, hKF⟩ ↦ hF.closure_singleton_subset_of_wClosed hx hnc (hKF hxK)
  intro y hy
  by_contra hyK
  exact isHCgClosed_iff.mp hK ({y} : Set X)ᶜ (fun z hzK hzy ↦ hyK (hzy ▸ hzK))
    (hx.isCSet_compl_singleton_of_mem_closure hnc hy) (hcl_hcl hy) rfl

private lemma not_mem_hClosure_of_mem_compl_isHCgOpen {s U : Set X} {z : X}
    (hsU : s ⊆ U) (hU : IsHCgOpen U) (hzU : z ∉ U) (hnz : ¬ IsClosed ({z} : Set X)) :
    z ∉ hClosure s := by
  by_cases hzw : IsWClosed ({z} : Set X)
  · have hcl_sub : closure ({z} : Set X) ⊆ Uᶜ :=
      closure_singleton_subset_of_isHCgClosed (isHCgOpen_iff.mp hU) hzw hnz hzU
    have hclopen : IsClopen (closure ({z} : Set X)) := hzw.isClopen_closure_singleton hnz
    have hs_sub : s ⊆ (closure ({z} : Set X))ᶜ := fun w hws hwz ↦ hcl_sub hwz (hsU hws)
    exact fun hz_hcl ↦
      hClosure_minimal hs_sub (IsClosed.isHClosed hclopen.isOpen.isClosed_compl) hz_hcl
        (subset_closure rfl)
  · have hs_sub : s ⊆ ({z} : Set X)ᶜ := fun w hws hwz ↦ hzU (hwz ▸ hsU hws)
    exact fun hz_hcl ↦
      hClosure_minimal hs_sub (isHClosed_compl_singleton_of_not_isWClosed hzw) hz_hcl rfl

/-- If a singleton `{x}` in a topological space is not closed, then `{x}ᶜ` is $H^*$-closed. -/
theorem isHStarClosed_compl_singleton_of_not_isClosed {x : X}
    (hnc : ¬ IsClosed ({x} : Set X)) : IsHStarClosed ({x} : Set X)ᶜ := by
  rw [isHStarClosed_iff]
  intro U hsub hU z hz
  by_contra hzx
  have hzx_eq : z = x := by by_contra hne; exact hzx (hsub hne)
  subst hzx_eq
  exact not_mem_hClosure_of_mem_compl_isHCgOpen hsub hU hzx hnc hz

/-- For every point $x$ of a topological space, either `{x}` is closed or `{x}ᶜ` is
$H^*$-closed. -/
theorem isClosed_singleton_or_isHStarClosed_compl_singleton (x : X) :
    IsClosed ({x} : Set X) ∨ IsHStarClosed ({x} : Set X)ᶜ :=
  (Classical.em (IsClosed ({x} : Set X))).imp_right isHStarClosed_compl_singleton_of_not_isClosed

/-- A subset $s \subseteq X$ is $H^*$-closed if and only if no closed singleton `{x}` disjoint
from $s$ meets $h\text{-}\mathrm{cl}(s)$. -/
theorem isHStarClosed_iff_forall_isClosed_singleton {s : Set X} :
    IsHStarClosed s ↔ ∀ x : X, IsClosed ({x} : Set X) → x ∉ s → x ∉ hClosure s := by
  refine ⟨fun hs x hx hxs hx_hcl ↦ ?_, fun hs ↦ isHStarClosed_iff.mpr fun U hsU hU z hz ↦ ?_⟩
  · exact isHStarClosed_iff.mp hs ({x} : Set X)ᶜ (fun y hys hyx ↦ hxs (hyx ▸ hys))
      (IsOpen.isHCgOpen hx.isOpen_compl) hx_hcl rfl
  · by_contra hzU
    by_cases hzc : IsClosed ({z} : Set X)
    · exact hs z hzc (fun hzs ↦ hzU (hsU hzs)) hz
    · exact not_mem_hClosure_of_mem_compl_isHCgOpen hsU hU hzU hzc hz

/-- In an arbitrary topological space, a subset is $gh$-closed iff it is $H^*$-closed. -/
theorem isGHClosed_iff_isHStarClosed {s : Set X} : IsGHClosed s ↔ IsHStarClosed s := by
  refine ⟨fun hs ↦ isHStarClosed_iff_forall_isClosed_singleton.mpr fun x hx hxs hx_hcl ↦ ?_,
    IsHStarClosed.isGHClosed⟩
  exact isGHClosed_iff.mp hs ({x} : Set X)ᶜ (fun y hys hyx ↦ hxs (hyx ▸ hys))
    (IsOpen.isHOpen hx.isOpen_compl) hx_hcl rfl

/-- In an arbitrary topological space, a subset is $gh$-open iff it is $H^*$-open. -/
theorem isGHOpen_iff_isHStarOpen {s : Set X} : IsGHOpen s ↔ IsHStarOpen s := by
  rw [isGHOpen_iff, isHStarOpen_iff, isGHClosed_iff_isHStarClosed]

/-- An arbitrary intersection of $H^*$-closed subsets is $H^*$-closed. -/
theorem IsHStarClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsHStarClosed s) :
    IsHStarClosed (⋂₀ S) := by
  rw [isHStarClosed_iff_forall_isClosed_singleton]
  intro x hx hxS hx_hcl
  rw [mem_sInter] at hxS; push Not at hxS
  obtain ⟨s, hsS, hxs⟩ := hxS
  exact isHStarClosed_iff_forall_isClosed_singleton.mp (hS s hsS) x hx hxs
    (hClosure_mono (sInter_subset_of_mem hsS) hx_hcl)

/-- An indexed intersection of $H^*$-closed subsets is $H^*$-closed. -/
theorem IsHStarClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsHStarClosed (s i)) :
    IsHStarClosed (⋂ i, s i) := sInter_range s ▸ IsHStarClosed.sInter (forall_mem_range.2 hs)

/-- The intersection of two $H^*$-closed subsets is $H^*$-closed. -/
theorem IsHStarClosed.inter {s t : Set X} (hs : IsHStarClosed s) (ht : IsHStarClosed t) :
    IsHStarClosed (s ∩ t) := by
  rw [inter_eq_iInter]; exact IsHStarClosed.iInter (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- An arbitrary union of $H^*$-open subsets is $H^*$-open. -/
theorem IsHStarOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsHStarOpen s) :
    IsHStarOpen (⋃₀ S) := by
  rw [isHStarOpen_iff, compl_sUnion]
  exact IsHStarClosed.sInter fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isHStarOpen_iff.mp (hS s hsS)

/-- An indexed union of $H^*$-open subsets is $H^*$-open. -/
theorem IsHStarOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsHStarOpen (s i)) :
    IsHStarOpen (⋃ i, s i) := sUnion_range s ▸ IsHStarOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two $H^*$-open subsets is $H^*$-open. -/
theorem IsHStarOpen.union {s t : Set X} (hs : IsHStarOpen s) (ht : IsHStarOpen t) :
    IsHStarOpen (s ∪ t) := by
  rw [union_eq_iUnion]; exact IsHStarOpen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- The **$H^*$-closure** $H^*\text{-}\mathrm{cl}(A)$ of $A \subseteq X$ is the intersection of all
$H^*$-closed subsets of $X$ containing $A$. -/
def hStarClosure (A : Set X) : Set X := ⋂₀ {F : Set X | IsHStarClosed F ∧ A ⊆ F}
lemma hStarClosure_def (A : Set X) :
    hStarClosure A = ⋂₀ {F : Set X | IsHStarClosed F ∧ A ⊆ F} := by rfl
/-- Every subset $A \subseteq X$ is contained in its $H^*$-closure. -/
theorem subset_hStarClosure {A : Set X} : A ⊆ hStarClosure A := subset_sInter fun _ ↦ And.right
/-- The $H^*$-closure of $A$ is contained in its $h$-closure $h\text{-}\mathrm{cl}(A)$. -/
theorem hStarClosure_subset_hClosure {A : Set X} : hStarClosure A ⊆ hClosure A := by
  rw [hClosure_def]; exact sInter_subset_sInter fun _ hF ↦ ⟨hF.1.isHStarClosed, hF.2⟩
/-- The $H^*$-closure of $A$ is contained in its topological closure $\overline{A}$. -/
theorem hStarClosure_subset_closure {A : Set X} : hStarClosure A ⊆ closure A :=
  hStarClosure_subset_hClosure.trans hClosure_subset_closure
/-- Monotonicity of $H^*\text{-}\mathrm{cl}$ with respect to set inclusion. -/
@[mono, gcongr] theorem hStarClosure_mono {A B : Set X} (h : A ⊆ B) :
    hStarClosure A ⊆ hStarClosure B := sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩
/-- For every subset $A \subseteq X$, $H^*\text{-}\mathrm{cl}(A)$ is $H^*$-closed. -/
theorem isHStarClosed_hStarClosure {A : Set X} : IsHStarClosed (hStarClosure A) :=
  IsHStarClosed.sInter fun _ hF ↦ hF.1
/-- If $A \subseteq X$ is $H^*$-closed, then $H^*\text{-}\mathrm{cl}(A) = A$. -/
theorem IsHStarClosed.hStarClosure_eq {A : Set X} (hA : IsHStarClosed A) : hStarClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_hStarClosure
/-- A subset $A \subseteq X$ equals $H^*\text{-}\mathrm{cl}(A)$ iff $A$ is $H^*$-closed. -/
theorem hStarClosure_eq_self_iff {A : Set X} : hStarClosure A = A ↔ IsHStarClosed A :=
  ⟨fun h ↦ h ▸ isHStarClosed_hStarClosure, IsHStarClosed.hStarClosure_eq⟩
/-- Idempotence of the $H^*$-closure operator. -/
theorem hStarClosure_idem {A : Set X} : hStarClosure (hStarClosure A) = hStarClosure A :=
  isHStarClosed_hStarClosure.hStarClosure_eq
/-- $H^*\text{-}\mathrm{cl}(A)$ is the smallest $H^*$-closed subset containing $A$. -/
theorem hStarClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsHStarClosed F) :
    hStarClosure A ⊆ F := sInter_subset_of_mem ⟨hF, hAF⟩
@[simp, grind =] lemma hStarClosure_empty : hStarClosure (∅ : Set X) = ∅ :=
  isHStarClosed_empty.hStarClosure_eq
@[simp, grind =] lemma hStarClosure_univ : hStarClosure (Set.univ : Set X) = Set.univ :=
  isHStarClosed_univ.hStarClosure_eq

/-- The **$H^*$-interior** $H^*\text{-}\mathrm{int}(A)$ of $A \subseteq X$ is the union of all
$H^*$-open subsets of $X$ contained in $A$. -/
def hStarInterior (A : Set X) : Set X := ⋃₀ {U : Set X | IsHStarOpen U ∧ U ⊆ A}
lemma hStarInterior_def (A : Set X) :
    hStarInterior A = ⋃₀ {U : Set X | IsHStarOpen U ∧ U ⊆ A} := by rfl
/-- The $H^*$-interior $H^*\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem hStarInterior_subset {A : Set X} : hStarInterior A ⊆ A := sUnion_subset fun _ ↦ And.right
/-- The $h$-interior $h\text{-}\mathrm{int}(A)$ is contained in $H^*\text{-}\mathrm{int}(A)$. -/
theorem hInterior_subset_hStarInterior {A : Set X} : hInterior A ⊆ hStarInterior A := by
  rw [hInterior_def]; exact sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1.isHStarOpen, hU.2⟩
/-- The topological interior $\mathrm{int}(A)$ is contained in $H^*\text{-}\mathrm{int}(A)$. -/
theorem interior_subset_hStarInterior {A : Set X} : interior A ⊆ hStarInterior A :=
  interior_subset_hInterior.trans hInterior_subset_hStarInterior
/-- Monotonicity of $H^*\text{-}\mathrm{int}$ with respect to set inclusion. -/
@[mono, gcongr] theorem hStarInterior_mono {A B : Set X} (h : A ⊆ B) :
    hStarInterior A ⊆ hStarInterior B := sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩
/-- For every subset $A \subseteq X$, $H^*\text{-}\mathrm{int}(A)$ is $H^*$-open. -/
theorem isHStarOpen_hStarInterior {A : Set X} : IsHStarOpen (hStarInterior A) :=
  IsHStarOpen.sUnion fun _ hU ↦ hU.1
/-- If $A \subseteq X$ is $H^*$-open, then $H^*\text{-}\mathrm{int}(A) = A$. -/
theorem IsHStarOpen.hStarInterior_eq {A : Set X} (hA : IsHStarOpen A) : hStarInterior A = A :=
  Subset.antisymm hStarInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)
/-- A subset $A \subseteq X$ equals $H^*\text{-}\mathrm{int}(A)$ iff $A$ is $H^*$-open. -/
theorem hStarInterior_eq_self_iff {A : Set X} : hStarInterior A = A ↔ IsHStarOpen A :=
  ⟨fun h ↦ h ▸ isHStarOpen_hStarInterior, IsHStarOpen.hStarInterior_eq⟩
/-- Idempotence of the $H^*$-interior operator. -/
theorem hStarInterior_idem {A : Set X} : hStarInterior (hStarInterior A) = hStarInterior A :=
  isHStarOpen_hStarInterior.hStarInterior_eq
/-- $H^*\text{-}\mathrm{int}(A)$ is the largest $H^*$-open subset contained in $A$. -/
theorem hStarInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsHStarOpen U) :
    U ⊆ hStarInterior A := subset_sUnion_of_mem ⟨hU, hUA⟩
@[simp, grind =] lemma hStarInterior_empty : hStarInterior (∅ : Set X) = ∅ :=
  isHStarOpen_empty.hStarInterior_eq
@[simp, grind =] lemma hStarInterior_univ : hStarInterior (Set.univ : Set X) = Set.univ :=
  isHStarOpen_univ.hStarInterior_eq
/-- Pointwise neighborhood characterization of $H^*\text{-}\mathrm{int}(A)$. -/
theorem mem_hStarInterior_iff {x : X} {A : Set X} :
    x ∈ hStarInterior A ↔ ∃ U : Set X, IsHStarOpen U ∧ x ∈ U ∧ U ⊆ A :=
  ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩, fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩
/-- Complement duality: $(H^*\text{-}\mathrm{int}(A))^c = H^*\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_hStarInterior {A : Set X} : (hStarInterior A)ᶜ = hStarClosure Aᶜ := compl_sUnion_dual
/-- Complement duality: $(H^*\text{-}\mathrm{cl}(A))^c = H^*\text{-}\mathrm{int}(A^c)$. -/
theorem compl_hStarClosure {A : Set X} : (hStarClosure A)ᶜ = hStarInterior Aᶜ := by
  simpa only [compl_compl] using (congrArg compl (compl_hStarInterior (A := Aᶜ))).symm
/-- Complement duality: $H^*\text{-}\mathrm{int}(A^c) = (H^*\text{-}\mathrm{cl}(A))^c$. -/
theorem hStarInterior_compl {A : Set X} : hStarInterior Aᶜ = (hStarClosure A)ᶜ :=
  compl_hStarClosure.symm
/-- Complement duality: $H^*\text{-}\mathrm{cl}(A^c) = (H^*\text{-}\mathrm{int}(A))^c$. -/
theorem hStarClosure_compl {A : Set X} : hStarClosure Aᶜ = (hStarInterior A)ᶜ :=
  compl_hStarInterior.symm

/-- A point $x \in X$ lies in $H^*\text{-}\mathrm{cl}(A)$ if and only if every $H^*$-open set
containing $x$ meets $A$. -/
theorem mem_hStarClosure_iff {x : X} {A : Set X} :
    x ∈ hStarClosure A ↔ ∀ U : Set X, IsHStarOpen U → x ∈ U → (U ∩ A).Nonempty := by
  rw [← not_notMem, ← mem_compl_iff, compl_hStarClosure, mem_hStarInterior_iff]
  push Not
  refine forall₂_congr fun U _ ↦ forall_congr' fun _ ↦ ?_
  rw [subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

end HStarClosed

section GHStarAndHStarGClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ is **generalized $H^*$-closed** ($gH^*$-closed) if
$H^*\text{-}\mathrm{cl}(s) \subseteq U$ whenever $s \subseteq U$ and $U$ is $H^*$-open. -/
def IsGHStarClosed (s : Set X) : Prop :=
  ∀ U : Set X, s ⊆ U → IsHStarOpen U → hStarClosure s ⊆ U
lemma isGHStarClosed_def (s : Set X) :
    IsGHStarClosed s = (∀ U : Set X, s ⊆ U → IsHStarOpen U → hStarClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isGHStarClosed_iff {s : Set X} :
    IsGHStarClosed s ↔ ∀ U : Set X, s ⊆ U → IsHStarOpen U → hStarClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$gH^*$-open** if its complement $s^c$ is $gH^*$-closed. -/
def IsGHStarOpen (s : Set X) : Prop := IsGHStarClosed sᶜ
lemma isGHStarOpen_def (s : Set X) : IsGHStarOpen s = IsGHStarClosed sᶜ := by rfl
@[simp, grind =] lemma isGHStarOpen_iff {s : Set X} : IsGHStarOpen s ↔ IsGHStarClosed sᶜ := by rfl
lemma isGHStarOpen_compl_iff {s : Set X} : IsGHStarOpen sᶜ ↔ IsGHStarClosed s := by
  rw [isGHStarOpen_iff, compl_compl]
lemma isGHStarClosed_compl_iff {s : Set X} : IsGHStarClosed sᶜ ↔ IsGHStarOpen s := by rfl

/-- A subset $s \subseteq X$ is **$H^*$-generalized closed** ($H^*g$-closed) if
$H^*\text{-}\mathrm{cl}(s) \subseteq U$ whenever $s \subseteq U$ and $U$ is open. -/
def IsHStarGClosed (s : Set X) : Prop := ∀ U : Set X, s ⊆ U → IsOpen U → hStarClosure s ⊆ U
lemma isHStarGClosed_def (s : Set X) :
    IsHStarGClosed s = (∀ U : Set X, s ⊆ U → IsOpen U → hStarClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isHStarGClosed_iff {s : Set X} :
    IsHStarGClosed s ↔ ∀ U : Set X, s ⊆ U → IsOpen U → hStarClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$H^*g$-open** if its complement $s^c$ is $H^*g$-closed. -/
def IsHStarGOpen (s : Set X) : Prop := IsHStarGClosed sᶜ
lemma isHStarGOpen_def (s : Set X) : IsHStarGOpen s = IsHStarGClosed sᶜ := by rfl
@[simp, grind =] lemma isHStarGOpen_iff {s : Set X} : IsHStarGOpen s ↔ IsHStarGClosed sᶜ := by rfl
lemma isHStarGOpen_compl_iff {s : Set X} : IsHStarGOpen sᶜ ↔ IsHStarGClosed s := by
  rw [isHStarGOpen_iff, compl_compl]
lemma isHStarGClosed_compl_iff {s : Set X} : IsHStarGClosed sᶜ ↔ IsHStarGOpen s := by rfl

/-- Every $H^*$-closed subset of a topological space is $gH^*$-closed. -/
theorem IsHStarClosed.isGHStarClosed {s : Set X} (hs : IsHStarClosed s) : IsGHStarClosed s :=
  isGHStarClosed_iff.mpr fun _ hsU _ ↦ hs.hStarClosure_eq.subset.trans hsU
/-- Every $H^*$-open subset of a topological space is $gH^*$-open. -/
theorem IsHStarOpen.isGHStarOpen {s : Set X} (hs : IsHStarOpen s) : IsGHStarOpen s :=
  isGHStarOpen_iff.mpr (isHStarOpen_iff.mp hs).isGHStarClosed
/-- Every $gH^*$-closed subset of a topological space is $H^*g$-closed. -/
theorem IsGHStarClosed.isHStarGClosed {s : Set X} (hs : IsGHStarClosed s) : IsHStarGClosed s :=
  isHStarGClosed_iff.mpr fun U hsU hU ↦ isGHStarClosed_iff.mp hs U hsU (IsOpen.isHStarOpen hU)
/-- Every $gH^*$-open subset of a topological space is $H^*g$-open. -/
theorem IsGHStarOpen.isHStarGOpen {s : Set X} (hs : IsGHStarOpen s) : IsHStarGOpen s :=
  isHStarGOpen_iff.mpr (isGHStarOpen_iff.mp hs).isHStarGClosed

/-- Every $H^*g$-closed subset of a topological space is $H^*$-closed. -/
theorem IsHStarGClosed.isHStarClosed {s : Set X} (hs : IsHStarGClosed s) : IsHStarClosed s := by
  rw [← hStarClosure_eq_self_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_hStarClosure
  by_contra hxs
  have hs_sub : s ⊆ ({x} : Set X)ᶜ := fun y hys hyx ↦ hxs (hyx ▸ hys)
  rcases isClosed_singleton_or_isHStarClosed_compl_singleton x with hxc | hxh
  · exact isHStarGClosed_iff.mp hs ({x} : Set X)ᶜ hs_sub hxc.isOpen_compl hx rfl
  · exact hStarClosure_minimal hs_sub hxh hx rfl

/-- Every $H^*g$-open subset of a topological space is $H^*$-open. -/
theorem IsHStarGOpen.isHStarOpen {s : Set X} (hs : IsHStarGOpen s) : IsHStarOpen s :=
  isHStarOpen_iff.mpr (isHStarGOpen_iff.mp hs).isHStarClosed
/-- In an arbitrary topological space, a subset is $gH^*$-closed iff it is $H^*$-closed. -/
theorem isGHStarClosed_iff_isHStarClosed {s : Set X} : IsGHStarClosed s ↔ IsHStarClosed s :=
  ⟨fun hs ↦ hs.isHStarGClosed.isHStarClosed, IsHStarClosed.isGHStarClosed⟩
/-- In an arbitrary topological space, a subset is $gH^*$-open iff it is $H^*$-open. -/
theorem isGHStarOpen_iff_isHStarOpen {s : Set X} : IsGHStarOpen s ↔ IsHStarOpen s := by
  rw [isGHStarOpen_iff, isHStarOpen_iff, isGHStarClosed_iff_isHStarClosed]
/-- In an arbitrary topological space, a subset is $H^*g$-closed iff it is $H^*$-closed. -/
theorem isHStarGClosed_iff_isHStarClosed {s : Set X} : IsHStarGClosed s ↔ IsHStarClosed s :=
  ⟨IsHStarGClosed.isHStarClosed, fun hs ↦ hs.isGHStarClosed.isHStarGClosed⟩
/-- In an arbitrary topological space, a subset is $H^*g$-open iff it is $H^*$-open. -/
theorem isHStarGOpen_iff_isHStarOpen {s : Set X} : IsHStarGOpen s ↔ IsHStarOpen s := by
  rw [isHStarGOpen_iff, isHStarOpen_iff, isHStarGClosed_iff_isHStarClosed]

/-- The **$gH^*$-closure** $gH^*\text{-}\mathrm{cl}(A)$ of $A \subseteq X$ is the intersection of
all $gH^*$-closed subsets of $X$ containing $A$. -/
def gHStarClosure (A : Set X) : Set X := ⋂₀ {F : Set X | IsGHStarClosed F ∧ A ⊆ F}
lemma gHStarClosure_def (A : Set X) :
    gHStarClosure A = ⋂₀ {F : Set X | IsGHStarClosed F ∧ A ⊆ F} := by rfl
/-- The **$gH^*$-interior** $gH^*\text{-}\mathrm{int}(A)$ of $A \subseteq X$ is the union of all
$gH^*$-open subsets of $X$ contained in $A$. -/
def gHStarInterior (A : Set X) : Set X := ⋃₀ {U : Set X | IsGHStarOpen U ∧ U ⊆ A}
lemma gHStarInterior_def (A : Set X) :
    gHStarInterior A = ⋃₀ {U : Set X | IsGHStarOpen U ∧ U ⊆ A} := by rfl

/-- For every subset $A \subseteq X$, the $gH^*$-closure coincides with the $H^*$-closure. -/
theorem gHStarClosure_eq_hStarClosure {A : Set X} : gHStarClosure A = hStarClosure A := by
  rw [gHStarClosure_def, hStarClosure_def]; congr 1; ext F
  simp only [Set.mem_ofPred_eq, isGHStarClosed_iff_isHStarClosed]
/-- For every subset $A \subseteq X$, the $gH^*$-interior coincides with the $H^*$-interior. -/
theorem gHStarInterior_eq_hStarInterior {A : Set X} : gHStarInterior A = hStarInterior A := by
  rw [gHStarInterior_def, hStarInterior_def]; congr 1; ext U
  simp only [Set.mem_ofPred_eq, isGHStarOpen_iff_isHStarOpen]
/-- Every subset $A \subseteq X$ is contained in its $gH^*$-closure. -/
theorem subset_gHStarClosure {A : Set X} : A ⊆ gHStarClosure A := by
  rw [gHStarClosure_eq_hStarClosure]; exact subset_hStarClosure
/-- Monotonicity of $gH^*\text{-}\mathrm{cl}$ with respect to set inclusion. -/
@[mono, gcongr] theorem gHStarClosure_mono {A B : Set X} (h : A ⊆ B) :
    gHStarClosure A ⊆ gHStarClosure B := by
  rw [gHStarClosure_eq_hStarClosure, gHStarClosure_eq_hStarClosure]; exact hStarClosure_mono h
/-- For every subset $A \subseteq X$, $gH^*\text{-}\mathrm{cl}(A)$ is $gH^*$-closed. -/
theorem isGHStarClosed_gHStarClosure {A : Set X} : IsGHStarClosed (gHStarClosure A) := by
  rw [gHStarClosure_eq_hStarClosure]; exact isHStarClosed_hStarClosure.isGHStarClosed
/-- If $A \subseteq X$ is $gH^*$-closed, then $gH^*\text{-}\mathrm{cl}(A) = A$. -/
theorem IsGHStarClosed.gHStarClosure_eq {A : Set X} (hA : IsGHStarClosed A) :
    gHStarClosure A = A :=
  gHStarClosure_eq_hStarClosure.trans (isGHStarClosed_iff_isHStarClosed.mp hA).hStarClosure_eq
/-- $gH^*\text{-}\mathrm{cl}(A)$ is the smallest $gH^*$-closed subset containing $A$. -/
theorem gHStarClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsGHStarClosed F) :
    gHStarClosure A ⊆ F := sInter_subset_of_mem ⟨hF, hAF⟩
@[simp, grind =] lemma gHStarClosure_empty : gHStarClosure (∅ : Set X) = ∅ := by
  rw [gHStarClosure_eq_hStarClosure, hStarClosure_empty]
@[simp, grind =] lemma gHStarClosure_univ : gHStarClosure (Set.univ : Set X) = Set.univ := by
  rw [gHStarClosure_eq_hStarClosure, hStarClosure_univ]
/-- The $gH^*$-interior $gH^*\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem gHStarInterior_subset {A : Set X} : gHStarInterior A ⊆ A := by
  rw [gHStarInterior_eq_hStarInterior]; exact hStarInterior_subset
/-- Monotonicity of $gH^*\text{-}\mathrm{int}$ with respect to set inclusion. -/
@[mono, gcongr] theorem gHStarInterior_mono {A B : Set X} (h : A ⊆ B) :
    gHStarInterior A ⊆ gHStarInterior B := by
  rw [gHStarInterior_eq_hStarInterior, gHStarInterior_eq_hStarInterior]; exact hStarInterior_mono h
/-- For every subset $A \subseteq X$, $gH^*\text{-}\mathrm{int}(A)$ is $gH^*$-open. -/
theorem isGHStarOpen_gHStarInterior {A : Set X} : IsGHStarOpen (gHStarInterior A) := by
  rw [gHStarInterior_eq_hStarInterior]; exact isHStarOpen_hStarInterior.isGHStarOpen
/-- If $A \subseteq X$ is $gH^*$-open, then $gH^*\text{-}\mathrm{int}(A) = A$. -/
theorem IsGHStarOpen.gHStarInterior_eq {A : Set X} (hA : IsGHStarOpen A) :
    gHStarInterior A = A :=
  gHStarInterior_eq_hStarInterior.trans (isGHStarOpen_iff_isHStarOpen.mp hA).hStarInterior_eq
/-- $gH^*\text{-}\mathrm{int}(A)$ is the largest $gH^*$-open subset contained in $A$. -/
theorem gHStarInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsGHStarOpen U) :
    U ⊆ gHStarInterior A := subset_sUnion_of_mem ⟨hU, hUA⟩
@[simp, grind =] lemma gHStarInterior_empty : gHStarInterior (∅ : Set X) = ∅ := by
  rw [gHStarInterior_eq_hStarInterior, hStarInterior_empty]
@[simp, grind =] lemma gHStarInterior_univ : gHStarInterior (Set.univ : Set X) = Set.univ := by
  rw [gHStarInterior_eq_hStarInterior, hStarInterior_univ]
/-- Complement duality: $(gH^*\text{-}\mathrm{int}(A))^c = gH^*\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_gHStarInterior {A : Set X} : (gHStarInterior A)ᶜ = gHStarClosure Aᶜ :=
  compl_sUnion_dual
/-- Complement duality: $(gH^*\text{-}\mathrm{cl}(A))^c = gH^*\text{-}\mathrm{int}(A^c)$. -/
theorem compl_gHStarClosure {A : Set X} : (gHStarClosure A)ᶜ = gHStarInterior Aᶜ := by
  rw [gHStarClosure_eq_hStarClosure, gHStarInterior_eq_hStarInterior, compl_hStarClosure]
/-- Complement duality: $gH^*\text{-}\mathrm{int}(A^c) = (gH^*\text{-}\mathrm{cl}(A))^c$. -/
theorem gHStarInterior_compl {A : Set X} : gHStarInterior Aᶜ = (gHStarClosure A)ᶜ :=
  compl_gHStarClosure.symm
/-- Complement duality: $gH^*\text{-}\mathrm{cl}(A^c) = (gH^*\text{-}\mathrm{int}(A))^c$. -/
theorem gHStarClosure_compl {A : Set X} : gHStarClosure Aᶜ = (gHStarInterior A)ᶜ :=
  compl_gHStarInterior.symm

/-- A subset $A \subseteq X$ is $H^*$-open if and only if every closed subset $F \subseteq A$ is
contained in $H^*\text{-}\mathrm{int}(A)$. -/
theorem isHStarOpen_iff_forall_isClosed_subset {A : Set X} :
    IsHStarOpen A ↔ ∀ F : Set X, IsClosed F → F ⊆ A → F ⊆ hStarInterior A := by
  refine ⟨fun hA F _ hFA ↦ hA.hStarInterior_eq.symm ▸ hFA, fun h ↦ ?_⟩
  rw [← isHStarGOpen_iff_isHStarOpen, isHStarGOpen_iff, isHStarGClosed_iff]
  intro U hAU hU
  rw [hStarClosure_compl]
  exact compl_subset_comm.mp (h Uᶜ hU.isClosed_compl (compl_subset_comm.mp hAU))

/-- A subset $A \subseteq X$ is $gH^*$-open if and only if every closed subset $F \subseteq A$ is
contained in $H^*\text{-}\mathrm{int}(A)$. -/
theorem isGHStarOpen_iff_forall_isClosed_subset {A : Set X} :
    IsGHStarOpen A ↔ ∀ F : Set X, IsClosed F → F ⊆ A → F ⊆ hStarInterior A := by
  rw [isGHStarOpen_iff_isHStarOpen, isHStarOpen_iff_forall_isClosed_subset]

/-- A subset $s \subseteq X$ is **regular-$H^*$-open** if
$U \subseteq s \subseteq H^*\text{-}\mathrm{cl}(U)$ for some regular open set $U$. -/
def IsRegularHStarOpen (s : Set X) : Prop :=
  ∃ U : Set X, IsRegularOpen U ∧ U ⊆ s ∧ s ⊆ hStarClosure U
lemma isRegularHStarOpen_def (s : Set X) :
    IsRegularHStarOpen s = (∃ U : Set X, IsRegularOpen U ∧ U ⊆ s ∧ s ⊆ hStarClosure U) := by rfl
@[simp, grind =] lemma isRegularHStarOpen_iff {s : Set X} :
    IsRegularHStarOpen s ↔ ∃ U : Set X, IsRegularOpen U ∧ U ⊆ s ∧ s ⊆ hStarClosure U := by rfl

/-- A subset $s \subseteq X$ is **regular-$H^*$-closed** if its complement $s^c$ is
regular-$H^*$-open. -/
def IsRegularHStarClosed (s : Set X) : Prop := IsRegularHStarOpen sᶜ
lemma isRegularHStarClosed_def (s : Set X) :
    IsRegularHStarClosed s = IsRegularHStarOpen sᶜ := by rfl
@[simp, grind =] lemma isRegularHStarClosed_iff {s : Set X} :
    IsRegularHStarClosed s ↔ IsRegularHStarOpen sᶜ := by rfl
lemma isRegularHStarOpen_compl_iff {s : Set X} :
    IsRegularHStarOpen sᶜ ↔ IsRegularHStarClosed s := by rfl
lemma isRegularHStarClosed_compl_iff {s : Set X} :
    IsRegularHStarClosed sᶜ ↔ IsRegularHStarOpen s := by
  rw [isRegularHStarClosed_iff, compl_compl]

/-- Because every regular open set is semi-closed and hence $H^*$-closed, a subset $s \subseteq X$
is regular-$H^*$-open if and only if it is regular open. -/
theorem isRegularHStarOpen_iff_isRegularOpen {s : Set X} :
    IsRegularHStarOpen s ↔ IsRegularOpen s := by
  rw [isRegularHStarOpen_iff]
  refine ⟨fun ⟨U, hU, hUs, hsU⟩ ↦ ?_, fun hs ↦ ⟨s, hs, Subset.rfl, subset_hStarClosure⟩⟩
  rw [(IsSemiClosed.isHClosed (isSemiClosed_of_isRegularOpen hU)).isHStarClosed.hStarClosure_eq]
    at hsU
  exact Subset.antisymm hsU hUs ▸ hU

/-- A subset $s \subseteq X$ is regular-$H^*$-closed iff it is regular closed. -/
theorem isRegularHStarClosed_iff_isRegularClosed {s : Set X} :
    IsRegularHStarClosed s ↔ IsRegularClosed s := by
  rw [isRegularHStarClosed_iff, isRegularHStarOpen_iff_isRegularOpen,
    isRegularOpen_compl_iff_isRegularClosed]

/-- A subset $s \subseteq X$ is **$rgH^*$-closed** if $H^*\text{-}\mathrm{cl}(s) \subseteq U$
whenever $s \subseteq U$ and $U$ is regular-$H^*$-open. -/
def IsRGHStarClosed (s : Set X) : Prop :=
  ∀ U : Set X, s ⊆ U → IsRegularHStarOpen U → hStarClosure s ⊆ U
lemma isRGHStarClosed_def (s : Set X) :
    IsRGHStarClosed s =
      (∀ U : Set X, s ⊆ U → IsRegularHStarOpen U → hStarClosure s ⊆ U) := by rfl
@[simp, grind =] lemma isRGHStarClosed_iff {s : Set X} :
    IsRGHStarClosed s ↔
      ∀ U : Set X, s ⊆ U → IsRegularHStarOpen U → hStarClosure s ⊆ U := by rfl

/-- A subset $s \subseteq X$ is **$rgH^*$-open** if its complement $s^c$ is $rgH^*$-closed. -/
def IsRGHStarOpen (s : Set X) : Prop := IsRGHStarClosed sᶜ
lemma isRGHStarOpen_def (s : Set X) : IsRGHStarOpen s = IsRGHStarClosed sᶜ := by rfl
@[simp, grind =] lemma isRGHStarOpen_iff {s : Set X} : IsRGHStarOpen s ↔ IsRGHStarClosed sᶜ := by
  rfl
lemma isRGHStarOpen_compl_iff {s : Set X} : IsRGHStarOpen sᶜ ↔ IsRGHStarClosed s := by
  rw [isRGHStarOpen_iff, compl_compl]
lemma isRGHStarClosed_compl_iff {s : Set X} : IsRGHStarClosed sᶜ ↔ IsRGHStarOpen s := by rfl

/-- Every $gH^*$-closed subset of a topological space is $rgH^*$-closed. -/
theorem IsGHStarClosed.isRGHStarClosed {s : Set X} (hs : IsGHStarClosed s) : IsRGHStarClosed s :=
  isRGHStarClosed_iff.mpr fun U hsU hU ↦
    isGHStarClosed_iff.mp hs U hsU
      (IsOpen.isHStarOpen (isRegularHStarOpen_iff_isRegularOpen.mp hU).isOpen)
/-- Every $gH^*$-open subset of a topological space is $rgH^*$-open. -/
theorem IsGHStarOpen.isRGHStarOpen {s : Set X} (hs : IsGHStarOpen s) : IsRGHStarOpen s :=
  isRGHStarOpen_iff.mpr (isGHStarOpen_iff.mp hs).isRGHStarClosed
/-- Every $rgh$-closed subset of a topological space is $rgH^*$-closed. -/
theorem IsRGHClosed.isRGHStarClosed {s : Set X} (hs : IsRGHClosed s) : IsRGHStarClosed s :=
  isRGHStarClosed_iff.mpr fun U hsU hU ↦
    hStarClosure_subset_hClosure.trans (isRGHClosed_iff.mp hs U hsU
      (isRegularHOpen_iff_isRegularOpen.mpr (isRegularHStarOpen_iff_isRegularOpen.mp hU)))
/-- Every $rgh$-open subset of a topological space is $rgH^*$-open. -/
theorem IsRGHOpen.isRGHStarOpen {s : Set X} (hs : IsRGHOpen s) : IsRGHStarOpen s :=
  isRGHStarOpen_iff.mpr (isRGHOpen_iff.mp hs).isRGHStarClosed
/-- Every $gh$-closed subset of a topological space is $rgH^*$-closed. -/
theorem IsGHClosed.isRGHStarClosed {s : Set X} (hs : IsGHClosed s) : IsRGHStarClosed s :=
  hs.isRGHClosed.isRGHStarClosed
/-- Every $gh$-open subset of a topological space is $rgH^*$-open. -/
theorem IsGHOpen.isRGHStarOpen {s : Set X} (hs : IsGHOpen s) : IsRGHStarOpen s :=
  hs.isRGHOpen.isRGHStarOpen

/-- Every subset of an arbitrary topological space is $rgH^*$-closed. -/
theorem isRGHStarClosed_of_subset (s : Set X) : IsRGHStarClosed s :=
  (isRGHClosed_of_subset s).isRGHStarClosed

/-- In an arbitrary topological space, `IsRGHStarClosed s` holds universally for every subset
$s$. -/
theorem isRGHStarClosed_iff_true {s : Set X} : IsRGHStarClosed s ↔ True :=
  iff_true_intro (isRGHStarClosed_of_subset s)

/-- In an arbitrary topological space, a subset is $rgh$-closed iff it is $rgH^*$-closed. -/
theorem isRGHClosed_iff_isRGHStarClosed {s : Set X} : IsRGHClosed s ↔ IsRGHStarClosed s :=
  ⟨IsRGHClosed.isRGHStarClosed, fun _ ↦ isRGHClosed_of_subset s⟩

/-- In an arbitrary topological space, a subset is $rgh$-open iff it is $rgH^*$-open. -/
theorem isRGHOpen_iff_isRGHStarOpen {s : Set X} : IsRGHOpen s ↔ IsRGHStarOpen s := by
  rw [isRGHOpen_iff, isRGHStarOpen_iff, isRGHClosed_iff_isRGHStarClosed]

end GHStarAndHStarGClosed

end Papers.arxiv_2506_16075
