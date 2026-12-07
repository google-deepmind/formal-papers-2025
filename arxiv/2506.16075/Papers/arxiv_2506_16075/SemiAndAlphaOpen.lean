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

public import PaperLib.Topology.GeneralizedOpen.AOpen
public import PaperLib.Topology.GeneralizedOpen.CSet
public import PaperLib.Topology.GeneralizedOpen.GeneralizedClosed
public import PaperLib.Topology.Sets.RegularClosed

/-!
# Semi-Open Sets, Semi-Closure, Semi-Interior, and $\alpha$-Open Sets

This module interfaces Definition 1.1(2),(4), the $s$-closure and $s$-interior operators, and the
semi-closed / $\alpha$-closed implications in Remark 1.4 of Neeraj Kumar Tomar, M. C. Sharma, and
Amit Ujlayan, *H\*-Normal Spaces and Some Related Functions* (`arXiv:2506.16075v2`).

The canonical carriers `TopologicalSpace.IsSemiOpen`, `TopologicalSpace.IsSemiClosed`,
`TopologicalSpace.semiClosure`, `TopologicalSpace.semiInterior`, `TopologicalSpace.IsAlphaOpen`,
and `TopologicalSpace.IsAlphaClosed` are imported directly from
`PaperLib.Topology.GeneralizedOpen.AOpen`. This module provides supplementary complement,
regularity, and closure/interior helper lemmas used in the rest of the formalization.

## Main declarations

- `Papers.arxiv_2506_16075.isSemiOpen_compl_iff`,
  `Papers.arxiv_2506_16075.isSemiClosed_compl_iff`,
  `Papers.arxiv_2506_16075.isSemiClosed_empty`,
  `Papers.arxiv_2506_16075.isSemiClosed_univ`
- `Papers.arxiv_2506_16075.isSemiClosed_of_isRegularOpen`,
  `Papers.arxiv_2506_16075.isSemiOpen_of_isRegularClosed`
- `Papers.arxiv_2506_16075.semiClosure_subset_closure`,
  `Papers.arxiv_2506_16075.semiClosure_eq_of_isSemiClosed`,
  `Papers.arxiv_2506_16075.interior_subset_semiInterior`
- `Papers.arxiv_2506_16075.isAlphaClosed_iff_closure_interior_closure_subset`,
  `Papers.arxiv_2506_16075.isAlphaOpen_compl_iff`,
  `Papers.arxiv_2506_16075.isAlphaClosed_compl_iff`

## Source correspondence

- `arXiv:2506.16075v2`, Section 1, Definition 1.1(2),(4) (`main.tex` lines 119, 121, 134, 144,
  149): canonical carriers `TopologicalSpace.IsSemiOpen`, `TopologicalSpace.IsSemiClosed`,
  `TopologicalSpace.semiClosure`, `TopologicalSpace.semiInterior`, `TopologicalSpace.IsAlphaOpen`,
  `TopologicalSpace.IsAlphaClosed`.
- `arXiv:2506.16075v2`, Section 1, Remark 1.4 (`main.tex` lines 199–204):
  `IsClosed.isAlphaClosed`, `TopologicalSpace.IsAlphaClosed.isSemiClosed`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section SemiAndAlphaHelpers

variable {X : Type*} [TopologicalSpace X]

/-- A complement $s^c$ is semi-open if and only if $s$ is semi-closed. -/
theorem isSemiOpen_compl_iff {s : Set X} : IsSemiOpen sᶜ ↔ IsSemiClosed s :=
  isSemiClosed_iff.symm

/-- A complement $s^c$ is semi-closed if and only if $s$ is semi-open. -/
theorem isSemiClosed_compl_iff {s : Set X} : IsSemiClosed sᶜ ↔ IsSemiOpen s := by
  rw [isSemiClosed_iff, compl_compl]

/-- Every regular open subset of a topological space is semi-closed. -/
theorem isSemiClosed_of_isRegularOpen {s : Set X} (hs : IsRegularOpen s) : IsSemiClosed s :=
  isSemiClosed_iff_interior_closure_subset.mpr hs.interior_closure.subset

/-- Every regular closed subset of a topological space is semi-open. -/
theorem isSemiOpen_of_isRegularClosed {s : Set X} (hs : IsRegularClosed s) : IsSemiOpen s :=
  isSemiOpen_iff.mpr (isRegularClosed_iff.mp hs).symm.subset

/-- The empty subset of a topological space is semi-closed. -/
theorem isSemiClosed_empty : IsSemiClosed (∅ : Set X) :=
  IsClosed.isSemiClosed isClosed_empty

/-- The whole space `Set.univ` is semi-closed. -/
theorem isSemiClosed_univ : IsSemiClosed (Set.univ : Set X) :=
  IsClosed.isSemiClosed isClosed_univ

/-- The semi-closure of $A$ is contained in the topological closure $\overline{A}$. -/
theorem semiClosure_subset_closure {A : Set X} : semiClosure A ⊆ closure A :=
  semiClosure_minimal subset_closure (IsClosed.isSemiClosed isClosed_closure)

/-- If $A \subseteq X$ is semi-closed, then $s\text{-}\mathrm{cl}(A) = A$. -/
theorem semiClosure_eq_of_isSemiClosed {A : Set X} (hA : IsSemiClosed A) : semiClosure A = A :=
  Subset.antisymm (semiClosure_minimal Subset.rfl hA) subset_semiClosure

/-- The topological interior $\mathrm{int}(A)$ is contained in $s\text{-}\mathrm{int}(A)$. -/
theorem interior_subset_semiInterior {A : Set X} : interior A ⊆ semiInterior A :=
  semiInterior_maximal interior_subset (IsOpen.isSemiOpen isOpen_interior)

/-- A subset $s \subseteq X$ is $\alpha$-closed if and only if
$\overline{\mathrm{int}(\overline{s})} \subseteq s$. -/
theorem isAlphaClosed_iff_closure_interior_closure_subset {s : Set X} :
    IsAlphaClosed s ↔ closure (interior (closure s)) ⊆ s := by
  rw [isAlphaClosed_iff, isAlphaOpen_iff, interior_compl, closure_compl, interior_compl,
    compl_subset_compl]

/-- A complement $s^c$ is $\alpha$-open if and only if $s$ is $\alpha$-closed. -/
theorem isAlphaOpen_compl_iff {s : Set X} : IsAlphaOpen sᶜ ↔ IsAlphaClosed s :=
  isAlphaClosed_iff.symm

/-- A complement $s^c$ is $\alpha$-closed if and only if $s$ is $\alpha$-open. -/
theorem isAlphaClosed_compl_iff {s : Set X} : IsAlphaClosed sᶜ ↔ IsAlphaOpen s := by
  rw [isAlphaClosed_iff, compl_compl]

end SemiAndAlphaHelpers

end Papers.arxiv_2506_16075
