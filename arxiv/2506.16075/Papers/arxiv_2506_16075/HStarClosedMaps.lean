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

public import Papers.arxiv_2506_16075.HStarFunctions

/-!
# Extensions of $H^*$-Closed and $H^*$-$gH^*$-Continuous Functions

This module formalizes Section 3 of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan,
*H\*-Normal Spaces and Some Related Functions* (`arXiv:2506.16075v2`):

1. **Generalized closed and continuous map classes (Definition 3.1)**:
   `IsHStarClosedMap`, `IsHStarGClosedMap`, `IsGHStarClosedMap`, `IsQuasiHStarClosed`,
   `IsHStarHStarGClosed`, `IsHStarGHStarClosed`, `IsAlmostGHStarClosed`,
   `IsHStarGHStarContinuous`, and `IsHStarIrresolute`.
2. **Characterization and image preservation for $H^*$-$gH^*$-closed maps
   (Lemma 3.4 and Theorem 3.5)**:
   `isHStarGHStarClosed_iff` and `IsHStarGHStarClosed.image_isGHStarClosed_of_continuous`.
3. **Composition and cancellation theorems (Theorems 3.2, 3.3, 3.11, and 3.12)**:
   `IsHStarGHStarClosed.comp_of_continuous`, `IsHStarGHStarClosed.comp_of_stronglyHStarClosed`,
   `IsHStarGHStarClosed.comp_of_quasiHStarClosed`,
   `IsHStarGHStarClosed.of_comp_surjective_isHStarIrresolute`,
   `IsHStarGHStarClosed.of_comp_isOpenMap_bijective_isHStarGHStarContinuous`, and
   `IsHStarGHStarClosed.of_comp_isClosedMap_injective_isHStarGHStarContinuous`.
4. **$H^*$-$gH^*$-continuity, equivalence with $H^*$-irresoluteness, and preimage preservation
   (Remark 3.6, Theorems 3.7, 3.8, 3.10, and Corollary 3.9)**:
   `IsHStarIrresolute.isHStarGHStarContinuous`,
   `isHStarGHStarContinuous_iff_isHStarIrresolute`,
   `isHStarGHStarContinuous_iff_preimage_isGHStarOpen`,
   `IsHStarGHStarContinuous.preimage_isGHStarClosed`,
   `IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isClosedMap`,
   `IsHStarIrresolute.preimage_isGHStarClosed_of_isClosedMap`, and
   `IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isOpenMap_bijective`.

## Main declarations

- `Papers.arxiv_2506_16075.IsHStarClosedMap`, `Papers.arxiv_2506_16075.IsHStarGClosedMap`,
  `Papers.arxiv_2506_16075.IsGHStarClosedMap`, `Papers.arxiv_2506_16075.IsQuasiHStarClosed`,
  `Papers.arxiv_2506_16075.IsHStarHStarGClosed`,
  `Papers.arxiv_2506_16075.IsHStarGHStarClosed`,
  `Papers.arxiv_2506_16075.IsAlmostGHStarClosed`,
  `Papers.arxiv_2506_16075.IsHStarGHStarContinuous`,
  `Papers.arxiv_2506_16075.IsHStarIrresolute`
- `Papers.arxiv_2506_16075.isHStarGHStarClosed_iff`
- `Papers.arxiv_2506_16075.IsHStarGHStarClosed.image_isGHStarClosed_of_continuous`
- `Papers.arxiv_2506_16075.IsHStarGHStarClosed.comp_of_continuous`,
  `Papers.arxiv_2506_16075.IsHStarGHStarClosed.comp_of_stronglyHStarClosed`,
  `Papers.arxiv_2506_16075.IsHStarGHStarClosed.comp_of_quasiHStarClosed`,
  `Papers.arxiv_2506_16075.IsHStarGHStarClosed.of_comp_surjective_isHStarIrresolute`
- `Papers.arxiv_2506_16075.IsHStarIrresolute.isHStarGHStarContinuous`,
  `Papers.arxiv_2506_16075.isHStarGHStarContinuous_iff_isHStarIrresolute`,
  `Papers.arxiv_2506_16075.isHStarGHStarContinuous_iff_preimage_isGHStarOpen`,
  `Papers.arxiv_2506_16075.IsHStarGHStarContinuous.preimage_isGHStarClosed`,
  `Papers.arxiv_2506_16075.IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isClosedMap`,
  `Papers.arxiv_2506_16075.IsHStarIrresolute.preimage_isGHStarClosed_of_isClosedMap`,
  `Papers.arxiv_2506_16075.IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isOpenMap_bijective`
- `Papers.arxiv_2506_16075.IsHStarGHStarClosed.`
  `of_comp_isOpenMap_bijective_isHStarGHStarContinuous`,
  `Papers.arxiv_2506_16075.IsHStarGHStarClosed.`
  `of_comp_isClosedMap_injective_isHStarGHStarContinuous`

## Source correspondence

- `arXiv:2506.16075v2`, Section 3, Definition 3.1(1)–(9) (`main.tex` lines 488–500):
  `IsHStarClosedMap`, `IsHStarGClosedMap`, `IsGHStarClosedMap`, `IsQuasiHStarClosed`,
  `IsHStarHStarGClosed`, `IsHStarGHStarClosed`, `IsAlmostGHStarClosed`,
  `IsHStarGHStarContinuous`, `IsHStarIrresolute`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.2(1)–(3) (`main.tex` lines 502–511):
  `IsHStarGHStarClosed.comp_of_continuous`, `IsHStarGHStarClosed.comp_of_stronglyHStarClosed`,
  `IsHStarGHStarClosed.comp_of_quasiHStarClosed`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.3 (`main.tex` lines 514–524):
  `IsHStarGHStarClosed.of_comp_surjective_isHStarIrresolute`.
- `arXiv:2506.16075v2`, Section 3, Lemma 3.4 (`main.tex` lines 529–537):
  `isHStarGHStarClosed_iff`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.5 (`main.tex` lines 541–555):
  `IsHStarGHStarClosed.image_isGHStarClosed_of_continuous`.
- `arXiv:2506.16075v2`, Section 3, Remark 3.6 (`main.tex` lines 558–559):
  `IsHStarIrresolute.isHStarGHStarContinuous`,
  `isHStarGHStarContinuous_iff_isHStarIrresolute`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.7 (`main.tex` lines 562–563):
  `isHStarGHStarContinuous_iff_preimage_isGHStarOpen`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.8 (`main.tex` lines 565–583):
  `IsHStarGHStarContinuous.preimage_isGHStarClosed`.
- `arXiv:2506.16075v2`, Section 3, Corollary 3.9 (`main.tex` lines 587–588):
  `IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isClosedMap`,
  `IsHStarIrresolute.preimage_isGHStarClosed_of_isClosedMap`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.10 (`main.tex` lines 592–613):
  `IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isOpenMap_bijective`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.11 (`main.tex` lines 616–631):
  `IsHStarGHStarClosed.of_comp_isOpenMap_bijective_isHStarGHStarContinuous`.
- `arXiv:2506.16075v2`, Section 3, Theorem 3.12 (`main.tex` lines 634–645):
  `IsHStarGHStarClosed.of_comp_isClosedMap_injective_isHStarGHStarContinuous`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $\phi : X \to Y$ is **$H^*$-closed** if $\phi(D)$ is $H^*$-closed in $Y$ for every
closed set $D \subseteq X$. -/
def IsHStarClosedMap (φ : X → Y) : Prop :=
  ∀ D : Set X, IsClosed D → IsHStarClosed (φ '' D)

lemma isHStarClosedMap_def (φ : X → Y) :
    IsHStarClosedMap φ = (∀ D : Set X, IsClosed D → IsHStarClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isHStarClosedMap_iff {φ : X → Y} :
    IsHStarClosedMap φ ↔ ∀ D : Set X, IsClosed D → IsHStarClosed (φ '' D) := by rfl

/-- A function $\phi : X \to Y$ is **$H^*g$-closed** if $\phi(D)$ is $H^*g$-closed in $Y$ for
every closed set $D \subseteq X$. -/
def IsHStarGClosedMap (φ : X → Y) : Prop :=
  ∀ D : Set X, IsClosed D → IsHStarGClosed (φ '' D)

lemma isHStarGClosedMap_def (φ : X → Y) :
    IsHStarGClosedMap φ = (∀ D : Set X, IsClosed D → IsHStarGClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isHStarGClosedMap_iff {φ : X → Y} :
    IsHStarGClosedMap φ ↔ ∀ D : Set X, IsClosed D → IsHStarGClosed (φ '' D) := by rfl

/-- A function $\phi : X \to Y$ is **$gH^*$-closed** if $\phi(D)$ is $gH^*$-closed in $Y$ for
every closed set $D \subseteq X$. -/
def IsGHStarClosedMap (φ : X → Y) : Prop :=
  ∀ D : Set X, IsClosed D → IsGHStarClosed (φ '' D)

lemma isGHStarClosedMap_def (φ : X → Y) :
    IsGHStarClosedMap φ = (∀ D : Set X, IsClosed D → IsGHStarClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isGHStarClosedMap_iff {φ : X → Y} :
    IsGHStarClosedMap φ ↔ ∀ D : Set X, IsClosed D → IsGHStarClosed (φ '' D) := by rfl

/-- A function $\phi : X \to Y$ is **quasi $H^*$-closed** if $\phi(D)$ is closed in $Y$ for every
$H^*$-closed set $D \subseteq X$. -/
def IsQuasiHStarClosed (φ : X → Y) : Prop :=
  ∀ D : Set X, IsHStarClosed D → IsClosed (φ '' D)

lemma isQuasiHStarClosed_def (φ : X → Y) :
    IsQuasiHStarClosed φ = (∀ D : Set X, IsHStarClosed D → IsClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isQuasiHStarClosed_iff {φ : X → Y} :
    IsQuasiHStarClosed φ ↔ ∀ D : Set X, IsHStarClosed D → IsClosed (φ '' D) := by rfl

/-- A function $\phi : X \to Y$ is **$H^*$-$H^*g$-closed** if $\phi(D)$ is $H^*g$-closed in $Y$ for
every $H^*$-closed set $D \subseteq X$. -/
def IsHStarHStarGClosed (φ : X → Y) : Prop :=
  ∀ D : Set X, IsHStarClosed D → IsHStarGClosed (φ '' D)

lemma isHStarHStarGClosed_def (φ : X → Y) :
    IsHStarHStarGClosed φ = (∀ D : Set X, IsHStarClosed D → IsHStarGClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isHStarHStarGClosed_iff {φ : X → Y} :
    IsHStarHStarGClosed φ ↔ ∀ D : Set X, IsHStarClosed D → IsHStarGClosed (φ '' D) := by rfl

/-- A function $\phi : X \to Y$ is **$H^*$-$gH^*$-closed** if $\phi(D)$ is $gH^*$-closed in $Y$ for
every $H^*$-closed set $D \subseteq X$. -/
def IsHStarGHStarClosed (φ : X → Y) : Prop :=
  ∀ D : Set X, IsHStarClosed D → IsGHStarClosed (φ '' D)

lemma isHStarGHStarClosed_def (φ : X → Y) :
    IsHStarGHStarClosed φ = (∀ D : Set X, IsHStarClosed D → IsGHStarClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isHStarGHStarClosed_iff_forall {φ : X → Y} :
    IsHStarGHStarClosed φ ↔ ∀ D : Set X, IsHStarClosed D → IsGHStarClosed (φ '' D) := by rfl

/-- A function $\phi : X \to Y$ is **almost $gH^*$-closed** if $\phi(D)$ is $gH^*$-closed in $Y$
for every regular closed set $D \subseteq X$. -/
def IsAlmostGHStarClosed (φ : X → Y) : Prop :=
  ∀ D : Set X, IsRegularClosed D → IsGHStarClosed (φ '' D)

lemma isAlmostGHStarClosed_def (φ : X → Y) :
    IsAlmostGHStarClosed φ = (∀ D : Set X, IsRegularClosed D → IsGHStarClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isAlmostGHStarClosed_iff_forall {φ : X → Y} :
    IsAlmostGHStarClosed φ ↔ ∀ D : Set X, IsRegularClosed D → IsGHStarClosed (φ '' D) := by rfl

/-- A function $\phi : X \to Y$ is **$H^*$-$gH^*$-continuous** if $\phi^{-1}(K)$ is $gH^*$-closed
in $X$ for every $H^*$-closed set $K \subseteq Y$. -/
def IsHStarGHStarContinuous (φ : X → Y) : Prop :=
  ∀ K : Set Y, IsHStarClosed K → IsGHStarClosed (φ ⁻¹' K)

lemma isHStarGHStarContinuous_def (φ : X → Y) :
    IsHStarGHStarContinuous φ = (∀ K : Set Y, IsHStarClosed K → IsGHStarClosed (φ ⁻¹' K)) := by
  rfl

@[simp, grind =] lemma isHStarGHStarContinuous_iff {φ : X → Y} :
    IsHStarGHStarContinuous φ ↔ ∀ K : Set Y, IsHStarClosed K → IsGHStarClosed (φ ⁻¹' K) := by rfl

/-- A function $\phi : X \to Y$ is **$H^*$-irresolute** if $\phi^{-1}(V)$ is $H^*$-open in $X$ for
every $H^*$-open set $V \subseteq Y$. -/
def IsHStarIrresolute (φ : X → Y) : Prop :=
  ∀ V : Set Y, IsHStarOpen V → IsHStarOpen (φ ⁻¹' V)

lemma isHStarIrresolute_def (φ : X → Y) :
    IsHStarIrresolute φ = (∀ V : Set Y, IsHStarOpen V → IsHStarOpen (φ ⁻¹' V)) := by rfl

@[simp, grind =] lemma isHStarIrresolute_iff {φ : X → Y} :
    IsHStarIrresolute φ ↔ ∀ V : Set Y, IsHStarOpen V → IsHStarOpen (φ ⁻¹' V) := by rfl

end Definitions

section Properties

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A mapping $\phi : X \to Y$ is $H^*$-$gH^*$-closed if and only if for every subset
$E \subseteq Y$ and every $H^*$-open set $Q \subseteq X$ containing $\phi^{-1}(E)$, there exists a
$gH^*$-open set $S \subseteq Y$ with $E \subseteq S$ and $\phi^{-1}(S) \subseteq Q$ (Lemma 3.4). -/
theorem isHStarGHStarClosed_iff {φ : X → Y} :
    IsHStarGHStarClosed φ ↔
      ∀ (E : Set Y) (Q : Set X), φ ⁻¹' E ⊆ Q → IsHStarOpen Q →
        ∃ S : Set Y, IsGHStarOpen S ∧ E ⊆ S ∧ φ ⁻¹' S ⊆ Q := by
  constructor
  · intro hφ E Q hEQ hQ
    refine ⟨(φ '' Qᶜ)ᶜ, isGHStarOpen_compl_iff.mpr (hφ Qᶜ (isHStarOpen_iff.mp hQ)), ?_, ?_⟩
    · rintro y hyE ⟨x, hxQ, rfl⟩
      exact hxQ (hEQ hyE)
    · intro x hxS
      by_contra hxQ
      exact hxS ⟨x, hxQ, rfl⟩
  · intro h W hW
    have hpre : φ ⁻¹' (φ '' W)ᶜ ⊆ Wᶜ := fun x hx hxW ↦ hx ⟨x, hxW, rfl⟩
    obtain ⟨S, hS, hES, hSW⟩ := h (φ '' W)ᶜ Wᶜ hpre (isHStarOpen_compl_iff.mpr hW)
    have hEq : φ '' W = Sᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨x, hxW, rfl⟩ hyS
        exact hSW hyS hxW
      · intro y hyS
        by_contra hyW
        exact hyS (hES hyW)
    rw [hEq]
    exact isGHStarOpen_iff.mp hS

/-- If $\phi : X \to Y$ is continuous and $H^*$-$gH^*$-closed, then $\phi(N)$ is $gH^*$-closed in
$Y$ for every $gH^*$-closed subset $N \subseteq X$ (Theorem 3.5). -/
theorem IsHStarGHStarClosed.image_isGHStarClosed_of_continuous {φ : X → Y}
    (hφ : IsHStarGHStarClosed φ) (hcont : Continuous φ) {N : Set X} (hN : IsGHStarClosed N) :
    IsGHStarClosed (φ '' N) := by
  refine isGHStarClosed_iff_isHStarClosed.mpr (isHStarGClosed_iff_isHStarClosed.mp ?_)
  refine isHStarGClosed_iff.mpr fun S hNS hS ↦ ?_
  have hpre_sub : N ⊆ φ ⁻¹' S := image_subset_iff.mp hNS
  have hcl_sub : hStarClosure N ⊆ φ ⁻¹' S :=
    isGHStarClosed_iff.mp hN (φ ⁻¹' S) hpre_sub (IsOpen.isHStarOpen (hS.preimage hcont))
  have him_sub : φ '' hStarClosure N ⊆ S := image_subset_iff.mpr hcl_sub
  have him_hclosed : IsHStarClosed (φ '' hStarClosure N) :=
    isGHStarClosed_iff_isHStarClosed.mp (hφ (hStarClosure N) isHStarClosed_hStarClosure)
  exact (hStarClosure_minimal (image_mono subset_hStarClosure) him_hclosed).trans him_sub

/-- Composition of an $H^*$-$gH^*$-closed map with a continuous $H^*$-$gH^*$-closed map is
$H^*$-$gH^*$-closed (Theorem 3.2(1)). -/
theorem IsHStarGHStarClosed.comp_of_continuous {φ : X → Y} {ψ : Y → Z}
    (hφ : IsHStarGHStarClosed φ) (hψ : IsHStarGHStarClosed ψ) (hψ_cont : Continuous ψ) :
    IsHStarGHStarClosed (ψ ∘ φ) := by
  intro D hD
  rw [image_comp]
  exact hψ.image_isGHStarClosed_of_continuous hψ_cont (hφ D hD)

/-- Composition of a strongly $H^*$-closed map with an $H^*$-$gH^*$-closed map is
$H^*$-$gH^*$-closed (Theorem 3.2(2)). -/
theorem IsHStarGHStarClosed.comp_of_stronglyHStarClosed {φ : X → Y} {ψ : Y → Z}
    (hφ : IsStronglyHStarClosed φ) (hψ : IsHStarGHStarClosed ψ) :
    IsHStarGHStarClosed (ψ ∘ φ) := by
  intro D hD
  rw [image_comp]
  exact hψ (φ '' D) (isStronglyHStarClosed_iff_forall.mp hφ D hD)

/-- Composition of a quasi $H^*$-closed map with a $gH^*$-closed map is $H^*$-$gH^*$-closed
(Theorem 3.2(3)). -/
theorem IsHStarGHStarClosed.comp_of_quasiHStarClosed {φ : X → Y} {ψ : Y → Z}
    (hφ : IsQuasiHStarClosed φ) (hψ : IsGHStarClosedMap ψ) : IsHStarGHStarClosed (ψ ∘ φ) := by
  intro D hD
  rw [image_comp]
  exact hψ (φ '' D) (hφ D hD)

/-- If $\psi \circ \phi : X \to Z$ is $H^*$-$gH^*$-closed and $\phi : X \to Y$ is an
$H^*$-irresolute surjection, then $\psi : Y \to Z$ is $H^*$-$gH^*$-closed (Theorem 3.3). -/
theorem IsHStarGHStarClosed.of_comp_surjective_isHStarIrresolute {φ : X → Y} {ψ : Y → Z}
    (hcomp : IsHStarGHStarClosed (ψ ∘ φ)) (hirr : IsHStarIrresolute φ)
    (hsurj : Function.Surjective φ) : IsHStarGHStarClosed ψ := by
  intro K hK
  have hpre : IsHStarClosed (φ ⁻¹' K) := by
    have h := isHStarClosed_compl_iff.mpr (hirr Kᶜ (isHStarOpen_compl_iff.mpr hK))
    simpa only [preimage_compl, compl_compl] using h
  have him : (ψ ∘ φ) '' (φ ⁻¹' K) = ψ '' K := by
    rw [image_comp, hsurj.image_preimage]
  exact him ▸ hcomp (φ ⁻¹' K) hpre

/-- Every $H^*$-irresolute function is $H^*$-$gH^*$-continuous (Remark 3.6). -/
theorem IsHStarIrresolute.isHStarGHStarContinuous {φ : X → Y} (hφ : IsHStarIrresolute φ) :
    IsHStarGHStarContinuous φ := by
  intro K hK
  have hopen : IsHStarOpen (φ ⁻¹' Kᶜ) := hφ Kᶜ (isHStarOpen_compl_iff.mpr hK)
  have hcl : IsHStarClosed (φ ⁻¹' K) := by
    simpa only [preimage_compl, compl_compl] using isHStarClosed_compl_iff.mpr hopen
  exact hcl.isGHStarClosed

/-- A mapping $\phi : X \to Y$ is $H^*$-$gH^*$-continuous if and only if it is $H^*$-irresolute
(Remark 3.6). -/
theorem isHStarGHStarContinuous_iff_isHStarIrresolute {φ : X → Y} :
    IsHStarGHStarContinuous φ ↔ IsHStarIrresolute φ := by
  refine ⟨fun h V hV ↦ ?_, IsHStarIrresolute.isHStarGHStarContinuous⟩
  have hclosed : IsHStarClosed (φ ⁻¹' Vᶜ) :=
    isGHStarClosed_iff_isHStarClosed.mp (h Vᶜ (isHStarOpen_iff.mp hV))
  simpa only [preimage_compl, compl_compl] using isHStarOpen_compl_iff.mpr hclosed

/-- A mapping $\phi : X \to Y$ is $H^*$-$gH^*$-continuous if and only if $\phi^{-1}(S)$ is
$gH^*$-open in $X$ for every $S \in H^*O(Y)$ (Theorem 3.7). -/
theorem isHStarGHStarContinuous_iff_preimage_isGHStarOpen {φ : X → Y} :
    IsHStarGHStarContinuous φ ↔ ∀ S : Set Y, IsHStarOpen S → IsGHStarOpen (φ ⁻¹' S) := by
  refine ⟨fun h S hS ↦ isGHStarOpen_iff.mpr (h Sᶜ (isHStarOpen_iff.mp hS)), fun h K hK ↦ ?_⟩
  have hcl : IsGHStarClosed (φ ⁻¹' K) := by
    simpa only [preimage_compl, compl_compl] using
      isGHStarClosed_compl_iff.mpr (h Kᶜ (isHStarOpen_compl_iff.mpr hK))
  exact hcl

/-- If $\phi : X \to Y$ is $H^*$-$gH^*$-continuous, then $\phi^{-1}(W)$ is $gH^*$-closed in $X$ for
every $gH^*$-closed subset $W \subseteq Y$ (Theorem 3.8). -/
theorem IsHStarGHStarContinuous.preimage_isGHStarClosed {φ : X → Y}
    (hφ : IsHStarGHStarContinuous φ) {W : Set Y} (hW : IsGHStarClosed W) :
    IsGHStarClosed (φ ⁻¹' W) :=
  hφ W (isGHStarClosed_iff_isHStarClosed.mp hW)

/-- If $\phi : X \to Y$ is closed and $H^*$-$gH^*$-continuous, then $\phi^{-1}(W)$ is $gH^*$-closed
in $X$ for every $gH^*$-closed subset $W \subseteq Y$. -/
theorem IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isClosedMap {φ : X → Y}
    (hφ : IsHStarGHStarContinuous φ) (hclosed : IsClosedMap φ) {W : Set Y}
    (hW : IsGHStarClosed W) : IsGHStarClosed (φ ⁻¹' W) := by
  refine isGHStarClosed_iff_isHStarClosed.mpr (isHStarGClosed_iff_isHStarClosed.mp ?_)
  refine isHStarGClosed_iff.mpr fun Q hWQ hQ ↦ ?_
  let S : Set Y := (φ '' Qᶜ)ᶜ
  have hS_open : IsOpen S := (hclosed Qᶜ hQ.isClosed_compl).isOpen_compl
  have hWS : W ⊆ S := by
    rintro y hyW ⟨x, hxQ, rfl⟩
    exact hxQ (hWQ hyW)
  have hSQ : φ ⁻¹' S ⊆ Q := by
    intro x hxS
    by_contra hxQ
    exact hxS ⟨x, hxQ, rfl⟩
  have hclW_S : hStarClosure W ⊆ S :=
    isGHStarClosed_iff.mp hW S hWS (IsOpen.isHStarOpen hS_open)
  have hpre_hclW : IsHStarClosed (φ ⁻¹' hStarClosure W) :=
    isGHStarClosed_iff_isHStarClosed.mp (hφ (hStarClosure W) isHStarClosed_hStarClosure)
  have hsub : φ ⁻¹' W ⊆ φ ⁻¹' hStarClosure W := preimage_mono subset_hStarClosure
  exact (hStarClosure_minimal hsub hpre_hclW).trans ((preimage_mono hclW_S).trans hSQ)

/-- If $\phi : X \to Y$ is closed and $H^*$-irresolute, then $\phi^{-1}(W)$ is $gH^*$-closed in $X$
for every $gH^*$-closed subset $W \subseteq Y$ (Corollary 3.9). -/
theorem IsHStarIrresolute.preimage_isGHStarClosed_of_isClosedMap {φ : X → Y}
    (hφ : IsHStarIrresolute φ) (hclosed : IsClosedMap φ) {W : Set Y} (hW : IsGHStarClosed W) :
    IsGHStarClosed (φ ⁻¹' W) :=
  hφ.isHStarGHStarContinuous.preimage_isGHStarClosed_of_isClosedMap hclosed hW

/-- If $\phi : X \to Y$ is open, bijective, and $H^*$-$gH^*$-continuous, then $\phi^{-1}(W)$ is
$gH^*$-closed in $X$ for every $gH^*$-closed subset $W \subseteq Y$ (Theorem 3.10). -/
theorem IsHStarGHStarContinuous.preimage_isGHStarClosed_of_isOpenMap_bijective {φ : X → Y}
    (hφ : IsHStarGHStarContinuous φ) (hopen : IsOpenMap φ) (hbij : Function.Bijective φ)
    {W : Set Y} (hW : IsGHStarClosed W) : IsGHStarClosed (φ ⁻¹' W) := by
  refine isGHStarClosed_iff_isHStarClosed.mpr (isHStarGClosed_iff_isHStarClosed.mp ?_)
  refine isHStarGClosed_iff.mpr fun Q hWQ hQ ↦ ?_
  have hW_sub : W ⊆ φ '' Q := by
    rw [← hbij.surjective.image_preimage W]
    exact image_mono hWQ
  have hclW_sub : hStarClosure W ⊆ φ '' Q :=
    isGHStarClosed_iff.mp hW (φ '' Q) hW_sub (IsOpen.isHStarOpen (hopen Q hQ))
  have hpre_hclW : IsHStarClosed (φ ⁻¹' hStarClosure W) :=
    isGHStarClosed_iff_isHStarClosed.mp (hφ (hStarClosure W) isHStarClosed_hStarClosure)
  have hsub : φ ⁻¹' W ⊆ φ ⁻¹' hStarClosure W := preimage_mono subset_hStarClosure
  have hpre_sub : φ ⁻¹' hStarClosure W ⊆ Q := by
    calc
      φ ⁻¹' hStarClosure W ⊆ φ ⁻¹' (φ '' Q) := preimage_mono hclW_sub
      _ = Q := hbij.injective.preimage_image Q
  exact (hStarClosure_minimal hsub hpre_hclW).trans hpre_sub

/-- If $\psi \circ \phi : X \to Z$ is $H^*$-$gH^*$-closed and $\psi : Y \to Z$ is open, bijective,
and $H^*$-$gH^*$-continuous, then $\phi : X \to Y$ is $H^*$-$gH^*$-closed (Theorem 3.11). -/
theorem IsHStarGHStarClosed.of_comp_isOpenMap_bijective_isHStarGHStarContinuous
    {φ : X → Y} {ψ : Y → Z} (hcomp : IsHStarGHStarClosed (ψ ∘ φ))
    (hopen : IsOpenMap ψ) (hbij : Function.Bijective ψ) (hψ : IsHStarGHStarContinuous ψ) :
    IsHStarGHStarClosed φ := by
  intro W hW
  have him : IsGHStarClosed ((ψ ∘ φ) '' W) := hcomp W hW
  have hpre : ψ ⁻¹' ((ψ ∘ φ) '' W) = φ '' W := by
    rw [image_comp, hbij.injective.preimage_image]
  exact hpre ▸ hψ.preimage_isGHStarClosed_of_isOpenMap_bijective hopen hbij him

/-- If $\psi \circ \phi : X \to Z$ is $H^*$-$gH^*$-closed and $\psi : Y \to Z$ is a closed,
$H^*$-$gH^*$-continuous injection, then $\phi : X \to Y$ is $H^*$-$gH^*$-closed
(Theorem 3.12). -/
theorem IsHStarGHStarClosed.of_comp_isClosedMap_injective_isHStarGHStarContinuous
    {φ : X → Y} {ψ : Y → Z} (hcomp : IsHStarGHStarClosed (ψ ∘ φ))
    (hclosed : IsClosedMap ψ) (hinj : Function.Injective ψ) (hψ : IsHStarGHStarContinuous ψ) :
    IsHStarGHStarClosed φ := by
  intro W hW
  have him : IsGHStarClosed ((ψ ∘ φ) '' W) := hcomp W hW
  have hpre : ψ ⁻¹' ((ψ ∘ φ) '' W) = φ '' W := by
    rw [image_comp, hinj.preimage_image]
  exact hpre ▸ hψ.preimage_isGHStarClosed_of_isClosedMap hclosed him

end Properties

end Papers.arxiv_2506_16075
