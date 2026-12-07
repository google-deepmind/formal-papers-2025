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

public import Papers.arxiv_2506_16075.HStarClosed
public import Papers.arxiv_2506_16075.HStarNormal

/-!
# Functions Associated with $H^*$-Normal Spaces

This module formalizes Section 2 of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan,
*H\*-Normal Spaces and Some Related Functions* (`arXiv:2506.16075v2`):

1. **Map classes (Definition 2.1)**: `IsRMap`, `IsCompletelyContinuous`, `IsRCContinuous`,
   `IsStronglyHStarOpen`, `IsStronglyHStarClosed`, `IsHStarNhds`, and
   `IsAlmostHStarIrresolute`.
2. **Characterization of strongly $H^*$-closed maps (`isStronglyHStarClosed_iff`, Theorem 2.2)**:
   $\phi : X \to Y$ is strongly $H^*$-closed if and only if for every $D \subseteq Y$ and every
   $H^*$-open $Q \supseteq \phi^{-1}(D)$ there exists an $H^*$-open $S \supseteq D$ with
   $\phi^{-1}(S) \subseteq Q$.
3. **Characterizations of almost $H^*$-irresolute maps (Lemma 2.3 and Theorem 2.4)**:
   `isAlmostHStarIrresolute_iff_subset_hStarInterior_hStarClosure` and
   `isAlmostHStarIrresolute_iff_image_hStarClosure_subset`.
4. **Preservation of $H^*$-normality (Theorem 2.6)**:
   `IsHStarNormalSpace.of_continuous_stronglyHStarClosed` proves that continuous, strongly
   $H^*$-closed surjective images of $H^*$-normal spaces are $H^*$-normal. Theorem 2.5 is false
   as stated; a finite counterexample refuting it under all standing hypotheses is formalized in
   `Papers.arxiv_2506_16075.HStarFunctionCounterexample`.
5. **Characterization of almost $H^*g$-closed maps (`isAlmostHStarGClosed_iff`, Theorem 2.7)**:
   $\phi : X \to Y$ is almost $H^*g$-closed if and only if for every $T \subseteq Y$ and every
   regular open $Q \supseteq \phi^{-1}(T)$ there exists an $H^*g$-open $R \supseteq T$ with
   $\phi^{-1}(R) \subseteq Q$ (holding even without the source paper's surjectivity hypothesis).

## Main declarations

- `Papers.arxiv_2506_16075.IsRMap`, `Papers.arxiv_2506_16075.IsCompletelyContinuous`,
  `Papers.arxiv_2506_16075.IsRCContinuous`, `Papers.arxiv_2506_16075.IsStronglyHStarOpen`,
  `Papers.arxiv_2506_16075.IsStronglyHStarClosed`, `Papers.arxiv_2506_16075.IsHStarNhds`,
  `Papers.arxiv_2506_16075.IsAlmostHStarIrresolute`,
  `Papers.arxiv_2506_16075.IsAlmostHStarGClosed`
- `Papers.arxiv_2506_16075.isStronglyHStarClosed_iff`
- `Papers.arxiv_2506_16075.isAlmostHStarIrresolute_iff_subset_hStarInterior_hStarClosure`
- `Papers.arxiv_2506_16075.isAlmostHStarIrresolute_iff_image_hStarClosure_subset`
- `Papers.arxiv_2506_16075.IsHStarNormalSpace.of_continuous_stronglyHStarClosed`
- `Papers.arxiv_2506_16075.isAlmostHStarGClosed_iff`

## Source correspondence

- `arXiv:2506.16075v2`, Section 2, Definition 2.1(1)–(6) (`main.tex` lines 316–325):
  `IsRMap`, `IsCompletelyContinuous`, `IsRCContinuous`, `IsStronglyHStarOpen`,
  `IsStronglyHStarClosed`, `IsHStarNhds`, `IsAlmostHStarIrresolute`.
- `arXiv:2506.16075v2`, Section 2, Theorem 2.2 (`main.tex` lines 327–345):
  `isStronglyHStarClosed_iff`.
- `arXiv:2506.16075v2`, Section 2, Lemma 2.3 (`main.tex` lines 347–356):
  `isAlmostHStarIrresolute_iff_subset_hStarInterior_hStarClosure`.
- `arXiv:2506.16075v2`, Section 2, Theorem 2.4 (`main.tex` lines 358–408):
  `isAlmostHStarIrresolute_iff_image_hStarClosure_subset`.
- `arXiv:2506.16075v2`, Section 2, Theorem 2.5 (`main.tex` lines 411–439):
  refuted in `Papers.arxiv_2506_16075.HStarFunctionCounterexample`
  (`not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute`).
- `arXiv:2506.16075v2`, Section 2, Theorem 2.6 (`main.tex` lines 442–458):
  `IsHStarNormalSpace.of_continuous_stronglyHStarClosed`.
- `arXiv:2506.16075v2`, Section 2, Theorem 2.7 (`main.tex` lines 461–484):
  `IsAlmostHStarGClosed`, `isAlmostHStarGClosed_iff`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $\phi : X \to Y$ is an **$R$-map** (Carnahan 1974) if $\phi^{-1}(V)$ is regular
open in $X$ for every regular open set $V \subseteq Y$. -/
def IsRMap (φ : X → Y) : Prop :=
  ∀ V : Set Y, IsRegularOpen V → IsRegularOpen (φ ⁻¹' V)

lemma isRMap_def (φ : X → Y) :
    IsRMap φ = (∀ V : Set Y, IsRegularOpen V → IsRegularOpen (φ ⁻¹' V)) := by rfl

@[simp, grind =] lemma isRMap_iff {φ : X → Y} :
    IsRMap φ ↔ ∀ V : Set Y, IsRegularOpen V → IsRegularOpen (φ ⁻¹' V) := by rfl

/-- A function $\phi : X \to Y$ is **completely continuous** (Arya–Gupta 1974) if $\phi^{-1}(V)$ is
regular open in $X$ for every open set $V \subseteq Y$. -/
def IsCompletelyContinuous (φ : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsRegularOpen (φ ⁻¹' V)

lemma isCompletelyContinuous_def (φ : X → Y) :
    IsCompletelyContinuous φ = (∀ V : Set Y, IsOpen V → IsRegularOpen (φ ⁻¹' V)) := by rfl

@[simp, grind =] lemma isCompletelyContinuous_iff {φ : X → Y} :
    IsCompletelyContinuous φ ↔ ∀ V : Set Y, IsOpen V → IsRegularOpen (φ ⁻¹' V) := by rfl

/-- A function $\phi : X \to Y$ is **$rc$-continuous** (Janković 1985) if $\phi^{-1}(F)$ is
regular closed in $X$ for every regular closed set $F \subseteq Y$. -/
def IsRCContinuous (φ : X → Y) : Prop :=
  ∀ F : Set Y, IsRegularClosed F → IsRegularClosed (φ ⁻¹' F)

lemma isRCContinuous_def (φ : X → Y) :
    IsRCContinuous φ = (∀ F : Set Y, IsRegularClosed F → IsRegularClosed (φ ⁻¹' F)) := by rfl

@[simp, grind =] lemma isRCContinuous_iff {φ : X → Y} :
    IsRCContinuous φ ↔ ∀ F : Set Y, IsRegularClosed F → IsRegularClosed (φ ⁻¹' F) := by rfl

/-- A function $\phi : X \to Y$ is **strongly $H^*$-open** if $\phi(U)$ is $H^*$-open in $Y$ for
every $H^*$-open set $U \subseteq X$. -/
def IsStronglyHStarOpen (φ : X → Y) : Prop :=
  ∀ U : Set X, IsHStarOpen U → IsHStarOpen (φ '' U)

lemma isStronglyHStarOpen_def (φ : X → Y) :
    IsStronglyHStarOpen φ = (∀ U : Set X, IsHStarOpen U → IsHStarOpen (φ '' U)) := by rfl

@[simp, grind =] lemma isStronglyHStarOpen_iff {φ : X → Y} :
    IsStronglyHStarOpen φ ↔ ∀ U : Set X, IsHStarOpen U → IsHStarOpen (φ '' U) := by rfl

/-- A function $\phi : X \to Y$ is **strongly $H^*$-closed** if $\phi(U)$ is $H^*$-closed in $Y$
for every $H^*$-closed set $U \subseteq X$. -/
def IsStronglyHStarClosed (φ : X → Y) : Prop :=
  ∀ U : Set X, IsHStarClosed U → IsHStarClosed (φ '' U)

lemma isStronglyHStarClosed_def (φ : X → Y) :
    IsStronglyHStarClosed φ = (∀ U : Set X, IsHStarClosed U → IsHStarClosed (φ '' U)) := by rfl

@[simp, grind =] lemma isStronglyHStarClosed_iff_forall {φ : X → Y} :
    IsStronglyHStarClosed φ ↔ ∀ U : Set X, IsHStarClosed U → IsHStarClosed (φ '' U) := by rfl

/-- A subset $s \subseteq X$ is an **$H^*$-neighborhood** of $x \in X$ if $x \in U \subseteq s$
for some $H^*$-open set $U \subseteq X$, equivalently $x \in H^*\text{-}\mathrm{int}(s)$. -/
def IsHStarNhds (s : Set X) (x : X) : Prop :=
  x ∈ hStarInterior s

lemma isHStarNhds_def (s : Set X) (x : X) :
    IsHStarNhds s x = (x ∈ hStarInterior s) := by rfl

@[simp, grind =] lemma isHStarNhds_iff {s : Set X} {x : X} :
    IsHStarNhds s x ↔ x ∈ hStarInterior s := by rfl

/-- A subset $s \subseteq X$ is an $H^*$-neighborhood of $x$ if and only if there exists an
$H^*$-open set $U$ with $x \in U \subseteq s$. -/
theorem isHStarNhds_iff_exists {s : Set X} {x : X} :
    IsHStarNhds s x ↔ ∃ U : Set X, IsHStarOpen U ∧ x ∈ U ∧ U ⊆ s :=
  mem_hStarInterior_iff

/-- A function $\phi : X \to Y$ is **almost $H^*$-irresolute** if for every $x \in X$ and every
$H^*$-neighborhood $V$ of $\phi(x)$, $H^*\text{-}\mathrm{cl}(\phi^{-1}(V))$ is an
$H^*$-neighborhood of $x$. -/
def IsAlmostHStarIrresolute (φ : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), IsHStarNhds V (φ x) → IsHStarNhds (hStarClosure (φ ⁻¹' V)) x

lemma isAlmostHStarIrresolute_def (φ : X → Y) :
    IsAlmostHStarIrresolute φ =
      (∀ (x : X) (V : Set Y), IsHStarNhds V (φ x) → IsHStarNhds (hStarClosure (φ ⁻¹' V)) x) := by
  rfl

@[simp, grind =] lemma isAlmostHStarIrresolute_iff {φ : X → Y} :
    IsAlmostHStarIrresolute φ ↔
      ∀ (x : X) (V : Set Y), IsHStarNhds V (φ x) → IsHStarNhds (hStarClosure (φ ⁻¹' V)) x := by
  rfl

/-- A function $\phi : X \to Y$ is **almost $H^*g$-closed** if $\phi(D)$ is $H^*g$-closed in $Y$
for every regular closed set $D \subseteq X$. -/
def IsAlmostHStarGClosed (φ : X → Y) : Prop :=
  ∀ D : Set X, IsRegularClosed D → IsHStarGClosed (φ '' D)

lemma isAlmostHStarGClosed_def (φ : X → Y) :
    IsAlmostHStarGClosed φ = (∀ D : Set X, IsRegularClosed D → IsHStarGClosed (φ '' D)) := by rfl

@[simp, grind =] lemma isAlmostHStarGClosed_iff_forall {φ : X → Y} :
    IsAlmostHStarGClosed φ ↔ ∀ D : Set X, IsRegularClosed D → IsHStarGClosed (φ '' D) := by rfl

end Definitions

section Characterizations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A mapping $\phi : X \to Y$ is strongly $H^*$-closed if and only if for every subset
$D \subseteq Y$ and every $H^*$-open set $Q \subseteq X$ containing $\phi^{-1}(D)$, there exists an
$H^*$-open set $S \subseteq Y$ with $D \subseteq S$ and $\phi^{-1}(S) \subseteq Q$. -/
theorem isStronglyHStarClosed_iff {φ : X → Y} :
    IsStronglyHStarClosed φ ↔
      ∀ (D : Set Y) (Q : Set X), φ ⁻¹' D ⊆ Q → IsHStarOpen Q →
        ∃ S : Set Y, IsHStarOpen S ∧ D ⊆ S ∧ φ ⁻¹' S ⊆ Q := by
  constructor
  · intro hφ D Q hDQ hQ
    refine ⟨(φ '' Qᶜ)ᶜ, isHStarOpen_compl_iff.mpr (hφ Qᶜ (isHStarOpen_iff.mp hQ)), ?_, ?_⟩
    · rintro y hyD ⟨x, hxQ, rfl⟩
      exact hxQ (hDQ hyD)
    · intro x hxS
      by_contra hxQ
      exact hxS ⟨x, hxQ, rfl⟩
  · intro h K hK
    have hpre : φ ⁻¹' (φ '' K)ᶜ ⊆ Kᶜ := fun x hx hxK ↦ hx ⟨x, hxK, rfl⟩
    obtain ⟨S, hS, hDS, hSQ⟩ := h (φ '' K)ᶜ Kᶜ hpre (isHStarOpen_compl_iff.mpr hK)
    have hEq : φ '' K = Sᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨x, hxK, rfl⟩ hyS
        exact hSQ hyS hxK
      · intro y hyS
        by_contra hyK
        exact hyS (hDS hyK)
    rw [hEq]
    exact isHStarOpen_iff.mp hS

/-- A mapping $\phi : X \to Y$ is almost $H^*$-irresolute if and only if
$\phi^{-1}(S) \subseteq H^*\text{-}\mathrm{int}(H^*\text{-}\mathrm{cl}(\phi^{-1}(S)))$ for every
$S \in H^*O(Y)$. -/
theorem isAlmostHStarIrresolute_iff_subset_hStarInterior_hStarClosure {φ : X → Y} :
    IsAlmostHStarIrresolute φ ↔
      ∀ S : Set Y, IsHStarOpen S → φ ⁻¹' S ⊆ hStarInterior (hStarClosure (φ ⁻¹' S)) := by
  constructor
  · intro hφ S hS x hx
    exact hφ x S (isHStarNhds_iff.mpr (hS.hStarInterior_eq.symm ▸ hx))
  · intro h x V hV
    obtain ⟨S, hS, hxS, hSV⟩ := isHStarNhds_iff_exists.mp hV
    exact hStarInterior_mono (hStarClosure_mono (preimage_mono hSV)) (h S hS hxS)

/-- A mapping $\phi : X \to Y$ is almost $H^*$-irresolute if and only if
$\phi(H^*\text{-}\mathrm{cl}(Q)) \subseteq H^*\text{-}\mathrm{cl}(\phi(Q))$ for every
$Q \in H^*O(X)$. -/
theorem isAlmostHStarIrresolute_iff_image_hStarClosure_subset {φ : X → Y} :
    IsAlmostHStarIrresolute φ ↔
      ∀ Q : Set X, IsHStarOpen Q → φ '' hStarClosure Q ⊆ hStarClosure (φ '' Q) := by
  rw [isAlmostHStarIrresolute_iff_subset_hStarInterior_hStarClosure]
  constructor
  · intro hφ Q hQ
    rintro _ ⟨x, hxQ, rfl⟩
    by_contra hx_not
    rw [mem_hStarClosure_iff] at hx_not
    push Not at hx_not
    obtain ⟨S, hS, hφxS, hdisj⟩ := hx_not
    have hx_int : x ∈ hStarInterior (hStarClosure (φ ⁻¹' S)) := hφ S hS hφxS
    obtain ⟨z, hz_int, hzQ⟩ :=
      mem_hStarClosure_iff.mp hxQ _ isHStarOpen_hStarInterior hx_int
    obtain ⟨w, hwQ, hwS⟩ :=
      mem_hStarClosure_iff.mp (hStarInterior_subset hz_int) Q hQ hzQ
    have hmem : φ w ∈ S ∩ φ '' Q := ⟨hwS, ⟨w, hwQ, rfl⟩⟩
    rw [hdisj] at hmem
    exact hmem
  · intro h S hS x hxS
    let M : Set X := (hStarClosure (φ ⁻¹' S))ᶜ
    have hM : IsHStarOpen M := isHStarOpen_compl_iff.mpr isHStarClosed_hStarClosure
    have hM_sub : φ '' M ⊆ Sᶜ := by
      rintro _ ⟨z, hzM, rfl⟩ hzS
      exact hzM (subset_hStarClosure hzS)
    have hcl_sub : hStarClosure M ⊆ (φ ⁻¹' S)ᶜ := by
      intro z hz hφzS
      have hmem : φ z ∈ hStarClosure (φ '' M) := h M hM ⟨z, hz, rfl⟩
      exact hStarClosure_minimal hM_sub (isHStarOpen_iff.mp hS) hmem hφzS
    have hx_not : x ∉ hStarClosure M := fun hxM ↦ hcl_sub hxM hxS
    rw [← mem_compl_iff, compl_hStarClosure, compl_compl] at hx_not
    exact hx_not

/-- Surjective continuous strongly $H^*$-closed images of $H^*$-normal spaces are $H^*$-normal. -/
theorem IsHStarNormalSpace.of_continuous_stronglyHStarClosed {φ : X → Y}
    (hX : IsHStarNormalSpace X) (hcont : Continuous φ) (hclosed : IsStronglyHStarClosed φ)
    (hsurj : Function.Surjective φ) : IsHStarNormalSpace Y := by
  refine isHStarNormalSpace_iff.mpr fun M₁ M₂ hM₁ hM₂ hdisj ↦ ?_
  have hpre_disj : Disjoint (φ ⁻¹' M₁) (φ ⁻¹' M₂) := hdisj.preimage φ
  obtain ⟨Q, S, hQ, hS, hsub₁, hsub₂, hQS⟩ :=
    hX.hStarNormal (φ ⁻¹' M₁) (φ ⁻¹' M₂) (hM₁.preimage hcont) (hM₂.preimage hcont) hpre_disj
  obtain ⟨D, hD, hM₁D, hDQ⟩ := (isStronglyHStarClosed_iff.mp hclosed) M₁ Q hsub₁ hQ
  obtain ⟨E, hE, hM₂E, hES⟩ := (isStronglyHStarClosed_iff.mp hclosed) M₂ S hsub₂ hS
  refine ⟨D, E, hD, hE, hM₁D, hM₂E, disjoint_left.mpr fun y hyD hyE ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact hQS.le_bot ⟨hDQ hyD, hES hyE⟩

/-- A function $\phi : X \to Y$ is almost $H^*g$-closed if and only if for every subset
$T \subseteq Y$ and every regular open set $Q \subseteq X$ containing $\phi^{-1}(T)$, there exists
an $H^*g$-open set $R \subseteq Y$ with $T \subseteq R$ and $\phi^{-1}(R) \subseteq Q$. -/
theorem isAlmostHStarGClosed_iff {φ : X → Y} :
    IsAlmostHStarGClosed φ ↔
      ∀ (T : Set Y) (Q : Set X), φ ⁻¹' T ⊆ Q → IsRegularOpen Q →
        ∃ R : Set Y, IsHStarGOpen R ∧ T ⊆ R ∧ φ ⁻¹' R ⊆ Q := by
  constructor
  · intro hφ T Q hTQ hQ
    have hQc : IsRegularClosed Qᶜ := isRegularClosed_compl_iff_isRegularOpen.mpr hQ
    refine ⟨(φ '' Qᶜ)ᶜ, isHStarGOpen_compl_iff.mpr (hφ Qᶜ hQc), ?_, ?_⟩
    · rintro y hyT ⟨x, hxQ, rfl⟩
      exact hxQ (hTQ hyT)
    · intro x hxR
      by_contra hxQ
      exact hxR ⟨x, hxQ, rfl⟩
  · intro h D hD
    have hpre : φ ⁻¹' (φ '' D)ᶜ ⊆ Dᶜ := fun x hx hxD ↦ hx ⟨x, hxD, rfl⟩
    obtain ⟨R, hR, hER, hRD⟩ :=
      h (φ '' D)ᶜ Dᶜ hpre (isRegularOpen_compl_iff_isRegularClosed.mpr hD)
    have hEq : φ '' D = Rᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨x, hxD, rfl⟩ hyR
        exact hRD hyR hxD
      · intro y hyR
        by_contra hyD
        exact hyR (hER hyD)
    rw [hEq]
    exact isHStarGOpen_iff.mp hR

end Characterizations

end Papers.arxiv_2506_16075
