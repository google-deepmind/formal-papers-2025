module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu,
   "Implicative-ortholattices as orthogonality spaces", arXiv:2503.01848 (v5),
   https://arxiv.org/abs/2503.01848. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_01848.OrthogonalitySpaces
import Papers.arxiv_2503_01848.Preliminaries

/-!
# Sasaki Sets of Projections on Implicative Ortholattices

This module formalizes Section 6 of Lavinia Corina Ciungu,
*Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v5`), introducing Sasaki
sets of projections and full Sasaki sets of projections on implicative ortholattices, establishing
their algebraic, order-theoretic, and orthogonality properties, showing that the unique projections
in a full Sasaki set coincide with the Sasaki projections $y \mapsto y \Cap x$, and proving that an
implicative ortholattice is an implicative orthomodular lattice if and only if it admits a full
Sasaki set of projections. All proofs use only standard Lean axioms.

## Source correspondence

Corresponds to Section 6 of `Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Definition 6.1 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1513`): `IsSasakiProjSet`,
  `isSasakiProjSet_def`, `isSasakiProjSet_iff`, `IsSasakiProjSet.mono`,
  `IsSasakiProjSet.comp_eq_left`, `IsSasakiProjSet.proj_bCompl_proj_leL`.
- Example 6.2 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1524`):
  `isSasakiProjSet_zero_id`.
- Proposition 6.3 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1529`):
  `IsSasakiProjSet.comp_eq_both`, `IsSasakiProjSet.comp_eq_right`,
  `IsSasakiProjSet.eq_of_apply_one_eq`, `IsSasakiProjSet.comp_self`,
  `IsSasakiProjSet.apply_apply_one`, `IsSasakiProjSet.apply_eq_zero_iff`,
  `IsSasakiProjSet.iolOrtho_left_of_apply`, `IsSasakiProjSet.iolOrtho_apply_iff`.
- Proposition 6.4 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1572`):
  `IsSasakiProjSet.map_imp`, `IsSasakiProjSet.map_oplus`.
- Definition 6.5 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1594`) and Remark 6.6
  (`:1601`): `IsFullSasakiProjSet`, `isFullSasakiProjSet_def`, `isFullSasakiProjSet_iff`,
  `existsUnique_of_isFullSasakiProjSet`, `fullSasakiMap`, `fullSasakiMap_mem`,
  `fullSasakiMap_apply_one`, `fullSasakiMap_eq`.
- Proposition 6.7 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1605`):
  `fullSasakiMap_leL_apply_bCompl_apply_bCompl`, `fullSasakiMap_le_apply_bCompl_apply_bCompl`,
  `fullSasakiMap_apply_bCompl_apply_bCompl`, `fullSasakiMap_apply_bCompl_apply_bCompl_eq_odot`,
  `fullSasakiMap_apply_bCompl_self`.
- Proposition 6.8 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1634`):
  `fullSasakiMap_apply_eq_cap`, `isFullSasakiProjSet_apply_eq_cap`.
- Theorem 6.9 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1655`):
  `ioml_iff_exists_isFullSasakiProjSet`.
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra

/-! ### Sasaki sets of projections -/

section SasakiProjSet

variable {X : Type*} [ImplicativeOrtholattice X]

/-- A set $S$ of self-maps on an implicative ortholattice `X` is a *Sasaki set of projections* if:
- every $\varphi \in S$ is monotone with respect to $\le_L$,
- whenever $\varphi, \psi \in S$ satisfy $\varphi(1) \le_L \psi(1)$, we have
  $\varphi \circ \psi = \varphi$, and
- every $\varphi \in S$ satisfies $\varphi((\varphi(x))^*) \le_L x^*$ for all $x \in X$. -/
def IsSasakiProjSet (S : Set (X → X)) : Prop :=
  (∀ φ ∈ S, ∀ x y : X, leL x y → leL (φ x) (φ y)) ∧
  (∀ φ ∈ S, ∀ ψ ∈ S, leL (φ 1) (ψ 1) → φ ∘ ψ = φ) ∧
  (∀ φ ∈ S, ∀ x : X, leL (φ (bCompl (φ x))) (bCompl x))

/-- Unfolded definition of `IsSasakiProjSet`. -/
lemma isSasakiProjSet_def (S : Set (X → X)) :
    IsSasakiProjSet S =
      ((∀ φ ∈ S, ∀ x y : X, leL x y → leL (φ x) (φ y)) ∧
        (∀ φ ∈ S, ∀ ψ ∈ S, leL (φ 1) (ψ 1) → φ ∘ ψ = φ) ∧
        (∀ φ ∈ S, ∀ x : X, leL (φ (bCompl (φ x))) (bCompl x))) := by
  rfl

/-- Characterization of `IsSasakiProjSet`. -/
@[simp, grind =]
lemma isSasakiProjSet_iff {S : Set (X → X)} :
    IsSasakiProjSet S ↔
      (∀ φ ∈ S, ∀ x y : X, leL x y → leL (φ x) (φ y)) ∧
      (∀ φ ∈ S, ∀ ψ ∈ S, leL (φ 1) (ψ 1) → φ ∘ ψ = φ) ∧
      (∀ φ ∈ S, ∀ x : X, leL (φ (bCompl (φ x))) (bCompl x)) :=
  Iff.rfl

namespace IsSasakiProjSet

/-- Monotonicity with respect to $\le_L$ for elements of a Sasaki set of projections. -/
theorem mono {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X} (hφ : φ ∈ S)
    {x y : X} (hxy : leL x y) : leL (φ x) (φ y) :=
  hS.1 φ hφ x y hxy

/-- Left composition absorption in a Sasaki set of projections:
if $\varphi(1) \le_L \psi(1)$, then $\varphi \circ \psi = \varphi$. -/
theorem comp_eq_left {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ ψ : X → X}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) (h : leL (φ 1) (ψ 1)) : φ ∘ ψ = φ :=
  hS.2.1 φ hφ ψ hψ h

/-- Adjoint-type inequality in a Sasaki set of projections:
$\varphi((\varphi(x))^*) \le_L x^*$. -/
theorem proj_bCompl_proj_leL {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X}
    (hφ : φ ∈ S) (x : X) : leL (φ (bCompl (φ x))) (bCompl x) :=
  hS.2.2 φ hφ x

end IsSasakiProjSet

/-- The constant-zero map and the identity map form a Sasaki set of projections on any
implicative ortholattice. -/
theorem isSasakiProjSet_zero_id :
    IsSasakiProjSet ({(fun _ : X ↦ (0 : X)), id} : Set (X → X)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ x y hxy
    rcases hφ with rfl | rfl
    · exact ImplicativeOrtholattice.leL_refl 0
    · exact hxy
  · intro φ hφ ψ hψ h1
    rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl
    · rfl
    · rfl
    · funext x
      have h10 : (1 : X) = 0 := leL_antisymm h1 (zero_leL 1)
      have hx0 : x = 0 := leL_antisymm (h10 ▸ leL_one x) (zero_leL x)
      exact hx0.symm
    · rfl
  · intro φ hφ x
    rcases hφ with rfl | rfl
    · exact zero_leL (bCompl x)
    · exact ImplicativeOrtholattice.leL_refl (bCompl x)

namespace IsSasakiProjSet

/-- Two-sided composition absorption in a Sasaki set of projections:
if $\varphi(1) \le_L \psi(1)$, then $\varphi \circ \psi = \varphi$ and
$\psi \circ \varphi = \varphi$. -/
theorem comp_eq_both {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ ψ : X → X}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) (h : leL (φ 1) (ψ 1)) :
    φ ∘ ψ = φ ∧ ψ ∘ φ = φ := by
  have hφψ : φ ∘ ψ = φ := hS.comp_eq_left hφ hψ h
  refine ⟨hφψ, ?_⟩
  have hφψ_apply : ∀ u : X, φ (ψ u) = φ u := fun u ↦ congrFun hφψ u
  have hle1 : ∀ x : X, leL (φ x) (ψ (φ x)) := by
    intro x
    have h1 : leL (ψ (bCompl (ψ (φ x)))) (bCompl (φ x)) :=
      hS.proj_bCompl_proj_leL hψ (φ x)
    have h2 : leL (φ (ψ (bCompl (ψ (φ x))))) (bCompl x) :=
      leL_trans (hS.mono hφ h1) (hS.proj_bCompl_proj_leL hφ x)
    rw [hφψ_apply] at h2
    have h3 : leL x (bCompl (φ (bCompl (ψ (φ x))))) := by
      have h' := iol_leL_iff_bCompl.mp h2
      rwa [bCompl_bCompl] at h'
    have h4 : leL (φ x) (φ (bCompl (φ (bCompl (ψ (φ x)))))) := hS.mono hφ h3
    have h5 : leL (φ (bCompl (φ (bCompl (ψ (φ x)))))) (bCompl (bCompl (ψ (φ x)))) :=
      hS.proj_bCompl_proj_leL hφ (bCompl (ψ (φ x)))
    rw [bCompl_bCompl] at h5
    exact leL_trans h4 h5
  have haux : ∀ u : X, leL (ψ (φ (bCompl (φ u)))) (bCompl u) := by
    intro u
    have h1 : leL (φ (bCompl (φ u))) (bCompl (ψ u)) := by
      simpa only [hφψ_apply u] using hS.proj_bCompl_proj_leL hφ (ψ u)
    exact leL_trans (hS.mono hψ h1) (hS.proj_bCompl_proj_leL hψ u)
  have hle2 : ∀ x : X, leL (ψ (φ x)) (φ x) := by
    intro x
    have h1 : leL (ψ (φ (bCompl (φ (bCompl (φ x)))))) (φ x) := by
      simpa only [bCompl_bCompl] using haux (bCompl (φ x))
    have h2 : leL x (bCompl (φ (bCompl (φ x)))) := by
      have h' := iol_leL_iff_bCompl.mp (hS.proj_bCompl_proj_leL hφ x)
      rwa [bCompl_bCompl] at h'
    exact leL_trans (hS.mono hψ (hS.mono hφ h2)) h1
  funext x
  exact leL_antisymm (hle2 x) (hle1 x)

/-- Right composition absorption in a Sasaki set of projections:
if $\varphi(1) \le_L \psi(1)$, then $\psi \circ \varphi = \varphi$. -/
theorem comp_eq_right {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ ψ : X → X}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) (h : leL (φ 1) (ψ 1)) : ψ ∘ φ = φ :=
  (hS.comp_eq_both hφ hψ h).2

/-- Elements of a Sasaki set of projections are uniquely determined by their value at $1$. -/
theorem eq_of_apply_one_eq {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ ψ : X → X}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) (h : φ 1 = ψ 1) : φ = ψ := by
  have h1 : ψ ∘ φ = φ :=
    hS.comp_eq_right hφ hψ (h ▸ ImplicativeOrtholattice.leL_refl (φ 1))
  have h2 : ψ ∘ φ = ψ :=
    hS.comp_eq_left hψ hφ (h ▸ ImplicativeOrtholattice.leL_refl (φ 1))
  exact h1.symm.trans h2

/-- Every element of a Sasaki set of projections is idempotent:
$\varphi \circ \varphi = \varphi$. -/
theorem comp_self {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X} (hφ : φ ∈ S) :
    φ ∘ φ = φ :=
  hS.comp_eq_left hφ hφ (ImplicativeOrtholattice.leL_refl (φ 1))

/-- If $\varphi(1) \le_L \psi(1)$ in a Sasaki set of projections, then
$\psi(\varphi(1)) = \varphi(1)$. -/
theorem apply_apply_one {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ ψ : X → X}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) (h : leL (φ 1) (ψ 1)) : ψ (φ 1) = φ 1 :=
  congrFun (hS.comp_eq_right hφ hψ h) 1

/-- Kernel characterization in a Sasaki set of projections:
$\varphi(x) = 0 \iff x \le_L (\varphi(1))^*$. -/
theorem apply_eq_zero_iff {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X}
    (hφ : φ ∈ S) (x : X) : φ x = 0 ↔ leL x (bCompl (φ 1)) := by
  constructor
  · intro hx
    have h1 : leL (φ 1) (bCompl x) := by
      simpa only [hx, bCompl_zero] using hS.proj_bCompl_proj_leL hφ x
    have h2 := iol_leL_iff_bCompl.mp h1
    rwa [bCompl_bCompl] at h2
  · intro hx
    have h1 : leL (φ x) (φ (bCompl (φ 1))) := hS.mono hφ hx
    have h2 : leL (φ (bCompl (φ 1))) 0 := by
      simpa only [bCompl_one] using hS.proj_bCompl_proj_leL hφ 1
    exact leL_antisymm (leL_trans h1 h2) (zero_leL (φ x))

/-- In a Sasaki set of projections, $\varphi(x) \perp \varphi(y)$ implies $x \perp \varphi(y)$. -/
theorem iolOrtho_left_of_apply {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X}
    (hφ : φ ∈ S) {x y : X} (h : iolOrtho (φ x) (φ y)) : iolOrtho x (φ y) := by
  have hle : leL (φ y) (bCompl (φ x)) := iolOrtho_iff_leL_bCompl.mp (iolOrtho_symm h)
  have h1 : leL (φ (φ y)) (φ (bCompl (φ x))) := hS.mono hφ hle
  have h2 : leL (φ y) (bCompl x) := by
    have hid : φ (φ y) = φ y := congrFun (hS.comp_self hφ) y
    rw [hid] at h1
    exact leL_trans h1 (hS.proj_bCompl_proj_leL hφ x)
  exact iolOrtho_symm (iolOrtho_iff_leL_bCompl.mpr h2)

/-- Self-adjointness with respect to orthogonality in a Sasaki set of projections:
$\varphi(x) \perp y \iff x \perp \varphi(y)$. -/
theorem iolOrtho_apply_iff {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X}
    (hφ : φ ∈ S) (x y : X) : iolOrtho (φ x) y ↔ iolOrtho x (φ y) := by
  have step : ∀ a b : X, iolOrtho a (φ b) → iolOrtho (φ a) b := by
    intro a b hab
    have h1 : leL a (bCompl (φ b)) := iolOrtho_iff_leL_bCompl.mp hab
    have h2 : leL (φ a) (bCompl b) :=
      leL_trans (hS.mono hφ h1) (hS.proj_bCompl_proj_leL hφ b)
    exact iolOrtho_iff_leL_bCompl.mpr h2
  exact ⟨fun h ↦ iolOrtho_symm (step y x (iolOrtho_symm h)), step x y⟩

/-- Action of an element of a Sasaki set of projections on implication:
$\varphi(x \to y) = (\varphi(x^*))^* \to \varphi(y)$. -/
theorem map_imp {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X} (hφ : φ ∈ S)
    (x y : X) : φ (imp x y) = imp (bCompl (φ (bCompl x))) (φ y) := by
  set z : X := imp (bCompl (φ (bCompl x))) (φ y)
  have hle1 : leL (φ (imp x y)) z := by
    have hfx : leL (φ (bCompl x)) z := (iol_leL_imp (φ (bCompl x)) (φ y)).2
    have hzx : leL (φ (bCompl z)) x := by
      have h1 : leL (bCompl z) (bCompl (φ (bCompl x))) := iol_leL_iff_bCompl.mp hfx
      have h2 : leL (φ (bCompl z)) (bCompl (bCompl x)) :=
        leL_trans (hS.mono hφ h1) (hS.proj_bCompl_proj_leL hφ (bCompl x))
      rwa [bCompl_bCompl] at h2
    have hx' : leL (bCompl x) (bCompl (φ (bCompl z))) := iol_leL_iff_bCompl.mp hzx
    have hfy : leL (φ y) z := (iol_leL_imp (φ y) (bCompl (φ (bCompl x)))).1
    have hzy : leL (φ (bCompl z)) (bCompl y) :=
      leL_trans (hS.mono hφ (iol_leL_iff_bCompl.mp hfy)) (hS.proj_bCompl_proj_leL hφ y)
    have hy' : leL y (bCompl (φ (bCompl z))) := by
      have h' := iol_leL_iff_bCompl.mp hzy
      rwa [bCompl_bCompl] at h'
    have himp : leL (imp x y) (bCompl (φ (bCompl z))) := by
      simpa only [bCompl_bCompl] using iol_oplus_leL hx' hy'
    have h3 : leL (φ (imp x y)) (bCompl (bCompl z)) :=
      leL_trans (hS.mono hφ himp) (hS.proj_bCompl_proj_leL hφ (bCompl z))
    rwa [bCompl_bCompl] at h3
  have hle2 : leL z (φ (imp x y)) := by
    have hx : leL (bCompl x) (imp x y) := by
      simpa only [bCompl_bCompl] using (iol_leL_imp (bCompl x) y).2
    have hy : leL y (imp x y) := (iol_leL_imp y x).1
    exact iol_oplus_leL (hS.mono hφ hx) (hS.mono hφ hy)
  exact leL_antisymm hle1 hle2

/-- Every element of a Sasaki set of projections preserves the join operation $\oplus$:
$\varphi(x \oplus y) = \varphi(x) \oplus \varphi(y)$. -/
theorem map_oplus {S : Set (X → X)} (hS : IsSasakiProjSet S) {φ : X → X} (hφ : φ ∈ S)
    (x y : X) : φ (oplus x y) = oplus (φ x) (φ y) := by
  rw [oplus_def, oplus_def, hS.map_imp hφ (bCompl x) y, bCompl_bCompl]

end IsSasakiProjSet

end SasakiProjSet

/-! ### Full Sasaki sets of projections and characterization of orthomodularity -/

section FullSasakiProjSet

variable {X : Type*} [ImplicativeOrtholattice X]

/-- A Sasaki set of projections $S$ on an implicative ortholattice `X` is *full* if for every
$x \in X$ there exists $\varphi \in S$ with $\varphi(1) = x$. -/
def IsFullSasakiProjSet (S : Set (X → X)) : Prop :=
  IsSasakiProjSet S ∧ ∀ x : X, ∃ φ ∈ S, φ 1 = x

/-- Unfolded definition of `IsFullSasakiProjSet`. -/
lemma isFullSasakiProjSet_def (S : Set (X → X)) :
    IsFullSasakiProjSet S = (IsSasakiProjSet S ∧ ∀ x : X, ∃ φ ∈ S, φ 1 = x) := by
  rfl

/-- Characterization of `IsFullSasakiProjSet`. -/
lemma isFullSasakiProjSet_iff {S : Set (X → X)} :
    IsFullSasakiProjSet S ↔ IsSasakiProjSet S ∧ ∀ x : X, ∃ φ ∈ S, φ 1 = x :=
  Iff.rfl

/-- In a full Sasaki set of projections $S$, for every $x \in X$ there is a unique
$\varphi \in S$ such that $\varphi(1) = x$. -/
theorem existsUnique_of_isFullSasakiProjSet {S : Set (X → X)} (hS : IsFullSasakiProjSet S)
    (x : X) : ∃! φ : X → X, φ ∈ S ∧ φ 1 = x := by
  rcases hS.2 x with ⟨φ, hφ, hφ1⟩
  refine ⟨φ, ⟨hφ, hφ1⟩, ?_⟩
  rintro ψ ⟨hψ, hψ1⟩
  exact hS.1.eq_of_apply_one_eq hψ hφ (hψ1.trans hφ1.symm)

/-- The unique projection $\varphi^x \in S$ satisfying $\varphi^x(1) = x$ associated with an
element $x$ by a full Sasaki set of projections $S$. -/
noncomputable def fullSasakiMap {S : Set (X → X)} (hS : IsFullSasakiProjSet S) (x : X) :
    X → X :=
  Classical.choose (hS.2 x)

/-- Membership of `fullSasakiMap hS x` in the full Sasaki set `S`. -/
@[simp]
theorem fullSasakiMap_mem {S : Set (X → X)} (hS : IsFullSasakiProjSet S) (x : X) :
    fullSasakiMap hS x ∈ S :=
  (Classical.choose_spec (hS.2 x)).1

/-- Evaluation of `fullSasakiMap hS x` at $1$ yields $x$. -/
@[simp]
theorem fullSasakiMap_apply_one {S : Set (X → X)} (hS : IsFullSasakiProjSet S) (x : X) :
    fullSasakiMap hS x 1 = x :=
  (Classical.choose_spec (hS.2 x)).2

/-- Uniqueness of `fullSasakiMap`: any $\varphi \in S$ with $\varphi(1) = x$ equals
`fullSasakiMap hS x`. -/
theorem fullSasakiMap_eq {S : Set (X → X)} (hS : IsFullSasakiProjSet S) {φ : X → X}
    {x : X} (hφ : φ ∈ S) (hφ1 : φ 1 = x) : φ = fullSasakiMap hS x :=
  hS.1.eq_of_apply_one_eq hφ (fullSasakiMap_mem hS x)
    (hφ1.trans (fullSasakiMap_apply_one hS x).symm)

/-- In an implicative ortholattice admitting a full Sasaki set of projections, if $z \le_L x$
and $z \le_L y$, then $z \le_L \varphi^x((\varphi^x(y^*))^*)$. -/
theorem fullSasakiMap_leL_apply_bCompl_apply_bCompl {S : Set (X → X)}
    (hS : IsFullSasakiProjSet S) {x y z : X} (hzx : leL z x) (hzy : leL z y) :
    leL z (fullSasakiMap hS x (bCompl (fullSasakiMap hS x (bCompl y)))) := by
  let φx := fullSasakiMap hS x
  let φz := fullSasakiMap hS z
  have hφx : φx ∈ S := fullSasakiMap_mem hS x
  have hφz : φz ∈ S := fullSasakiMap_mem hS z
  have hφx1 : φx 1 = x := fullSasakiMap_apply_one hS x
  have hφz1 : φz 1 = z := fullSasakiMap_apply_one hS z
  have h1 : leL (φz 1) (φx 1) := by rwa [hφz1, hφx1]
  have hcomp : φz ∘ φx = φz := hS.1.comp_eq_left hφz hφx h1
  have hyz : leL (bCompl y) (bCompl (φz 1)) := by
    rw [hφz1]
    exact iol_leL_iff_bCompl.mp hzy
  have hφzy : φz (bCompl y) = 0 := (hS.1.apply_eq_zero_iff hφz (bCompl y)).mpr hyz
  have hφzφx : φz (φx (bCompl y)) = 0 := by
    change (φz ∘ φx) (bCompl y) = 0
    rw [hcomp, hφzy]
  have hle_bCompl : leL (φx (bCompl y)) (bCompl z) := by
    have h' := (hS.1.apply_eq_zero_iff hφz (φx (bCompl y))).mp hφzφx
    rwa [hφz1] at h'
  have hz_le : leL z (bCompl (φx (bCompl y))) := by
    have h' := iol_leL_iff_bCompl.mp hle_bCompl
    rwa [bCompl_bCompl] at h'
  have hφxz : φx z = z := by
    simpa only [hφz1] using hS.1.apply_apply_one hφz hφx h1
  simpa only [hφxz] using hS.1.mono hφx hz_le

/-- Preorder form of `fullSasakiMap_leL_apply_bCompl_apply_bCompl`: if $z \le_L x$ and
$z \le_L y$, then $z \le \varphi^x((\varphi^x(y^*))^*)$. -/
theorem fullSasakiMap_le_apply_bCompl_apply_bCompl {S : Set (X → X)}
    (hS : IsFullSasakiProjSet S) {x y z : X} (hzx : leL z x) (hzy : leL z y) :
    z ≤ fullSasakiMap hS x (bCompl (fullSasakiMap hS x (bCompl y))) :=
  le_of_leL (fullSasakiMap_leL_apply_bCompl_apply_bCompl hS hzx hzy)

/-- Meet formula for projections in a full Sasaki set:
$\varphi^x((\varphi^x(y^*))^*) = (x \to y^*)^*$. -/
theorem fullSasakiMap_apply_bCompl_apply_bCompl {S : Set (X → X)}
    (hS : IsFullSasakiProjSet S) (x y : X) :
    fullSasakiMap hS x (bCompl (fullSasakiMap hS x (bCompl y))) =
      bCompl (imp x (bCompl y)) := by
  let φx := fullSasakiMap hS x
  have hφx : φx ∈ S := fullSasakiMap_mem hS x
  have hφx1 : φx 1 = x := fullSasakiMap_apply_one hS x
  have hle_x : leL (φx (bCompl (φx (bCompl y)))) x := by
    simpa only [hφx1] using hS.1.mono hφx (leL_one (bCompl (φx (bCompl y))))
  have hle_y : leL (φx (bCompl (φx (bCompl y)))) y := by
    simpa only [bCompl_bCompl] using hS.1.proj_bCompl_proj_leL hφx (bCompl y)
  have hle1 : leL (φx (bCompl (φx (bCompl y)))) (bCompl (imp x (bCompl y))) :=
    invBE_leL_odot_of_leL hle_x hle_y
  have hle2 : leL (bCompl (imp x (bCompl y))) (φx (bCompl (φx (bCompl y)))) :=
    fullSasakiMap_leL_apply_bCompl_apply_bCompl hS (iol_odot_leL x y).1 (iol_odot_leL x y).2
  exact leL_antisymm hle1 hle2

/-- Equivalent form of `fullSasakiMap_apply_bCompl_apply_bCompl` in terms of $\odot$:
$\varphi^x((\varphi^x(y^*))^*) = x \odot y$. -/
theorem fullSasakiMap_apply_bCompl_apply_bCompl_eq_odot {S : Set (X → X)}
    (hS : IsFullSasakiProjSet S) (x y : X) :
    fullSasakiMap hS x (bCompl (fullSasakiMap hS x (bCompl y))) = odot x y := by
  rw [odot_def]
  exact fullSasakiMap_apply_bCompl_apply_bCompl hS x y

/-- Complement annihilation for projections in a full Sasaki set: $\varphi^x(x^*) = 0$. -/
theorem fullSasakiMap_apply_bCompl_self {S : Set (X → X)} (hS : IsFullSasakiProjSet S)
    (x : X) : fullSasakiMap hS x (bCompl x) = 0 := by
  rw [hS.1.apply_eq_zero_iff (fullSasakiMap_mem hS x), fullSasakiMap_apply_one]
  exact ImplicativeOrtholattice.leL_refl (bCompl x)

/-- Every projection in a full Sasaki set is the Sasaki projection $y \mapsto y \Cap x$. -/
theorem fullSasakiMap_apply_eq_cap {S : Set (X → X)} (hS : IsFullSasakiProjSet S)
    (x y : X) : fullSasakiMap hS x y = cap y x := by
  let φx := fullSasakiMap hS x
  have hφx : φx ∈ S := fullSasakiMap_mem hS x
  have hφx_compl : φx (bCompl x) = 0 := fullSasakiMap_apply_bCompl_self hS x
  have hbCompl_imp : bCompl (imp x y) = φx (bCompl (φx y)) := by
    simpa only [bCompl_bCompl] using
      (fullSasakiMap_apply_bCompl_apply_bCompl hS x (bCompl y)).symm
  have hidem : ∀ u : X, φx (φx u) = φx u := fun u ↦ congrFun (hS.1.comp_self hφx) u
  symm
  calc cap y x
      = bCompl (imp (imp (bCompl y) (bCompl x)) (bCompl x)) := cap_def y x
    _ = bCompl (imp x (bCompl (imp (bCompl y) (bCompl x)))) := by rw [imp_bCompl_comm]
    _ = φx (bCompl (φx (bCompl (imp (bCompl y) (bCompl x))))) :=
        (fullSasakiMap_apply_bCompl_apply_bCompl hS x (imp (bCompl y) (bCompl x))).symm
    _ = φx (bCompl (φx (bCompl (imp x y)))) := by rw [bCompl_imp_bCompl]
    _ = φx (bCompl (φx (φx (bCompl (φx y))))) := by rw [hbCompl_imp]
    _ = φx (bCompl (φx (bCompl (φx y)))) := by rw [hidem]
    _ = φx (imp x y) := by rw [← hbCompl_imp, bCompl_bCompl]
    _ = φx (imp (bCompl y) (bCompl x)) := by rw [bCompl_imp_bCompl]
    _ = imp (bCompl (φx (bCompl (bCompl y)))) (φx (bCompl x)) :=
        hS.1.map_imp hφx (bCompl y) (bCompl x)
    _ = imp (bCompl (φx y)) 0 := by rw [bCompl_bCompl, hφx_compl]
    _ = bCompl (bCompl (φx y)) := (bCompl_def (bCompl (φx y))).symm
    _ = φx y := bCompl_bCompl (φx y)

/-- Memberwise form of `fullSasakiMap_apply_eq_cap`: if $\varphi$ belongs to a full Sasaki set
of projections and $\varphi(1) = x$, then $\varphi(y) = y \Cap x$ for all $y$. -/
theorem isFullSasakiProjSet_apply_eq_cap {S : Set (X → X)} (hS : IsFullSasakiProjSet S)
    {φ : X → X} {x : X} (hφ : φ ∈ S) (hφ1 : φ 1 = x) (y : X) : φ y = cap y x := by
  rw [fullSasakiMap_eq hS hφ hφ1]
  exact fullSasakiMap_apply_eq_cap hS x y

private lemma iol_cap_one_left (a : X) : cap (1 : X) a = a := by
  rw [cap_eq_bCompl_imp_imp, BEAlgebra.imp_one, BEAlgebra.one_imp, bCompl_bCompl]

private lemma ioml_cap_bCompl_cap_eq_bCompl_imp (hiom : ∀ u v : X, cap u (imp v u) = u)
    (a x : X) : cap (bCompl (cap x a)) a = bCompl (imp a x) := by
  have h1 : imp a (bCompl (cap x a)) = imp (imp a x) (bCompl a) := by
    calc imp a (bCompl (cap x a))
        = imp a (imp (imp a x) (bCompl a)) := by rw [cap_eq_bCompl_imp_imp, bCompl_bCompl]
      _ = imp (imp a x) (imp a (bCompl a)) := imp_left_comm a (imp a x) (bCompl a)
      _ = imp (imp a x) (bCompl a) := by rw [iol_imp_bCompl_self]
  have hle : leL (bCompl a) (imp a x) := by
    simpa only [bCompl_bCompl] using (iol_leL_imp (bCompl a) x).2
  have h13 : (∀ u v : X, cap u (imp v u) = u) ↔ (∀ u v : X, leL u v → v = cup v u) :=
    ioml_tfae_order.out 1 3
  have hcup : imp a x = cup (imp a x) (bCompl a) := h13.mp hiom (bCompl a) (imp a x) hle
  calc cap (bCompl (cap x a)) a
      = bCompl (imp (imp a (bCompl (cap x a))) (bCompl a)) := cap_eq_bCompl_imp_imp _ _
    _ = bCompl (imp (imp (imp a x) (bCompl a)) (bCompl a)) := by rw [h1]
    _ = bCompl (cup (imp a x) (bCompl a)) := by rw [← cup_def]
    _ = bCompl (imp a x) := by rw [← hcup]

/-- Characterization of implicative orthomodular lattices via full Sasaki sets of projections:
an implicative ortholattice is an implicative orthomodular lattice if and only if it admits a
full Sasaki set of projections. -/
theorem ioml_iff_exists_isFullSasakiProjSet :
    (∀ x y : X, cap x (imp y x) = x) ↔ ∃ S : Set (X → X), IsFullSasakiProjSet S := by
  constructor
  · intro hiom
    let _ : ImplicativeOrthomodularLattice X := ⟨hiom⟩
    refine ⟨Set.range (fun a x : X ↦ cap x a), ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, rfl⟩ x y hxy
      exact (iol_cup_cap_leL_of_leL hxy a).2
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      have hle : leL a b := by
        simpa only [iol_cap_one_left] using hab
      funext x
      exact ioml_cap_cap_of_leL_right hle x
    · rintro _ ⟨a, rfl⟩ x
      dsimp only
      rw [ioml_cap_bCompl_cap_eq_bCompl_imp hiom]
      exact iol_leL_iff_bCompl.mp (iol_leL_imp x a).1
    · intro x
      exact ⟨fun y ↦ cap y x, ⟨x, rfl⟩, iol_cap_one_left x⟩
  · rintro ⟨S, hS⟩
    refine (ioml_tfae.out 3 1).mp (fun x y hxy hyx ↦ ?_)
    let φx := fullSasakiMap hS x
    let φy := fullSasakiMap hS y
    have hφx : φx ∈ S := fullSasakiMap_mem hS x
    have hφy : φy ∈ S := fullSasakiMap_mem hS y
    have hφx1 : φx 1 = x := fullSasakiMap_apply_one hS x
    have hφy1 : φy 1 = y := fullSasakiMap_apply_one hS y
    have h1 : φx (bCompl (φx y)) = bCompl (imp x y) := by
      simpa only [bCompl_bCompl] using
        fullSasakiMap_apply_bCompl_apply_bCompl hS x (bCompl y)
    have hle1 : leL (φy 1) (φx 1) := by rwa [hφy1, hφx1]
    have hφxy : φx y = y := by
      simpa only [hφy1] using hS.1.apply_apply_one hφy hφx hle1
    have h0 : φx (bCompl y) = 0 := by
      rw [← hφxy, h1, (le_iff_imp_eq_one x y).mp hxy, bCompl_one]
    have hle_bCompl : leL (bCompl y) (bCompl x) := by
      have h' := (hS.1.apply_eq_zero_iff hφx (bCompl y)).mp h0
      rwa [hφx1] at h'
    exact leL_antisymm (iol_leL_iff_bCompl.mpr hle_bCompl) hyx

end FullSasakiProjSet

attribute [nolint defsWithUnderscore]
  IsSasakiProjSet IsFullSasakiProjSet fullSasakiMap

end Papers.arxiv_2503_01848

end
