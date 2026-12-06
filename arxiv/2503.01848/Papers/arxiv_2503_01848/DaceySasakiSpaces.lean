module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu,
   "Implicative-ortholattices as orthogonality spaces", arXiv:2503.01848 (v1),
   https://arxiv.org/abs/2503.01848. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_01848.BooleanCenter
public import Papers.arxiv_2503_01848.SasakiSets

/-!
# Dacey, Sasaki, and Normal Orthogonality Spaces of Implicative Ortholattices

This module formalizes Section 7 of Lavinia Corina Ciungu,
*Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v1`), characterizing Dacey
spaces associated with implicative ortholattices, establishing principal-ideal calculus and the
isomorphism $X \cong \mathcal{CL}(X', \perp)$ for complete implicative ortholattices, constructing
Sasaki maps from Sasaki projections on complete implicative orthomodular lattices (and complete
implicative ortholattices admitting a full Sasaki set of projections), and proving that every block
in a normal associated orthogonality space generates an implicative Boolean subalgebra of
$\mathcal{CL}(X', \perp)$. All proofs use only standard Lean axioms.

## Source correspondence

Corresponds to Section 7 of `Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Definition 7.1 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1781`):
  `isDaceySpace_nonzero_iff_orthoclosed_ioml`.
- Proposition 7.2 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1787`):
  `isDaceySpace_nonzero_iff_ortho_mem_booleanSubalgebra`.
- Definition 7.3 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1807`):
  `isDaceySpace_nonzero_of_isSasakiSpace`.
- Lemma 7.4 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1827`):
  `iolDown`, `iolDown_def`, `mem_iolDown`, `iolPerpSet`, `iolPerpSet_def`, `mem_iolPerpSet`,
  `principalDown`,
  `principalDown_def`, `mem_principalDown`, `iolDown_inter_iolDown_bCompl`,
  `iolDown_inter_ortho_eq_singleton_zero`, `iolPerpSet_iolDown`, `iolDown_bCompl_eq_ortho`,
  `iolPerpSet_iolDown_inter_ne_zero`, `perpSet_principalDown`, `principalDown_bCompl_eq_ortho`,
  `iolDown_inter_iolDown`, `principalDown_inter_principalDown`, `iolDown_imp`, `principalDown_imp`,
  `iInter_iolDown`, `iInter_principalDown`, `iolPerpSet_eq_iolDown_sInfL`,
  `perpSet_eq_principalDown_sInfL`.
- Proposition 7.5 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1875`):
  `isOrthoclosed_principalDown`, `principalDownOrthoclosed`, `coe_principalDownOrthoclosed`,
  `mem_principalDownOrthoclosed`, `principalDown_injective`, `principalDownOrthoclosed_injective`,
  `orthoclosed_eq_range_principalDown`, `setOf_isOrthoclosed_eq_range_principalDown`,
  `range_principalDownOrthoclosed`, `completeIOLEquivOrthoclosed`,
  `completeIOLEquivOrthoclosed_apply`.
- Theorem 7.6 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1897`):
  `completeIOMLSasakiMap`, `completeIOML_isSasakiSpace`, `completeIOML_isDaceySpace`.
- Proposition 7.7 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1923`):
  `isSasakiSpace_of_exists_isFullSasakiProjSet`.
- Definition 7.8 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1939`) and Lemma 7.9
  (`:1947`): `isNormal_nonzero_iff_perpSet_isDecomposition`.
- Proposition 7.10 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1953`):
  `blockBooleanSubalgebra`, `mem_blockBooleanSubalgebra_iff`,
  `blockBooleanSubalgebra_isImplicativeBoolean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra
open PaperLib.Orthoposet PaperLib.Orthoposet.OrthogonalitySpace

/-! ### Dacey spaces and Sasaki spaces for implicative ortholattices -/

section DaceyAndSasakiBasic

variable {X : Type*} [ImplicativeOrtholattice X]

private lemma orthoclosedIOL_cup_eq_sup_inf_compl (A B : Orthoclosed (Nonzero X)) :
    @cup _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra B A = A ⊔ (B ⊓ Aᶜ) := by
  apply SetLike.coe_injective
  rw [@cup_def _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra,
    orthoclosedIOL_imp_coe, orthoclosedIOL_imp_coe,
    Orthoclosed.coe_sup, Orthoclosed.coe_inf, Orthoclosed.coe_compl, Set.inter_comm]

/-- The associated orthogonality space $(X', \perp)$ of an implicative ortholattice is a Dacey
space if and only if $(\mathcal{CL}(X', \perp), \to, ^*, X')$ satisfies the implicative
orthomodular law $A \Cap (B \to A) = A$. -/
theorem isDaceySpace_nonzero_iff_orthoclosed_ioml :
    IsDaceySpace (Nonzero X) ↔
      ∀ A B : Orthoclosed (Nonzero X),
        @cap _ (orthoclosedImplicativeOrtholattice X).toInvolutiveBEAlgebra A
          (@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra B A) = A := by
  have h13 := (@ioml_tfae_order (Orthoclosed (Nonzero X))
    (orthoclosedImplicativeOrtholattice X)).out 1 3
  rw [h13, isDaceySpace_iff]
  refine forall₂_congr fun A B ↦ ?_
  rw [Orthoclosed.coe_le_iff, orthoclosedIOL_leL_iff, orthoclosedIOL_cup_eq_sup_inf_compl]

/-- The associated orthogonality space $(X', \perp)$ is a Dacey space if and only if every pair
of orthogonal elements of $\mathcal{CL}(X', \perp)$ lies in an implicative Boolean subalgebra of
$\mathcal{CL}(X', \perp)$. -/
theorem isDaceySpace_nonzero_iff_ortho_mem_booleanSubalgebra :
    IsDaceySpace (Nonzero X) ↔
      ∀ A B : Orthoclosed (Nonzero X),
        @iolOrtho _ (orthoclosedImplicativeOrtholattice X) A B →
          ∃ S : @ImplicativeSubalgebra _ (orthoclosedImplicativeOrtholattice X),
            @ImplicativeSubalgebra.IsImplicativeBoolean _ (orthoclosedImplicativeOrtholattice X) S ∧
              A ∈ @ImplicativeSubalgebra.carrier _ (orthoclosedImplicativeOrtholattice X) S ∧
              B ∈ @ImplicativeSubalgebra.carrier _ (orthoclosedImplicativeOrtholattice X) S :=
  isDaceySpace_nonzero_iff_orthoclosed_ioml.trans
    (@ioml_iff_ortho_mem_booleanSubalgebra (Orthoclosed (Nonzero X))
      (orthoclosedImplicativeOrtholattice X))

/-- If the associated orthogonality space $(X', \perp)$ of an implicative ortholattice is a Sasaki
space, then it is a Dacey space. -/
theorem isDaceySpace_nonzero_of_isSasakiSpace (h : IsSasakiSpace (Nonzero X)) :
    IsDaceySpace (Nonzero X) :=
  isDaceySpace_of_isSasakiSpace h

end DaceyAndSasakiBasic

/-! ### Principal order ideals and orthogonality calculus -/

section PrincipalDown

variable {X : Type*} [ImplicativeOrtholattice X]

/-- The principal down-set $\downarrow x = \{y \in X \mid y \le_L x\}$ in an implicative
ortholattice. -/
def iolDown (x : X) : Set X :=
  {y : X | leL y x}

/-- Unfolded definition of `iolDown`. -/
lemma iolDown_def (x : X) : iolDown x = {y : X | leL y x} := by
  rfl

/-- Membership characterization of `iolDown`. -/
@[simp, grind =]
lemma mem_iolDown {x y : X} : y ∈ iolDown x ↔ leL y x :=
  Iff.rfl

/-- The orthogonal complement $Y^\perp = \{u \in X \mid \forall y \in Y,\; u \perp y\}$ of a
subset $Y \subseteq X$ in an implicative ortholattice. -/
def iolPerpSet (Y : Set X) : Set X :=
  {u : X | ∀ y ∈ Y, iolOrtho u y}

/-- Unfolded definition of `iolPerpSet`. -/
lemma iolPerpSet_def (Y : Set X) : iolPerpSet Y = {u : X | ∀ y ∈ Y, iolOrtho u y} := by
  rfl

/-- Membership characterization of `iolPerpSet`. -/
@[simp, grind =]
lemma mem_iolPerpSet {Y : Set X} {u : X} : u ∈ iolPerpSet Y ↔ ∀ y ∈ Y, iolOrtho u y :=
  Iff.rfl

/-- The principal down-set restricted to nonzero elements:
$\downarrow x \cap X' = \{u \in X' \mid u \le_L x\}$. -/
def principalDown (x : X) : Set (Nonzero X) :=
  {u : Nonzero X | leL u.val x}

/-- Unfolded definition of `principalDown`. -/
lemma principalDown_def (x : X) : principalDown x = {u : Nonzero X | leL u.val x} := by
  rfl

/-- Membership characterization of `principalDown`. -/
@[simp, grind =]
lemma mem_principalDown {x : X} {u : Nonzero X} : u ∈ principalDown x ↔ leL u.val x :=
  Iff.rfl

/-- The principal down-set of $0$ in $X'$ is empty. -/
@[simp, grind =]
lemma principalDown_zero : principalDown (0 : X) = ∅ := by
  ext u
  simp only [mem_principalDown, Set.mem_empty_iff_false, iff_false]
  intro h
  exact u.ne_zero (leL_antisymm h (zero_leL u.val))

/-- The principal down-set of $1$ in $X'$ is the entire space $X'$. -/
@[simp, grind =]
lemma principalDown_one : principalDown (1 : X) = Set.univ := by
  ext u
  simp only [mem_principalDown, Set.mem_univ, iff_true]
  exact leL_one u.val

/-- The intersection of $\downarrow x$ and $\downarrow x^*$ is $\{0\}$. -/
theorem iolDown_inter_iolDown_bCompl (x : X) :
    iolDown x ∩ iolDown (bCompl x) = {0} := by
  ext u
  simp only [Set.mem_inter_iff, mem_iolDown, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hux, hux'⟩
    have hxu : leL x (bCompl u) := by
      have h := iol_leL_iff_bCompl.mp hux'
      rwa [bCompl_bCompl] at h
    have huu : leL u (bCompl u) := leL_trans hux hxu
    exact iolOrtho_self_iff.mp (iolOrtho_iff_leL_bCompl.mpr huu)
  · rintro rfl
    exact ⟨zero_leL x, zero_leL (bCompl x)⟩

/-- The intersection of $\downarrow x$ with $\{u \in X \mid u \perp x\}$ is $\{0\}$. -/
theorem iolDown_inter_ortho_eq_singleton_zero (x : X) :
    iolDown x ∩ {u : X | iolOrtho u x} = {0} := by
  have heq : {u : X | iolOrtho u x} = iolDown (bCompl x) := by
    ext u
    exact iolOrtho_iff_leL_bCompl
  rw [heq]
  exact iolDown_inter_iolDown_bCompl x

/-- The orthogonal complement of $\downarrow x$ in $X$ is $\downarrow x^*$. -/
theorem iolPerpSet_iolDown (x : X) : iolPerpSet (iolDown x) = iolDown (bCompl x) := by
  ext u
  simp only [mem_iolPerpSet, mem_iolDown]
  constructor
  · intro h
    exact iolOrtho_iff_leL_bCompl.mp (h x (ImplicativeOrtholattice.leL_refl x))
  · intro h y hy
    exact iolOrtho_iff_leL_bCompl.mpr (leL_trans h (iol_leL_iff_bCompl.mp hy))

/-- The principal down-set $\downarrow x^*$ equals $\{u \in X \mid u \perp x\}$. -/
theorem iolDown_bCompl_eq_ortho (x : X) :
    iolDown (bCompl x) = {u : X | iolOrtho u x} := by
  ext u
  exact iolOrtho_iff_leL_bCompl.symm

/-- Nonzero-element intersection form of orthogonal complement of $\downarrow x$:
$(\downarrow x)^\perp \cap X' = \downarrow x^* \cap X' = x^\perp \cap X'$. -/
theorem iolPerpSet_iolDown_inter_ne_zero (x : X) :
    iolPerpSet (iolDown x) ∩ {u : X | u ≠ 0} = iolDown (bCompl x) ∩ {u : X | u ≠ 0} ∧
      iolDown (bCompl x) ∩ {u : X | u ≠ 0} = {u : X | iolOrtho u x} ∩ {u : X | u ≠ 0} := by
  rw [iolPerpSet_iolDown, iolDown_bCompl_eq_ortho]
  exact ⟨rfl, rfl⟩

/-- The orthogonal complement of $\downarrow x \cap X'$ in $(X', \perp)$ is
$\downarrow x^* \cap X'$. -/
theorem perpSet_principalDown (x : X) :
    perpSet (principalDown x) = principalDown (bCompl x) := by
  ext u
  simp only [mem_perpSet, mem_principalDown, ortho_nonzero_iff]
  constructor
  · intro h
    by_cases hx : x = 0
    · rw [hx, bCompl_zero]
      exact leL_one u.val
    · exact iolOrtho_iff_leL_bCompl.mp (h ⟨x, hx⟩ (ImplicativeOrtholattice.leL_refl x))
  · intro h v hv
    exact iolOrtho_iff_leL_bCompl.mpr (leL_trans h (iol_leL_iff_bCompl.mp hv))

/-- The principal down-set $\downarrow x^* \cap X'$ coincides with
$\{u \in X' \mid u \perp x\}$. -/
theorem principalDown_bCompl_eq_ortho (x : X) :
    principalDown (bCompl x) = {u : Nonzero X | iolOrtho u.val x} := by
  ext u
  exact iolOrtho_iff_leL_bCompl.symm

/-- Intersection of principal down-sets in $X$:
$(\downarrow x) \cap (\downarrow y) = \downarrow (x \to y^*)^*$. -/
theorem iolDown_inter_iolDown (x y : X) :
    iolDown x ∩ iolDown y = iolDown (bCompl (imp x (bCompl y))) := by
  ext u
  simp only [Set.mem_inter_iff, mem_iolDown]
  exact ⟨fun ⟨hx, hy⟩ ↦ invBE_leL_odot_of_leL hx hy,
    fun h ↦ ⟨leL_trans h (iol_odot_leL x y).1, leL_trans h (iol_odot_leL x y).2⟩⟩

/-- Intersection of principal down-sets in $X'$:
$(\downarrow x \cap X') \cap (\downarrow y \cap X') = \downarrow (x \to y^*)^* \cap X'$. -/
theorem principalDown_inter_principalDown (x y : X) :
    principalDown x ∩ principalDown y = principalDown (bCompl (imp x (bCompl y))) := by
  ext u
  simp only [Set.mem_inter_iff, mem_principalDown]
  exact ⟨fun ⟨hx, hy⟩ ↦ invBE_leL_odot_of_leL hx hy,
    fun h ↦ ⟨leL_trans h (iol_odot_leL x y).1, leL_trans h (iol_odot_leL x y).2⟩⟩

/-- Implication of principal down-sets in $X$:
$\downarrow (x \to y) = (\downarrow x \cap (\downarrow y)^\perp)^\perp$. -/
theorem iolDown_imp (x y : X) :
    iolDown (imp x y) = iolPerpSet (iolDown x ∩ iolPerpSet (iolDown y)) := by
  calc iolDown (imp x y)
      = iolDown (bCompl (bCompl (imp x y))) := by rw [bCompl_bCompl]
    _ = iolPerpSet (iolDown (bCompl (imp x y))) := (iolPerpSet_iolDown _).symm
    _ = iolPerpSet (iolDown (bCompl (imp x (bCompl (bCompl y))))) := by rw [bCompl_bCompl]
    _ = iolPerpSet (iolDown x ∩ iolDown (bCompl y)) := by rw [iolDown_inter_iolDown]
    _ = iolPerpSet (iolDown x ∩ iolPerpSet (iolDown y)) := by rw [iolPerpSet_iolDown]

/-- Implication of principal down-sets in $(X', \perp)$:
$\downarrow (x \to y) \cap X' =
((\downarrow x \cap X') \cap (\downarrow y \cap X')^\perp)^\perp$. -/
theorem principalDown_imp (x y : X) :
    principalDown (imp x y) = perpSet (principalDown x ∩ perpSet (principalDown y)) := by
  calc principalDown (imp x y)
      = principalDown (bCompl (bCompl (imp x y))) := by rw [bCompl_bCompl]
    _ = perpSet (principalDown (bCompl (imp x y))) := (perpSet_principalDown _).symm
    _ = perpSet (principalDown (bCompl (imp x (bCompl (bCompl y))))) := by rw [bCompl_bCompl]
    _ = perpSet (principalDown x ∩ principalDown (bCompl y)) := by
        rw [principalDown_inter_principalDown]
    _ = perpSet (principalDown x ∩ perpSet (principalDown y)) := by
        rw [perpSet_principalDown]

/-- Every principal down-set $\downarrow x \cap X'$ is orthoclosed in $(X', \perp)$. -/
theorem isOrthoclosed_principalDown (x : X) : IsOrthoclosed (principalDown x) := by
  rw [isOrthoclosed_iff, perpSet_principalDown, perpSet_principalDown, bCompl_bCompl]

/-- The principal down-set $\downarrow x \cap X'$ bundled as an element of
$\mathcal{CL}(X', \perp)$. -/
def principalDownOrthoclosed (x : X) : Orthoclosed (Nonzero X) :=
  ⟨principalDown x, isOrthoclosed_principalDown x⟩

/-- Underlying set of `principalDownOrthoclosed x`. -/
@[simp, grind =]
lemma coe_principalDownOrthoclosed (x : X) :
    (principalDownOrthoclosed x : Set (Nonzero X)) = principalDown x := by
  rfl

/-- Membership characterization of `principalDownOrthoclosed x`. -/
@[simp, grind =]
lemma mem_principalDownOrthoclosed {x : X} {u : Nonzero X} :
    u ∈ principalDownOrthoclosed x ↔ leL u.val x :=
  Iff.rfl

/-- The map $x \mapsto \downarrow x \cap X'$ is injective. -/
theorem principalDown_injective : Function.Injective (principalDown (X := X)) := by
  intro x y hxy
  by_cases hx : x = 0
  · subst hx
    rw [principalDown_zero] at hxy
    by_contra hy
    have hmem : (⟨y, Ne.symm hy⟩ : Nonzero X) ∈ principalDown y :=
      ImplicativeOrtholattice.leL_refl y
    rw [← hxy] at hmem
    exact hmem
  · have hle1 : leL x y := by
      have hmem : (⟨x, hx⟩ : Nonzero X) ∈ principalDown x := ImplicativeOrtholattice.leL_refl x
      rwa [hxy] at hmem
    have hy : y ≠ 0 := fun hy0 ↦ hx (leL_antisymm (hy0 ▸ hle1) (zero_leL x))
    have hle2 : leL y x := by
      have hmem : (⟨y, hy⟩ : Nonzero X) ∈ principalDown y := ImplicativeOrtholattice.leL_refl y
      rwa [← hxy] at hmem
    exact leL_antisymm hle1 hle2

/-- The map `principalDownOrthoclosed : X → Orthoclosed (Nonzero X)` is injective. -/
theorem principalDownOrthoclosed_injective :
    Function.Injective (principalDownOrthoclosed (X := X)) :=
  fun _ _ h ↦
    principalDown_injective (congrArg (fun A : Orthoclosed (Nonzero X) ↦ (A : Set (Nonzero X))) h)

end PrincipalDown

/-! ### Complete implicative ortholattices and the isomorphism $X \cong \mathcal{CL}(X', \perp)$ -/

section CompleteIOL

variable {X : Type*} [CompleteImplicativeOrtholattice X]

/-- Arbitrary intersections of principal down-sets in a complete implicative ortholattice:
$\bigcap_{y \in Y} (\downarrow y) = \downarrow (\bigwedge_{y \in Y} y)$. -/
theorem iInter_iolDown (Y : Set X) :
    (⋂ y ∈ Y, iolDown y) = iolDown (CompleteImplicativeOrtholattice.sInfL Y) := by
  ext u
  simp only [Set.mem_iInter, mem_iolDown]
  exact ⟨CompleteImplicativeOrtholattice.leL_sInfL,
    fun h y hy ↦ leL_trans h (CompleteImplicativeOrtholattice.sInfL_leL hy)⟩

/-- Arbitrary intersections of principal down-sets in $X'$:
$\bigcap_{y \in Y} (\downarrow y \cap X') = \downarrow (\bigwedge_{y \in Y} y) \cap X'$. -/
theorem iInter_principalDown (Y : Set X) :
    (⋂ y ∈ Y, principalDown y) = principalDown (CompleteImplicativeOrtholattice.sInfL Y) := by
  ext u
  simp only [Set.mem_iInter, mem_principalDown]
  exact ⟨CompleteImplicativeOrtholattice.leL_sInfL,
    fun h y hy ↦ leL_trans h (CompleteImplicativeOrtholattice.sInfL_leL hy)⟩

/-- Orthogonal complement in a complete implicative ortholattice as a principal down-set:
$Y^\perp = \downarrow (\bigwedge_{y \in Y} y^*)$. -/
theorem iolPerpSet_eq_iolDown_sInfL (Y : Set X) :
    iolPerpSet Y = iolDown (CompleteImplicativeOrtholattice.sInfL (bCompl '' Y)) := by
  ext u
  simp only [mem_iolPerpSet, mem_iolDown]
  constructor
  · intro h
    refine CompleteImplicativeOrtholattice.leL_sInfL ?_
    rintro _ ⟨y, hy, rfl⟩
    exact iolOrtho_iff_leL_bCompl.mp (h y hy)
  · intro h y hy
    exact iolOrtho_iff_leL_bCompl.mpr
      (leL_trans h (CompleteImplicativeOrtholattice.sInfL_leL ⟨y, hy, rfl⟩))

/-- Orthogonal complement in $(X', \perp)$ for a complete implicative ortholattice as a principal
down-set: $Y^\perp = \downarrow (\bigwedge_{u \in Y} u^*) \cap X'$. -/
theorem perpSet_eq_principalDown_sInfL (Y : Set (Nonzero X)) :
    perpSet Y =
      principalDown
        (CompleteImplicativeOrtholattice.sInfL ((fun u : Nonzero X ↦ bCompl u.val) '' Y)) := by
  ext v
  simp only [mem_perpSet, mem_principalDown, ortho_nonzero_iff]
  constructor
  · intro h
    refine CompleteImplicativeOrtholattice.leL_sInfL ?_
    rintro _ ⟨u, hu, rfl⟩
    exact iolOrtho_iff_leL_bCompl.mp (h u hu)
  · intro h u hu
    exact iolOrtho_iff_leL_bCompl.mpr
      (leL_trans h (CompleteImplicativeOrtholattice.sInfL_leL ⟨u, hu, rfl⟩))

/-- Every orthoclosed subset of $(X', \perp)$ for a complete implicative ortholattice is of the
form $\downarrow x \cap X'$ for some $x \in X$. -/
theorem orthoclosed_eq_range_principalDown (A : Orthoclosed (Nonzero X)) :
    ∃ x : X, A = principalDownOrthoclosed x := by
  refine ⟨CompleteImplicativeOrtholattice.sInfL
      ((fun u : Nonzero X ↦ bCompl u.val) '' perpSet (A : Set (Nonzero X))), ?_⟩
  apply SetLike.coe_injective
  rw [coe_principalDownOrthoclosed, ← perpSet_eq_principalDown_sInfL, A.perpSet_perpSet]

/-- Set-level description of the orthoclosed subsets of $(X', \perp)$ for a complete implicative
ortholattice: $\mathcal{CL}(X', \perp) = \{\downarrow x \cap X' \mid x \in X\}$. -/
theorem setOf_isOrthoclosed_eq_range_principalDown :
    {A : Set (Nonzero X) | IsOrthoclosed A} = Set.range (principalDown (X := X)) := by
  ext A
  simp only [Set.mem_range]
  constructor
  · intro hA
    rcases orthoclosed_eq_range_principalDown ⟨A, hA⟩ with ⟨x, hx⟩
    exact ⟨x, (congrArg (fun C : Orthoclosed (Nonzero X) ↦ (C : Set (Nonzero X))) hx).symm⟩
  · rintro ⟨x, rfl⟩
    exact isOrthoclosed_principalDown x

/-- The map `principalDownOrthoclosed` is surjective onto `Orthoclosed (Nonzero X)`. -/
theorem range_principalDownOrthoclosed :
    Set.range (principalDownOrthoclosed (X := X)) = Set.univ := by
  ext A
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  rcases orthoclosed_eq_range_principalDown A with ⟨x, hx⟩
  exact ⟨x, hx.symm⟩

/-- Every complete implicative ortholattice `X` is isomorphic as an implicative ortholattice to
$\mathcal{CL}(X', \perp)$ via $H(x) = \downarrow x \cap X'$. -/
noncomputable def completeIOLEquivOrthoclosed :
    @ImplicativeOrtholatticeEquiv X (Orthoclosed (Nonzero X)) _
      (orthoclosedImplicativeOrtholattice X) :=
  @ImplicativeOrtholatticeEquiv.mk X (Orthoclosed (Nonzero X)) _
    (orthoclosedImplicativeOrtholattice X)
    (Equiv.ofBijective principalDownOrthoclosed
      ⟨principalDownOrthoclosed_injective, fun A ↦
        let ⟨x, hx⟩ := orthoclosed_eq_range_principalDown A
        ⟨x, hx.symm⟩⟩)
    (fun x y ↦ by
      apply SetLike.coe_injective
      change (principalDownOrthoclosed (imp x y) : Set (Nonzero X)) =
        ((@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra
          (principalDownOrthoclosed x) (principalDownOrthoclosed y) : Orthoclosed (Nonzero X)) :
          Set (Nonzero X))
      rw [orthoclosedIOL_imp_coe, coe_principalDownOrthoclosed, coe_principalDownOrthoclosed,
        coe_principalDownOrthoclosed, principalDown_imp])
    (by
      apply SetLike.coe_injective
      change (principalDownOrthoclosed (0 : X) : Set (Nonzero X)) =
        ((@Zero.zero _ (orthoclosedImplicativeOrtholattice X).toZero : Orthoclosed (Nonzero X)) :
          Set (Nonzero X))
      rw [orthoclosedIOL_zero_coe, coe_principalDownOrthoclosed, principalDown_zero])

/-- Pointwise evaluation of `completeIOLEquivOrthoclosed`:
$H(x) = \downarrow x \cap X'$. -/
@[simp]
lemma completeIOLEquivOrthoclosed_apply (x : X) :
    @DFunLike.coe _ _ _
      (@EquivLike.toFunLike _ _ _
        (@ImplicativeOrtholatticeEquiv.instEquivLike X (Orthoclosed (Nonzero X)) _
          (orthoclosedImplicativeOrtholattice X)))
      completeIOLEquivOrthoclosed x = principalDownOrthoclosed x := by
  rfl

end CompleteIOL

/-! ### Sasaki spaces from complete implicative orthomodular lattices -/

section CompleteIOMLSasaki

variable {X : Type*} [CompleteImplicativeOrthomodularLattice X]

/-- The Sasaki map onto an orthoclosed subset $A = \downarrow x \cap X'$ of $(X', \perp)$ for a
complete implicative orthomodular lattice, induced by restricting the Sasaki projection $\varphi_x$
to $\complement A^\perp = X' \setminus \downarrow x^*$. -/
def completeIOMLSasakiMap (A : Orthoclosed (Nonzero X)) : SasakiMap A :=
  let x : X := CompleteImplicativeOrtholattice.sInfL
    ((fun u : Nonzero X ↦ bCompl u.val) '' perpSet (A : Set (Nonzero X)))
  have hA : (A : Set (Nonzero X)) = principalDown x := by
    rw [← perpSet_eq_principalDown_sInfL, A.perpSet_perpSet]
  have hperp : perpSet (A : Set (Nonzero X)) = principalDown (bCompl x) := by
    rw [hA, perpSet_principalDown]
  { toFun := fun ⟨y, hy⟩ ↦
      have hnotle : ¬ leL y.val (bCompl x) := by
        simpa only [hperp, mem_principalDown] using hy
      have hne : sasakiProj x y.val ≠ 0 :=
        fun h0 ↦ hnotle (sasakiProj_eq_zero_iff.mp h0)
      have hmem : (⟨sasakiProj x y.val, hne⟩ : Nonzero X) ∈ A := by
        rw [← SetLike.mem_coe, hA, mem_principalDown]
        exact sasakiProj_leL x y.val
      ⟨⟨sasakiProj x y.val, hne⟩, hmem⟩
    map_mem' := fun u hu ↦ by
      have hle : leL u.val x := by
        rw [← SetLike.mem_coe, hA, mem_principalDown] at hu
        exact hu
      apply Subtype.ext
      apply Nonzero.ext
      exact sasakiProj_eq_self_iff.mpr hle
    ortho_map_iff' := fun u v ↦ by
      exact iolOrtho_sasakiProj_iff x u.1.val v.1.val }

/-- The associated orthogonality space $(X', \perp)$ of any complete implicative orthomodular
lattice is a Sasaki space. -/
theorem completeIOML_isSasakiSpace : IsSasakiSpace (Nonzero X) :=
  isSasakiSpace_iff.mpr fun A ↦ ⟨completeIOMLSasakiMap A⟩

/-- The associated orthogonality space $(X', \perp)$ of any complete implicative orthomodular
lattice is a Dacey space. -/
theorem completeIOML_isDaceySpace : IsDaceySpace (Nonzero X) :=
  isDaceySpace_nonzero_of_isSasakiSpace completeIOML_isSasakiSpace

end CompleteIOMLSasaki

/-- If a complete implicative ortholattice admits a full Sasaki set of projections, then its
associated orthogonality space $(X', \perp)$ is a Sasaki space. -/
theorem isSasakiSpace_of_exists_isFullSasakiProjSet {X : Type*}
    [CompleteImplicativeOrtholattice X]
    (h : ∃ S : Set (X → X), IsFullSasakiProjSet S) :
    IsSasakiSpace (Nonzero X) := by
  have hiom : ∀ x y : X, cap x (imp y x) = x := ioml_iff_exists_isFullSasakiProjSet.mpr h
  let _ : CompleteImplicativeOrthomodularLattice X := { cap_imp_self := hiom }
  exact completeIOML_isSasakiSpace

/-! ### Normal orthogonality spaces and block Boolean subalgebras -/

section NormalBlockBoolean

variable {X : Type*} [ImplicativeOrtholattice X]

/-- The associated orthogonality space $(X', \perp)$ is normal if and only if for every block
partition $(E_1, E_2)$, the pair $(E_2^\perp, E_1^\perp)$ is a decomposition of $(X', \perp)$. -/
theorem isNormal_nonzero_iff_perpSet_isDecomposition :
    IsNormal (Nonzero X) ↔
      ∀ ⦃E₁ E₂ : Set (Nonzero X)⦄, IsBlockPartition E₁ E₂ →
        IsDecomposition (perpSet E₂) (perpSet E₁) :=
  isNormal_iff_perpSet_isDecomposition

private lemma perpSet_perpSet_eq_perpSet_sdiff {E A : Set (Nonzero X)}
    (hN : IsNormal (Nonzero X)) (hE : IsBlock E) (hA : A ⊆ E) :
    perpSet (perpSet A) = perpSet (E \ A) ∧ perpSet A = perpSet (perpSet (E \ A)) := by
  by_cases hA0 : A = ∅
  · subst hA0
    rw [Set.sdiff_empty, perpSet_empty, perpSet_univ, perpSet_eq_empty_of_isBlock hE,
      perpSet_empty]
    exact ⟨rfl, rfl⟩
  · by_cases hD0 : E \ A = ∅
    · have hAE : A = E := Set.Subset.antisymm hA (Set.sdiff_eq_empty.mp hD0)
      subst hAE
      rw [hD0, perpSet_empty, perpSet_univ, perpSet_eq_empty_of_isBlock hE, perpSet_empty]
      exact ⟨rfl, rfl⟩
    · have hpart : IsBlockPartition A (E \ A) := by
        rw [isBlockPartition_iff]
        refine ⟨Set.nonempty_iff_ne_empty.mpr hA0, Set.nonempty_iff_ne_empty.mpr hD0,
          disjoint_sdiff_self_right, ?_⟩
        rwa [Set.union_sdiff_cancel hA]
      have hd := isDecomposition_iff.mp ((isNormal_nonzero_iff_perpSet_isDecomposition.mp hN) hpart)
      exact ⟨hd.2.2.1.symm, hd.2.2.2⟩

private lemma perpSet_perpSet_inter_of_subset_block {E A B : Set (Nonzero X)}
    (hN : IsNormal (Nonzero X)) (hE : IsBlock E) (hA : A ⊆ E) (hB : B ⊆ E) :
    perpSet (perpSet A) ∩ perpSet (perpSet B) = perpSet (perpSet (A ∩ B)) := by
  have h1 := (perpSet_perpSet_eq_perpSet_sdiff hN hE hA).1
  have h2 := (perpSet_perpSet_eq_perpSet_sdiff hN hE hB).1
  have h3 := (perpSet_perpSet_eq_perpSet_sdiff hN hE
    ((Set.inter_subset_left (s := A) (t := B)).trans hA)).1
  calc perpSet (perpSet A) ∩ perpSet (perpSet B)
      = perpSet (E \ A) ∩ perpSet (E \ B) := by rw [h1, h2]
    _ = perpSet ((E \ A) ∪ (E \ B)) := (perpSet_union _ _).symm
    _ = perpSet (E \ (A ∩ B)) := by rw [Set.sdiff_inter]
    _ = perpSet (perpSet (A ∩ B)) := h3.symm

private lemma perpSet_inter_perpSet_of_subset_block {E A B : Set (Nonzero X)}
    (hN : IsNormal (Nonzero X)) (hE : IsBlock E) (hA : A ⊆ E) (hB : B ⊆ E) :
    perpSet (perpSet (perpSet A) ∩ perpSet (perpSet (perpSet B))) =
      perpSet (perpSet ((E \ A) ∪ B)) := by
  have hBsdiff : E \ B ⊆ E := Set.sdiff_subset
  have hBperp : perpSet (perpSet (perpSet B)) = perpSet (perpSet (E \ B)) := by
    rw [perpSet_perpSet_perpSet, (perpSet_perpSet_eq_perpSet_sdiff hN hE hB).2]
  have hAB : A ∩ (E \ B) = A \ B := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hxA, _, hxB⟩ ↦ ⟨hxA, hxB⟩, fun ⟨hxA, hxB⟩ ↦ ⟨hxA, hA hxA, hxB⟩⟩
  have hdiff : E \ (A \ B) = (E \ A) ∪ B := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, not_and, not_not]
    constructor
    · intro ⟨hxE, hx⟩
      by_cases hxA : x ∈ A
      · exact Or.inr (hx hxA)
      · exact Or.inl ⟨hxE, hxA⟩
    · rintro (⟨hxE, hxA⟩ | hxB)
      · exact ⟨hxE, fun h ↦ (hxA h).elim⟩
      · exact ⟨hB hxB, fun _ ↦ hxB⟩
  calc perpSet (perpSet (perpSet A) ∩ perpSet (perpSet (perpSet B)))
      = perpSet (perpSet (perpSet A) ∩ perpSet (perpSet (E \ B))) := by rw [hBperp]
    _ = perpSet (perpSet (perpSet (A ∩ (E \ B)))) := by
        rw [perpSet_perpSet_inter_of_subset_block hN hE hA hBsdiff]
    _ = perpSet (A \ B) := by rw [perpSet_perpSet_perpSet, hAB]
    _ = perpSet (perpSet (E \ (A \ B))) :=
        (perpSet_perpSet_eq_perpSet_sdiff hN hE (Set.sdiff_subset.trans hA)).2
    _ = perpSet (perpSet ((E \ A) ∪ B)) := by rw [hdiff]

/-- Given a block $E$ in a normal associated orthogonality space $(X', \perp)$, the family
$\mathcal{B}_E = \{A^{\perp\perp} \mid A \subseteq E\}$ forms an implicative subalgebra of
$\mathcal{CL}(X', \perp)$. -/
def blockBooleanSubalgebra {E : Set (Nonzero X)}
    (hN : IsNormal (Nonzero X)) (hE : IsBlock E) :
    @ImplicativeSubalgebra (Orthoclosed (Nonzero X)) (orthoclosedImplicativeOrtholattice X) :=
  @ImplicativeSubalgebra.mk (Orthoclosed (Nonzero X)) (orthoclosedImplicativeOrtholattice X)
    {C : Orthoclosed (Nonzero X) | ∃ A ⊆ E, (C : Set (Nonzero X)) = perpSet (perpSet A)}
    (by
      refine ⟨∅, Set.empty_subset E, ?_⟩
      change ((@Zero.zero _ (orthoclosedImplicativeOrtholattice X).toZero :
        Orthoclosed (Nonzero X)) : Set (Nonzero X)) = perpSet (perpSet ∅)
      rw [orthoclosedIOL_zero_coe, perpSet_empty, perpSet_univ])
    (by
      refine ⟨E, Set.Subset.rfl, ?_⟩
      change ((@One.one _ (orthoclosedImplicativeOrtholattice X).toOne :
        Orthoclosed (Nonzero X)) : Set (Nonzero X)) = perpSet (perpSet E)
      rw [orthoclosedIOL_one_coe, perpSet_perpSet_eq_univ_of_isBlock hE])
    (by
      intro C₁ C₂ hC₁ hC₂
      rcases hC₁ with ⟨A, hA, hC₁A⟩
      rcases hC₂ with ⟨B, hB, hC₂B⟩
      refine ⟨(E \ A) ∪ B, Set.union_subset Set.sdiff_subset hB, ?_⟩
      rw [orthoclosedIOL_imp_coe, hC₁A, hC₂B]
      exact perpSet_inter_perpSet_of_subset_block hN hE hA hB)

/-- Membership characterization of `blockBooleanSubalgebra`. -/
@[simp, grind =]
lemma mem_blockBooleanSubalgebra_iff {E : Set (Nonzero X)}
    (hN : IsNormal (Nonzero X)) (hE : IsBlock E) {C : Orthoclosed (Nonzero X)} :
    C ∈ @ImplicativeSubalgebra.carrier _ (orthoclosedImplicativeOrtholattice X)
      (blockBooleanSubalgebra hN hE) ↔
      ∃ A ⊆ E, (C : Set (Nonzero X)) = perpSet (perpSet A) :=
  Iff.rfl

/-- For every block $E$ in a normal associated orthogonality space $(X', \perp)$, the subalgebra
$\mathcal{B}_E = \{A^{\perp\perp} \mid A \subseteq E\}$ is an implicative Boolean subalgebra of
$\mathcal{CL}(X', \perp)$. -/
theorem blockBooleanSubalgebra_isImplicativeBoolean {E : Set (Nonzero X)}
    (hN : IsNormal (Nonzero X)) (hE : IsBlock E) :
    @ImplicativeSubalgebra.IsImplicativeBoolean _ (orthoclosedImplicativeOrtholattice X)
      (blockBooleanSubalgebra hN hE) := by
  rw [@ImplicativeSubalgebra.isImplicativeBoolean_iff _ (orthoclosedImplicativeOrtholattice X)]
  intro C₁ hC₁ C₂ hC₂
  rcases (mem_blockBooleanSubalgebra_iff hN hE).mp hC₁ with ⟨A, hA, hC₁A⟩
  rcases (mem_blockBooleanSubalgebra_iff hN hE).mp hC₂ with ⟨B, hB, hC₂B⟩
  apply SetLike.coe_injective
  have hC₂_compl :
      ((@bCompl _ (orthoclosedImplicativeOrtholattice X).toBoundedBEAlgebra C₂ :
        Orthoclosed (Nonzero X)) : Set (Nonzero X)) = perpSet (perpSet (E \ B)) := by
    rw [orthoclosedIOL_bCompl_coe, hC₂B, perpSet_perpSet_perpSet,
      (perpSet_perpSet_eq_perpSet_sdiff hN hE hB).2]
  have hmid :
      ((@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra
        (@bCompl _ (orthoclosedImplicativeOrtholattice X).toBoundedBEAlgebra C₂) C₁ :
        Orthoclosed (Nonzero X)) : Set (Nonzero X)) = perpSet (perpSet ((E \ (E \ B)) ∪ A)) := by
    rw [orthoclosedIOL_imp_coe, hC₂_compl, hC₁A]
    exact perpSet_inter_perpSet_of_subset_block hN hE Set.sdiff_subset hA
  have hlhs :
      ((@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra
        (@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra
          (@bCompl _ (orthoclosedImplicativeOrtholattice X).toBoundedBEAlgebra C₂) C₁) C₂ :
        Orthoclosed (Nonzero X)) : Set (Nonzero X)) =
        perpSet (perpSet ((E \ ((E \ (E \ B)) ∪ A)) ∪ B)) := by
    rw [orthoclosedIOL_imp_coe, hmid, hC₂B]
    exact perpSet_inter_perpSet_of_subset_block hN hE
      (Set.union_subset Set.sdiff_subset hA) hB
  have hrhs :
      ((@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra C₁ C₂ :
        Orthoclosed (Nonzero X)) : Set (Nonzero X)) = perpSet (perpSet ((E \ A) ∪ B)) := by
    rw [orthoclosedIOL_imp_coe, hC₁A, hC₂B]
    exact perpSet_inter_perpSet_of_subset_block hN hE hA hB
  have hset : (E \ ((E \ (E \ B)) ∪ A)) ∪ B = (E \ A) ∪ B := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not]
    constructor
    · rintro (⟨hxE, _, hxA⟩ | hxB)
      · exact Or.inl ⟨hxE, hxA⟩
      · exact Or.inr hxB
    · rintro (⟨hxE, hxA⟩ | hxB)
      · by_cases hxB' : x ∈ B
        · exact Or.inr hxB'
        · exact Or.inl ⟨hxE, fun _ h ↦ hxB' (h hxE), hxA⟩
      · exact Or.inr hxB
  rw [hlhs, hrhs, hset]

end NormalBlockBoolean

attribute [nolint defsWithUnderscore]
  iolDown iolPerpSet principalDown principalDownOrthoclosed completeIOLEquivOrthoclosed
  completeIOMLSasakiMap blockBooleanSubalgebra

end Papers.arxiv_2503_01848

end
