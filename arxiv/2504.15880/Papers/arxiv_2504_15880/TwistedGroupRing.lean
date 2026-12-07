module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "On key exchange
   protocol based on Two-side multiplication action", arXiv:2504.15880 (v2),
   https://arxiv.org/abs/2504.15880v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.RingTheory.AlgebraTower
public import Papers.arxiv_2504_15880.TwoSidedAction
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Adjoint Operators, Extended Diffie-Hellman, and Twisted Group Ring Key Exchange

This module formalizes the general semigroup-adjoint and twisted group ring theory of Section 2.2
(`\subsection{Finite ring}`) of Alvaro Otero Sanchez, *On key exchange protocol based on Two-side
multiplication action* (`arXiv:2504.15880v2`):

1. **Adjoint operators on semigroups and Extended Diffie-Hellman key exchange**
   (`IsRightAdjointOn`, `IsLeftAdjointOn`, `IsSemigroupAction`, `extendedDH_key_agreement`):
   Definition 2.11 and Protocol 2.12, formalizing right-adjoint symmetry ($a \cdot b^* = b \cdot
   a^*$), left-adjoint symmetry ($a^* \cdot b = b^* \cdot a$), semigroup actions
   $\varphi : G \to S \to S$, and the extended Diffie-Hellman shared-key agreement chain
   $\varphi(a^*, pk_B) = \varphi(a^*, \varphi(b, h)) = \varphi(a^* b, h) = \varphi(b^* a, h) =
   \varphi(b^*, \varphi(a, h)) = \varphi(b^*, pk_A)$.
2. **Normalized $2$-cocycles, twisted group rings $K^\alpha G$, commutative subalgebras
   $T_1 = K C$, and base-field bases**
   (`IsNormalizedTwoCocycle`, `isNormalizedTwoCocycle_iff_isFactorSet`, `twistedTerm`,
   `twistedTerm_mul_twistedTerm`, `twistedSpan`, `twistedSpan_mul_comm`,
   `isCommutativeSet_twistedSpan`, `isCommutativeSet_twistedSpan_of_subset_center`,
   `twistedSubalgebra`, `commSemiringTwistedSubalgebra`, `commRingTwistedSubalgebra`,
   `commSemiringTwistedSubalgebra_of_subset_center`, `commRingTwistedSubalgebra_of_subset_center`,
   `twistedSpanKBasis`, `twistedSpanBasis`, `mem_span_twistedTerm_of_mem_twistedSpan`): Definitions
   2.13-2.14, Lemma 2.15 (showing $T_1 = K C$ is a commutative ring / $K$-subalgebra when $C$ is a
   commuting submonoid or central subgroup with symmetric $\alpha$), and the $F$-basis
   $\{v_i \overline{g} : i \in \iota_K, g \in C\}$ of $K C$ obtained from an $F$-basis
   $\{v_i\}$ of $K$, all on canonical `TauCeti.IsFactorSet` and `TauCeti.twistedMonoidAlgebra`.
3. **Twisted group ring key exchange and linear cryptanalysis with adjoint**
   (`aliceAdjointSharedKey`, `bobAdjointSharedKey`, `twistedGroupRing_key_agreement`,
   `adjointBilinearExpansion`, `adjointAttackEval`, `adjoint_attack_key_recovery`,
   `adjointBilinearExpansion_prod`, `exists_adjointBilinearExpansion_eq`): Protocol 2.16
   and Equations (11)-(12), proving key agreement $a pk_B b^* = a c h d b^* = c a h b d^* =
   c pk_A d^*$, proving that the bilinear linear system
   $a h b = \sum_{i, j} z_{ij} (L_i^1 h L_j^2)$ always admits a solution $z_{ij} = c_i^1 c_j^2$
   whenever $a, b$ lie in the $F$-spans of $L_1, L_2$, and proving that any $F$-linear solution
   $z_{ij}$ recovers the shared key via
   $\sum_{i, j} z_{ij} (L_i^1 pk_B (L_j^2)^*) = c a h b d^*$.

## Main declarations

- `Papers.arxiv_2504_15880.IsRightAdjointOn`,
  `Papers.arxiv_2504_15880.IsLeftAdjointOn`,
  `Papers.arxiv_2504_15880.IsSemigroupAction`,
  `Papers.arxiv_2504_15880.extendedDH_key_agreement`
- `Papers.arxiv_2504_15880.IsNormalizedTwoCocycle`,
  `Papers.arxiv_2504_15880.isNormalizedTwoCocycle_iff_isFactorSet`,
  `Papers.arxiv_2504_15880.twistedTerm`,
  `Papers.arxiv_2504_15880.twistedTerm_mul_twistedTerm`,
  `Papers.arxiv_2504_15880.twistedSpan`,
  `Papers.arxiv_2504_15880.twistedSpan_mul_comm`,
  `Papers.arxiv_2504_15880.isCommutativeSet_twistedSpan_of_subset_center`,
  `Papers.arxiv_2504_15880.twistedSubalgebra`,
  `Papers.arxiv_2504_15880.commSemiringTwistedSubalgebra`,
  `Papers.arxiv_2504_15880.commRingTwistedSubalgebra`,
  `Papers.arxiv_2504_15880.commRingTwistedSubalgebra_of_subset_center`,
  `Papers.arxiv_2504_15880.twistedSpanKBasis`,
  `Papers.arxiv_2504_15880.twistedSpanBasis`
- `Papers.arxiv_2504_15880.aliceAdjointSharedKey`,
  `Papers.arxiv_2504_15880.bobAdjointSharedKey`,
  `Papers.arxiv_2504_15880.twistedGroupRing_key_agreement`,
  `Papers.arxiv_2504_15880.adjoint_attack_key_recovery`,
  `Papers.arxiv_2504_15880.adjointBilinearExpansion_prod`,
  `Papers.arxiv_2504_15880.exists_adjointBilinearExpansion_eq`

## Source correspondence

- `Arkiv.tex`, Section 2.2 (`\subsection{Finite ring}`):
  - Definition 2.11 (lines 280-285): `IsRightAdjointOn`, `IsLeftAdjointOn`.
  - Protocol 2.12 (lines 289-300): `IsSemigroupAction`, `extendedDH_key_agreement`.
  - Definition 2.13 (lines 304-315): `IsNormalizedTwoCocycle`,
    `isNormalizedTwoCocycle_iff_isFactorSet`.
  - Definition 2.14 (lines 317-323): `twistedTerm`, `twistedTerm_mul_twistedTerm`.
  - Lemma 2.15 (lines 326-334): `twistedSpan`, `twistedSpan_mul_comm`,
    `isCommutativeSet_twistedSpan`, `isCommutativeSet_twistedSpan_of_subset_center`,
    `twistedSubalgebra`, `commSemiringTwistedSubalgebra`, `commRingTwistedSubalgebra`,
    `commSemiringTwistedSubalgebra_of_subset_center`, `commRingTwistedSubalgebra_of_subset_center`.
  - Base-field basis construction (line 355): `twistedSpanKBasis`, `twistedSpanBasis`,
    `mem_span_twistedTerm_of_mem_twistedSpan`.
  - Protocol 2.16 & Equations (11)-(12) (lines 338-368): `aliceAdjointSharedKey`,
    `bobAdjointSharedKey`, `twistedGroupRing_key_agreement`, `adjointBilinearExpansion`,
    `adjointAttackEval`, `adjoint_attack_key_recovery`, `adjointBilinearExpansion_prod`,
    `exists_adjointBilinearExpansion_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15880

/-! ### 1. Adjoint Maps on Semigroups and Extended Diffie-Hellman Protocol -/

section AdjointAndExtendedDH

variable {G S : Type*}

/-- **Right-adjoint symmetry on a subset $T \subseteq G$ (Definition 2.11, Equation (9))**:
a map $(-)^* : G \to G$ satisfies $a \cdot b^* = b \cdot a^*$ for all $a, b \in T$. -/
def IsRightAdjointOn [Mul G] (T : Set G) (starMap : G → G) : Prop :=
  ∀ ⦃a : G⦄, a ∈ T → ∀ ⦃b : G⦄, b ∈ T → a * starMap b = b * starMap a

/-- Definitional equality for `IsRightAdjointOn`. -/
theorem isRightAdjointOn_def [Mul G] (T : Set G) (starMap : G → G) :
    IsRightAdjointOn T starMap =
      (∀ ⦃a : G⦄, a ∈ T → ∀ ⦃b : G⦄, b ∈ T → a * starMap b = b * starMap a) := rfl

/-- Unfolding equivalence for `IsRightAdjointOn`. -/
@[simp, grind =]
theorem isRightAdjointOn_iff [Mul G] {T : Set G} {starMap : G → G} :
    IsRightAdjointOn T starMap ↔
      ∀ ⦃a : G⦄, a ∈ T → ∀ ⦃b : G⦄, b ∈ T → a * starMap b = b * starMap a := Iff.rfl

/-- **Left-adjoint symmetry on a subset $T \subseteq G$ (Protocol 2.12)**:
a map $(-)^* : G \to G$ satisfies $a^* \cdot b = b^* \cdot a$ for all $a, b \in T$. -/
def IsLeftAdjointOn [Mul G] (T : Set G) (starMap : G → G) : Prop :=
  ∀ ⦃a : G⦄, a ∈ T → ∀ ⦃b : G⦄, b ∈ T → starMap a * b = starMap b * a

/-- Definitional equality for `IsLeftAdjointOn`. -/
theorem isLeftAdjointOn_def [Mul G] (T : Set G) (starMap : G → G) :
    IsLeftAdjointOn T starMap =
      (∀ ⦃a : G⦄, a ∈ T → ∀ ⦃b : G⦄, b ∈ T → starMap a * b = starMap b * a) := rfl

/-- Unfolding equivalence for `IsLeftAdjointOn`. -/
@[simp, grind =]
theorem isLeftAdjointOn_iff [Mul G] {T : Set G} {starMap : G → G} :
    IsLeftAdjointOn T starMap ↔
      ∀ ⦃a : G⦄, a ∈ T → ∀ ⦃b : G⦄, b ∈ T → starMap a * b = starMap b * a := Iff.rfl

/-- A left action $\varphi : G \to S \to S$ of a semigroup $G$ on a set $S$ satisfies the
associativity law $\varphi(g_1, \varphi(g_2, s)) = \varphi(g_1 g_2, s)$. -/
def IsSemigroupAction [Mul G] (φ : G → S → S) : Prop :=
  ∀ (g₁ g₂ : G) (s : S), φ g₁ (φ g₂ s) = φ (g₁ * g₂) s

/-- Definitional equality for `IsSemigroupAction`. -/
theorem isSemigroupAction_def [Mul G] (φ : G → S → S) :
    IsSemigroupAction φ = ∀ (g₁ g₂ : G) (s : S), φ g₁ (φ g₂ s) = φ (g₁ * g₂) s := rfl

/-- **Extended Diffie-Hellman key agreement over a semigroup action (Protocol 2.12)**:
if $\varphi : G \to S \to S$ is a semigroup action, $starMap : G \to G$ satisfies
$a^* \cdot b = b^* \cdot a$ on $T \subseteq G$, and Alice and Bob choose $a, b \in T$ with public
keys $pk_A = \varphi(a, h)$ and $pk_B = \varphi(b, h)$, then
$\varphi(a^*, pk_B) = \varphi(a^* b, h) = \varphi(b^* a, h) = \varphi(b^*, pk_A)$. -/
theorem extendedDH_key_agreement [Mul G] {φ : G → S → S} (hφ : IsSemigroupAction φ)
    {T : Set G} {starMap : G → G} (hstar : IsLeftAdjointOn T starMap)
    (h : S) {a b : G} (ha : a ∈ T) (hb : b ∈ T) :
    φ (starMap a) (φ b h) = φ (starMap a * b) h ∧
      φ (starMap a * b) h = φ (starMap b * a) h ∧
      φ (starMap b * a) h = φ (starMap b) (φ a h) ∧
      φ (starMap a) (φ b h) = φ (starMap b) (φ a h) := by
  have h1 : φ (starMap a) (φ b h) = φ (starMap a * b) h := hφ (starMap a) b h
  have h2 : φ (starMap a * b) h = φ (starMap b * a) h := congrArg (fun g ↦ φ g h) (hstar ha hb)
  have h3 : φ (starMap b * a) h = φ (starMap b) (φ a h) := (hφ (starMap b) a h).symm
  exact ⟨h1, h2, h3, h1.trans (h2.trans h3)⟩

end AdjointAndExtendedDH

/-! ### 2. Normalized $2$-Cocycles, Twisted Group Rings $K^\alpha G$, and Lemma 2.15 -/

section TwistedGroupRingGeneral

variable {K G A : Type*}

/-- **Normalized $2$-cocycle (Definition 2.13)**: a map $\alpha : G \to G \to A$ from a group $G$
to an abelian group $A$ satisfying $\alpha(g, 1) = \alpha(1, g) = 1$ and
$\alpha(g, h) \alpha(gh, k) = \alpha(g, hk) \alpha(h, k)$. -/
structure IsNormalizedTwoCocycle [One G] [Mul G] [CommGroup A] (α : G → G → A) : Prop where
  /-- Right normalization: $\alpha(g, 1) = 1$. -/
  map_one_right : ∀ g : G, α g 1 = 1
  /-- Left normalization: $\alpha(1, g) = 1$. -/
  map_one_left : ∀ g : G, α 1 g = 1
  /-- Multiplicative $2$-cocycle identity:
  $\alpha(g, h) \alpha(gh, k) = \alpha(g, hk) \alpha(h, k)$. -/
  cocycle_eq : ∀ g h k : G, α g h * α (g * h) k = α g (h * k) * α h k

/-- Definitional characterization of `IsNormalizedTwoCocycle`. -/
theorem isNormalizedTwoCocycle_def [One G] [Mul G] [CommGroup A] (α : G → G → A) :
    IsNormalizedTwoCocycle α ↔
      (∀ g : G, α g 1 = 1) ∧ (∀ g : G, α 1 g = 1) ∧
        (∀ g h k : G, α g h * α (g * h) k = α g (h * k) * α h k) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A map $\alpha : G \to G \to K^\times$ into the units of a commutative ring $K$ satisfies
Definition 2.13 (`IsNormalizedTwoCocycle`) if and only if it is a canonical
`TauCeti.IsFactorSet`. -/
theorem isNormalizedTwoCocycle_iff_isFactorSet [CommSemiring K] [Monoid G] (α : G → G → Kˣ) :
    IsNormalizedTwoCocycle α ↔ TauCeti.IsFactorSet α := by
  constructor
  · intro h
    refine { cocycle := fun g x j ↦ ?_, one_left := h.map_one_left }
    rw [mul_comm (α (g * x) j), h.cocycle_eq g x j, mul_comm]
  · intro h
    refine { map_one_right := @TauCeti.IsFactorSet.one_right _ _ _ _ _ h
             map_one_left := @TauCeti.IsFactorSet.one_left _ _ _ _ _ h
             cocycle_eq := fun g x k ↦ ?_ }
    rw [mul_comm (α g x), @TauCeti.IsFactorSet.cocycle _ _ _ _ _ h g x k, mul_comm]

/-- Scalar-basis monomial $a \overline{g} = a \bullet \mathrm{of}(g)$ in the twisted group ring
$K^\alpha G$ (`TauCeti.twistedMonoidAlgebra K G α`). -/
noncomputable def twistedTerm [CommSemiring K] [Monoid G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α]
    (a : K) (g : G) : TauCeti.twistedMonoidAlgebra K G α :=
  a • TauCeti.TwistedMonoidAlgebra.of g

/-- Definitional equality for `twistedTerm`. -/
theorem twistedTerm_def [CommSemiring K] [Monoid G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α]
    (a : K) (g : G) :
    twistedTerm α a g = a • TauCeti.TwistedMonoidAlgebra.of g := rfl

/-- **Twisted group ring monomial multiplication (Definition 2.14, Equation (10))**:
$(a \overline{g})(b \overline{h}) = (a b \alpha(g, h)) \overline{g h}$. -/
@[simp, grind =]
theorem twistedTerm_mul_twistedTerm [CommSemiring K] [Monoid G] (α : G → G → Kˣ)
    [TauCeti.IsFactorSet α] (a b : K) (g h : G) :
    twistedTerm α a g * twistedTerm α b h =
      twistedTerm α (a * b * (α g h : K)) (g * h) := by
  simp only [twistedTerm_def, smul_mul_assoc, mul_smul_comm,
    TauCeti.TwistedMonoidAlgebra.of_mul_of, smul_smul]
  congr 1
  ring

/-- The $K$-submodule $K C \subseteq K^\alpha G$ spanned by the basis elements
$\{\overline{g} : g \in C\}$ for a subset $C \subseteq G$. -/
noncomputable def twistedSpan (K : Type*) {G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] (C : Set G) :
    Submodule K (TauCeti.twistedMonoidAlgebra K G α) :=
  Submodule.span K (TauCeti.TwistedMonoidAlgebra.of '' C)

/-- Definitional equality for `twistedSpan`. -/
theorem twistedSpan_def (K : Type*) {G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] (C : Set G) :
    twistedSpan K α C = Submodule.span K (TauCeti.TwistedMonoidAlgebra.of '' C) := rfl

/-- Every basis element $\overline{g}$ with $g \in C$ belongs to `twistedSpan K α C`. -/
theorem of_mem_twistedSpan [CommSemiring K] [Monoid G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α]
    {C : Set G} {g : G} (hg : g ∈ C) :
    TauCeti.TwistedMonoidAlgebra.of g ∈ twistedSpan K α C :=
  Submodule.subset_span ⟨g, hg, rfl⟩

/-- Every monomial $a \overline{g}$ with $g \in C$ belongs to `twistedSpan K α C`. -/
theorem twistedTerm_mem_twistedSpan [CommSemiring K] [Monoid G] (α : G → G → Kˣ)
    [TauCeti.IsFactorSet α] {C : Set G} (a : K) {g : G} (hg : g ∈ C) :
    twistedTerm α a g ∈ twistedSpan K α C :=
  Submodule.smul_mem _ a (of_mem_twistedSpan α hg)

/-- **Commutativity of $T_1 = K C$ (Lemma 2.15)**: if $K$ is a commutative semiring, elements of
$C \subseteq G$ commute pairwise, and $\alpha(g, h) = \alpha(h, g)$ for all $g, h \in C$, then any
two elements $x, y \in K C$ commute in $K^\alpha G$. -/
theorem twistedSpan_mul_comm [CommSemiring K] [Monoid G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α]
    {C : Set G} (hC : IsCommutativeSet C)
    (hα : ∀ ⦃g : G⦄, g ∈ C → ∀ ⦃h : G⦄, h ∈ C → α g h = α h g)
    {x y : TauCeti.twistedMonoidAlgebra K G α}
    (hx : x ∈ twistedSpan K α C) (hy : y ∈ twistedSpan K α C) :
    x * y = y * x := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨g, hg, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨h, hh, rfl⟩
      rw [TauCeti.TwistedMonoidAlgebra.of_mul_of, TauCeti.TwistedMonoidAlgebra.of_mul_of,
        hα hg hh, hC hg hh]
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | smul r v _ ih => rw [mul_smul_comm, smul_mul_assoc, ih]
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
  | smul r u _ ih => rw [smul_mul_assoc, mul_smul_comm, ih]

/-- Under the hypotheses of Lemma 2.15, the carrier of $T_1 = K C$ is a commutative subset of
$K^\alpha G$. -/
theorem isCommutativeSet_twistedSpan [CommSemiring K] [Monoid G] (α : G → G → Kˣ)
    [TauCeti.IsFactorSet α] {C : Set G} (hC : IsCommutativeSet C)
    (hα : ∀ ⦃g : G⦄, g ∈ C → ∀ ⦃h : G⦄, h ∈ C → α g h = α h g) :
    IsCommutativeSet (twistedSpan K α C : Set (TauCeti.twistedMonoidAlgebra K G α)) :=
  fun _ hx _ hy ↦ twistedSpan_mul_comm α hC hα hx hy

/-- **Lemma 2.15 for subsets of the center $Z(G)$**: if $C \subseteq Z(G)$ and
$\alpha(g, h) = \alpha(h, g)$ for all $g, h \in C$, then $T_1 = K C$ is a commutative subset of
$K^\alpha G$. -/
theorem isCommutativeSet_twistedSpan_of_subset_center [CommSemiring K] [Group G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] {C : Set G}
    (hC : C ⊆ (Subgroup.center G : Set G))
    (hα : ∀ ⦃g : G⦄, g ∈ C → ∀ ⦃h : G⦄, h ∈ C → α g h = α h g) :
    IsCommutativeSet (twistedSpan K α C : Set (TauCeti.twistedMonoidAlgebra K G α)) :=
  isCommutativeSet_twistedSpan α
    (fun _ hg b _ ↦ (Subgroup.mem_center_iff.mp (hC hg) b).symm) hα

/-- For a submonoid $C \le G$, the $K$-span $T_1 = K C$ is closed under multiplication and forms a
$K$-subalgebra of $K^\alpha G$ (Lemma 2.15). -/
noncomputable def twistedSubalgebra (K : Type*) {G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] (C : Submonoid G) :
    Subalgebra K (TauCeti.twistedMonoidAlgebra K G α) where
  carrier := (twistedSpan K α (C : Set G) : Set (TauCeti.twistedMonoidAlgebra K G α))
  mul_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨g, hg, rfl⟩
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨h, hh, rfl⟩
        rw [TauCeti.TwistedMonoidAlgebra.of_mul_of]
        exact Submodule.smul_mem _ _ (of_mem_twistedSpan α (C.mul_mem hg hh))
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r v _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  one_mem' := by
    change (1 : TauCeti.twistedMonoidAlgebra K G α) ∈ twistedSpan K α (C : Set G)
    rw [← TauCeti.TwistedMonoidAlgebra.of_one]
    exact of_mem_twistedSpan α C.one_mem
  add_mem' := (twistedSpan K α (C : Set G)).add_mem'
  zero_mem' := (twistedSpan K α (C : Set G)).zero_mem'
  algebraMap_mem' r := by
    change algebraMap K (TauCeti.twistedMonoidAlgebra K G α) r ∈ twistedSpan K α (C : Set G)
    rw [Algebra.algebraMap_eq_smul_one, ← TauCeti.TwistedMonoidAlgebra.of_one]
    exact Submodule.smul_mem _ r (of_mem_twistedSpan α C.one_mem)

/-- The underlying $K$-submodule of `twistedSubalgebra K α C` is `twistedSpan K α (C : Set G)`. -/
@[simp, grind =]
theorem toSubmodule_twistedSubalgebra (K : Type*) {G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] (C : Submonoid G) :
    (twistedSubalgebra K α C).toSubmodule = twistedSpan K α (C : Set G) := rfl

/-- Membership in `twistedSubalgebra K α C` is membership in `twistedSpan K α (C : Set G)`. -/
@[simp, grind =]
theorem mem_twistedSubalgebra_iff {K G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] {C : Submonoid G}
    {x : TauCeti.twistedMonoidAlgebra K G α} :
    x ∈ twistedSubalgebra K α C ↔ x ∈ twistedSpan K α (C : Set G) := Iff.rfl

/-- **Lemma 2.15 (commutative semiring structure on $T_1 = K C$)**: if $C \le G$ is a commuting
submonoid and $\alpha(g, h) = \alpha(h, g)$ for all $g, h \in C$, then `twistedSubalgebra K α C`
carries a `CommSemiring` structure. -/
@[instance_reducible]
noncomputable def commSemiringTwistedSubalgebra (K : Type*) {G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] {C : Submonoid G}
    (hC : IsCommutativeSet (C : Set G))
    (hα : ∀ ⦃g : G⦄, g ∈ C → ∀ ⦃h : G⦄, h ∈ C → α g h = α h g) :
    CommSemiring (twistedSubalgebra K α C) :=
  { (inferInstance : Semiring (twistedSubalgebra K α C)) with
    mul_comm := fun x y ↦ Subtype.ext (twistedSpan_mul_comm α hC hα x.2 y.2) }

/-- **Lemma 2.15 (commutative ring structure on $T_1 = K C$)**: if $K$ is a commutative ring,
$C \le G$ is a commuting submonoid, and $\alpha(g, h) = \alpha(h, g)$ for all $g, h \in C$, then
`twistedSubalgebra K α C` carries a `CommRing` structure. -/
@[instance_reducible]
noncomputable def commRingTwistedSubalgebra (K : Type*) {G : Type*} [CommRing K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] {C : Submonoid G}
    (hC : IsCommutativeSet (C : Set G))
    (hα : ∀ ⦃g : G⦄, g ∈ C → ∀ ⦃h : G⦄, h ∈ C → α g h = α h g) :
    CommRing (twistedSubalgebra K α C) :=
  { (inferInstance : Ring (twistedSubalgebra K α C)) with
    mul_comm := fun x y ↦ Subtype.ext (twistedSpan_mul_comm α hC hα x.2 y.2) }

/-- **Lemma 2.15 (central subgroup semiring corollary)**: if $C \le G$ is a subgroup contained in
the center $Z(G)$ and $\alpha(g, h) = \alpha(h, g)$ for all $g, h \in C$, then
`twistedSubalgebra K α C.toSubmonoid` is a commutative semiring. -/
@[instance_reducible]
noncomputable def commSemiringTwistedSubalgebra_of_subset_center (K : Type*) {G : Type*}
    [CommSemiring K] [Group G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α] {C : Subgroup G}
    (hC : (C : Set G) ⊆ (Subgroup.center G : Set G))
    (hα : ∀ ⦃g : G⦄, g ∈ C → ∀ ⦃h : G⦄, h ∈ C → α g h = α h g) :
    CommSemiring (twistedSubalgebra K α C.toSubmonoid) :=
  commSemiringTwistedSubalgebra K α
    (fun _ hg b _ ↦ (Subgroup.mem_center_iff.mp (hC hg) b).symm) hα

/-- **Lemma 2.15 (central subgroup ring corollary)**: if $K$ is a commutative ring, $C \le G$ is a
subgroup contained in the center $Z(G)$, and $\alpha(g, h) = \alpha(h, g)$ for all $g, h \in C$,
then `twistedSubalgebra K α C.toSubmonoid` is a commutative ring. -/
@[instance_reducible]
noncomputable def commRingTwistedSubalgebra_of_subset_center (K : Type*) {G : Type*}
    [CommRing K] [Group G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α] {C : Subgroup G}
    (hC : (C : Set G) ⊆ (Subgroup.center G : Set G))
    (hα : ∀ ⦃g : G⦄, g ∈ C → ∀ ⦃h : G⦄, h ∈ C → α g h = α h g) :
    CommRing (twistedSubalgebra K α C.toSubmonoid) :=
  commRingTwistedSubalgebra K α
    (fun _ hg b _ ↦ (Subgroup.mem_center_iff.mp (hC hg) b).symm) hα

/-- The canonical $K$-basis $\{\overline{g} : g \in C\}$ of the $K$-submodule
`twistedSpan K α C`. -/
noncomputable def twistedSpanKBasis (K : Type*) {G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] (C : Set G) :
    Module.Basis C K (twistedSpan K α C) :=
  have hli : LinearIndependent K (fun g : C ↦
      (TauCeti.TwistedMonoidAlgebra.of g.1 : TauCeti.twistedMonoidAlgebra K G α)) := by
    have hfun : (fun g : G ↦
        (TauCeti.TwistedMonoidAlgebra.of g : TauCeti.twistedMonoidAlgebra K G α)) =
        ⇑(TauCeti.TwistedMonoidAlgebra.basis K G α) :=
      funext fun g ↦ (TauCeti.TwistedMonoidAlgebra.basis_apply K G α g).symm
    have hall : LinearIndependent K (fun g : G ↦
        (TauCeti.TwistedMonoidAlgebra.of g : TauCeti.twistedMonoidAlgebra K G α)) := by
      rw [hfun]
      exact (TauCeti.TwistedMonoidAlgebra.basis K G α).linearIndependent
    exact hall.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span K (Set.range fun g : C ↦
      (TauCeti.TwistedMonoidAlgebra.of g.1 : TauCeti.twistedMonoidAlgebra K G α)) =
      twistedSpan K α C := by
    rw [twistedSpan_def, Set.image_eq_range]
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

/-- Coercion of `twistedSpanKBasis K α C g` into $K^\alpha G$ is $\overline{g}$. -/
@[simp]
theorem coe_twistedSpanKBasis_apply (K : Type*) {G : Type*} [CommSemiring K] [Monoid G]
    (α : G → G → Kˣ) [TauCeti.IsFactorSet α] (C : Set G) (g : C) :
    (twistedSpanKBasis K α C g : TauCeti.twistedMonoidAlgebra K G α) =
      TauCeti.TwistedMonoidAlgebra.of g.1 := by
  simp [twistedSpanKBasis]

/-- **Base-field basis of $K C$**: given an $F$-basis $\{v_i\}_{i \in \iota_K}$ of $K$, the
monomials $\{v_i \overline{g} : i \in \iota_K, g \in C\}$ form an $F$-basis of
`(twistedSpan K α C).restrictScalars F`. -/
noncomputable def twistedSpanBasis (F K : Type*) {G ιK : Type*} [CommSemiring F] [CommSemiring K]
    [Algebra F K] [Monoid G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α]
    (C : Set G) (v : Module.Basis ιK F K) :
    Module.Basis (ιK × C) F ((twistedSpan K α C).restrictScalars F) :=
  v.smulTower ((twistedSpanKBasis K α C).map
    (Submodule.restrictScalarsEquiv F K _ (twistedSpan K α C)).symm)

/-- Coercion of `twistedSpanBasis F K α C v (i, g)` into $K^\alpha G$ is the monomial
$v_i \overline{g}$. -/
@[simp]
theorem coe_twistedSpanBasis_apply (F K : Type*) {G ιK : Type*} [CommSemiring F] [CommSemiring K]
    [Algebra F K] [Monoid G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α]
    (C : Set G) (v : Module.Basis ιK F K) (i : ιK) (g : C) :
    (twistedSpanBasis F K α C v (i, g) : TauCeti.twistedMonoidAlgebra K G α) =
      twistedTerm α (v i) g.1 := by
  simp only [twistedSpanBasis, Module.Basis.smulTower_apply, Module.Basis.map_apply,
    Submodule.restrictScalarsEquiv_symm_apply, twistedTerm_def]
  change (v i • (twistedSpanKBasis K α C g : TauCeti.twistedMonoidAlgebra K G α)) = _
  rw [coe_twistedSpanKBasis_apply]

/-- Every element of $K C$ lies in the $F$-span of the basis monomials
$\{v_i \overline{g} : i \in \iota_K, g \in C\}$. -/
theorem mem_span_twistedTerm_of_mem_twistedSpan (F K : Type*) {G ιK : Type*} [CommSemiring F]
    [CommSemiring K] [Algebra F K] [Monoid G] (α : G → G → Kˣ) [TauCeti.IsFactorSet α]
    {C : Set G} (v : Module.Basis ιK F K) {x : TauCeti.twistedMonoidAlgebra K G α}
    (hx : x ∈ twistedSpan K α C) :
    x ∈ Submodule.span F (Set.range fun p : ιK × C ↦ twistedTerm α (v p.1) p.2.1) := by
  let b := twistedSpanBasis F K α C v
  have hx' : (⟨x, hx⟩ : (twistedSpan K α C).restrictScalars F) ∈
      Submodule.span F (Set.range b) := b.mem_span ⟨x, hx⟩
  have hmap : x ∈ (Submodule.span F (Set.range b)).map
      ((twistedSpan K α C).restrictScalars F).subtype :=
    ⟨⟨x, hx⟩, hx', rfl⟩
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  have hcomp : (((twistedSpan K α C).restrictScalars F).subtype ∘ b) =
      fun p : ιK × C ↦ twistedTerm α (v p.1) p.2.1 := by
    funext ⟨i, g⟩
    exact coe_twistedSpanBasis_apply F K α C v i g
  rwa [hcomp] at hmap

end TwistedGroupRingGeneral

/-! ### 3. Protocol 2.16 and Linear Cryptanalysis With Adjoint -/

section AdjointProtocolAndAttack

variable {F R : Type*} [Semiring R]

/-- Alice's shared key $a \cdot pk_B \cdot b^*$ in the two-sided protocol with adjoint
(Protocol 2.16). -/
def aliceAdjointSharedKey (starMap : R → R) (a b pkB : R) : R :=
  a * pkB * starMap b

/-- Definitional equality for `aliceAdjointSharedKey`. -/
theorem aliceAdjointSharedKey_def (starMap : R → R) (a b pkB : R) :
    aliceAdjointSharedKey starMap a b pkB = a * pkB * starMap b := rfl

/-- Bob's shared key $c \cdot pk_A \cdot d^*$ in the two-sided protocol with adjoint
(Protocol 2.16). -/
def bobAdjointSharedKey (starMap : R → R) (c d pkA : R) : R :=
  c * pkA * starMap d

/-- Definitional equality for `bobAdjointSharedKey`. -/
theorem bobAdjointSharedKey_def (starMap : R → R) (c d pkA : R) :
    bobAdjointSharedKey starMap c d pkA = c * pkA * starMap d := rfl

/-- **Key agreement for Protocol 2.16**: if $T_1 \subseteq R$ is a commutative set,
$(-)^* : R \to R$ is a right adjoint on $T_2 \subseteq R$ ($d b^* = b d^*$ for all
$b, d \in T_2$), and $(a, b), (c, d) \in T_1 \times T_2$ with $pk_A = a h b$ and $pk_B = c h d$,
then
$$a pk_B b^* = a c h d b^* = c a h b d^* = c pk_A d^*.$$ -/
theorem twistedGroupRing_key_agreement {T₁ T₂ : Set R} (hT₁ : IsCommutativeSet T₁)
    {starMap : R → R} (hT₂ : IsRightAdjointOn T₂ starMap) (h : R)
    {a c : R} (ha : a ∈ T₁) (hc : c ∈ T₁) {b d : R} (hb : b ∈ T₂) (hd : d ∈ T₂) :
    aliceAdjointSharedKey starMap a b (twoSidedPublicKey h c d) =
        a * c * h * d * starMap b ∧
      a * c * h * d * starMap b = c * a * h * b * starMap d ∧
      c * a * h * b * starMap d =
        bobAdjointSharedKey starMap c d (twoSidedPublicKey h a b) ∧
      aliceAdjointSharedKey starMap a b (twoSidedPublicKey h c d) =
        bobAdjointSharedKey starMap c d (twoSidedPublicKey h a b) := by
  have h1 : aliceAdjointSharedKey starMap a b (twoSidedPublicKey h c d) =
      a * c * h * d * starMap b := by
    simp only [aliceAdjointSharedKey_def, twoSidedPublicKey_def, mul_assoc]
  have h2 : a * c * h * d * starMap b = c * a * h * b * starMap d := by
    have hac : a * c = c * a := hT₁ ha hc
    have hdb : d * starMap b = b * starMap d := hT₂ hd hb
    calc
      a * c * h * d * starMap b = (a * c) * h * (d * starMap b) := by simp only [mul_assoc]
      _ = (c * a) * h * (b * starMap d) := by rw [hac, hdb]
      _ = c * a * h * b * starMap d := by simp only [mul_assoc]
  have h3 : c * a * h * b * starMap d =
      bobAdjointSharedKey starMap c d (twoSidedPublicKey h a b) := by
    simp only [bobAdjointSharedKey_def, twoSidedPublicKey_def, mul_assoc]
  exact ⟨h1, h2, h3, h1.trans (h2.trans h3)⟩

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [CommSemiring F] [Module F R]

/-- Bilinear expansion $\sum_{i \in \iota_1} \sum_{j \in \iota_2} z_{ij} \bullet (L_i^1 h L_j^2)$
over a central base ring $F$ (Equation (11)). -/
def adjointBilinearExpansion (z : ι₁ → ι₂ → F) (L₁ : ι₁ → R) (h : R) (L₂ : ι₂ → R) : R :=
  ∑ i : ι₁, ∑ j : ι₂, z i j • (L₁ i * h * L₂ j)

/-- Definitional equality for `adjointBilinearExpansion`. -/
theorem adjointBilinearExpansion_def (z : ι₁ → ι₂ → F) (L₁ : ι₁ → R) (h : R) (L₂ : ι₂ → R) :
    adjointBilinearExpansion z L₁ h L₂ = ∑ i : ι₁, ∑ j : ι₂, z i j • (L₁ i * h * L₂ j) := rfl

/-- Attack evaluation $\sum_{i \in \iota_1} \sum_{j \in \iota_2} z_{ij} \bullet
(L_i^1 pk_B (L_j^2)^*)$ applying the adjoint $(-)^*$ to the right basis elements $L_j^2$. -/
def adjointAttackEval (starMap : R → R) (z : ι₁ → ι₂ → F) (L₁ : ι₁ → R) (pkB : R)
    (L₂ : ι₂ → R) : R :=
  ∑ i : ι₁, ∑ j : ι₂, z i j • (L₁ i * pkB * starMap (L₂ j))

/-- Definitional equality for `adjointAttackEval`. -/
theorem adjointAttackEval_def (starMap : R → R) (z : ι₁ → ι₂ → F) (L₁ : ι₁ → R) (pkB : R)
    (L₂ : ι₂ → R) :
    adjointAttackEval starMap z L₁ pkB L₂ =
      ∑ i : ι₁, ∑ j : ι₂, z i j • (L₁ i * pkB * starMap (L₂ j)) := rfl

/-- **Linear Cryptanalysis Theorem With Adjoint (Equations (11)-(12))**: if $T_1 \subseteq R$ is
commutative, $(-)^* : R \to R$ is a right adjoint on $T_2 \subseteq R$,
$\{L_i^1\}_{i \in \iota_1} \subseteq T_1$, $\{L_j^2\}_{j \in \iota_2} \subseteq T_2$,
$(a, b), (c, d) \in T_1 \times T_2$, and $z : \iota_1 \to \iota_2 \to F$ solves the linear system
$$a h b = \sum_{i, j} z_{ij} \bullet (L_i^1 h L_j^2),$$
then evaluating $\sum_{i, j} z_{ij} \bullet (L_i^1 pk_B (L_j^2)^*)$ on Bob's public key
$pk_B = c h d$ recovers the shared secret key
$c a h b d^* = c pk_A d^* = a pk_B b^*$. -/
theorem adjoint_attack_key_recovery [IsScalarTower F R R] [SMulCommClass F R R]
    {T₁ T₂ : Set R} (hT₁ : IsCommutativeSet T₁)
    {starMap : R → R} (hT₂ : IsRightAdjointOn T₂ starMap)
    {L₁ : ι₁ → R} (hL₁ : ∀ i, L₁ i ∈ T₁) {L₂ : ι₂ → R} (hL₂ : ∀ j, L₂ j ∈ T₂)
    {a c : R} (ha : a ∈ T₁) (hc : c ∈ T₁) {b d : R} (hb : b ∈ T₂) (hd : d ∈ T₂)
    (h : R) (z : ι₁ → ι₂ → F)
    (hz : adjointBilinearExpansion z L₁ h L₂ = twoSidedPublicKey h a b) :
    adjointAttackEval starMap z L₁ (twoSidedPublicKey h c d) L₂ =
        bobAdjointSharedKey starMap c d (twoSidedPublicKey h a b) ∧
      adjointAttackEval starMap z L₁ (twoSidedPublicKey h c d) L₂ =
        aliceAdjointSharedKey starMap a b (twoSidedPublicKey h c d) := by
  have hbob : adjointAttackEval starMap z L₁ (twoSidedPublicKey h c d) L₂ =
      bobAdjointSharedKey starMap c d (twoSidedPublicKey h a b) := by
    calc
      adjointAttackEval starMap z L₁ (twoSidedPublicKey h c d) L₂
        = ∑ i : ι₁, ∑ j : ι₂, z i j • (L₁ i * (c * h * d) * starMap (L₂ j)) := rfl
      _ = ∑ i : ι₁, ∑ j : ι₂, z i j • (c * (L₁ i * h * L₂ j) * starMap d) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have h₁ : L₁ i * c = c * L₁ i := hT₁ (hL₁ i) hc
          have h₂ : d * starMap (L₂ j) = L₂ j * starMap d := hT₂ hd (hL₂ j)
          congr 1
          calc
            L₁ i * (c * h * d) * starMap (L₂ j)
              = (L₁ i * c) * h * (d * starMap (L₂ j)) := by simp only [mul_assoc]
            _ = (c * L₁ i) * h * (L₂ j * starMap d) := by rw [h₁, h₂]
            _ = c * (L₁ i * h * L₂ j) * starMap d := by simp only [mul_assoc]
      _ = c * adjointBilinearExpansion z L₁ h L₂ * starMap d := by
          simp only [adjointBilinearExpansion_def, Finset.mul_sum, Finset.sum_mul,
            mul_smul_comm, smul_mul_assoc]
      _ = bobAdjointSharedKey starMap c d (twoSidedPublicKey h a b) := by
          rw [hz, bobAdjointSharedKey_def]
  refine ⟨hbob, ?_⟩
  rw [hbob, (twistedGroupRing_key_agreement hT₁ hT₂ h ha hc hb hd).2.2.2]

/-- **Product-coefficient bilinear expansion**: for $F$-linear combinations
$a = \sum_i c_i^1 \bullet L_i^1$ and $b = \sum_j c_j^2 \bullet L_j^2$, the public key $a h b$
equals `adjointBilinearExpansion (fun i j ↦ c₁ i * c₂ j) L₁ h L₂`. -/
theorem adjointBilinearExpansion_prod [IsScalarTower F R R] [SMulCommClass F R R]
    (c₁ : ι₁ → F) (c₂ : ι₂ → F) (L₁ : ι₁ → R) (h : R) (L₂ : ι₂ → R) :
    twoSidedPublicKey h (∑ i : ι₁, c₁ i • L₁ i) (∑ j : ι₂, c₂ j • L₂ j) =
      adjointBilinearExpansion (fun i j ↦ c₁ i * c₂ j) L₁ h L₂ := by
  calc
    twoSidedPublicKey h (∑ i : ι₁, c₁ i • L₁ i) (∑ j : ι₂, c₂ j • L₂ j)
      = ((∑ i : ι₁, c₁ i • L₁ i) * h) * ∑ j : ι₂, c₂ j • L₂ j := rfl
    _ = (∑ i : ι₁, (c₁ i • L₁ i) * h) * ∑ j : ι₂, c₂ j • L₂ j := by
        rw [Finset.sum_mul]
    _ = ∑ i : ι₁, (c₁ i • L₁ i) * h * ∑ j : ι₂, c₂ j • L₂ j := Finset.sum_mul _ _ _
    _ = ∑ i : ι₁, ∑ j : ι₂, (c₁ i • L₁ i) * h * (c₂ j • L₂ j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = adjointBilinearExpansion (fun i j ↦ c₁ i * c₂ j) L₁ h L₂ := by
        rw [adjointBilinearExpansion_def]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        calc
          (c₁ i • L₁ i) * h * (c₂ j • L₂ j)
            = (c₁ i • (L₁ i * h)) * (c₂ j • L₂ j) := by rw [smul_mul_assoc]
          _ = c₁ i • ((L₁ i * h) * (c₂ j • L₂ j)) :=
              smul_mul_assoc (c₁ i) (L₁ i * h) (c₂ j • L₂ j)
          _ = c₁ i • (c₂ j • (L₁ i * h * L₂ j)) := by rw [mul_smul_comm]
          _ = (c₁ i * c₂ j) • (L₁ i * h * L₂ j) := smul_smul (c₁ i) (c₂ j) (L₁ i * h * L₂ j)

/-- **Existence of a linear-system solution for Protocol 2.16**: whenever $a$ lies in the
$F$-span of $\{L_i^1\}_{i \in \iota_1}$ and $b$ lies in the $F$-span of
$\{L_j^2\}_{j \in \iota_2}$, there exists $z : \iota_1 \to \iota_2 \to F$ solving
$\sum_{i, j} z_{ij} \bullet (L_i^1 h L_j^2) = a h b$. -/
theorem exists_adjointBilinearExpansion_eq [IsScalarTower F R R] [SMulCommClass F R R]
    {L₁ : ι₁ → R} {L₂ : ι₂ → R} (h : R) {a b : R}
    (ha : a ∈ Submodule.span F (Set.range L₁)) (hb : b ∈ Submodule.span F (Set.range L₂)) :
    ∃ z : ι₁ → ι₂ → F, adjointBilinearExpansion z L₁ h L₂ = twoSidedPublicKey h a b := by
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp ha with ⟨c₁, hc₁⟩
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hb with ⟨c₂, hc₂⟩
  rw [Finsupp.sum_fintype c₁ (fun i a ↦ a • L₁ i) (fun _ ↦ zero_smul F _)] at hc₁
  rw [Finsupp.sum_fintype c₂ (fun j b ↦ b • L₂ j) (fun _ ↦ zero_smul F _)] at hc₂
  rw [← hc₁, ← hc₂]
  exact ⟨fun i j ↦ c₁ i * c₂ j, (adjointBilinearExpansion_prod c₁ c₂ L₁ h L₂).symm⟩

end AdjointProtocolAndAttack

end Papers.arxiv_2504_15880
