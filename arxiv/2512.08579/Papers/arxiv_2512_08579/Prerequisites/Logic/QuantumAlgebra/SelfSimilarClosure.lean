module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Properzi, Yufei Qin, "L-algebras and
   their ideals: from simplicity to semidirect products", arXiv:2512.08579,
   https://arxiv.org/abs/2512.08579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.LAlgebra
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.GroupTheory.Congruence.Basic

import Mathlib.Data.Fintype.EquivFin

/-!
# Self-Similar L-Algebras and the Self-Similar Closure

This module develops Rump's theory of self-similar L-algebras and the self-similar closure
$S(X)$ of an arbitrary L-algebra $X$, including the canonical monoid structure on any
self-similar L-algebra, the free monoid extension of left multiplication, Rump's congruence,
the universal property of $S(X)$, preservation of the KL axiom, uniqueness of the self-similar
closure up to isomorphism, and concrete witnesses on `Unit` and `Bool`.

## Main declarations

- `QuantumAlgebra.LAlgebra.IsSelfSimilar`: self-similar L-algebras, where left multiplication
  by each $x \in X$ maps $\downarrow x = \{y \in X \mid y \le x\}$ bijectively onto $X$.
- `QuantumAlgebra.LAlgebra.IsSelfSimilar.subsingleton_of_finite`,
  `QuantumAlgebra.BoundedLAlgebra.subsingleton_of_isSelfSimilar`: finiteness and boundedness
  obstructions to nontrivial self-similar L-algebras.
- `QuantumAlgebra.LAlgebra.selfSimilarMonoid`: canonical `Monoid` structure on any self-similar
  L-algebra sharing `1` definitionally, with $a * b$ defined as the unique $w \le b$ satisfying
  $b \cdot w = a$, together with `mul_le_right`, `lMul_mul_self`, `mul_eq_iff`,
  `lMul_mul_assoc`, `lMul_right_mul`, and `IsSelfSimilar.hom_map_mul`.
- `QuantumAlgebra.LAlgebra.wordOf`, `QuantumAlgebra.LAlgebra.wordMul`,
  `QuantumAlgebra.LAlgebra.rumpRel`, `QuantumAlgebra.LAlgebra.rumpCon`: Rump's extension of
  $L$-multiplication to the free monoid $M(X)$ on $X \setminus \{1\}$ and the congruence
  $a \approx b \iff \forall c, d,\ (c \cdot a) \cdot d = (c \cdot b) \cdot d$.
- `QuantumAlgebra.LAlgebra.SelfSimilarClosure`,
  `QuantumAlgebra.LAlgebra.SelfSimilarClosure.isSelfSimilar`,
  `QuantumAlgebra.LAlgebra.SelfSimilarClosure.ofHom`,
  `QuantumAlgebra.LAlgebra.SelfSimilarClosure.ofHom_injective`,
  `QuantumAlgebra.LAlgebra.SelfSimilarClosure.instKLAlgebra`: the self-similar closure
  $S(X) = M(X) / {\approx}$, its canonical L-algebra and monoid instances, injectivity of the
  embedding $X \hookrightarrow S(X)$, and preservation of KL-algebras.
- `QuantumAlgebra.LAlgebra.SelfSimilarClosure.lift`,
  `QuantumAlgebra.LAlgebra.SelfSimilarClosure.lift_unique`,
  `QuantumAlgebra.LAlgebra.IsSelfSimilarClosure`,
  `QuantumAlgebra.LAlgebra.IsSelfSimilarClosure.equiv`,
  `QuantumAlgebra.LAlgebra.IsSelfSimilarClosure.mulEquiv`: universal property and uniqueness
  of the self-similar closure up to L-algebra and monoid isomorphism.
- `QuantumAlgebra.Unit.instHilbertAlgebra`, `QuantumAlgebra.Unit.isSelfSimilar`,
  `QuantumAlgebra.Bool.not_isSelfSimilar`,
  `QuantumAlgebra.LAlgebra.SelfSimilarClosure.boolMulEquiv`: concrete witnesses showing `Unit`
  is self-similar while `Bool` is not, and identifying `SelfSimilarClosure Bool` with
  `Multiplicative ℕ`.
-/

public section

namespace QuantumAlgebra

namespace LAlgebra

section SelfSimilarDefs

variable {X : Type*} [LAlgebra X]

/-- Right monotonicity of `lMul` holds in every L-algebra: $u \le v \implies a \cdot u \le
a \cdot v$. -/
lemma lMul_mono_right {u v : X} (h : u ≤ v) (a : X) : lMul a u ≤ lMul a v := by
  rw [le_iff_lMul_eq_one] at h ⊢
  rw [cycloid a u v, h, lMul_one]

/-- Cycloid reduction for comparable elements: if $u \le v$ in an L-algebra, then
$u \cdot z = (v \cdot u) \cdot (v \cdot z)$ for all $z$. -/
lemma lMul_eq_of_le {u v : X} (h : u ≤ v) (z : X) :
    lMul u z = lMul (lMul v u) (lMul v z) := by
  rw [le_iff_lMul_eq_one] at h
  rw [← one_lMul (lMul u z), ← h, cycloid u v z]

/-- In every L-algebra, left multiplication $\sigma_x$ is injective on $\downarrow x$. -/
lemma lMul_injOn_Iic (x : X) : Set.InjOn (lMul x) {y : X | y ≤ x} := by
  intro y₁ hy₁ y₂ hy₂ h
  have h₁₂ : lMul y₁ y₂ = 1 := by
    rw [lMul_eq_of_le hy₁ y₂, h, lMul_self]
  have h₂₁ : lMul y₂ y₁ = 1 := by
    rw [lMul_eq_of_le hy₂ y₁, h, lMul_self]
  exact lMul_antisymm h₁₂ h₂₁

/-- In every L-algebra, the restriction of $\sigma_x$ to `{y : X | y ≤ x}` is injective. -/
lemma lMul_Iic_injective (x : X) :
    Function.Injective (fun y : {y : X | y ≤ x} ↦ lMul x y.1) := by
  intro y₁ y₂ h
  exact Subtype.ext (lMul_injOn_Iic x y₁.2 y₂.2 h)

variable (X) in
/-- An L-algebra $X$ is *self-similar* if for every $x \in X$, the restriction of left
multiplication $y \mapsto x \cdot y$ to $\downarrow x = \{y \in X \mid y \le x\}$ is a
bijection onto $X$. -/
class IsSelfSimilar : Prop where
  /-- Bijectivity of `lMul x` on `{y : X | y ≤ x}` for every `x : X`. -/
  bijective_lMul_Iic (x : X) : Function.Bijective (fun y : {y : X | y ≤ x} ↦ lMul x y.1)

/-- Characterization of `IsSelfSimilar X` as bijectivity of `lMul x` on `{y : X | y ≤ x}`. -/
theorem isSelfSimilar_iff :
    IsSelfSimilar X ↔ ∀ x : X, Function.Bijective (fun y : {y : X | y ≤ x} ↦ lMul x y.1) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- An L-algebra is self-similar if and only if `lMul x` maps `{y : X | y ≤ x}` surjectively
onto `X` for every `x`. -/
theorem isSelfSimilar_iff_surjective :
    IsSelfSimilar X ↔ ∀ x a : X, ∃ y : {y : X | y ≤ x}, lMul x y.1 = a := by
  refine isSelfSimilar_iff.trans ⟨fun h x a ↦ (h x).2 a, fun h x ↦ ⟨lMul_Iic_injective x, h x⟩⟩

/-- Every finite self-similar L-algebra is a subsingleton (trivial). -/
theorem IsSelfSimilar.subsingleton_of_finite [Finite X] [IsSelfSimilar X] : Subsingleton X := by
  refine ⟨fun a b ↦ ?_⟩
  have htriv : ∀ x : X, x = 1 := by
    intro x
    let e := _root_.Equiv.ofBijective (fun y : {y : X | y ≤ x} ↦ lMul x y.1)
      (IsSelfSimilar.bijective_lMul_Iic x)
    have hinj : Function.Injective (fun z : X ↦ (e.symm z).1) :=
      Subtype.val_injective.comp e.symm.injective
    obtain ⟨z, hz⟩ := Finite.surjective_of_injective hinj (1 : X)
    have h1x : (1 : X) ≤ x := hz ▸ (e.symm z).2
    exact eq_one_of_one_le h1x
  exact (htriv a).trans (htriv b).symm

end SelfSimilarDefs

end LAlgebra

/-- Every bounded self-similar L-algebra is a subsingleton, since $\downarrow 0 = \{0\}$. -/
theorem BoundedLAlgebra.subsingleton_of_isSelfSimilar {X : Type*} [BoundedLAlgebra X]
    [LAlgebra.IsSelfSimilar X] : Subsingleton X := by
  refine ⟨fun a b ↦ ?_⟩
  have htriv : ∀ x : X, x = 1 := by
    intro x
    obtain ⟨y, hy⟩ := (LAlgebra.IsSelfSimilar.bijective_lMul_Iic (0 : X)).2 x
    dsimp only at hy
    have hy0 : y.1 = 0 := LAlgebra.le_antisymm y.2 (BoundedLAlgebra.zero_le y.1)
    rw [← hy, hy0, LAlgebra.lMul_self]
  exact (htriv a).trans (htriv b).symm

namespace LAlgebra

section SelfSimilarMonoid

private noncomputable def selfSimilarMul {X : Type*} [LAlgebra X] [IsSelfSimilar X]
    (a b : X) : X :=
  ((_root_.Equiv.ofBijective (fun y : {y : X | y ≤ b} ↦ lMul b y.1)
    (IsSelfSimilar.bijective_lMul_Iic b)).symm a).1

private lemma selfSimilarMul_le_right {X : Type*} [LAlgebra X] [IsSelfSimilar X] (a b : X) :
    selfSimilarMul a b ≤ b :=
  ((_root_.Equiv.ofBijective (fun y : {y : X | y ≤ b} ↦ lMul b y.1)
    (IsSelfSimilar.bijective_lMul_Iic b)).symm a).2

private lemma lMul_selfSimilarMul_self {X : Type*} [LAlgebra X] [IsSelfSimilar X] (a b : X) :
    lMul b (selfSimilarMul a b) = a := by
  let f : {y : X | y ≤ b} → X := fun y ↦ lMul b y.1
  let e := _root_.Equiv.ofBijective f (IsSelfSimilar.bijective_lMul_Iic b)
  change f (e.symm a) = a
  rw [← _root_.Equiv.ofBijective_apply f (IsSelfSimilar.bijective_lMul_Iic b)]
  exact e.apply_symm_apply a

private lemma selfSimilarMul_eq_iff {X : Type*} [LAlgebra X] [IsSelfSimilar X] {a b w : X} :
    selfSimilarMul a b = w ↔ w ≤ b ∧ lMul b w = a := by
  refine ⟨fun h ↦ h ▸ ⟨selfSimilarMul_le_right a b, lMul_selfSimilarMul_self a b⟩, ?_⟩
  rintro ⟨hw, heq⟩
  exact lMul_injOn_Iic b (selfSimilarMul_le_right a b) hw
    ((lMul_selfSimilarMul_self a b).trans heq.symm)

private lemma le_selfSimilarMul_iff {X : Type*} [LAlgebra X] [IsSelfSimilar X] {a b c : X} :
    a ≤ selfSimilarMul b c ↔ a ≤ c ∧ lMul c a ≤ b := by
  refine ⟨fun h ↦ ⟨le_trans h (selfSimilarMul_le_right b c), ?_⟩, fun ⟨hac, hca⟩ ↦ ?_⟩
  · simpa only [lMul_selfSimilarMul_self] using lMul_mono_right h c
  · rw [le_iff_lMul_eq_one, lMul_eq_of_le hac, lMul_selfSimilarMul_self]
    exact (le_iff_lMul_eq_one _ _).1 hca

private lemma selfSimilarMul_one_mul {X : Type*} [LAlgebra X] [IsSelfSimilar X] (a : X) :
    selfSimilarMul (1 : X) a = a :=
  selfSimilarMul_eq_iff.2 ⟨LAlgebra.le_refl a, lMul_self a⟩

private lemma selfSimilarMul_mul_one {X : Type*} [LAlgebra X] [IsSelfSimilar X] (a : X) :
    selfSimilarMul a (1 : X) = a :=
  selfSimilarMul_eq_iff.2 ⟨LAlgebra.le_one a, one_lMul a⟩

private lemma selfSimilarMul_assoc {X : Type*} [LAlgebra X] [IsSelfSimilar X] (a b c : X) :
    selfSimilarMul (selfSimilarMul a b) c = selfSimilarMul a (selfSimilarMul b c) := by
  refine Eq.symm (selfSimilarMul_eq_iff.2 ⟨?_, ?_⟩)
  · exact le_selfSimilarMul_iff.2 ⟨selfSimilarMul_le_right _ c, by
      rw [lMul_selfSimilarMul_self]; exact selfSimilarMul_le_right a b⟩
  · rw [lMul_eq_of_le (selfSimilarMul_le_right b c), lMul_selfSimilarMul_self,
      lMul_selfSimilarMul_self, lMul_selfSimilarMul_self]

/-- Canonical `Monoid` structure on any self-similar L-algebra `X`, sharing `1` definitionally
with `LAlgebra X`. Defined as `@[instance_reducible]` (and scoped to
`QuantumAlgebra.SelfSimilar`) to avoid typeclass diamonds on types carrying an independent
`Monoid` instance. -/
@[instance_reducible]
noncomputable def selfSimilarMonoid (X : Type*) [A : LAlgebra X] [IsSelfSimilar X] :
    Monoid X where
  mul := selfSimilarMul
  mul_assoc := selfSimilarMul_assoc
  toOne := A.toOne
  one_mul := selfSimilarMul_one_mul
  mul_one := selfSimilarMul_mul_one

scoped[QuantumAlgebra.SelfSimilar] attribute [instance 100]
  QuantumAlgebra.LAlgebra.selfSimilarMonoid

/-- The multiplicative identity of `selfSimilarMonoid X` agrees definitionally with `1 : X`. -/
lemma selfSimilarMonoid_one (X : Type*) [A : LAlgebra X] [IsSelfSimilar X] :
    @One.one X (selfSimilarMonoid X).toOne = @One.one X A.toOne := by rfl

section MonoidAPI

open scoped QuantumAlgebra.SelfSimilar

variable {X : Type*} [LAlgebra X] [IsSelfSimilar X]

/-- In a self-similar L-algebra, $a * b \le b$. -/
lemma mul_le_right (a b : X) : a * b ≤ b := selfSimilarMul_le_right a b

/-- In a self-similar L-algebra, $b \cdot (a * b) = a$. -/
@[simp]
lemma lMul_mul_self (a b : X) : lMul b (a * b) = a := lMul_selfSimilarMul_self a b

/-- Characterization of multiplication in a self-similar L-algebra: $a * b = w$ iff $w \le b$
and $b \cdot w = a$. -/
theorem mul_eq_iff {a b w : X} : a * b = w ↔ w ≤ b ∧ lMul b w = a := selfSimilarMul_eq_iff

/-- Order characterization of multiplication in a self-similar L-algebra:
$a \le b * c \iff a \le c \land c \cdot a \le b$. -/
theorem le_mul_iff {a b c : X} : a ≤ b * c ↔ a ≤ c ∧ lMul c a ≤ b := le_selfSimilarMul_iff

/-- Left action law in a self-similar L-algebra: $(a * b) \cdot c = a \cdot (b \cdot c)$. -/
theorem lMul_mul_assoc (a b c : X) : lMul (a * b) c = lMul a (lMul b c) := by
  rw [lMul_eq_of_le (mul_le_right a b), lMul_mul_self]

/-- Right action law in a self-similar L-algebra:
$a \cdot (b * c) = ((c \cdot a) \cdot b) * (a \cdot c)$. -/
theorem lMul_right_mul (a b c : X) :
    lMul a (b * c) = lMul (lMul c a) b * lMul a c := by
  refine Eq.symm (mul_eq_iff.2 ⟨lMul_mono_right (mul_le_right b c) a, ?_⟩)
  rw [cycloid a c (b * c), lMul_mul_self]

/-- Left identity law for `selfSimilarMonoid`. -/
lemma selfSimilarMonoid_one_mul (a : X) : (1 : X) * a = a := one_mul a

/-- Right identity law for `selfSimilarMonoid`. -/
lemma selfSimilarMonoid_mul_one (a : X) : a * (1 : X) = a := mul_one a

/-- Associativity of multiplication in `selfSimilarMonoid`. -/
lemma selfSimilarMonoid_mul_assoc (a b c : X) : a * b * c = a * (b * c) := mul_assoc a b c

/-- Every L-algebra homomorphism between self-similar L-algebras automatically preserves the
canonical monoid multiplication `*`. -/
theorem IsSelfSimilar.hom_map_mul {Y : Type*} [LAlgebra Y] [IsSelfSimilar Y]
    (f : Hom X Y) (a b : X) : f (a * b) = f a * f b := by
  refine Eq.symm (mul_eq_iff.2 ⟨f.map_le (mul_le_right a b), ?_⟩)
  rw [← f.map_lMul, lMul_mul_self]

/-- Bundle an L-algebra homomorphism between self-similar L-algebras as a `MonoidHom`. -/
noncomputable def IsSelfSimilar.homToMonoidHom {Y : Type*} [LAlgebra Y] [IsSelfSimilar Y]
    (f : Hom X Y) : X →* Y where
  toFun := f
  map_one' := f.map_one
  map_mul' := IsSelfSimilar.hom_map_mul f

@[simp]
lemma IsSelfSimilar.homToMonoidHom_apply {Y : Type*} [LAlgebra Y] [IsSelfSimilar Y]
    (f : Hom X Y) (x : X) : IsSelfSimilar.homToMonoidHom f x = f x := by rfl

end MonoidAPI

section CompatibleMonoid

open scoped QuantumAlgebra.SelfSimilar

/-- Any L-algebra equipped with a `Monoid` structure satisfying $a * b \le b$ and
$b \cdot (a * b) = a$ is self-similar. -/
theorem IsSelfSimilar.of_compatible_monoid {Y : Type*} [LAlgebra Y] [Monoid Y]
    (hcomp : ∀ a b : Y, a * b ≤ b ∧ lMul b (a * b) = a) : IsSelfSimilar Y :=
  isSelfSimilar_iff_surjective.2 fun x a ↦ ⟨⟨a * x, (hcomp a x).1⟩, (hcomp a x).2⟩

/-- Compatibility $a * b \le b$ forces the monoid unit to coincide with the L-algebra top
element $1$. -/
theorem IsSelfSimilar.monoid_one_eq_of_compatible {Y : Type*} [A : LAlgebra Y] [M : Monoid Y]
    (hcomp : ∀ a b : Y, a * b ≤ b ∧ lMul b (a * b) = a) :
    @One.one Y M.toOne = @One.one Y A.toOne := by
  have h1 : @One.one Y A.toOne ≤ @One.one Y M.toOne := by
    have hmul := (hcomp (@One.one Y A.toOne) (@One.one Y M.toOne)).1
    have hm1 : @HMul.hMul Y Y Y (@instHMul Y M.toMul) (@One.one Y A.toOne)
        (@One.one Y M.toOne) = @One.one Y A.toOne := M.mul_one _
    rwa [hm1] at hmul
  exact LAlgebra.le_antisymm (LAlgebra.le_one _) h1

/-- Compatibility $a * b \le b$ and $b \cdot (a * b) = a$ forces the ambient monoid
multiplication on `Y` to agree pointwise with `selfSimilarMonoid Y`. -/
theorem IsSelfSimilar.monoid_mul_eq_selfSimilarMul {Y : Type*} [LAlgebra Y] [M : Monoid Y]
    (hcomp : ∀ a b : Y, a * b ≤ b ∧ lMul b (a * b) = a) (a b : Y) :
    @HMul.hMul Y Y Y (@instHMul Y M.toMul) a b =
      @HMul.hMul Y Y Y (@instHMul Y (@selfSimilarMonoid Y _
        (IsSelfSimilar.of_compatible_monoid hcomp)).toMul) a b := by
  let _ : IsSelfSimilar Y := IsSelfSimilar.of_compatible_monoid hcomp
  exact (mul_eq_iff.2 (hcomp a b)).symm

/-- An L-algebra homomorphism from a self-similar L-algebra into `[LAlgebra Y] [Monoid Y]`
satisfying compatibility preserves the ambient `Monoid` multiplication. -/
theorem IsSelfSimilar.hom_map_mul_of_compatible {X Y : Type*} [LAlgebra X] [IsSelfSimilar X]
    [LAlgebra Y] [M : Monoid Y] (hcomp : ∀ a b : Y, a * b ≤ b ∧ lMul b (a * b) = a)
    (f : Hom X Y) (a b : X) :
    f (a * b) = @HMul.hMul Y Y Y (@instHMul Y M.toMul) (f a) (f b) := by
  let _ : IsSelfSimilar Y := IsSelfSimilar.of_compatible_monoid hcomp
  rw [IsSelfSimilar.hom_map_mul f a b, IsSelfSimilar.monoid_mul_eq_selfSimilarMul hcomp]

end CompatibleMonoid

end SelfSimilarMonoid

section FreeMonoidExtension

/-- Embed an element $x \in X$ into the free monoid on $X \setminus \{1\}$ (`1 ↦ 1`,
`x ≠ 1 ↦ of ⟨x, hx⟩`). -/
noncomputable def wordOf (X : Type*) [One X] (x : X) : FreeMonoid {y : X // y ≠ 1} := by
  classical
  exact if h : x = 1 then 1 else FreeMonoid.of ⟨x, h⟩

@[simp]
lemma wordOf_one (X : Type*) [One X] : wordOf X (1 : X) = 1 := by
  classical
  simp [wordOf]

lemma wordOf_ne {X : Type*} [One X] {x : X} (hx : x ≠ 1) :
    wordOf X x = FreeMonoid.of ⟨x, hx⟩ := by
  classical
  simp [wordOf, hx]

@[simp]
lemma wordOf_eq_one_iff {X : Type*} [One X] {x : X} : wordOf X x = 1 ↔ x = 1 := by
  classical
  by_cases hx : x = 1
  · simp [hx]
  · simp [wordOf_ne hx, hx, FreeMonoid.ext_iff]

private noncomputable def listOf (X : Type*) [One X] (x : X) : List {y : X // y ≠ 1} :=
  (wordOf X x).toList

@[simp]
private lemma listOf_one (X : Type*) [One X] : listOf X (1 : X) = [] := by
  simp [listOf]

private lemma listOf_ne {X : Type*} [One X] {x : X} (hx : x ≠ 1) :
    listOf X x = [⟨x, hx⟩] := by
  simp [listOf, wordOf_ne hx]

@[simp]
private lemma listOf_eq_nil_iff {X : Type*} [One X] {x : X} : listOf X x = [] ↔ x = 1 := by
  classical
  by_cases hx : x = 1
  · simp [hx]
  · simp [listOf_ne hx, hx]

private def wordAct_aux {X : Type*} [LAlgebra X]
    (u : List {y : X // y ≠ 1}) (z : X) : X :=
  u.foldr (fun x acc ↦ lMul x.1 acc) z

@[simp]
private lemma wordAct_nil {X : Type*} [LAlgebra X] (z : X) :
    wordAct_aux ([] : List {y : X // y ≠ 1}) z = z := rfl

@[simp]
private lemma wordAct_cons {X : Type*} [LAlgebra X] (x : {y : X // y ≠ 1})
    (xs : List {y : X // y ≠ 1}) (z : X) :
    wordAct_aux (x :: xs) z = lMul x.1 (wordAct_aux xs z) := rfl

private lemma wordAct_append {X : Type*} [LAlgebra X] (u v : List {y : X // y ≠ 1}) (z : X) :
    wordAct_aux (u ++ v) z = wordAct_aux u (wordAct_aux v z) := List.foldr_append

@[simp]
private lemma wordAct_one {X : Type*} [LAlgebra X] (u : List {y : X // y ≠ 1}) :
    wordAct_aux u (1 : X) = 1 := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [ih]

private noncomputable def listLetterAct {X : Type*} [LAlgebra X] (x : X) :
    List {y : X // y ≠ 1} → List {y : X // y ≠ 1}
  | [] => []
  | y :: ys => listOf X (lMul (wordAct_aux ys x) y.1) ++ listLetterAct x ys

@[simp]
private lemma listLetterAct_nil {X : Type*} [LAlgebra X] (x : X) :
    listLetterAct x ([] : List {y : X // y ≠ 1}) = [] := rfl

private lemma listLetterAct_one {X : Type*} [LAlgebra X] (v : List {y : X // y ≠ 1}) :
    listLetterAct (1 : X) v = v := by
  induction v with
  | nil => rfl
  | cons y ys ih => simp [listLetterAct, wordAct_one, one_lMul, listOf_ne y.2, ih]

private lemma listLetterAct_length_le {X : Type*} [LAlgebra X] (x : X)
    (v : List {y : X // y ≠ 1}) : (listLetterAct x v).length ≤ v.length := by
  induction v with
  | nil => simp
  | cons y ys ih =>
    simp only [listLetterAct, List.length_append, List.length_cons]
    have hlen : (listOf X (lMul (wordAct_aux ys x) y.1)).length ≤ 1 := by
      classical
      by_cases h : lMul (wordAct_aux ys x) y.1 = 1
      · simp [listOf, h]
      · simp [listOf_ne h]
    omega

private noncomputable def listWordMul {X : Type*} [LAlgebra X]
    (u v : List {y : X // y ≠ 1}) : List {y : X // y ≠ 1} :=
  u.foldr (fun x w ↦ listLetterAct x.1 w) v

@[simp]
private lemma listWordMul_nil_left {X : Type*} [LAlgebra X] (v : List {y : X // y ≠ 1}) :
    listWordMul ([] : List {y : X // y ≠ 1}) v = v := rfl

@[simp]
private lemma listWordMul_nil_right {X : Type*} [LAlgebra X] (u : List {y : X // y ≠ 1}) :
    listWordMul u ([] : List {y : X // y ≠ 1}) = [] := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    change listLetterAct x.1 (listWordMul xs []) = []
    rw [ih, listLetterAct_nil]

private lemma listWordMul_cons {X : Type*} [LAlgebra X] (x : {y : X // y ≠ 1})
    (xs v : List {y : X // y ≠ 1}) :
    listWordMul (x :: xs) v = listLetterAct x.1 (listWordMul xs v) := rfl

private lemma listWordMul_append_left {X : Type*} [LAlgebra X]
    (u₁ u₂ v : List {y : X // y ≠ 1}) :
    listWordMul (u₁ ++ u₂) v = listWordMul u₁ (listWordMul u₂ v) := List.foldr_append

private lemma listWordMul_length_le {X : Type*} [LAlgebra X]
    (u v : List {y : X // y ≠ 1}) : (listWordMul u v).length ≤ v.length := by
  induction u with
  | nil => simp
  | cons x xs ih => exact (listLetterAct_length_le x.1 _).trans ih

private lemma listWordMul_listOf_left {X : Type*} [LAlgebra X] (x : X)
    (v : List {y : X // y ≠ 1}) : listWordMul (listOf X x) v = listLetterAct x v := by
  classical
  by_cases hx : x = 1
  · simp [hx, listLetterAct_one]
  · simp [listOf_ne hx, listWordMul]

private lemma listWordMul_listOf_right {X : Type*} [LAlgebra X] (u : List {y : X // y ≠ 1})
    (y : X) : listWordMul u (listOf X y) = listOf X (wordAct_aux u y) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [listWordMul_cons, ih, wordAct_cons]
    classical
    by_cases h : wordAct_aux xs y = 1
    · simp [h]
    · simp [listOf_ne h, listLetterAct]

private lemma listWordMul_listOf {X : Type*} [LAlgebra X] (x y : X) :
    listWordMul (listOf X x) (listOf X y) = listOf X (lMul x y) := by
  rw [listWordMul_listOf_right]
  classical
  by_cases hx : x = 1
  · simp [hx]
  · simp [listOf_ne hx]

private lemma listLetterAct_append {X : Type*} [LAlgebra X] (x : X)
    (b c : List {y : X // y ≠ 1}) :
    listLetterAct x (b ++ c) =
      listWordMul (listOf X (wordAct_aux c x)) b ++ listLetterAct x c := by
  induction b with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, listLetterAct, wordAct_append, ih]
    classical
    by_cases hz : wordAct_aux c x = 1
    · simp only [hz, wordAct_one, one_lMul, listOf_one, listWordMul_nil_left,
        listOf_ne y.2, List.singleton_append]
      rfl
    · simp only [listWordMul_listOf_left, listLetterAct, List.append_assoc]

private lemma listWordMul_append_right_aux {X : Type*} [LAlgebra X] :
    ∀ n : ℕ, ∀ a b c : List {y : X // y ≠ 1}, a.length + b.length + c.length = n →
      listWordMul a (b ++ c) = listWordMul (listWordMul c a) b ++ listWordMul a c := by
  intro n
  refine Nat.strongRecOn n (fun n ih a b c hlen ↦ ?_)
  cases a with
  | nil => simp
  | cons x a' =>
    cases b with
    | nil => simp
    | cons z b' =>
      cases a' with
      | nil =>
        have hx : [x] = listOf X x.1 := (listOf_ne x.2).symm
        rw [listWordMul_cons, listWordMul_nil_left, listLetterAct_append]
        rw [hx, listWordMul_listOf_right, listWordMul_listOf_left,
          listWordMul_listOf_left (x := x.1)]
      | cons y a'' =>
        have h1 : (y :: a'').length + (z :: b').length + c.length < n := by
          subst hlen; simp
        have h2 : c.length + [x].length + (y :: a'').length < n := by
          subst hlen; simp; omega
        have ih1 := ih _ h1 (y :: a'') (z :: b') c rfl
        have ih2 := ih _ h2 c [x] (y :: a'') rfl
        rw [listWordMul_cons, ih1, listLetterAct_append]
        have hact : listOf X (wordAct_aux (listWordMul (y :: a'') c) x.1) =
            listWordMul (listWordMul (y :: a'') c) [x] := by
          rw [← listOf_ne x.2, listWordMul_listOf_right]
        rw [hact, ← listWordMul_append_left]
        have hjoin : listWordMul (listWordMul (y :: a'') c) [x] ++ listWordMul c (y :: a'') =
            listWordMul c (x :: y :: a'') := ih2.symm
        rw [hjoin]
        rfl

private lemma listWordMul_append_right {X : Type*} [LAlgebra X]
    (a b c : List {y : X // y ≠ 1}) :
    listWordMul a (b ++ c) = listWordMul (listWordMul c a) b ++ listWordMul a c :=
  listWordMul_append_right_aux _ a b c rfl

private lemma listWordMul_self {X : Type*} [LAlgebra X] (a : List {y : X // y ≠ 1}) :
    listWordMul a a = [] := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hsplit : x :: xs = [x] ++ xs := rfl
    rw [hsplit, listWordMul_append_left, listWordMul_append_right, ih, listWordMul_nil_left,
      List.append_nil]
    have hx : [x] = listOf X x.1 := (listOf_ne x.2).symm
    rw [hx, listWordMul_listOf]
    simp

private lemma listWordMul_cycloid_aux {X : Type*} [LAlgebra X] :
    ∀ n : ℕ, ∀ a b c : List {y : X // y ≠ 1}, a.length + b.length + c.length = n →
      listWordMul (listWordMul a b) (listWordMul a c) =
        listWordMul (listWordMul b a) (listWordMul b c) := by
  intro n
  refine Nat.strongRecOn n (fun n ih a b c hlen ↦ ?_)
  cases a with
  | nil => simp
  | cons x a' =>
    cases b with
    | nil => simp
    | cons y b' =>
      cases c with
      | nil => simp
      | cons z c' =>
        cases a' with
        | cons u a'' =>
          have hu := listWordMul_length_le (u :: a'') (y :: b')
          have hv := listWordMul_length_le (u :: a'') (z :: c')
          have h1 : [x].length + (listWordMul (u :: a'') (y :: b')).length +
              (listWordMul (u :: a'') (z :: c')).length < n := by
            subst hlen; simp only [List.length_cons, List.length_nil] at hu hv ⊢; omega
          have h2 : (u :: a'').length + (y :: b').length + (z :: c').length < n := by
            subst hlen; simp
          have ih1 := ih _ h1 [x] (listWordMul (u :: a'') (y :: b'))
            (listWordMul (u :: a'') (z :: c')) rfl
          have ih2 := ih _ h2 (u :: a'') (y :: b') (z :: c') rfl
          have hsplit : x :: u :: a'' = [x] ++ (u :: a'') := rfl
          rw [hsplit, listWordMul_append_left, listWordMul_append_left]
          rw [ih1, ih2, ← listWordMul_append_left, ← listWordMul_append_right]
        | nil =>
          cases b' with
          | cons v b'' =>
            have hu := listWordMul_length_le (v :: b'') [x]
            have hv := listWordMul_length_le (v :: b'') (z :: c')
            have h1 : [y].length + (listWordMul (v :: b'') [x]).length +
                (listWordMul (v :: b'') (z :: c')).length < n := by
              subst hlen; simp only [List.length_cons, List.length_nil] at hu hv ⊢; omega
            have h2 : (v :: b'').length + [x].length + (z :: c').length < n := by
              subst hlen; simp
            have ih1 := ih _ h1 [y] (listWordMul (v :: b'') [x])
              (listWordMul (v :: b'') (z :: c')) rfl
            have ih2 := ih _ h2 (v :: b'') [x] (z :: c') rfl
            have hsplit : y :: v :: b'' = [y] ++ (v :: b'') := rfl
            rw [hsplit, listWordMul_append_left, listWordMul_append_left]
            symm
            rw [ih1, ih2, ← listWordMul_append_left, ← listWordMul_append_right]
          | nil =>
            cases c' with
            | nil =>
              have hx : [x] = listOf X x.1 := (listOf_ne x.2).symm
              have hy : [y] = listOf X y.1 := (listOf_ne y.2).symm
              have hz : [z] = listOf X z.1 := (listOf_ne z.2).symm
              rw [hx, hy, hz, listWordMul_listOf, listWordMul_listOf, listWordMul_listOf,
                listWordMul_listOf, listWordMul_listOf, listWordMul_listOf,
                LAlgebra.cycloid x.1 y.1 z.1]
            | cons w c'' =>
              have hxyc : [x].length + [y].length + (w :: c'').length < n := by
                subst hlen; simp
              have hcyx : [x].length + (w :: c'').length + [y].length < n := by
                subst hlen; simp; omega
              have hcx := listWordMul_length_le (w :: c'') [x]
              have hcy := listWordMul_length_le (w :: c'') [y]
              have hcyz : (listWordMul (w :: c'') [x]).length +
                  (listWordMul (w :: c'') [y]).length + [z].length < n := by
                subst hlen; simp only [List.length_cons, List.length_nil] at hcx hcy ⊢; omega
              have hycx : [y].length + (w :: c'').length + [x].length < n := by
                subst hlen; simp; omega
              have ih_xyc := ih _ hxyc [x] [y] (w :: c'') rfl
              have ih_cyx := ih _ hcyx [x] (w :: c'') [y] rfl
              have ih_cyz := ih _ hcyz (listWordMul (w :: c'') [x])
                (listWordMul (w :: c'') [y]) [z] rfl
              have ih_ycx := ih _ hycx [y] (w :: c'') [x] rfl
              have hsplit : z :: w :: c'' = [z] ++ (w :: c'') := rfl
              rw [hsplit]
              rw [listWordMul_append_right [x] [z] (w :: c'')]
              rw [listWordMul_append_right (listWordMul [x] [y])]
              rw [ih_xyc, ih_cyx, ih_cyz, ← ih_ycx]
              rw [← listWordMul_append_right (listWordMul [y] [x])]
              rw [← listWordMul_append_right [y] [z] (w :: c'')]

private lemma listWordMul_cycloid {X : Type*} [LAlgebra X]
    (a b c : List {y : X // y ≠ 1}) :
    listWordMul (listWordMul a b) (listWordMul a c) =
      listWordMul (listWordMul b a) (listWordMul b c) :=
  listWordMul_cycloid_aux _ a b c rfl

/-- Rump's extension of L-algebra multiplication to the free monoid `FreeMonoid {y : X // y ≠ 1}`.
It satisfies `1 · c = c`, `(a * b) · c = a · (b · c)`, and
`a · (b * c) = ((c · a) · b) * (a · c)`. -/
noncomputable def wordMul {X : Type*} [LAlgebra X] (u v : FreeMonoid {y : X // y ≠ 1}) :
    FreeMonoid {y : X // y ≠ 1} :=
  FreeMonoid.ofList (listWordMul u.toList v.toList)

section WordMulProps

variable {X : Type*} [LAlgebra X]

/-- Left unit law for `wordMul`: `1 · v = v`. -/
@[simp]
lemma one_wordMul (v : FreeMonoid {y : X // y ≠ 1}) : wordMul (1 : _) v = v := by
  ext1; simp [wordMul]

/-- Right top absorption for `wordMul`: `u · 1 = 1`. -/
@[simp]
lemma wordMul_one (u : FreeMonoid {y : X // y ≠ 1}) : wordMul u (1 : _) = 1 := by
  ext1; simp [wordMul]

/-- Self-annihilation for `wordMul`: `u · u = 1`. -/
@[simp]
lemma wordMul_self (u : FreeMonoid {y : X // y ≠ 1}) : wordMul u u = 1 := by
  ext1; simp [wordMul, listWordMul_self]

/-- Left monoid action law for `wordMul`: `(u₁ * u₂) · v = u₁ · (u₂ · v)`. -/
lemma wordMul_mul_left (u₁ u₂ v : FreeMonoid {y : X // y ≠ 1}) :
    wordMul (u₁ * u₂) v = wordMul u₁ (wordMul u₂ v) := by
  ext1; simp [wordMul, listWordMul_append_left]

/-- Right monoid splitting law for `wordMul`:
`a · (b * c) = ((c · a) · b) * (a · c)`. -/
lemma wordMul_mul_right (a b c : FreeMonoid {y : X // y ≠ 1}) :
    wordMul a (b * c) = wordMul (wordMul c a) b * wordMul a c := by
  ext1; simp [wordMul, listWordMul_append_right]

/-- `wordMul` extends `lMul` along `wordOf`. -/
@[simp]
lemma wordMul_wordOf (x y : X) :
    wordMul (wordOf X x) (wordOf X y) = wordOf X (lMul x y) := by
  ext1
  change listWordMul (listOf X x) (listOf X y) = listOf X (lMul x y)
  exact listWordMul_listOf x y

/-- The cycloid identity holds identically on `FreeMonoid {y : X // y ≠ 1}` under `wordMul`. -/
lemma wordMul_cycloid (a b c : FreeMonoid {y : X // y ≠ 1}) :
    wordMul (wordMul a b) (wordMul a c) = wordMul (wordMul b a) (wordMul b c) := by
  ext1; simp [wordMul, listWordMul_cycloid]

end WordMulProps

section RumpCongruence

/-- Rump's congruence relation on the free monoid $M(X)$:
$a \approx b \iff \forall c, d,\ (c \cdot a) \cdot d = (c \cdot b) \cdot d$. -/
def rumpRel (X : Type*) [LAlgebra X] (a b : FreeMonoid {y : X // y ≠ 1}) : Prop :=
  ∀ c d : FreeMonoid {y : X // y ≠ 1}, wordMul (wordMul c a) d = wordMul (wordMul c b) d

/-- Equivalence characterization of Rump's relation:
$a \approx b \iff a \cdot b = 1 \land b \cdot a = 1$. -/
theorem rumpRel_iff {X : Type*} [LAlgebra X] {a b : FreeMonoid {y : X // y ≠ 1}} :
    rumpRel X a b ↔ wordMul a b = 1 ∧ wordMul b a = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hab, hba⟩ c d ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · have h1 := h 1 b
      simpa using h1
    · have h1 := (h 1 a).symm
      simpa using h1
  · have hca_cb : wordMul (wordMul c a) (wordMul c b) = 1 := by
      rw [wordMul_cycloid, hab, wordMul_one]
    have hcb_ca : wordMul (wordMul c b) (wordMul c a) = 1 := by
      rw [wordMul_cycloid, hba, wordMul_one]
    calc
      wordMul (wordMul c a) d
        = wordMul 1 (wordMul (wordMul c a) d) := (one_wordMul _).symm
      _ = wordMul (wordMul (wordMul c a) (wordMul c b)) (wordMul (wordMul c a) d) := by
          rw [hca_cb]
      _ = wordMul (wordMul (wordMul c b) (wordMul c a)) (wordMul (wordMul c b) d) :=
          wordMul_cycloid _ _ _
      _ = wordMul (wordMul c b) d := by rw [hcb_ca, one_wordMul]

/-- Rump's relation respects `wordMul` on both arguments. -/
lemma rumpRel_wordMul {X : Type*} [LAlgebra X] {a₁ a₂ b₁ b₂ : FreeMonoid {y : X // y ≠ 1}}
    (ha : rumpRel X a₁ a₂) (hb : rumpRel X b₁ b₂) :
    rumpRel X (wordMul a₁ b₁) (wordMul a₂ b₂) := by
  obtain ⟨ha12, ha21⟩ := rumpRel_iff.1 ha
  obtain ⟨hb12, hb21⟩ := rumpRel_iff.1 hb
  have h1 : wordMul a₁ b₁ = wordMul a₂ b₁ := by
    have hc := wordMul_cycloid a₁ a₂ b₁
    rwa [ha12, ha21, one_wordMul, one_wordMul] at hc
  rw [h1]
  refine rumpRel_iff.2 ⟨?_, ?_⟩
  · rw [wordMul_cycloid, hb12, wordMul_one]
  · rw [wordMul_cycloid, hb21, wordMul_one]

/-- Rump's congruence `rumpCon X` as a monoid congruence on `FreeMonoid {y : X // y ≠ 1}`. -/
def rumpCon (X : Type*) [LAlgebra X] : Con (FreeMonoid {y : X // y ≠ 1}) where
  r := rumpRel X
  iseqv :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun h c d ↦ (h c d).symm
      trans := fun h₁ h₂ c d ↦ (h₁ c d).trans (h₂ c d) }
  mul' := by
    intro a₁ a₂ b₁ b₂ ha hb
    obtain ⟨ha12, ha21⟩ := rumpRel_iff.1 ha
    obtain ⟨hb12, hb21⟩ := rumpRel_iff.1 hb
    have hmul_ab : ∀ u v x y : FreeMonoid {y : X // y ≠ 1},
        wordMul u v = 1 → wordMul x y = 1 → wordMul y x = 1 →
          wordMul (u * x) (v * y) = 1 := by
      intro u v x y huv hxy hyx
      rw [wordMul_mul_left, wordMul_mul_right, hyx, hxy, one_wordMul, mul_one, huv]
    exact rumpRel_iff.2
      ⟨hmul_ab a₁ a₂ b₁ b₂ ha12 hb12 hb21, hmul_ab a₂ a₁ b₂ b₁ ha21 hb21 hb12⟩

end RumpCongruence

end FreeMonoidExtension

section SelfSimilarClosureDefs

/-- Rump's self-similar closure $S(X) := M(X) / {\approx}$ of an L-algebra $X$. -/
@[expose] def SelfSimilarClosure (X : Type*) [LAlgebra X] : Type _ :=
  (rumpCon X).Quotient

namespace SelfSimilarClosure

section Instances

variable (X : Type*) [LAlgebra X]

/-- Canonical `Monoid` instance on `SelfSimilarClosure X`, sharing `1` definitionally with
`LAlgebra`. -/
noncomputable instance instMonoid : Monoid (SelfSimilarClosure X) where
  mul := Quotient.lift₂ (fun u v ↦ (rumpCon X).toQuotient (u * v)) fun _ _ _ _ hu hv ↦
    Quotient.sound ((rumpCon X).mul hu hv)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun u v w ↦
    congrArg (rumpCon X).toQuotient (mul_assoc u v w)
  one := (rumpCon X).toQuotient 1
  one_mul a := Quotient.inductionOn a fun u ↦ congrArg (rumpCon X).toQuotient (one_mul u)
  mul_one a := Quotient.inductionOn a fun u ↦ congrArg (rumpCon X).toQuotient (mul_one u)

/-- Canonical `Inhabited` instance on `SelfSimilarClosure X`. -/
noncomputable instance instInhabited : Inhabited (SelfSimilarClosure X) := ⟨1⟩

lemma rumpCon_rel_iff {u v : FreeMonoid {y : X // y ≠ 1}} :
    (rumpCon X).r u v ↔ rumpRel X u v := by rfl

/-- Canonical `LAlgebra` instance on `SelfSimilarClosure X`, sharing `1` definitionally with
`Monoid`. -/
noncomputable instance instLAlgebra : LAlgebra (SelfSimilarClosure X) where
  toOne := (instMonoid X).toOne
  le a b := Quotient.lift₂ (fun u v ↦ (rumpCon X).toQuotient (wordMul u v))
    (fun _ _ _ _ hu hv ↦ Quotient.sound ((rumpCon_rel_iff X).2
      (rumpRel_wordMul ((rumpCon_rel_iff X).1 hu) ((rumpCon_rel_iff X).1 hv)))) a b =
    (instMonoid X).toOne.one
  lMul := Quotient.lift₂ (fun u v ↦ (rumpCon X).toQuotient (wordMul u v))
    fun _ _ _ _ hu hv ↦ Quotient.sound ((rumpCon_rel_iff X).2
      (rumpRel_wordMul ((rumpCon_rel_iff X).1 hu) ((rumpCon_rel_iff X).1 hv)))
  one_lMul a := Quotient.inductionOn a fun u ↦ congrArg (rumpCon X).toQuotient (one_wordMul u)
  lMul_one a := Quotient.inductionOn a fun u ↦ congrArg (rumpCon X).toQuotient (wordMul_one u)
  lMul_self a := Quotient.inductionOn a fun u ↦ congrArg (rumpCon X).toQuotient (wordMul_self u)
  cycloid a b c := Quotient.inductionOn₃ a b c fun u v w ↦
    congrArg (rumpCon X).toQuotient (wordMul_cycloid u v w)
  lMul_antisymm {a b} := Quotient.inductionOn₂ a b fun u v huv hvu ↦ by
    have huv' : wordMul u v = 1 := by
      have h := Quotient.exact huv
      simpa using (rumpRel_iff.1 h).2
    have hvu' : wordMul v u = 1 := by
      have h := Quotient.exact hvu
      simpa using (rumpRel_iff.1 h).2
    exact Quotient.sound (rumpRel_iff.2 ⟨huv', hvu'⟩)
  le_iff_lMul_eq_one _ _ := Iff.rfl

end Instances

section ClosureAPI

variable {X : Type*} [LAlgebra X]

/-- Canonical quotient monoid homomorphism from `FreeMonoid {y : X // y ≠ 1}` onto
`SelfSimilarClosure X`. -/
noncomputable def ofWord : FreeMonoid {y : X // y ≠ 1} →* SelfSimilarClosure X where
  toFun := (rumpCon X).toQuotient
  map_one' := rfl
  map_mul' _ _ := rfl

lemma ofWord_surjective : Function.Surjective (ofWord (X := X)) := by exact Quotient.exists_rep

lemma ofWord_eq_iff {u v : FreeMonoid {y : X // y ≠ 1}} :
    ofWord u = ofWord v ↔ rumpRel X u v := by exact Quotient.eq

@[simp]
lemma ofWord_wordMul (u v : FreeMonoid {y : X // y ≠ 1}) :
    ofWord (wordMul u v) = lMul (ofWord u) (ofWord v) := by rfl

/-- In `SelfSimilarClosure X`, $a * b \le b$. -/
lemma mul_le_right (a b : SelfSimilarClosure X) : a * b ≤ b := by
  obtain ⟨u, rfl⟩ := ofWord_surjective a
  obtain ⟨v, rfl⟩ := ofWord_surjective b
  change ofWord (wordMul (u * v) v) = 1
  rw [wordMul_mul_left, wordMul_self, wordMul_one, map_one]

/-- In `SelfSimilarClosure X`, $b \cdot (a * b) = a$. -/
@[simp]
lemma lMul_mul_self (a b : SelfSimilarClosure X) : lMul b (a * b) = a := by
  obtain ⟨u, rfl⟩ := ofWord_surjective a
  obtain ⟨v, rfl⟩ := ofWord_surjective b
  change ofWord (wordMul v (u * v)) = ofWord u
  rw [wordMul_mul_right, wordMul_self, one_wordMul, mul_one]

/-- `SelfSimilarClosure X` is a self-similar L-algebra. -/
instance instIsSelfSimilar : IsSelfSimilar (SelfSimilarClosure X) :=
  IsSelfSimilar.of_compatible_monoid fun a b ↦ ⟨mul_le_right a b, lMul_mul_self a b⟩

/-- Canonical embedding `X → SelfSimilarClosure X` as an L-algebra homomorphism. -/
noncomputable def ofHom : Hom X (SelfSimilarClosure X) where
  toFun x := ofWord (wordOf X x)
  map_lMul' x y := by rw [← ofWord_wordMul, wordMul_wordOf]

lemma ofHom_apply (x : X) : ofHom x = ofWord (wordOf X x) := by rfl

/-- The canonical embedding `SelfSimilarClosure.ofHom : X → SelfSimilarClosure X` is
injective. -/
theorem ofHom_injective : Function.Injective (ofHom (X := X)) := by
  intro x y hxy
  have hrel : rumpRel X (wordOf X x) (wordOf X y) := ofWord_eq_iff.1 hxy
  obtain ⟨h1, h2⟩ := rumpRel_iff.1 hrel
  rw [wordMul_wordOf, wordOf_eq_one_iff] at h1 h2
  exact lMul_antisymm h1 h2

/-- The image of `ofHom` generates `SelfSimilarClosure X` as a monoid. -/
theorem submonoid_closure_range_ofHom :
    Submonoid.closure (Set.range (ofHom (X := X))) = ⊤ := by
  have hmem : ∀ l : List {y : X // y ≠ 1},
      ofWord (FreeMonoid.ofList l) ∈ Submonoid.closure (Set.range (ofHom (X := X))) := by
    intro l
    induction l with
    | nil => rw [FreeMonoid.ofList_nil, map_one]; exact one_mem _
    | cons y ys ih =>
      rw [FreeMonoid.ofList_cons, map_mul]
      refine mul_mem (Submonoid.subset_closure ⟨y.1, ?_⟩) ih
      rw [ofHom_apply, wordOf_ne y.2]
  refine eq_top_iff.2 fun w _ ↦ ?_
  obtain ⟨u, rfl⟩ := ofWord_surjective w
  obtain ⟨l, rfl⟩ : ∃ l, FreeMonoid.ofList l = u := ⟨u.toList, FreeMonoid.ofList_toList u⟩
  exact hmem l

end ClosureAPI

/-- Alias theorem for `SelfSimilarClosure.instIsSelfSimilar`. -/
theorem isSelfSimilar (X : Type*) [LAlgebra X] : IsSelfSimilar (SelfSimilarClosure X) :=
  instIsSelfSimilar

section KLPreservation

private lemma le_wordAct_of_kl {X : Type*} [KLAlgebra X]
    (v : List {y : X // y ≠ 1}) (x : X) : x ≤ wordAct_aux v x := by
  induction v with
  | nil => exact LAlgebra.le_refl x
  | cons _ _ ih => exact le_trans ih (KLAlgebra.le_lMul_left _ _)

private lemma listWordMul_kl_singleton {X : Type*} [KLAlgebra X]
    (v : List {y : X // y ≠ 1}) (x : {y : X // y ≠ 1}) :
    listWordMul [x] (listWordMul v [x]) = [] := by
  have hx : [x] = listOf X x.1 := (listOf_ne x.2).symm
  rw [hx, listWordMul_listOf_right, listWordMul_listOf]
  have hle : lMul x.1 (wordAct_aux v x.1) = 1 :=
    (le_iff_lMul_eq_one _ _).1 (le_wordAct_of_kl v x.1)
  rw [hle, listOf_one]

private lemma listWordMul_kl {X : Type*} [KLAlgebra X] (u v : List {y : X // y ≠ 1}) :
    listWordMul u (listWordMul v u) = [] := by
  induction u generalizing v with
  | nil => simp
  | cons x b ih =>
    have hsplit : x :: b = [x] ++ b := rfl
    rw [hsplit, listWordMul_append_left, listWordMul_append_right v [x] b]
    rw [listWordMul_append_right b (listWordMul (listWordMul b v) [x]) (listWordMul v b)]
    rw [ih v, List.append_nil,
      ← listWordMul_append_left (listWordMul (listWordMul v b) b) (listWordMul b v) [x]]
    exact listWordMul_kl_singleton _ x

/-- Rump (2009, Proposition 1.19): the self-similar closure of a KL-algebra is again a
KL-algebra. -/
noncomputable instance instKLAlgebra {X : Type*} [KLAlgebra X] :
    KLAlgebra (SelfSimilarClosure X) where
  toLAlgebra := instLAlgebra X
  lMul_lMul_self a b := by
    obtain ⟨u, rfl⟩ := ofWord_surjective a
    obtain ⟨v, rfl⟩ := ofWord_surjective b
    rw [← ofWord_wordMul, ← ofWord_wordMul]
    have h : wordMul u (wordMul v u) = 1 := by
      ext1
      simp only [wordMul, FreeMonoid.toList_ofList, FreeMonoid.toList_one]
      exact listWordMul_kl u.toList v.toList
    rw [h, map_one]

end KLPreservation

section UniversalProperty

section WithSelfSimilarMonoid

open scoped QuantumAlgebra.SelfSimilar

private noncomputable def wordLiftHom {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) : FreeMonoid {y : X // y ≠ 1} →* H :=
  FreeMonoid.lift fun y ↦ f y.1

private lemma wordLift_wordAct {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (u : List {y : X // y ≠ 1}) (z : X) :
    f (wordAct_aux u z) = lMul (wordLiftHom f (FreeMonoid.ofList u)) (f z) := by
  induction u with
  | nil => simp [wordLiftHom]
  | cons y ys ih =>
    rw [wordAct_cons, f.map_lMul, ih, FreeMonoid.ofList_cons, map_mul]
    simp only [wordLiftHom, FreeMonoid.lift_eval_of]
    exact (lMul_mul_assoc _ _ _).symm

private lemma wordLift_letterAct {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (x : X) (v : List {y : X // y ≠ 1}) :
    wordLiftHom f (FreeMonoid.ofList (listLetterAct x v)) =
      lMul (f x) (wordLiftHom f (FreeMonoid.ofList v)) := by
  induction v with
  | nil => simp [wordLiftHom]
  | cons y ys ih =>
    simp only [listLetterAct, FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_cons, ih]
    have hy : wordLiftHom f (FreeMonoid.of y) = f y.1 := by simp [wordLiftHom]
    have hof : wordLiftHom f (FreeMonoid.ofList (listOf X (lMul (wordAct_aux ys x) y.1))) =
        lMul (f (wordAct_aux ys x)) (f y.1) := by
      classical
      by_cases h : lMul (wordAct_aux ys x) y.1 = 1
      · simp only [listOf_one, h, FreeMonoid.ofList_nil, map_one, ← f.map_lMul, f.map_one]
      · simp only [listOf_ne h, FreeMonoid.ofList_singleton, wordLiftHom,
          FreeMonoid.lift_eval_of, f.map_lMul]
    rw [hof, hy, wordLift_wordAct f ys x, ← lMul_right_mul]

private lemma wordLift_wordMul {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (u v : FreeMonoid {y : X // y ≠ 1}) :
    wordLiftHom f (wordMul u v) = lMul (wordLiftHom f u) (wordLiftHom f v) := by
  obtain ⟨lu, rfl⟩ : ∃ l, FreeMonoid.ofList l = u := ⟨u.toList, FreeMonoid.ofList_toList u⟩
  obtain ⟨lv, rfl⟩ : ∃ l, FreeMonoid.ofList l = v := ⟨v.toList, FreeMonoid.ofList_toList v⟩
  induction lu with
  | nil => simp [wordLiftHom]
  | cons y ys ih =>
    have hmul : wordMul (FreeMonoid.ofList (y :: ys)) (FreeMonoid.ofList lv) =
        FreeMonoid.ofList (listLetterAct y.1 (wordMul (FreeMonoid.ofList ys)
          (FreeMonoid.ofList lv)).toList) := by
      ext1; simp [wordMul, listWordMul_cons]
    rw [hmul, ← FreeMonoid.ofList_toList (wordMul (FreeMonoid.ofList ys) (FreeMonoid.ofList lv)),
      wordLift_letterAct f y.1, FreeMonoid.ofList_toList, ih, FreeMonoid.ofList_cons, map_mul]
    have hy : wordLiftHom f (FreeMonoid.of y) = f y.1 := by simp [wordLiftHom]
    rw [hy, lMul_mul_assoc]

/-- Universal property of `SelfSimilarClosure X`: any L-algebra homomorphism `f : Hom X H`
into a self-similar L-algebra `H` extends to an L-algebra homomorphism
`SelfSimilarClosure X → H`. -/
noncomputable def lift {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) : Hom (SelfSimilarClosure X) H where
  toFun := Quotient.lift (wordLiftHom f) fun u v huv ↦ by
    obtain ⟨huv1, hvu1⟩ := rumpRel_iff.1 huv
    have h1 : lMul (wordLiftHom f u) (wordLiftHom f v) = 1 := by
      rw [← wordLift_wordMul f u v, huv1, map_one]
    have h2 : lMul (wordLiftHom f v) (wordLiftHom f u) = 1 := by
      rw [← wordLift_wordMul f v u, hvu1, map_one]
    exact lMul_antisymm h1 h2
  map_lMul' a b := by
    obtain ⟨u, rfl⟩ := ofWord_surjective a
    obtain ⟨v, rfl⟩ := ofWord_surjective b
    exact wordLift_wordMul f u v

lemma lift_ofWord {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (u : FreeMonoid {y : X // y ≠ 1}) :
    lift f (ofWord u) = FreeMonoid.lift (fun y ↦ f y.1) u := by rfl

/-- The universal extension `SelfSimilarClosure.lift f` extends `f` along `ofHom`. -/
@[simp]
theorem lift_ofHom {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (x : X) : lift f (ofHom x) = f x := by
  rw [ofHom_apply, lift_ofWord]
  classical
  by_cases hx : x = 1
  · simp [hx]
  · simp [wordOf_ne hx]

/-- The universal extension `SelfSimilarClosure.lift f` preserves monoid multiplication (with
respect to `selfSimilarMonoid H`). -/
theorem lift_mul {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (a b : SelfSimilarClosure X) :
    lift f (a * b) = lift f a * lift f b := by
  obtain ⟨u, rfl⟩ := ofWord_surjective a
  obtain ⟨v, rfl⟩ := ofWord_surjective b
  rw [← map_mul, lift_ofWord, lift_ofWord, lift_ofWord]
  exact (FreeMonoid.lift fun y ↦ f y.1).map_mul u v

/-- Bundle `SelfSimilarClosure.lift f` as a `MonoidHom` into `(H, selfSimilarMonoid H)`. -/
noncomputable def liftMonoidHom {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) : SelfSimilarClosure X →* H where
  toFun := lift f
  map_one' := (lift f).map_one
  map_mul' := lift_mul f

@[simp]
lemma liftMonoidHom_apply {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (a : SelfSimilarClosure X) : liftMonoidHom f a = lift f a := by rfl

/-- Uniqueness in the universal property of `SelfSimilarClosure X`: any L-algebra homomorphism
`g : Hom (SelfSimilarClosure X) H` extending `f` along `ofHom` equals `lift f`. -/
theorem lift_unique {X H : Type*} [LAlgebra X] [LAlgebra H] [IsSelfSimilar H]
    (f : Hom X H) (g : Hom (SelfSimilarClosure X) H) (hg : ∀ x : X, g (ofHom x) = f x) :
    g = lift f := by
  ext w
  obtain ⟨u, rfl⟩ := ofWord_surjective w
  obtain ⟨l, rfl⟩ : ∃ l, FreeMonoid.ofList l = u := ⟨u.toList, FreeMonoid.ofList_toList u⟩
  induction l with
  | nil => rw [FreeMonoid.ofList_nil, map_one, g.map_one, (lift f).map_one]
  | cons y ys ih =>
    rw [FreeMonoid.ofList_cons, map_mul]
    have hmul : ofWord (FreeMonoid.of y) * ofWord (FreeMonoid.ofList ys) =
        @HMul.hMul (SelfSimilarClosure X) (SelfSimilarClosure X) (SelfSimilarClosure X)
          (@instHMul (SelfSimilarClosure X) (selfSimilarMonoid (SelfSimilarClosure X)).toMul)
          (ofWord (FreeMonoid.of y)) (ofWord (FreeMonoid.ofList ys)) :=
      IsSelfSimilar.monoid_mul_eq_selfSimilarMul
        (fun a b ↦ ⟨mul_le_right a b, lMul_mul_self a b⟩) _ _
    have hgmul := IsSelfSimilar.hom_map_mul g (ofWord (FreeMonoid.of y))
      (ofWord (FreeMonoid.ofList ys))
    have hfmul := IsSelfSimilar.hom_map_mul (lift f) (ofWord (FreeMonoid.of y))
      (ofWord (FreeMonoid.ofList ys))
    rw [hmul, hgmul, hfmul, ← wordOf_ne y.2, ← ofHom_apply, hg y.1, lift_ofHom, ih]

end WithSelfSimilarMonoid

/-- The universal extension `SelfSimilarClosure.lift f` preserves any compatible ambient `Monoid`
structure on `H`. -/
theorem lift_mul_of_compatible {X H : Type*} [LAlgebra X] [LAlgebra H] [M : Monoid H]
    (hcomp : ∀ a b : H, a * b ≤ b ∧ lMul b (a * b) = a) (f : Hom X H)
    (a b : SelfSimilarClosure X) :
    let _ := IsSelfSimilar.of_compatible_monoid hcomp
    lift f (a * b) = lift f a * lift f b := by
  let _ : IsSelfSimilar H := IsSelfSimilar.of_compatible_monoid hcomp
  dsimp only
  rw [lift_mul f a b, ← IsSelfSimilar.monoid_mul_eq_selfSimilarMul hcomp]

end UniversalProperty

end SelfSimilarClosure

section UniquenessOfClosure

/-- Predicate characterizing when `(Y, ι)` is a self-similar closure of an L-algebra `X`:
`Y` is self-similar, `ι : Hom X Y` is injective, `Set.range ι` generates `Y` as a monoid,
and the monoid structure on `Y` is compatible with the L-algebra structure ($a * b \le b$
and $b \cdot (a * b) = a$). -/
def IsSelfSimilarClosure {X Y : Type*} [LAlgebra X] [LAlgebra Y] [Monoid Y]
    (ι : Hom X Y) : Prop :=
  IsSelfSimilar Y ∧
    Function.Injective ι ∧
    Submonoid.closure (Set.range ι) = ⊤ ∧
    (∀ a b : Y, a * b ≤ b ∧ lMul b (a * b) = a)

/-- Characterization of `IsSelfSimilarClosure`. -/
theorem isSelfSimilarClosure_iff {X Y : Type*} [LAlgebra X] [LAlgebra Y] [Monoid Y]
    (ι : Hom X Y) :
    IsSelfSimilarClosure ι ↔
      IsSelfSimilar Y ∧
        Function.Injective ι ∧
        Submonoid.closure (Set.range ι) = ⊤ ∧
        (∀ a b : Y, a * b ≤ b ∧ lMul b (a * b) = a) := Iff.rfl

/-- `SelfSimilarClosure X` together with `SelfSimilarClosure.ofHom` satisfies
`IsSelfSimilarClosure`. -/
theorem SelfSimilarClosure.isSelfSimilarClosure (X : Type*) [LAlgebra X] :
    IsSelfSimilarClosure (SelfSimilarClosure.ofHom (X := X)) :=
  ⟨SelfSimilarClosure.instIsSelfSimilar,
   SelfSimilarClosure.ofHom_injective,
   SelfSimilarClosure.submonoid_closure_range_ofHom,
   fun a b ↦ ⟨SelfSimilarClosure.mul_le_right a b, SelfSimilarClosure.lMul_mul_self a b⟩⟩

private noncomputable def closureLiftMonoidHom {X Y : Type*} [LAlgebra X] [AY : LAlgebra Y]
    [MY : Monoid Y] (ι : Hom X Y) (h : IsSelfSimilarClosure ι) :
    SelfSimilarClosure X →* Y :=
  let _ : IsSelfSimilar Y := h.1
  { toFun := SelfSimilarClosure.lift ι
    map_one' := by
      have h1 : (SelfSimilarClosure.lift ι) 1 = @One.one Y AY.toOne :=
        (SelfSimilarClosure.lift ι).map_one
      exact h1.trans (IsSelfSimilar.monoid_one_eq_of_compatible h.2.2.2).symm
    map_mul' := SelfSimilarClosure.lift_mul_of_compatible h.2.2.2 ι }

private lemma closureLift_bijective {X Y : Type*} [LAlgebra X] [AY : LAlgebra Y] [MY : Monoid Y]
    (ι : Hom X Y) (h : IsSelfSimilarClosure ι) :
    let _ : IsSelfSimilar Y := h.1
    Function.Bijective (SelfSimilarClosure.lift ι) := by
  let _ : IsSelfSimilar Y := h.1
  refine ⟨?_, ?_⟩
  · have hker : ∀ w : SelfSimilarClosure X,
        SelfSimilarClosure.lift ι w = @One.one Y AY.toOne → w = 1 := by
      intro w hw
      obtain ⟨u, rfl⟩ := SelfSimilarClosure.ofWord_surjective w
      obtain ⟨l, rfl⟩ : ∃ l, FreeMonoid.ofList l = u := ⟨u.toList, FreeMonoid.ofList_toList u⟩
      induction l with
      | nil => rfl
      | cons y ys ih =>
        rw [FreeMonoid.ofList_cons, map_mul] at hw ⊢
        have hle : SelfSimilarClosure.ofWord (FreeMonoid.of y) *
            SelfSimilarClosure.ofWord (FreeMonoid.ofList ys) ≤
            SelfSimilarClosure.ofWord (FreeMonoid.ofList ys) :=
          SelfSimilarClosure.mul_le_right _ _
        have hleY : @One.one Y AY.toOne ≤
            SelfSimilarClosure.lift ι (SelfSimilarClosure.ofWord (FreeMonoid.ofList ys)) := by
          rw [← hw]; exact (SelfSimilarClosure.lift ι).map_le hle
        have hys1 : SelfSimilarClosure.lift ι
            (SelfSimilarClosure.ofWord (FreeMonoid.ofList ys)) = @One.one Y AY.toOne :=
          eq_one_of_one_le hleY
        rw [ih hys1, mul_one, ← wordOf_ne y.2, ← SelfSimilarClosure.ofHom_apply,
          SelfSimilarClosure.lift_ofHom] at hw
        exact absurd (h.2.1 (hw.trans ι.map_one.symm)) y.2
    intro a b hab
    have h1 : SelfSimilarClosure.lift ι (lMul a b) = @One.one Y AY.toOne := by
      rw [Hom.map_lMul, hab, lMul_self]; rfl
    have h2 : SelfSimilarClosure.lift ι (lMul b a) = @One.one Y AY.toOne := by
      rw [Hom.map_lMul, hab, lMul_self]; rfl
    exact lMul_antisymm (hker _ h1) (hker _ h2)
  · intro y
    have hrange : MonoidHom.mrange (closureLiftMonoidHom ι h) = ⊤ := by
      refine eq_top_iff.2 ?_
      rw [← h.2.2.1, Submonoid.closure_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨SelfSimilarClosure.ofHom x, SelfSimilarClosure.lift_ofHom ι x⟩
    obtain ⟨w, rfl⟩ := (hrange ▸ Submonoid.mem_top y : y ∈ MonoidHom.mrange _)
    exact ⟨w, rfl⟩

/-- Any self-similar closure `(Y, ι)` of `X` is canonically L-algebra isomorphic to
`SelfSimilarClosure X`. -/
noncomputable def IsSelfSimilarClosure.equiv {X Y : Type*} [LAlgebra X] [LAlgebra Y] [Monoid Y]
    {ι : Hom X Y} (h : IsSelfSimilarClosure ι) : Equiv (SelfSimilarClosure X) Y :=
  let _ : IsSelfSimilar Y := h.1
  Equiv.ofBijective (SelfSimilarClosure.lift ι) (closureLift_bijective ι h)

@[simp]
theorem IsSelfSimilarClosure.equiv_ofHom {X Y : Type*} [LAlgebra X] [LAlgebra Y] [Monoid Y]
    {ι : Hom X Y} (h : IsSelfSimilarClosure ι) (x : X) :
    IsSelfSimilarClosure.equiv h (SelfSimilarClosure.ofHom x) = ι x := by
  let _ : IsSelfSimilar Y := h.1
  rw [IsSelfSimilarClosure.equiv, Equiv.ofBijective_apply, SelfSimilarClosure.lift_ofHom]

/-- Any self-similar closure `(Y, ι)` of `X` is canonically monoid isomorphic to
`SelfSimilarClosure X`. -/
noncomputable def IsSelfSimilarClosure.mulEquiv {X Y : Type*} [LAlgebra X] [LAlgebra Y]
    [Monoid Y] {ι : Hom X Y} (h : IsSelfSimilarClosure ι) : SelfSimilarClosure X ≃* Y :=
  MulEquiv.ofBijective (closureLiftMonoidHom ι h) (closureLift_bijective ι h)

@[simp]
theorem IsSelfSimilarClosure.mulEquiv_ofHom {X Y : Type*} [LAlgebra X] [LAlgebra Y] [Monoid Y]
    {ι : Hom X Y} (h : IsSelfSimilarClosure ι) (x : X) :
    IsSelfSimilarClosure.mulEquiv h (SelfSimilarClosure.ofHom x) = ι x :=
  let _ : IsSelfSimilar Y := h.1
  SelfSimilarClosure.lift_ofHom ι x

/-- Uniqueness of the isomorphism between `SelfSimilarClosure X` and `(Y, ι)`: any L-algebra
homomorphism `g : Hom (SelfSimilarClosure X) Y` satisfying `g (ofHom x) = ι x` equals
`(IsSelfSimilarClosure.equiv h).toHom`. -/
theorem IsSelfSimilarClosure.equiv_unique {X Y : Type*} [LAlgebra X] [LAlgebra Y] [Monoid Y]
    {ι : Hom X Y} (h : IsSelfSimilarClosure ι) (g : Hom (SelfSimilarClosure X) Y)
    (hg : ∀ x : X, g (SelfSimilarClosure.ofHom x) = ι x) :
    g = (IsSelfSimilarClosure.equiv h).toHom := by
  let _ : IsSelfSimilar Y := h.1
  rw [SelfSimilarClosure.lift_unique ι g hg]
  ext w
  rw [IsSelfSimilarClosure.equiv, Equiv.toHom_apply, Equiv.ofBijective_apply]

end UniquenessOfClosure

end SelfSimilarClosureDefs

end LAlgebra

section ConcreteWitnesses

namespace Unit

/-- Canonical trivial Hilbert algebra structure on `Unit`, reusing `One Unit` and `LE Unit`. -/
instance instHilbertAlgebra : HilbertAlgebra Unit where
  toOne := inferInstance
  toLE := inferInstance
  lMul _ _ := ()
  one_lMul _ := rfl
  lMul_one _ := rfl
  lMul_self _ := rfl
  cycloid _ _ _ := rfl
  lMul_antisymm _ _ := rfl
  le_iff_lMul_eq_one _ _ := ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  lMul_lMul_self _ _ := rfl
  lMul_left_comm _ _ _ := rfl
  lMul_self_distrib _ _ _ := rfl

/-- `Unit` is a self-similar L-algebra. -/
theorem isSelfSimilar : LAlgebra.IsSelfSimilar Unit :=
  LAlgebra.isSelfSimilar_iff_surjective.2 fun x _ ↦ ⟨⟨x, LAlgebra.le_refl x⟩, rfl⟩

end Unit

/-- `SelfSimilarClosure Unit` is a `Unique` one-element type. -/
noncomputable instance LAlgebra.SelfSimilarClosure.instUniqueUnit :
    Unique (LAlgebra.SelfSimilarClosure Unit) where
  default := 1
  uniq a := by
    obtain ⟨u, rfl⟩ := LAlgebra.SelfSimilarClosure.ofWord_surjective a
    have hu : u = 1 := by
      ext1
      cases l : u.toList with
      | nil => rfl
      | cons y _ => exact absurd rfl y.2
    rw [hu, map_one]

/-- Canonical L-algebra isomorphism `SelfSimilarClosure Unit ≃ Unit`. -/
noncomputable def LAlgebra.SelfSimilarClosure.unitEquiv :
    LAlgebra.Equiv (LAlgebra.SelfSimilarClosure Unit) Unit where
  toFun _ := ()
  invFun _ := 1
  left_inv a := (Unique.uniq _ a).symm
  right_inv _ := rfl
  map_lMul' _ _ := rfl

/-- Canonical monoid isomorphism `SelfSimilarClosure Unit ≃* Unit`. -/
noncomputable def LAlgebra.SelfSimilarClosure.unitMulEquiv :
    LAlgebra.SelfSimilarClosure Unit ≃* Unit where
  toFun _ := ()
  invFun _ := 1
  left_inv a := (Unique.uniq _ a).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

namespace Bool

/-- `Bool` is not self-similar as an L-algebra (`Set.Iic false = {false}` cannot surject onto
`Bool`), matching `BoundedLAlgebra.subsingleton_of_isSelfSimilar`. -/
theorem not_isSelfSimilar : ¬ LAlgebra.IsSelfSimilar Bool := by
  intro h; have _ : Subsingleton Bool := BoundedLAlgebra.subsingleton_of_isSelfSimilar
  exact Bool.false_ne_true (Subsingleton.elim false true)

end Bool

namespace LAlgebra.SelfSimilarClosure

private lemma list_eq_replicate_false (l : List {x : Bool // x ≠ 1}) :
    l = List.replicate l.length ⟨false, by decide⟩ := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have hy : y = ⟨false, by decide⟩ := by
      rcases y with ⟨b, hb⟩
      cases b
      · rfl
      · exact absurd rfl hb
    rw [hy, List.length_cons, List.replicate_succ, ← ih]

private lemma wordAct_bool_replicate_succ (m : ℕ) :
    wordAct_aux (List.replicate (m + 1) ⟨false, by decide⟩) false = 1 := by
  induction m with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, wordAct_cons, ih, lMul_one]

private lemma listWordMul_bool_one (n : ℕ) :
    listWordMul [⟨false, by decide⟩] (List.replicate n ⟨false, by decide⟩) =
      List.replicate (n - 1) ⟨false, by decide⟩ := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change listLetterAct false [⟨false, by decide⟩] = []
      simp [listLetterAct, wordAct_nil]
    | succ m =>
      have ih := listWordMul_bool_one (m + 1)
      change listLetterAct false (⟨false, by decide⟩ :: List.replicate (m + 1) ⟨false, by decide⟩) =
        List.replicate (m + 1) ⟨false, by decide⟩
      simp only [listLetterAct, wordAct_bool_replicate_succ, one_lMul,
        listOf_ne (show (false : Bool) ≠ 1 by decide), List.singleton_append]
      change ⟨false, by decide⟩ ::
          listWordMul [⟨false, by decide⟩] (List.replicate (m + 1) ⟨false, by decide⟩) =
        List.replicate (m + 1) ⟨false, by decide⟩
      rw [ih, Nat.add_sub_cancel, List.replicate_succ]

private lemma listWordMul_bool_replicate (m n : ℕ) :
    listWordMul (List.replicate m ⟨false, by decide⟩) (List.replicate n ⟨false, by decide⟩) =
      List.replicate (n - m) ⟨false, by decide⟩ := by
  induction m generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, listWordMul_cons, ih]
    change listWordMul [⟨false, by decide⟩] (List.replicate (n - k) ⟨false, by decide⟩) =
      List.replicate (n - (k + 1)) ⟨false, by decide⟩
    rw [listWordMul_bool_one]
    rfl

/-- Generator `ofHom false` of `SelfSimilarClosure Bool`. -/
noncomputable def boolGen : SelfSimilarClosure Bool := ofHom false

lemma boolGen_pow_eq_ofWord (n : ℕ) :
    boolGen ^ n = ofWord (FreeMonoid.ofList (List.replicate n ⟨false, by decide⟩)) := by
  induction n with
  | zero => rw [pow_zero, List.replicate_zero, FreeMonoid.ofList_nil, map_one]
  | succ k ih =>
    rw [pow_succ', ih, List.replicate_succ, FreeMonoid.ofList_cons, map_mul, boolGen, ofHom_apply,
      wordOf_ne (by decide)]

/-- Implication on powers of `boolGen` in `SelfSimilarClosure Bool`:
`(boolGen ^ m) · (boolGen ^ n) = boolGen ^ (n - m)`. -/
@[simp]
theorem boolGen_pow_lMul (m n : ℕ) :
    lMul (boolGen ^ m) (boolGen ^ n) = boolGen ^ (n - m) := by
  rw [boolGen_pow_eq_ofWord m, boolGen_pow_eq_ofWord n, boolGen_pow_eq_ofWord (n - m),
    ← ofWord_wordMul]
  congr 1
  ext1
  simp [wordMul, listWordMul_bool_replicate]

/-- Order comparison on powers of `boolGen` in `SelfSimilarClosure Bool`:
`boolGen ^ m ≤ boolGen ^ n ↔ n ≤ m`. -/
@[simp]
theorem boolGen_pow_le_iff (m n : ℕ) : boolGen ^ m ≤ boolGen ^ n ↔ n ≤ m := by
  rw [le_iff_lMul_eq_one, boolGen_pow_lMul]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [Nat.sub_eq_zero_of_le h]⟩
  rw [boolGen_pow_eq_ofWord (n - m)] at h
  have hrel : rumpRel Bool (FreeMonoid.ofList (List.replicate (n - m) ⟨false, by decide⟩)) 1 :=
    ofWord_eq_iff.1 (h.trans (map_one ofWord).symm)
  have h1 := (rumpRel_iff.1 hrel).2
  rw [one_wordMul] at h1
  have hlen := congrArg (fun z : FreeMonoid {x : Bool // x ≠ 1} ↦ z.toList.length) h1
  simp at hlen
  omega

/-- Every element of `SelfSimilarClosure Bool` is a power `boolGen ^ n`, uniquely in `n : ℕ`. -/
theorem boolGen_pow_bijective : Function.Bijective (fun n : ℕ ↦ boolGen ^ n) := by
  refine ⟨fun m n h ↦ ?_, fun w ↦ ?_⟩
  · dsimp only at h
    have h1 : boolGen ^ m ≤ boolGen ^ n := by rw [h]; exact LAlgebra.le_refl _
    have h2 : boolGen ^ n ≤ boolGen ^ m := by rw [h]; exact LAlgebra.le_refl _
    rw [boolGen_pow_le_iff] at h1 h2
    omega
  · obtain ⟨u, rfl⟩ := ofWord_surjective w
    obtain ⟨l, rfl⟩ : ∃ l, FreeMonoid.ofList l = u := ⟨u.toList, FreeMonoid.ofList_toList u⟩
    refine ⟨l.length, ?_⟩
    dsimp only
    rw [boolGen_pow_eq_ofWord, ← list_eq_replicate_false l]

/-- Canonical monoid isomorphism `SelfSimilarClosure Bool ≃* Multiplicative ℕ`, sending
`boolGen ^ n` to `Multiplicative.ofAdd n`. -/
noncomputable def boolMulEquiv : SelfSimilarClosure Bool ≃* Multiplicative ℕ :=
  (MulEquiv.ofBijective
    ({ toFun := fun n : Multiplicative ℕ ↦ boolGen ^ Multiplicative.toAdd n
       map_one' := by simp
       map_mul' := fun x y ↦ by simp [toAdd_mul, pow_add] } :
      Multiplicative ℕ →* SelfSimilarClosure Bool)
    (boolGen_pow_bijective.comp Multiplicative.toAdd.bijective)).symm

/-- `SelfSimilarClosure Bool` is infinite (isomorphic as a monoid to `Multiplicative ℕ`). -/
instance instInfiniteBool : Infinite (SelfSimilarClosure Bool) :=
  Infinite.of_injective _ boolGen_pow_bijective.1

end LAlgebra.SelfSimilarClosure

end ConcreteWitnesses

end QuantumAlgebra
