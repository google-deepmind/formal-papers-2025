module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finite.Perm
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.LinearAlgebra.Projectivization.Action

/-!
# Group Cohomology Machinery for Anomalous Actions on Tensor Categories

Formalizes Sections 2.2, 3, and 4.2 of Noah Lanier, "Anomalous Actions of Groups on Tensor
Categories" (`arXiv:2505.01826v2`).

## Main declarations
* `NormalizedCochain₃`, `coboundary₃`, `coboundary₃_def`, `coboundary₃_eq_one_of_mem_ker`,
  `NormalizedCochain₃.restrictKerThreeCocycle`
* `conj`, `sectionFactorSet`, `psiScalar`, `chiScalar`, `omegaScalar`, `psiScalar_monoidal`,
  `chiScalar_pseudonatural`, `omegaScalar_modification`, `omegaScalar_pentagonator`
* `IsAddCocycle₂`, `isAddCocycle₂_iff`, `IsAddCocycle₄`, `isAddCocycle₄_iff`, `addCoboundary₃`,
  `addCoboundary₃_def`, `cup₂₂`, `cup₂₂_def`, `addCocycle₂ToFactorSet`,
  `addCoboundary₃_cupExtension`, `pushforwardCochain₃`, `zmodToAddUnits`, `kummerShortComplex`,
  `injective_map_of_coprime_H3`
* `p1ZMod3EquivFin4`, `gl2ZMod3ToPermFin4`, `gl2ZMod3KerEquivZMod2`,
  `gl2ZMod3ToPermFin4_surjective`, `s4Section`, `s4Sigma2`, `permSignZMod2`, `s4PiFour`,
  `slantProduct`, `slant_coboundary₃_eq_one`, `s4PiFour_not_coboundary`, `s4DoubleCover`,
  `s4Proj`, `s4Omega`

## Source correspondence
* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Sections 2.2, 3 (eqs. (2.1)-(2.2)), and 4.2.
## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2505_01826

/-! ### 1. Normalized Multiplicative 3-Cochains and Pullback Trivialization -/

/-- A normalized multiplicative 3-cochain on `G` with values in `M`, equal to `1` whenever any
argument is `1`. -/
structure NormalizedCochain₃ (G : Type*) [Group G] (M : Type*) [CommGroup M] where
  /-- Underlying 3-cochain function `G → G → G → M`. -/
  toFun : G → G → G → M
  /-- Normalization in the first argument. -/
  one_fst : ∀ y z : G, toFun 1 y z = 1
  /-- Normalization in the second argument. -/
  one_snd : ∀ x z : G, toFun x 1 z = 1
  /-- Normalization in the third argument. -/
  one_thd : ∀ x y : G, toFun x y 1 = 1

namespace NormalizedCochain₃
variable {G : Type*} [Group G] {M : Type*} [CommGroup M]
/-- `FunLike` instance viewing a normalized 3-cochain as a 3-argument function. -/
instance : FunLike (NormalizedCochain₃ G M) G (G → G → M) where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr
@[simp] theorem coe_mk (f : G → G → G → M) (h₁ h₂ h₃) : ⇑(mk f h₁ h₂ h₃) = f := rfl
@[ext] theorem ext {ω₁ ω₂ : NormalizedCochain₃ G M} (h : ∀ x y z : G, ω₁ x y z = ω₂ x y z) :
    ω₁ = ω₂ := DFunLike.ext ω₁ ω₂ fun x ↦ funext₂ (h x)
@[simp] theorem apply_one_fst (ω : NormalizedCochain₃ G M) (y z : G) : ω 1 y z = 1 := ω.one_fst y z
@[simp] theorem apply_one_snd (ω : NormalizedCochain₃ G M) (x z : G) : ω x 1 z = 1 := ω.one_snd x z
@[simp] theorem apply_one_thd (ω : NormalizedCochain₃ G M) (x y : G) : ω x y 1 = 1 := ω.one_thd x y
end NormalizedCochain₃

/-- Multiplicative 3-coboundary differential `d ω` evaluated at `(x, y, z, w)`. -/
def coboundary₃ {G M : Type*} [Group G] [CommGroup M] (ω : G → G → G → M) (x y z w : G) : M :=
  ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z

/-- Definitional expansion of `coboundary₃`. -/
theorem coboundary₃_def {G M : Type*} [Group G] [CommGroup M] (ω : G → G → G → M) (x y z w : G) :
    coboundary₃ ω x y z w =
      ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z := by rfl

/-- If `d ω = ρ^* π` and `π` is normalized, then `(d ω)(x, y, z, w) = 1` whenever at least one
argument lies in `ρ.ker`. -/
theorem coboundary₃_eq_one_of_mem_ker {G Q M : Type*} [Group G] [Group Q] [CommGroup M]
    (ω : G → G → G → M) (ρ : G →* Q) (π : Q → Q → Q → Q → M)
    (hπ₁ : ∀ b c d : Q, π 1 b c d = 1) (hπ₂ : ∀ a c d : Q, π a 1 c d = 1)
    (hπ₃ : ∀ a b d : Q, π a b 1 d = 1) (hπ₄ : ∀ a b c : Q, π a b c 1 = 1)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w))
    {x y z w : G} (hker : x ∈ ρ.ker ∨ y ∈ ρ.ker ∨ z ∈ ρ.ker ∨ w ∈ ρ.ker) :
    coboundary₃ ω x y z w = 1 := by
  rw [hω]; rcases hker with hx | hy | hz | hw
  · rw [MonoidHom.mem_ker.mp hx, hπ₁]
  · rw [MonoidHom.mem_ker.mp hy, hπ₂]
  · rw [MonoidHom.mem_ker.mp hz, hπ₃]
  · rw [MonoidHom.mem_ker.mp hw, hπ₄]

/-- Restricting a normalized 3-cochain `ω` with `d ω = ρ^* π` to `ρ.ker` yields a
`CategoryTheory.MonoidalCategory.NormalizedThreeCocycle ρ.ker k`. -/
def NormalizedCochain₃.restrictKerThreeCocycle {G Q k : Type*}
    [Group G] [Group Q] [CommMonoid k]
    (ω : NormalizedCochain₃ G kˣ) (ρ : G →* Q) (π : Q → Q → Q → Q → kˣ)
    (hπ₁ : ∀ b c d : Q, π 1 b c d = 1) (hπ₂ : ∀ a c d : Q, π a 1 c d = 1)
    (hπ₃ : ∀ a b d : Q, π a b 1 d = 1) (hπ₄ : ∀ a b c : Q, π a b c 1 = 1)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w)) :
    CategoryTheory.MonoidalCategory.NormalizedThreeCocycle ρ.ker k where
  ω g₁ g₂ g₃ := ω g₁.1 g₂.1 g₃.1
  pentagon g₁ g₂ g₃ g₄ := by
    have ha := congrArg Additive.ofMul (coboundary₃_eq_one_of_mem_ker (⇑ω) ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω
      (x := g₁.1) (y := g₂.1) (z := g₃.1) (w := g₄.1) (Or.inl g₁.2))
    rw [ofMul_one] at ha; apply Additive.ofMul.injective
    simp only [coboundary₃, ofMul_mul, ofMul_inv, Subgroup.coe_mul] at ha ⊢
    rw [← sub_eq_zero, ← ha]; abel
  one_mid g h := ω.one_snd g.1 h.1

/-- Evaluation of the restricted normalized 3-cocycle on `ρ.ker`. -/
@[simp] theorem NormalizedCochain₃.restrictKerThreeCocycle_ω {G Q k : Type*}
    [Group G] [Group Q] [CommMonoid k]
    (ω : NormalizedCochain₃ G kˣ) (ρ : G →* Q) (π : Q → Q → Q → Q → kˣ)
    (hπ₁ : ∀ b c d : Q, π 1 b c d = 1) (hπ₂ : ∀ a c d : Q, π a 1 c d = 1)
    (hπ₃ : ∀ a b d : Q, π a b 1 d = 1) (hπ₄ : ∀ a b c : Q, π a b c 1 = 1)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w))
    (g₁ g₂ g₃ : ρ.ker) :
    (ω.restrictKerThreeCocycle ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω).ω g₁ g₂ g₃ = ω g₁.1 g₂.1 g₃.1 := by rfl

/-! ### 2. Section 3 Scalar Coherence Identities -/

section Section3Scalars
/-- Left conjugation `g * k * g⁻¹` in a group `G`. -/
def conj {G : Type*} [Group G] (g k : G) : G := g * k * g⁻¹
/-- Factor set `sec q * sec r * (sec (q * r))⁻¹` of a section `sec : Q → G`. -/
def sectionFactorSet {G Q : Type*} [Group G] [Mul Q] (sec : Q → G) (q r : Q) : G :=
  sec q * sec r * (sec (q * r))⁻¹
/-- Scalar factor `ψ^q_{k, l}` governing the monoidal constraint of the induced `Q`-action. -/
def psiScalar {G Q M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q : Q) (k l : G) : M :=
  (ω (conj (sec q) k) (conj (sec q) l) (sec q))⁻¹ *
    ω (conj (sec q) k) (sec q) l * (ω (sec q) k l)⁻¹
/-- Scalar factor `χ_{q, r}(k)` governing the pseudonatural composition isomorphism. -/
def chiScalar {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) (k : G) : M :=
  (ω (conj (sec q * sec r) k) (sectionFactorSet sec q r) (sec (q * r)))⁻¹ *
    ω (conj (sec q * sec r) k) (sec q) (sec r) *
    (ω (sec q) (conj (sec r) k) (sec r))⁻¹ * ω (sec q) (sec r) k *
    (ω (sectionFactorSet sec q r) (sec (q * r)) k)⁻¹ *
    ω (sectionFactorSet sec q r) (conj (sec (q * r)) k) (sec (q * r))
/-- Scalar factor `Ω_{q, r, s}` governing the invertible modification (associator coherence). -/
def omegaScalar {G Q M : Type*} [Group G] [Semigroup Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r s : Q) : M :=
  (ω (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
      (sec (q * r * s)))⁻¹ *
    ω (conj (sec q) (sectionFactorSet sec r s)) (sec q) (sec (r * s)) *
    (ω (sec q) (sectionFactorSet sec r s) (sec (r * s)))⁻¹ * ω (sec q) (sec r) (sec s) *
    (ω (sectionFactorSet sec q r) (sec (q * r)) (sec s))⁻¹ *
    ω (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s) (sec (q * r * s))

/-- Definitional expansion of `conj`. -/
theorem conj_def {G : Type*} [Group G] (g k : G) : conj g k = g * k * g⁻¹ := by rfl

/-- Definitional expansion of `sectionFactorSet`. -/
theorem sectionFactorSet_def {G Q : Type*} [Group G] [Mul Q] (sec : Q → G) (q r : Q) :
    sectionFactorSet sec q r = sec q * sec r * (sec (q * r))⁻¹ := by rfl

/-- Definitional expansion of `psiScalar`. -/
theorem psiScalar_def {G Q M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q : Q) (k l : G) :
    psiScalar ω sec q k l =
      (ω (conj (sec q) k) (conj (sec q) l) (sec q))⁻¹ *
        ω (conj (sec q) k) (sec q) l * (ω (sec q) k l)⁻¹ := by rfl

/-- Definitional expansion of `chiScalar`. -/
theorem chiScalar_def {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) (k : G) :
    chiScalar ω sec q r k =
      (ω (conj (sec q * sec r) k) (sectionFactorSet sec q r) (sec (q * r)))⁻¹ *
        ω (conj (sec q * sec r) k) (sec q) (sec r) *
        (ω (sec q) (conj (sec r) k) (sec r))⁻¹ * ω (sec q) (sec r) k *
        (ω (sectionFactorSet sec q r) (sec (q * r)) k)⁻¹ *
        ω (sectionFactorSet sec q r) (conj (sec (q * r)) k) (sec (q * r)) := by rfl

/-- Definitional expansion of `omegaScalar`. -/
theorem omegaScalar_def {G Q M : Type*} [Group G] [Semigroup Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r s : Q) :
    omegaScalar ω sec q r s =
      (ω (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
          (sec (q * r * s)))⁻¹ *
        ω (conj (sec q) (sectionFactorSet sec r s)) (sec q) (sec (r * s)) *
        (ω (sec q) (sectionFactorSet sec r s) (sec (r * s)))⁻¹ * ω (sec q) (sec r) (sec s) *
        (ω (sectionFactorSet sec q r) (sec (q * r)) (sec s))⁻¹ *
        ω (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s) (sec (q * r * s)) := by rfl

section Normalization
variable {G Q M : Type*} [Group G] [CommGroup M] (ω : NormalizedCochain₃ G M) (sec : Q → G)
@[simp] theorem psiScalar_one_left (q : Q) (l : G) :
    psiScalar ω sec q 1 l = 1 := by simp [psiScalar, conj]
@[simp] theorem psiScalar_one_right (q : Q) (k : G) :
    psiScalar ω sec q k 1 = 1 := by simp [psiScalar, conj]
@[simp] theorem psiScalar_one_q [One Q] (hsec₁ : sec 1 = 1) (k l : G) :
    psiScalar ω sec 1 k l = 1 := by simp [psiScalar, conj, hsec₁]
@[simp] theorem chiScalar_one_k [Mul Q] (q r : Q) :
    chiScalar ω sec q r 1 = 1 := by simp [chiScalar, conj]
@[simp] theorem chiScalar_one_q [Monoid Q] (hsec₁ : sec 1 = 1) (r : Q) (k : G) :
    chiScalar ω sec 1 r k = 1 := by simp [chiScalar, sectionFactorSet, conj, hsec₁]
@[simp] theorem chiScalar_one_r [Monoid Q] (hsec₁ : sec 1 = 1) (q : Q) (k : G) :
    chiScalar ω sec q 1 k = 1 := by simp [chiScalar, sectionFactorSet, conj, hsec₁]
@[simp] theorem omegaScalar_one_q [Monoid Q] (hsec₁ : sec 1 = 1) (r s : Q) :
    omegaScalar ω sec 1 r s = 1 := by simp [omegaScalar, sectionFactorSet, conj, hsec₁]
@[simp] theorem omegaScalar_one_r [Monoid Q] (hsec₁ : sec 1 = 1) (q s : Q) :
    omegaScalar ω sec q 1 s = 1 := by simp [omegaScalar, sectionFactorSet, conj, hsec₁]
@[simp] theorem omegaScalar_one_s [Monoid Q] (hsec₁ : sec 1 = 1) (q r : Q) :
    omegaScalar ω sec q r 1 = 1 := by simp [omegaScalar, sectionFactorSet, conj, hsec₁]
end Normalization

section ScalarIdentities
/-- Conjugation absorption identity `conj g k * g = g * k`. -/
theorem conj_mul_self {G : Type*} [Group G] (g k : G) : conj g k * g = g * k := by
  simp [conj, mul_assoc]
/-- Conjugation `conj g` distributes over multiplication. -/
theorem conj_mul_ker {G : Type*} [Group G] (g k l : G) :
    conj g (k * l) = conj g k * conj g l := by simp [conj, mul_assoc]
/-- Factor-set defining identity `sectionFactorSet sec q r * sec (q * r) = sec q * sec r`. -/
theorem sectionFactorSet_mul_sec {G Q : Type*} [Group G] [Mul Q] (sec : Q → G) (q r : Q) :
    sectionFactorSet sec q r * sec (q * r) = sec q * sec r := by simp [sectionFactorSet, mul_assoc]
/-- Iterated section conjugation factorizes through `sectionFactorSet`. -/
theorem conj_sec_mul_sec {G Q : Type*} [Group G] [Mul Q] (sec : Q → G) (q r : Q) (k : G) :
    conj (sec q * sec r) k = conj (sectionFactorSet sec q r) (conj (sec (q * r)) k) := by
  simp [conj, sectionFactorSet, mul_assoc]
/-- Conjugation preserves the normal subgroup `ρ.ker`. -/
theorem conj_mem_ker {G Q : Type*} [Group G] [Group Q]
    (ρ : G →* Q) (g : G) {k : G} (hk : k ∈ ρ.ker) : conj g k ∈ ρ.ker := by
  rw [MonoidHom.mem_ker] at hk ⊢; simp [conj, map_mul, map_inv, hk]
/-- The factor set of any section of `ρ` takes values in `ρ.ker`. -/
theorem sectionFactorSet_mem_ker {G Q : Type*} [Group G] [Group Q]
    (ρ : G →* Q) (sec : Q → G) (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) :
    sectionFactorSet sec q r ∈ ρ.ker := by
  rw [MonoidHom.mem_ker]; simp [sectionFactorSet, map_mul, map_inv, hsec]
private lemma addZ {A : Type*} [AddCommGroup A] {x y : A} (hy : y = 0) (h : x + y = 0) :
    x = 0 := by rwa [hy, add_zero] at h
private lemma subZ {A : Type*} [AddCommGroup A] {x y : A} (hy : y = 0) (h : x - y = 0) :
    x = 0 := by rwa [hy, sub_zero] at h
private def passScalar {G M : Type*} [Group G] [CommGroup M] (ω : G → G → G → M) (x y m : G) :
    M := (ω (conj (x * y) m) x y)⁻¹ * ω x (conj y m) y * (ω x y m)⁻¹
private def passPairScalar {G M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (g k l : G) : M :=
  (ω (conj g k) (conj g l) g)⁻¹ * ω (conj g k) g l * (ω g k l)⁻¹
private lemma chiScalar_eq_pass {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) (k : G) :
    chiScalar ω sec q r k = passScalar ω (sectionFactorSet sec q r) (sec (q * r)) k *
      (passScalar ω (sec q) (sec r) k)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [chiScalar, passScalar, sectionFactorSet_mul_sec, ofMul_mul, ofMul_inv]; abel
private def cob₃Add {G M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (x y z w : G) : Additive M :=
  Additive.ofMul (ω y z w) - Additive.ofMul (ω (x * y) z w) +
    Additive.ofMul (ω x (y * z) w) - Additive.ofMul (ω x y (z * w)) + Additive.ofMul (ω x y z)

section CocycleCtx
variable {G Q M : Type*} [Group G] [Group Q] [CommGroup M]
  (ω : G → G → G → M) (ρ : G →* Q) (π : Q → Q → Q → Q → M)
  (hπ₁ : ∀ b c d : Q, π 1 b c d = 1) (hπ₂ : ∀ a c d : Q, π a 1 c d = 1)
  (hπ₃ : ∀ a b d : Q, π a b 1 d = 1) (hπ₄ : ∀ a b c : Q, π a b c 1 = 1)
  (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w))
include hπ₁ hπ₂ hπ₃ hπ₄ hω

private lemma cob₃Add_eq_zero (x y z w : G)
    (hker : x ∈ ρ.ker ∨ y ∈ ρ.ker ∨ z ∈ ρ.ker ∨ w ∈ ρ.ker) : cob₃Add ω x y z w = 0 := by
  have hc := congrArg Additive.ofMul (coboundary₃_eq_one_of_mem_ker ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω hker)
  rw [ofMul_one] at hc
  simpa only [cob₃Add, coboundary₃, ofMul_mul, ofMul_inv, sub_eq_add_neg] using hc

private lemma passPairScalar_monoidal (g : G) {k : G} (l m : G) (hk : k ∈ ρ.ker) :
    passPairScalar ω g l m * passPairScalar ω g k (l * m) * ω k l m =
      ω (conj g k) (conj g l) (conj g m) * passPairScalar ω g k l *
        passPairScalar ω g (k * l) m := by
  let hc := cob₃Add_eq_zero ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω; let hk' := conj_mem_ker ρ g hk
  apply Additive.ofMul.injective; rw [← sub_eq_zero]
  refine addZ (hc (conj g k) (conj g l) (conj g m) g (Or.inl hk')) <|
    subZ (hc (conj g k) (conj g l) g m (Or.inl hk')) <| addZ (hc (conj g k) g l m (Or.inl hk')) <|
    subZ (hc g k l m (Or.inr (Or.inl hk))) ?_
  simp only [cob₃Add, passPairScalar, conj_mul_self, ← conj_mul_ker, ofMul_mul, ofMul_inv]; abel

private lemma passPairScalar_mul (x y : G) {k : G} (l : G) (hk : k ∈ ρ.ker) :
    passPairScalar ω x (conj y k) (conj y l) * passPairScalar ω y k l *
      passScalar ω x y l * passScalar ω x y k =
      passPairScalar ω (x * y) k l * passScalar ω x y (k * l) := by
  let hc := cob₃Add_eq_zero ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω
  apply Additive.ofMul.injective; rw [← sub_eq_zero]
  refine addZ (hc (conj (x * y) k) (conj (x * y) l) x y (Or.inl (conj_mem_ker ρ (x * y) hk))) <|
    subZ (hc (conj (x * y) k) x (conj y l) y (Or.inl (conj_mem_ker ρ (x * y) hk))) <|
    addZ (hc (conj (x * y) k) x y l (Or.inl (conj_mem_ker ρ (x * y) hk))) <|
    addZ (hc x (conj y k) (conj y l) y (Or.inr (Or.inl (conj_mem_ker ρ y hk)))) <|
    subZ (hc x (conj y k) y l (Or.inr (Or.inl (conj_mem_ker ρ y hk)))) <|
    addZ (hc x y k l (Or.inr (Or.inr (Or.inl hk)))) ?_
  simp only [cob₃Add, passPairScalar, passScalar, conj, mul_assoc, mul_inv_rev,
    inv_mul_cancel_left, inv_mul_cancel, mul_one, ofMul_mul, ofMul_inv]; abel

private lemma pass_triple_add (a b c : G) {m : G} (hm : m ∈ ρ.ker) :
    Additive.ofMul (passScalar ω a b (conj c m)) - Additive.ofMul (passScalar ω b c m) +
      Additive.ofMul (passScalar ω (a * b) c m) -
      Additive.ofMul (passScalar ω a (b * c) m) = 0 := by
  let hc := cob₃Add_eq_zero ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω
  refine subZ (hc a b c m (Or.inr (Or.inr (Or.inr hm)))) <|
    addZ (hc a b (conj c m) c (Or.inr (Or.inr (Or.inl (conj_mem_ker ρ c hm))))) <|
    subZ (hc a (conj (b * c) m) b c (Or.inr (Or.inl (conj_mem_ker ρ (b * c) hm)))) <|
    addZ (hc (conj (a * b * c) m) a b c (Or.inl (conj_mem_ker ρ (a * b * c) hm))) ?_
  simp only [cob₃Add, passScalar, conj, mul_assoc, mul_inv_rev, inv_mul_cancel, mul_one,
    ofMul_mul, ofMul_inv]; abel

/-- Monoidal functor coherence for `psiScalar` on `ρ.ker`. -/
theorem psiScalar_monoidal (sec : Q → G) (q : Q) (k l m : ρ.ker) :
    psiScalar ω sec q l.1 m.1 * psiScalar ω sec q k.1 (l.1 * m.1) * ω k.1 l.1 m.1 =
      ω (conj (sec q) k.1) (conj (sec q) l.1) (conj (sec q) m.1) *
        psiScalar ω sec q k.1 l.1 * psiScalar ω sec q (k.1 * l.1) m.1 :=
  passPairScalar_monoidal ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω (sec q) l.1 m.1 k.2

/-- Pseudonaturality coherence for `chiScalar` and `psiScalar` on `ρ.ker`. -/
theorem chiScalar_pseudonatural (sec : Q → G) (q r : Q) (k l : ρ.ker) :
    (ω (conj (sec q * sec r) k.1) (conj (sec q * sec r) l.1) (sectionFactorSet sec q r))⁻¹ *
        chiScalar ω sec q r l.1 *
        ω (conj (sec q * sec r) k.1) (sectionFactorSet sec q r) (conj (sec (q * r)) l.1) *
        chiScalar ω sec q r k.1 *
        (ω (sectionFactorSet sec q r) (conj (sec (q * r)) k.1) (conj (sec (q * r)) l.1))⁻¹ *
        psiScalar ω sec (q * r) k.1 l.1 =
      psiScalar ω sec q (conj (sec r) k.1) (conj (sec r) l.1) * psiScalar ω sec r k.1 l.1 *
        chiScalar ω sec q r (k.1 * l.1) := by
  have h1 := sub_eq_zero.mpr <| congrArg Additive.ofMul <|
    passPairScalar_mul ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω (sec q) (sec r) l.1 k.2
  have h2 := sub_eq_zero.mpr <| congrArg Additive.ofMul <|
    passPairScalar_mul ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω (sectionFactorSet sec q r) (sec (q * r)) l.1 k.2
  rw [sectionFactorSet_mul_sec] at h2; apply Additive.ofMul.injective; rw [← sub_eq_zero]
  refine subZ h2 (addZ h1 ?_)
  simp only [psiScalar, chiScalar_eq_pass, passPairScalar, conj_sec_mul_sec, ofMul_mul, ofMul_inv]
  abel

/-- Modification coherence for `omegaScalar` via `pass_triple_add` on its six triples. -/
theorem omegaScalar_modification (sec : Q → G) (q r s : Q) (k : ρ.ker) :
    ω (conj (sec q * sec r * sec s) k.1) (conj (sec q) (sectionFactorSet sec r s))
          (sectionFactorSet sec q (r * s)) *
        psiScalar ω sec q (conj (sec r * sec s) k.1) (sectionFactorSet sec r s) *
        chiScalar ω sec r s k.1 *
        (psiScalar ω sec q (sectionFactorSet sec r s) (conj (sec (r * s)) k.1))⁻¹ *
        (ω (conj (sec q) (sectionFactorSet sec r s)) (conj (sec q * sec (r * s)) k.1)
          (sectionFactorSet sec q (r * s)))⁻¹ *
        chiScalar ω sec q (r * s) k.1 *
        ω (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
          (conj (sec (q * r * s)) k.1) =
      ω (conj (sec q * sec r * sec s) k.1) (sectionFactorSet sec q r)
          (sectionFactorSet sec (q * r) s) *
        chiScalar ω sec q r (conj (sec s) k.1) *
        (ω (sectionFactorSet sec q r) (conj (sec (q * r) * sec s) k.1)
          (sectionFactorSet sec (q * r) s))⁻¹ *
        chiScalar ω sec (q * r) s k.1 *
        ω (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s)
          (conj (sec (q * r * s)) k.1) := by
  have hp := fun a b c ↦ pass_triple_add ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω a b c k.2
  let t₁ := conj (sec q) (sectionFactorSet sec r s); let t₂ := sectionFactorSet sec q (r * s)
  let t₃ := sectionFactorSet sec r s; let t₄ := sectionFactorSet sec q r
  let t₅ := sectionFactorSet sec (q * r) s; apply Additive.ofMul.injective; rw [← sub_eq_zero]
  refine addZ (hp t₁ t₂ (sec (q * r * s))) <| subZ (hp t₁ (sec q) (sec (r * s))) <|
    addZ (hp (sec q) t₃ (sec (r * s))) <| subZ (hp (sec q) (sec r) (sec s)) <|
    addZ (hp t₄ (sec (q * r)) (sec s)) <| subZ (hp t₄ t₅ (sec (q * r * s))) ?_
  simp only [t₁, t₂, t₃, t₄, t₅, psiScalar, chiScalar_eq_pass, passScalar, conj,
    sectionFactorSet, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left, inv_mul_cancel,
    mul_one, ofMul_mul, ofMul_inv]; abel

/-- Pentagonator coherence for `omegaScalar`, using 1 evaluation of `hω` at
`(sec q, sec r, sec s, sec t)` and 23 evaluations of `hω` on `ρ.ker`-containing 4-tuples. -/
theorem omegaScalar_pentagonator (sec : Q → G) (hsec : ∀ q : Q, ρ (sec q) = q) (q r s t : Q) :
    psiScalar ω sec q (conj (sec r) (sectionFactorSet sec s t)) (sectionFactorSet sec r (s * t)) *
        omegaScalar ω sec r s t *
        (psiScalar ω sec q (sectionFactorSet sec r s) (sectionFactorSet sec (r * s) t))⁻¹ *
        (ω (conj (sec q) (sectionFactorSet sec r s))
          (conj (sec q) (sectionFactorSet sec (r * s) t))
          (sectionFactorSet sec q (r * s * t)))⁻¹ *
        omegaScalar ω sec q (r * s) t *
        ω (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
          (sectionFactorSet sec (q * r * s) t) *
        omegaScalar ω sec q r s =
      π q r s t *
        ((ω (conj (sec q * sec r) (sectionFactorSet sec s t))
            (conj (sec q) (sectionFactorSet sec r (s * t)))
            (sectionFactorSet sec q (r * s * t)))⁻¹ *
          omegaScalar ω sec q r (s * t) *
          ω (conj (sec q * sec r) (sectionFactorSet sec s t)) (sectionFactorSet sec q r)
            (sectionFactorSet sec (q * r) (s * t)) *
          chiScalar ω sec q r (sectionFactorSet sec s t) *
          (ω (sectionFactorSet sec q r) (conj (sec (q * r)) (sectionFactorSet sec s t))
            (sectionFactorSet sec (q * r) (s * t)))⁻¹ *
          omegaScalar ω sec (q * r) s t *
          ω (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s)
            (sectionFactorSet sec (q * r * s) t)) := by
  have hk := fun a b ↦ sectionFactorSet_mem_ker ρ sec hsec a b
  let hc := cob₃Add_eq_zero ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω
  have hmain : Additive.ofMul (π q r s t) - cob₃Add ω (sec q) (sec r) (sec s) (sec t) = 0 := by
    rw [sub_eq_zero]; symm; simpa only [hsec, cob₃Add, coboundary₃, ofMul_mul, ofMul_inv,
      sub_eq_add_neg] using congrArg Additive.ofMul (hω (sec q) (sec r) (sec s) (sec t))
  let sq := sec q; let sr := sec r; let ss := sec s; let st := sec t; let sqr := sec (q * r)
  let srs := sec (r * s); let sst := sec (s * t); let sqrs := sec (q * r * s)
  let srst := sec (r * s * t); let sqrst := sec (q * r * s * t); let f := sectionFactorSet sec
  let gqr := f q r; let grs := f r s; let gst := f s t; let gqrs := f q (r * s)
  let gqrs' := f (q * r) s; let grst := f r (s * t); let grst' := f (r * s) t
  let gqrst₁ := f q (r * s * t); let gqrst₂ := f (q * r) (s * t); let gqrst₃ := f (q * r * s) t
  let k₁ := hk q r; let k₂ := hk r s; let k₃ := hk s t
  let c₃ {P : Prop} (g : G) : conj g gst ∈ ρ.ker ∨ P := Or.inl (conj_mem_ker ρ g k₃)
  let hc₁ (b c d : G) := hc gqr b c d (Or.inl k₁)
  let hc₂ (g a b c : G) := hc (conj g grs) a b c (Or.inl (conj_mem_ker ρ g k₂))
  let hc₃ (g a b c : G) := hc (conj g gst) a b c (c₃ g)
  apply Additive.ofMul.injective; rw [← sub_eq_zero]
  refine addZ hmain <| addZ (hc₁ gqrs' gqrst₃ sqrst) <| subZ (hc₂ sq gqrs gqrst₃ sqrst) <|
    subZ (hc₁ (conj sqr gst) gqrst₂ sqrst) <| addZ (hc₃ (sq * sr) gqr gqrst₂ sqrst) <|
    addZ (hc₂ sq (conj sq grst') gqrst₁ sqrst) <|
    subZ (hc₃ (sq * sr) (conj sq grst) gqrst₁ sqrst) <|
    subZ (hc₁ gqrs' sqrs st) <| addZ (hc₂ sq gqrs sqrs st) <| subZ (hc₃ (sq * sr) gqr sqr sst) <|
    addZ (hc₁ (conj sqr gst) sqr sst) <| subZ (hc sq grs grst' srst (Or.inr (Or.inl k₂))) <|
    addZ (hc sq (conj sr gst) grst srst (Or.inr (c₃ sr))) <|
    subZ (hc₂ sq (conj sq grst') sq srst) <| addZ (hc₃ (sq * sr) (conj sq grst) sq srst) <|
    addZ (hc₁ sqr ss st) <| addZ (hc sq grs srs st (Or.inr (Or.inl k₂))) <|
    addZ (hc sq sr gst sst (Or.inr (Or.inr (Or.inl k₃)))) <| subZ (hc₁ sqr gst sst) <|
    subZ (hc₂ sq sq srs st) <| addZ (hc₃ (sq * sr) sq sr sst) <|
    subZ (hc sq (conj sr gst) sr sst (Or.inr (c₃ sr))) <|
    subZ (hc₃ (sq * sr) sq grst srst) <| addZ (hc₂ sq sq grst' srst) ?_
  simp only [cob₃Add, sq, sr, ss, st, sqr, srs, sst, sqrs, srst, sqrst, f, gqr, grs, gst, gqrs,
    gqrs', grst, grst', gqrst₁, gqrst₂, gqrst₃, psiScalar, chiScalar, omegaScalar, conj,
    sectionFactorSet, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left, inv_mul_cancel,
    mul_one, ofMul_mul, ofMul_inv]; abel

end CocycleCtx
end ScalarIdentities
end Section3Scalars

/-! ### 3. Section 4.2 Finite-Group Cohomology Constructions -/

section CupAndCentralExtension
/-- Additive 2-cocycle condition for a trivial `Q`-action on `A`. -/
def IsAddCocycle₂ {Q A : Type*} [Mul Q] [AddCommGroup A] (c : Q × Q → A) : Prop :=
  ∀ x y z : Q, c (y, z) - c (x * y, z) + c (x, y * z) - c (x, y) = 0
/-- Definitional expansion of `IsAddCocycle₂`. -/
theorem isAddCocycle₂_iff {Q A : Type*} [Mul Q] [AddCommGroup A] (c : Q × Q → A) :
    IsAddCocycle₂ c ↔ ∀ x y z : Q, c (y, z) - c (x * y, z) + c (x, y * z) - c (x, y) = 0 :=
  Iff.rfl
/-- Additive 4-cocycle condition for a trivial `Q`-action on `A`. -/
def IsAddCocycle₄ {Q A : Type*} [Mul Q] [AddCommGroup A] (π : Q → Q → Q → Q → A) : Prop :=
  ∀ q₁ q₂ q₃ q₄ q₅ : Q, π q₂ q₃ q₄ q₅ - π (q₁ * q₂) q₃ q₄ q₅ + π q₁ (q₂ * q₃) q₄ q₅ -
    π q₁ q₂ (q₃ * q₄) q₅ + π q₁ q₂ q₃ (q₄ * q₅) - π q₁ q₂ q₃ q₄ = 0
/-- Definitional expansion of `IsAddCocycle₄`. -/
theorem isAddCocycle₄_iff {Q A : Type*} [Mul Q] [AddCommGroup A] (π : Q → Q → Q → Q → A) :
    IsAddCocycle₄ π ↔
      ∀ q₁ q₂ q₃ q₄ q₅ : Q, π q₂ q₃ q₄ q₅ - π (q₁ * q₂) q₃ q₄ q₅ + π q₁ (q₂ * q₃) q₄ q₅ -
        π q₁ q₂ (q₃ * q₄) q₅ + π q₁ q₂ q₃ (q₄ * q₅) - π q₁ q₂ q₃ q₄ = 0 := Iff.rfl
/-- Additive 3-coboundary differential `d ω` for a trivial `G`-action on `A`. -/
def addCoboundary₃ {G A : Type*} [Mul G] [AddCommGroup A]
    (ω : G → G → G → A) (g₁ g₂ g₃ g₄ : G) : A :=
  ω g₂ g₃ g₄ - ω (g₁ * g₂) g₃ g₄ + ω g₁ (g₂ * g₃) g₄ - ω g₁ g₂ (g₃ * g₄) + ω g₁ g₂ g₃
/-- Definitional expansion of `addCoboundary₃`. -/
theorem addCoboundary₃_def {G A : Type*} [Mul G] [AddCommGroup A]
    (ω : G → G → G → A) (g₁ g₂ g₃ g₄ : G) :
    addCoboundary₃ ω g₁ g₂ g₃ g₄ =
      ω g₂ g₃ g₄ - ω (g₁ * g₂) g₃ g₄ + ω g₁ (g₂ * g₃) g₄ - ω g₁ g₂ (g₃ * g₄) + ω g₁ g₂ g₃ := by rfl
/-- Cup product of two 2-cochains `c₂, σ : Q × Q → R` into a 4-cochain on `Q`. -/
def cup₂₂ {Q R : Type*} [Mul R] (c₂ σ : Q × Q → R) (q₁ q₂ q₃ q₄ : Q) : R :=
  c₂ (q₁, q₂) * σ (q₃, q₄)
/-- Definitional expansion of `cup₂₂`. -/
theorem cup₂₂_def {Q R : Type*} [Mul R] (c₂ σ : Q × Q → R) (q₁ q₂ q₃ q₄ : Q) :
    cup₂₂ c₂ σ q₁ q₂ q₃ q₄ = c₂ (q₁, q₂) * σ (q₃, q₄) := by rfl

/-- Normalization of `cup₂₂ c₂ σ` when both `c₂` and `σ` are normalized. -/
theorem cup₂₂_normalized {Q R : Type*} [Monoid Q] [CommRing R] {c₂ σ : Q × Q → R}
    (hc₁ : ∀ q : Q, c₂ (1, q) = 0) (hc₂ : ∀ q : Q, c₂ (q, 1) = 0)
    (hσ₁ : ∀ q : Q, σ (1, q) = 0) (hσ₂ : ∀ q : Q, σ (q, 1) = 0) :
    (∀ b c d : Q, cup₂₂ c₂ σ 1 b c d = 0) ∧ (∀ a c d : Q, cup₂₂ c₂ σ a 1 c d = 0) ∧
    (∀ a b d : Q, cup₂₂ c₂ σ a b 1 d = 0) ∧ (∀ a b c : Q, cup₂₂ c₂ σ a b c 1 = 0) :=
  ⟨fun _ _ _ ↦ by simp [cup₂₂, hc₁], fun _ _ _ ↦ by simp [cup₂₂, hc₂],
   fun _ _ _ ↦ by simp [cup₂₂, hσ₁], fun _ _ _ ↦ by simp [cup₂₂, hσ₂]⟩

/-- The cup product `cup₂₂ c₂ σ` of two additive 2-cocycles is an additive 4-cocycle. -/
theorem isAddCocycle₄_cup₂₂ {Q R : Type*} [Group Q] [CommRing R]
    {c₂ σ : Q × Q → R} (hc : IsAddCocycle₂ c₂) (hσ : IsAddCocycle₂ σ) :
    IsAddCocycle₄ (cup₂₂ c₂ σ) := fun q₁ q₂ q₃ q₄ q₅ ↦ by
  have h1 := hc q₁ q₂ q₃; have h2 := hσ q₃ q₄ q₅; simp only [cup₂₂]
  linear_combination σ (q₄, q₅) * h1 + c₂ (q₁, q₂) * h2

section ExtensionTrivialization
attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- Package a normalized additive 2-cocycle `σ : Q × Q → R` as a central `TauCeti.FactorSet`
valued in `Multiplicative R`. -/
def addCocycle₂ToFactorSet {Q R : Type*} [Group Q] [CommRing R]
    (σ : Q × Q → R) (hσ : IsAddCocycle₂ σ) (hσ₁ : σ (1, 1) = 0) :
    TauCeti.FactorSet Q (Multiplicative R) where
  toFun p := Multiplicative.ofAdd (σ p)
  isMulCocycle₂' g h j := by
    apply Additive.ofMul.injective; have hc := hσ g h j
    simp only [TauCeti.trivialMulDistribMulAction_smul, ← ofAdd_add]
    change Additive.ofMul (Multiplicative.ofAdd (σ (g * h, j) + σ (g, h))) =
      Additive.ofMul (Multiplicative.ofAdd (σ (h, j) + σ (g, h * j)))
    congr 2; linear_combination -hc
  map_one_one' := by simp [hσ₁]

/-- Evaluation of `addCocycle₂ToFactorSet` on a pair `p : Q × Q`. -/
@[simp] theorem addCocycle₂ToFactorSet_apply {Q R : Type*} [Group Q] [CommRing R]
    (σ : Q × Q → R) (hσ : IsAddCocycle₂ σ) (hσ₁ : σ (1, 1) = 0) (p : Q × Q) :
    addCocycle₂ToFactorSet σ hσ hσ₁ p = Multiplicative.ofAdd (σ p) := by rfl

/-- Trivialization of `ρ^* (cup₂₂ c₂ σ)` on the central extension
`E := (addCocycle₂ToFactorSet σ ...).Extension`. -/
theorem addCoboundary₃_cupExtension {Q R : Type*} [Group Q] [CommRing R]
    (σ c₂ : Q × Q → R) (hσ : IsAddCocycle₂ σ) (hσ₁ : σ (1, 1) = 0) (hc : IsAddCocycle₂ c₂) :
    let α := addCocycle₂ToFactorSet σ hσ hσ₁; let ρ := TauCeti.FactorSet.rightHom α
    let ω : α.Extension → α.Extension → α.Extension → R :=
      fun g₁ g₂ g₃ ↦ -(c₂ (ρ g₁, ρ g₂) * Multiplicative.toAdd g₃.left)
    ∀ g₁ g₂ g₃ g₄ : α.Extension,
      addCoboundary₃ ω g₁ g₂ g₃ g₄ = cup₂₂ c₂ σ (ρ g₁) (ρ g₂) (ρ g₃) (ρ g₄) := by
  intro α ρ ω g₁ g₂ g₃ g₄; have hcoc := hc (ρ g₁) (ρ g₂) (ρ g₃)
  have hleft : Multiplicative.toAdd (g₃ * g₄).left =
      Multiplicative.toAdd g₃.left + Multiplicative.toAdd g₄.left + σ (ρ g₃, ρ g₄) := by
    simp only [TauCeti.FactorSet.Extension.mul_left, TauCeti.trivialMulDistribMulAction_smul,
      toAdd_mul, add_assoc]
    dsimp only [ρ]; rw [TauCeti.FactorSet.rightHom_apply, TauCeti.FactorSet.rightHom_apply]
    dsimp only [α]; rw [addCocycle₂ToFactorSet_apply, toAdd_ofAdd]
  simp only [ω, addCoboundary₃, cup₂₂, map_mul, hleft]
  linear_combination -(Multiplicative.toAdd g₄.left * hcoc)

/-- Pushforward of an additive normalized 3-cochain along `χ : Multiplicative R →* M`. -/
def pushforwardCochain₃ {G R M : Type*} [Group G] [CommRing R] [CommGroup M]
    (χ : Multiplicative R →* M) (ω : G → G → G → R) (h₁ : ∀ y z : G, ω 1 y z = 0)
    (h₂ : ∀ x z : G, ω x 1 z = 0) (h₃ : ∀ x y : G, ω x y 1 = 0) : NormalizedCochain₃ G M where
  toFun x y z := χ (Multiplicative.ofAdd (ω x y z))
  one_fst y z := by simp [h₁]
  one_snd x z := by simp [h₂]
  one_thd x y := by simp [h₃]

/-- Evaluation of `pushforwardCochain₃` at `(x, y, z)`. -/
@[simp] theorem pushforwardCochain₃_apply {G R M : Type*} [Group G] [CommRing R] [CommGroup M]
    (χ : Multiplicative R →* M) (ω : G → G → G → R) (h₁ : ∀ y z : G, ω 1 y z = 0)
    (h₂ : ∀ x z : G, ω x 1 z = 0) (h₃ : ∀ x y : G, ω x y 1 = 0) (x y z : G) :
    pushforwardCochain₃ χ ω h₁ h₂ h₃ x y z = χ (Multiplicative.ofAdd (ω x y z)) := by rfl

/-- Coboundary of `pushforwardCochain₃` when `addCoboundary₃ ω = ρ^* π`. -/
theorem coboundary₃_pushforwardCochain₃ {G Q R M : Type*} [Group G] [Group Q] [CommRing R]
    [CommGroup M] (χ : Multiplicative R →* M) (ω : G → G → G → R)
    (h₁ : ∀ y z : G, ω 1 y z = 0) (h₂ : ∀ x z : G, ω x 1 z = 0)
    (h₃ : ∀ x y : G, ω x y 1 = 0) (ρ : G →* Q) (π : Q → Q → Q → Q → R)
    (hω : ∀ x y z w : G, addCoboundary₃ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w)) :
    ∀ x y z w : G, coboundary₃ (pushforwardCochain₃ χ ω h₁ h₂ h₃) x y z w =
      χ (Multiplicative.ofAdd (π (ρ x) (ρ y) (ρ z) (ρ w))) := fun x y z w ↦ by
  simpa only [coboundary₃, pushforwardCochain₃, NormalizedCochain₃.coe_mk, addCoboundary₃,
    sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv] using
    congrArg (fun r : R ↦ χ (Multiplicative.ofAdd r)) (hω x y z w)

end ExtensionTrivialization
end CupAndCentralExtension

section LESInjectivity
open groupCohomology
/-- Canonical injective homomorphism `ZMod p →+ Additive ℂˣ` sending `a ↦ exp(2π i a / p)`. -/
noncomputable def zmodToAddUnits (p : ℕ) (hp : 0 < p) : ZMod p →+ Additive ℂˣ where
  toFun a := Additive.ofMul
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / p)) (Complex.exp_ne_zero _))
  map_zero' := by
    let _ : NeZero p := ⟨hp.ne'⟩
    apply Additive.toMul.injective; apply Units.ext; simp [ZMod.val_zero]
  map_add' a b := by
    let _ : NeZero p := ⟨hp.ne'⟩; apply Additive.toMul.injective; apply Units.ext
    rw [toMul_add, Units.val_mul]
    change Complex.exp (2 * Real.pi * Complex.I * ((a + b).val : ℂ) / p) =
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / p) *
      Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / p)
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
    refine ⟨-((a.val + b.val) / p : ℕ), ?_⟩
    have hdiv := Nat.div_add_mod (a.val + b.val) p; have hval := ZMod.val_add a b
    have hz : ((a + b).val : ℂ) + (((a.val + b.val) / p : ℕ) : ℂ) * p = a.val + b.val := by
      exact_mod_cast (by linarith : (a + b).val + ((a.val + b.val) / p) * p = a.val + b.val)
    have hcast : ((a + b).val : ℂ) = (a.val : ℂ) + b.val - ((a.val + b.val) / p : ℕ) * p := by
      linear_combination hz
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [hcast, Int.cast_neg, Int.cast_natCast]; field_simp [hp0]; ring

private lemma zmodToAddUnits_injective (p : ℕ) (hp : 0 < p) :
    Function.Injective (zmodToAddUnits p hp) := by
  let _ : NeZero p := ⟨hp.ne'⟩; rw [injective_iff_map_eq_zero]; intro a ha
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show
    Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / p) = 1 by
    simpa [zmodToAddUnits] using congrArg (fun x : Additive ℂˣ ↦ ((Additive.toMul x : ℂˣ) : ℂ)) ha)
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hrat : (a.val : ℂ) / p = n := mul_left_cancel₀ hpi (by linear_combination hn)
  have hint : (a.val : ℤ) = n * p := Int.cast_injective <| by
    calc ((a.val : ℤ) : ℂ) = (a.val : ℂ) / p * p := by rw [Int.cast_natCast]; field_simp [hp0]
      _ = ((n * (p : ℤ) : ℤ) : ℂ) := by rw [hrat]; norm_cast
  have ha_lt : (a.val : ℤ) < p := by exact_mod_cast a.val_lt
  have hn0 : n = 0 := by nlinarith [Int.natCast_nonneg a.val]
  rw [hn0, zero_mul] at hint; exact (ZMod.val_eq_zero a).mp (Int.natCast_eq_zero.mp hint)
private lemma zmodToAddUnits_pow (p : ℕ) (hp : 0 < p) (a : ZMod p) :
    (p : ℤ) • zmodToAddUnits p hp a = 0 := by
  apply Additive.toMul.injective; apply Units.ext
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  change (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / p)) ^ (p : ℤ) = 1
  rw [zpow_natCast, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  exact ⟨a.val, by field_simp [hp0]; norm_cast⟩

/-- Short complex `0 → ZMod p → ℂˣ --(·^p)--> ℂˣ → 0` in `Rep ℤ Q` with trivial `Q`-action. -/
noncomputable def kummerShortComplex (Q : Type) [Group Q] {p : ℕ} (hp : 0 < p) :
    CategoryTheory.ShortComplex (Rep ℤ Q) where
  X₁ := Rep.trivial ℤ Q (ZMod p); X₂ := Rep.trivial ℤ Q (Additive ℂˣ)
  X₃ := Rep.trivial ℤ Q (Additive ℂˣ)
  f := Rep.ofHom ⟨(zmodToAddUnits p hp).toIntLinearMap, fun _ ↦ rfl⟩
  g := Rep.ofHom ⟨((p : ℤ) • LinearMap.id), fun _ ↦ rfl⟩
  zero := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun a ↦ by
    simpa using zmodToAddUnits_pow p hp a

private lemma kummerShortComplex_shortExact (Q : Type) [Group Q] {p : ℕ} (hp : 0 < p) :
    (kummerShortComplex Q hp).ShortExact where
  exact := (CategoryTheory.forget₂ (Rep ℤ Q) (ModuleCat ℤ)).reflects_exact_of_faithful _ <|
    (CategoryTheory.ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ by
      let _ : NeZero p := ⟨hp.ne'⟩; let x' : Additive ℂˣ := x; have hx' : (p : ℤ) • x' = 0 := hx
      have hxpow : x'.toMul ^ p = 1 := Units.ext <| by
        simpa [toMul_zsmul] using congrArg (fun y : Additive ℂˣ ↦ (y.toMul : ℂ)) hx'
      obtain ⟨i, hi, hxi⟩ := (Complex.mem_rootsOfUnity p x'.toMul).mp
        ((mem_rootsOfUnity p _).mpr hxpow)
      refine ⟨(i : ZMod p), Additive.toMul.injective (Units.ext ?_)⟩
      change Complex.exp (2 * Real.pi * Complex.I * ((i : ZMod p).val : ℂ) / p) = (x'.toMul : ℂ)
      rw [ZMod.val_natCast_of_lt hi, ← hxi]; congr 1; ring
  mono_f := (Rep.mono_iff_injective _).2 (zmodToAddUnits_injective p hp)
  epi_g := (Rep.epi_iff_surjective _).2 fun y ↦ by
    let y' : Additive ℂˣ := y; obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y'.toMul : ℂ) hp
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hp.ne'] at hz; exact y'.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), Additive.toMul.injective (Units.ext ?_)⟩
    change ((Additive.toMul ((p : ℤ) • Additive.ofMul (Units.mk0 z hz0)) : ℂˣ) : ℂ) =
      (y'.toMul : ℂ); simpa [toMul_zsmul] using hz

/-- If `p > 0` is coprime to `|H³(Q, ℂˣ)|`, then `H⁴(Q, ZMod p) ⟶ H⁴(Q, ℂˣ)` induced by
`a ↦ exp(2π i a / p)` is injective. -/
theorem injective_map_of_coprime_H3 (Q : Type) [Group Q] {p : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime p (Nat.card (groupCohomology (Rep.trivial ℤ Q (Additive ℂˣ)) 3))) :
    Function.Injective (groupCohomology.map (MonoidHom.id Q) (kummerShortComplex Q hp).f 4) := by
  have hS := mapShortComplex₁_exact (kummerShortComplex_shortExact Q hp) (show 3 + 1 = 4 by rfl)
  rw [CategoryTheory.ShortComplex.moduleCat_exact_iff] at hS; rw [injective_iff_map_eq_zero]
  intro y hy
  change (mapShortComplex₁ (kummerShortComplex_shortExact Q hp) rfl).g y = 0 at hy
  obtain ⟨x, rfl⟩ := hS y hy
  set N := Nat.card (groupCohomology (Rep.trivial ℤ Q (Additive ℂˣ)) 3)
  let x₃ : groupCohomology (kummerShortComplex Q hp).X₃ 3 := x
  let z : groupCohomology (kummerShortComplex Q hp).X₁ 4 :=
    δ (kummerShortComplex_shortExact Q hp) 3 4 rfl x₃
  have hNx : (N : ℤ) • x₃ = 0 := by rw [natCast_zsmul]; exact card_nsmul_eq_zero'
  have hNy : (N : ℤ) • z = 0 := by
    change (N : ℤ) • (δ (kummerShortComplex_shortExact Q hp) 3 4 rfl).hom x₃ = 0
    rw [← map_zsmul, hNx, map_zero]
  have hpy : (p : ℤ) • z = 0 := by
    induction z using groupCohomology_induction_on with | _ c =>
    have hc : (p : ℤ) • c = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles (kummerShortComplex Q hp).X₁ 4)).1
        inferInstance; rw [map_zsmul, map_zero]; ext g
      let val : ZMod p := iCocycles (kummerShortComplex Q hp).X₁ 4 c g
      change (p : ℤ) • val = 0; rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← map_zsmul, hc, map_zero]
  have hbez : (Nat.gcdA p N * p + Nat.gcdB p N * N : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p N; rw [hcop.gcd_eq_one] at hg; linear_combination -hg
  change z = 0
  rw [← one_zsmul z, ← hbez, add_zsmul, mul_zsmul, mul_zsmul, hpy, hNy, zsmul_zero, zsmul_zero,
    add_zero]
end LESInjectivity

section SymmetricFourExample
open scoped LinearAlgebra.Projectivization
private lemma fin_two_vec_ne_zero {R : Type*} [Ring R]
    (a b : R) (h : a ≠ 0 ∨ b ≠ 0) : (![a, b] : Fin 2 → R) ≠ 0 := by
  intro h0; rcases h with ha | hb; · exact ha (congrFun h0 0)
  · exact hb (congrFun h0 1)
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_two_ne_one : (2 : ZMod 3) ≠ 1 := by decide
private lemma zmod3_one_div_two : (1 : ZMod 3) / 2 = 2 :=
  (div_eq_iff zmod3_two_ne_zero).mpr (by decide)
private lemma zmod3_two_div_two : (2 : ZMod 3) / 2 = 1 := div_self zmod3_two_ne_zero
private noncomputable def p1ToFin4 : ℙ (ZMod 3) (Fin 2 → ZMod 3) → Fin 4 :=
  Projectivization.lift
    (fun v : { v : Fin 2 → ZMod 3 // v ≠ 0 } ↦ if v.1 0 = 0 then 1 else
      if v.1 1 / v.1 0 = 0 then 0 else if v.1 1 / v.1 0 = 1 then 2 else 3)
    (fun v w u hu ↦ by
      have hu0 : u ≠ 0 := fun h0 ↦ v.2 (by rw [hu, h0, zero_smul])
      have hv : v.1 0 = 0 ↔ w.1 0 = 0 := by simp [hu, Pi.smul_apply, smul_eq_mul, hu0]
      have hdiv : v.1 1 / v.1 0 = w.1 1 / w.1 0 := by
        by_cases h0 : w.1 0 = 0; · simp [hv.mpr h0, h0]
        · simp only [hu, Pi.smul_apply, smul_eq_mul]; field_simp [hu0, h0]
      simp [hv, hdiv])
private def fin4ToP1 : Fin 4 → ℙ (ZMod 3) (Fin 2 → ZMod 3)
  | 0 => Projectivization.mk (ZMod 3) ![1, 0] (fin_two_vec_ne_zero 1 0 (Or.inl one_ne_zero))
  | 1 => Projectivization.mk (ZMod 3) ![0, 1] (fin_two_vec_ne_zero 0 1 (Or.inr one_ne_zero))
  | 2 => Projectivization.mk (ZMod 3) ![1, 1] (fin_two_vec_ne_zero 1 1 (Or.inl one_ne_zero))
  | 3 => Projectivization.mk (ZMod 3) ![1, 2] (fin_two_vec_ne_zero 1 2 (Or.inl one_ne_zero))

/-- Explicit equivalence identifying `ℙ (ZMod 3) (Fin 2 → ZMod 3)` with `Fin 4`. -/
noncomputable def p1ZMod3EquivFin4 : ℙ (ZMod 3) (Fin 2 → ZMod 3) ≃ Fin 4 where
  toFun := p1ToFin4; invFun := fin4ToP1
  left_inv p := by
    induction p using Projectivization.ind with | _ v hv =>
    simp only [p1ToFin4, Projectivization.lift_mk]
    rcases zmod3_cases (v 0) with ha | ha | ha <;> rcases zmod3_cases (v 1) with hb | hb | hb
    · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hv
    all_goals
      simp only [ha, hb, zero_div, div_one, one_ne_zero, zmod3_two_ne_zero, zmod3_one_div_two,
        zmod3_two_div_two, zmod3_two_ne_one, ↓reduceIte, fin4ToP1]
      rw [Projectivization.mk_eq_mk_iff']
      first
      | refine ⟨1, funext fun i ↦ ?_⟩; fin_cases i <;>
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, ha, hb] <;> rfl
      | refine ⟨2, funext fun i ↦ ?_⟩; fin_cases i <;>
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, ha, hb] <;> rfl
  right_inv i := by
    fin_cases i <;> simp [fin4ToP1, p1ToFin4, Projectivization.lift_mk,
      zmod3_two_ne_zero, zmod3_two_ne_one]

/-- Homomorphism `GL₂(𝔽₃) →* S₄` induced by the projective action on `ℙ¹(𝔽₃)`. -/
noncomputable def gl2ZMod3ToPermFin4 : GL (Fin 2) (ZMod 3) →* Equiv.Perm (Fin 4) where
  toFun g := p1ZMod3EquivFin4.permCongr
    (MulAction.toPermHom (GL (Fin 2) (ZMod 3)) (ℙ (ZMod 3) (Fin 2 → ZMod 3)) g)
  map_one' := by ext i; simp [Equiv.permCongr_apply]
  map_mul' g h := by ext i; simp [Equiv.permCongr_apply, mul_smul]

private lemma gl2ZMod3ToPermFin4_apply (g : GL (Fin 2) (ZMod 3)) (i : Fin 4) :
    gl2ZMod3ToPermFin4 g i = p1ZMod3EquivFin4 (g • p1ZMod3EquivFin4.symm i) := rfl
private lemma gl2ZMod3_mulVec_smul (g : GL (Fin 2) (ZMod 3)) (v : Fin 2 → ZMod 3) :
    g • v = Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) v := rfl
private lemma scalar_gl2_injective :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : (ZMod 3)ˣ → _) := fun _ _ h ↦ by
  simpa [Units.ext_iff] using congrArg (fun M : GL (Fin 2) (ZMod 3) ↦ M 0 0) h
private lemma gl2ZMod3ToPermFin4_ker_eq_range_scalar :
    gl2ZMod3ToPermFin4.ker = (Matrix.GeneralLinearGroup.scalar (Fin 2)).range := by
  ext g; simp only [gl2ZMod3ToPermFin4, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk,
    MonoidHom.mem_range]
  have hperm : p1ZMod3EquivFin4.permCongr (MulAction.toPermHom (GL (Fin 2) (ZMod 3))
      (ℙ (ZMod 3) (Fin 2 → ZMod 3)) g) = 1 ↔ ∀ p, g • p = p :=
    ⟨fun h p ↦ by simpa [Equiv.permCongr_apply] using Equiv.ext_iff.mp h (p1ZMod3EquivFin4 p),
     fun h ↦ Equiv.ext fun i ↦ by simp [Equiv.permCongr_apply, h]⟩
  rw [hperm, TauCeti.Projectivization.forall_smul_eq_iff_exists_smul]; constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ by
      have hinv := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦
        Matrix.mulVec M (Pi.single 0 1)) (Units.inv_mul g)
      have hcol : Matrix.mulVec g.1 (Pi.single 0 (1 : ZMod 3)) = 0 := by
        ext i; simpa [gl2ZMod3_mulVec_smul, h0] using congrFun (hc (Pi.single 0 1)) i
      rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero, Matrix.one_mulVec] at hinv
      exact one_ne_zero (by simpa using (congrFun hinv 0).symm : (1 : ZMod 3) = 0)
    refine ⟨Units.mk0 c hc0, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
    simpa [gl2ZMod3_mulVec_smul, Matrix.mulVec_single, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply, Pi.single_apply, mul_boole, eq_comm] using
      congrFun (hc (Pi.single j 1)) i
  · rintro ⟨u, rfl⟩; exact ⟨u.1, fun v ↦ by ext i; simp [Matrix.mulVec_diagonal, Units.smul_def]⟩
private def zmodTwoEquivUnitsZMod3 : Multiplicative (ZMod 2) ≃* (ZMod 3)ˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  invFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  left_inv x := Multiplicative.toAdd.injective <| by
    rcases zmod2_cases (Multiplicative.toAdd x) with h | h
    · simp [h]
    · simp [h, (by decide : (-1 : (ZMod 3)ˣ) ≠ 1)]
  right_inv u := by fin_cases u <;> decide
  map_mul' x y := by
    rcases zmod2_cases (Multiplicative.toAdd x) with hx | hx <;>
      rcases zmod2_cases (Multiplicative.toAdd y) with hy | hy <;>
      simp only [toAdd_mul, hx, hy] <;> decide

/-- Multiplicative equivalence `gl2ZMod3ToPermFin4.ker ≃* Multiplicative (ZMod 2)`. -/
noncomputable def gl2ZMod3KerEquivZMod2 : gl2ZMod3ToPermFin4.ker ≃* Multiplicative (ZMod 2) :=
  let e1 : (ZMod 3)ˣ ≃* (Matrix.GeneralLinearGroup.scalar (Fin 2) : (ZMod 3)ˣ →* _).range :=
    MulEquiv.ofBijective (Matrix.GeneralLinearGroup.scalar (Fin 2)).rangeRestrict
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr scalar_gl2_injective,
       MonoidHom.rangeRestrict_surjective _⟩
  ((MulEquiv.subgroupCongr gl2ZMod3ToPermFin4_ker_eq_range_scalar).trans e1.symm).trans
    zmodTwoEquivUnitsZMod3.symm

/-- `gl2ZMod3ToPermFin4 : GL₂(𝔽₃) →* S₄` is surjective. -/
theorem gl2ZMod3ToPermFin4_surjective : Function.Surjective gl2ZMod3ToPermFin4 := by
  have hGL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    rw [Matrix.card_GL_field 2]; norm_num [Fin.prod_univ_two]
  have hker : Nat.card gl2ZMod3ToPermFin4.ker = 2 := by
    rw [Nat.card_congr gl2ZMod3KerEquivZMod2.toEquiv]; simp
  have hprod : Nat.card gl2ZMod3ToPermFin4.range * Nat.card gl2ZMod3ToPermFin4.ker = 48 := by
    rw [← Subgroup.index_ker gl2ZMod3ToPermFin4, mul_comm, Subgroup.card_mul_index, hGL]
  have hperm : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  intro y; rw [← MonoidHom.mem_range, Subgroup.eq_top_of_card_eq gl2ZMod3ToPermFin4.range
    (by rw [hker] at hprod; rw [hperm]; omega)]
  exact Subgroup.mem_top y

private def zmodTwoToGL2 : Multiplicative (ZMod 2) →* GL (Fin 2) (ZMod 3) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2)).comp zmodTwoEquivUnitsZMod3.toMonoidHom
private noncomputable def s4Gl2GroupExtension :
    GroupExtension (Multiplicative (ZMod 2)) (GL (Fin 2) (ZMod 3)) (Equiv.Perm (Fin 4)) where
  inl := zmodTwoToGL2; rightHom := gl2ZMod3ToPermFin4
  inl_injective := scalar_gl2_injective.comp zmodTwoEquivUnitsZMod3.injective
  range_inl_eq_ker_rightHom := by
    rw [zmodTwoToGL2, MonoidHom.range_comp, MulEquiv.toMonoidHom_eq_coe,
      zmodTwoEquivUnitsZMod3.range_eq_top, ← MonoidHom.range_eq_map,
      gl2ZMod3ToPermFin4_ker_eq_range_scalar]
  rightHom_surjective := gl2ZMod3ToPermFin4_surjective

/-- A unital set-theoretic section `S₄ → GL₂(𝔽₃)` of `gl2ZMod3ToPermFin4`. -/
noncomputable def s4Section : Equiv.Perm (Fin 4) → GL (Fin 2) (ZMod 3) :=
  fun q ↦ if q = 1 then 1 else Classical.choose (gl2ZMod3ToPermFin4_surjective q)
@[simp] theorem s4Section_one : s4Section 1 = 1 := by simp [s4Section]
@[simp] theorem gl2ZMod3ToPermFin4_s4Section (q : Equiv.Perm (Fin 4)) :
    gl2ZMod3ToPermFin4 (s4Section q) = q := by
  by_cases hq : q = 1; · subst hq; simp
  · simp only [s4Section, hq, ↓reduceIte]
    exact Classical.choose_spec (gl2ZMod3ToPermFin4_surjective q)
private noncomputable def s4SectionBundled : s4Gl2GroupExtension.Section :=
  ⟨s4Section, gl2ZMod3ToPermFin4_s4Section⟩

/-- Normalized 2-cocycle `σ₂ : S₄ × S₄ → ZMod 2` extracted from `s4Section`. -/
noncomputable def s4Sigma2 : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) → ZMod 2 :=
  fun p ↦ Multiplicative.toAdd (TauCeti.GroupExtension.factorSetFun s4SectionBundled p)
private lemma s4Gl2_central :
    s4Gl2GroupExtension.inl.range ≤ Subgroup.center (GL (Fin 2) (ZMod 3)) :=
  fun _ ⟨_, ha⟩ ↦ ha ▸ Subgroup.mem_center_iff.mpr fun A ↦
    (Matrix.GeneralLinearGroup.scalar_commute _ A).symm
section S4FactorSetLemmas
attribute [local instance] TauCeti.trivialMulDistribMulAction
/-- `s4Sigma2` satisfies the additive 2-cocycle condition. -/
theorem s4Sigma2_isAddCocycle₂ : IsAddCocycle₂ s4Sigma2 := by
  have hact : TauCeti.GroupExtension.InducesAction s4Gl2GroupExtension :=
    (TauCeti.GroupExtension.inducesAction_iff_smul_eq_self s4Gl2_central).mpr
      TauCeti.trivialMulDistribMulAction_smul
  have hcoc := TauCeti.GroupExtension.isMulCocycle₂_factorSetFun s4SectionBundled hact
  intro x y z; have hz := congrArg Multiplicative.toAdd (hcoc x y z)
  simp only [TauCeti.trivialMulDistribMulAction_smul, toAdd_mul] at hz
  change s4Sigma2 (x * y, z) + s4Sigma2 (x, y) = s4Sigma2 (y, z) + s4Sigma2 (x, y * z) at hz
  linear_combination -hz
end S4FactorSetLemmas
@[simp] theorem s4Sigma2_one_left (q : Equiv.Perm (Fin 4)) : s4Sigma2 (1, q) = 0 := by
  change Multiplicative.toAdd (TauCeti.GroupExtension.factorSetFun s4SectionBundled (1, q)) = 0
  rw [GroupExtension.Section.factorSetFun_one_left s4SectionBundled s4Section_one q, toAdd_one]
@[simp] theorem s4Sigma2_one_right (q : Equiv.Perm (Fin 4)) : s4Sigma2 (q, 1) = 0 := by
  change Multiplicative.toAdd (TauCeti.GroupExtension.factorSetFun s4SectionBundled (q, 1)) = 0
  rw [GroupExtension.Section.factorSetFun_one_right s4SectionBundled s4Section_one q, toAdd_one]

/-- Sign homomorphism `S₄ → ZMod 2` sending odd permutations to `1` and even ones to `0`. -/
def permSignZMod2 (g : Equiv.Perm (Fin 4)) : ZMod 2 := if Equiv.Perm.sign g = 1 then 0 else 1
/-- Definitional expansion of `permSignZMod2`. -/
theorem permSignZMod2_def (g : Equiv.Perm (Fin 4)) :
    permSignZMod2 g = if Equiv.Perm.sign g = 1 then 0 else 1 := by rfl
@[simp] theorem permSignZMod2_one : permSignZMod2 1 = 0 := by simp [permSignZMod2]
@[simp] theorem permSignZMod2_mul (g h : Equiv.Perm (Fin 4)) :
    permSignZMod2 (g * h) = permSignZMod2 g + permSignZMod2 h := by
  simp only [permSignZMod2, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hh | hh <;>
    simp only [hg, hh, mul_one, mul_neg, neg_neg, ↓reduceIte,
      show (-1 : ℤˣ) ≠ 1 by decide] <;> decide
private def s4Sigma1 (p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) : ZMod 2 :=
  permSignZMod2 p.1 * permSignZMod2 p.2
private lemma s4Sigma1_isAddCocycle₂ : IsAddCocycle₂ s4Sigma1 := fun x y z ↦ by
  simp only [s4Sigma1, permSignZMod2_mul]; ring
private def zmodTwoSignHom : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have hz : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := fun z ↦
      (zmod2_cases z.toAdd).imp (fun h ↦ Multiplicative.toAdd.injective (by simpa using h))
        (fun h ↦ Multiplicative.toAdd.injective (by simpa using h))
    have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
      Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)
    rcases hz x with rfl | rfl <;> rcases hz y with rfl | rfl <;> simp [hmul]

/-- Explicit nontrivial normalized 4-cocycle `π₄ : S₄⁴ → ℂˣ` given by
`(-1)^(sgn(g₁) * sgn(g₂) * σ₂(g₃, g₄))`. -/
noncomputable def s4PiFour (g₁ g₂ g₃ g₄ : Equiv.Perm (Fin 4)) : ℂˣ :=
  zmodTwoSignHom (Multiplicative.ofAdd (cup₂₂ s4Sigma1 s4Sigma2 g₁ g₂ g₃ g₄))
/-- Explicit evaluation of `s4PiFour` in terms of `permSignZMod2` and `s4Sigma2`. -/
theorem s4PiFour_def (g₁ g₂ g₃ g₄ : Equiv.Perm (Fin 4)) :
    s4PiFour g₁ g₂ g₃ g₄ =
      if permSignZMod2 g₁ * permSignZMod2 g₂ * s4Sigma2 (g₃, g₄) = 0 then 1 else -1 := by
  simp [s4PiFour, zmodTwoSignHom, cup₂₂, s4Sigma1, ← ofAdd_zero]
/-- Normalization of `s4PiFour` in all four arguments. -/
theorem s4PiFour_normalized :
    (∀ b c d, s4PiFour 1 b c d = 1) ∧ (∀ a c d, s4PiFour a 1 c d = 1) ∧
    (∀ a b d, s4PiFour a b 1 d = 1) ∧ (∀ a b c, s4PiFour a b c 1 = 1) := by
  have h := cup₂₂_normalized (c₂ := s4Sigma1) (σ := s4Sigma2)
    (fun q ↦ by simp [s4Sigma1]) (fun q ↦ by simp [s4Sigma1]) s4Sigma2_one_left s4Sigma2_one_right
  refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;>
    simp [s4PiFour, h.1, h.2.1, h.2.2.1, h.2.2.2]
/-- The 4-cochain `s4PiFour` satisfies the 4-cocycle identity. -/
theorem s4PiFour_isAddCocycle₄ (g₁ g₂ g₃ g₄ g₅ : Equiv.Perm (Fin 4)) :
    s4PiFour g₂ g₃ g₄ g₅ * (s4PiFour (g₁ * g₂) g₃ g₄ g₅)⁻¹ * s4PiFour g₁ (g₂ * g₃) g₄ g₅ *
      (s4PiFour g₁ g₂ (g₃ * g₄) g₅)⁻¹ * s4PiFour g₁ g₂ g₃ (g₄ * g₅) *
      (s4PiFour g₁ g₂ g₃ g₄)⁻¹ = 1 := by
  simpa only [s4PiFour, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, ofAdd_zero,
    map_one] using congrArg (fun r : ZMod 2 ↦ zmodTwoSignHom (Multiplicative.ofAdd r))
      (isAddCocycle₄_cup₂₂ s4Sigma1_isAddCocycle₂ s4Sigma2_isAddCocycle₂ g₁ g₂ g₃ g₄ g₅)
/-- The slant evaluation of a 4-cochain `π` on a commuting pair `(a, b)` with `b * b = 1`. -/
def slantProduct {G M : Type*} [Group G] [CommGroup M] (π : G → G → G → G → M) (a b : G) : M :=
  π a b b b * (π b a b b)⁻¹ * π b b a b * (π b b b a)⁻¹ *
    π a 1 1 b * (π b 1 1 a)⁻¹ * π 1 1 a b * (π 1 1 b a)⁻¹ * π a b 1 1 * (π b a 1 1)⁻¹
/-- Definitional expansion of `slantProduct`. -/
theorem slantProduct_def {G M : Type*} [Group G] [CommGroup M] (π : G → G → G → G → M) (a b : G) :
    slantProduct π a b =
      π a b b b * (π b a b b)⁻¹ * π b b a b * (π b b b a)⁻¹ *
        π a 1 1 b * (π b 1 1 a)⁻¹ * π 1 1 a b * (π 1 1 b a)⁻¹ * π a b 1 1 * (π b a 1 1)⁻¹ := by
  rfl
/-- General slant-product coboundary vanishing: for commuting `a, b : G` with `b * b = 1` and any
3-cochain `f`, `slantProduct (coboundary₃ f) a b = 1`. -/
theorem slant_coboundary₃_eq_one {G M : Type*} [Group G] [CommGroup M]
    (f : G → G → G → M) {a b : G} (hcomm : a * b = b * a) (hb : b * b = 1) :
    slantProduct (coboundary₃ f) a b = 1 := by
  apply Additive.ofMul.injective
  simp only [slantProduct, coboundary₃, hcomm, hb, mul_one, one_mul, ofMul_mul, ofMul_inv,
    ofMul_one]; abel
private def gl2MatA0 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun i j ↦ if i = j then 0 else 1
private def gl2MatB0 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else 0
private lemma gl2MatA0_sq : gl2MatA0 * gl2MatA0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gl2MatA0, Matrix.mul_apply, Fin.sum_univ_two]
private lemma gl2MatB0_sq : gl2MatB0 * gl2MatB0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [gl2MatB0, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply] <;> decide
private def gl2A0 : GL (Fin 2) (ZMod 3) := ⟨gl2MatA0, gl2MatA0, gl2MatA0_sq, gl2MatA0_sq⟩
private def gl2B0 : GL (Fin 2) (ZMod 3) := ⟨gl2MatB0, gl2MatB0, gl2MatB0_sq, gl2MatB0_sq⟩
private lemma gl2_smul_mk (g : GL (Fin 2) (ZMod 3)) (w : (Fin 2 → ZMod 3) → Fin 2 → ZMod 3)
    (hw : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → w v ≠ 0)
    (hmul : ∀ v k, (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).mulVec v k = w v k)
    (v : Fin 2 → ZMod 3) (hv : v ≠ 0) :
    g • Projectivization.mk (ZMod 3) v hv = Projectivization.mk (ZMod 3) (w v) (hw v hv) := by
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by ext k; simpa [gl2ZMod3_mulVec_smul] using (hmul v k).symm⟩
private lemma gl2A0_toPerm : gl2ZMod3ToPermFin4 gl2A0 = Equiv.swap (0 : Fin 4) 1 := by
  ext i; rw [gl2ZMod3ToPermFin4_apply]
  have hsmul := gl2_smul_mk gl2A0 (fun v ↦ ![v 1, v 0])
    (fun v hv ↦ fin_two_vec_ne_zero _ _ (if h0 : v 1 = 0 then
      Or.inr fun h1 ↦ hv (funext fun k ↦ by fin_cases k <;> assumption) else Or.inl h0))
    (fun v k ↦ by fin_cases k <;> simp [gl2A0, gl2MatA0, Matrix.mulVec, dotProduct])
  fin_cases i <;> dsimp only [p1ZMod3EquivFin4, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, fin4ToP1]
    <;> rw [hsmul, p1ToFin4, Projectivization.lift_mk] <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_ne_zero, zmod3_two_ne_zero, zmod3_two_ne_one,
      zmod3_one_div_two, ↓reduceIte, Equiv.swap_apply_def] <;> decide
private lemma gl2B0_toPerm : gl2ZMod3ToPermFin4 gl2B0 = Equiv.swap (2 : Fin 4) 3 := by
  ext i; rw [gl2ZMod3ToPermFin4_apply]
  have hsmul := gl2_smul_mk gl2B0 (fun v ↦ ![v 0, 2 * v 1])
    (fun v hv ↦ fin_two_vec_ne_zero _ _ (if h0 : v 0 = 0 then
      Or.inr (mul_ne_zero zmod3_two_ne_zero fun h1 ↦
        hv (funext fun k ↦ by fin_cases k <;> assumption)) else Or.inl h0))
    (fun v k ↦ by fin_cases k <;> simp [gl2B0, gl2MatB0, Matrix.mulVec, dotProduct])
  have h4 : (2 : ZMod 3) * 2 = 1 := by decide
  fin_cases i <;> dsimp only [p1ZMod3EquivFin4, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, fin4ToP1]
    <;> rw [hsmul, p1ToFin4, Projectivization.lift_mk] <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, h4, div_one, one_ne_zero, zmod3_two_ne_zero,
      zmod3_two_ne_one, ↓reduceIte, Equiv.swap_apply_def] <;> decide
private lemma gl2A0_gl2B0_commutator : gl2A0 * gl2B0 * gl2A0⁻¹ * gl2B0⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ) := by
  have hinvA : gl2A0⁻¹ = gl2A0 := rfl; have hinvB : gl2B0⁻¹ = gl2B0 := rfl
  rw [hinvA, hinvB]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, gl2A0,
      gl2B0, gl2MatA0, gl2MatB0, Matrix.of_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply] <;> decide
private lemma scalar_comm_commutator {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (ua ub : Rˣ) (A B : GL n R) :
    (Matrix.GeneralLinearGroup.scalar n ua * A) * (Matrix.GeneralLinearGroup.scalar n ub * B) *
      (Matrix.GeneralLinearGroup.scalar n ua * A)⁻¹ *
      (Matrix.GeneralLinearGroup.scalar n ub * B)⁻¹ = A * B * A⁻¹ * B⁻¹ := by
  let s := (Matrix.GeneralLinearGroup.scalar n : Rˣ →* GL n R)
  have hm (u : Rˣ) (X Y : GL n R) : X * (s u * Y) = s u * (X * Y) := by
    rw [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute u X, mul_assoc]
  have hi (u : Rˣ) (X : GL n R) : (s u * X)⁻¹ = s u⁻¹ * X⁻¹ := by
    rw [mul_inv_rev, ← map_inv, Matrix.GeneralLinearGroup.scalar_commute]
  have hpair (u v : Rˣ) (X Y : GL n R) : (s u * X) * (s v * Y) = s (u * v) * (X * Y) := by
    rw [mul_assoc, hm, ← mul_assoc, ← map_mul]
  change (s ua * A) * (s ub * B) * (s ua * A)⁻¹ * (s ub * B)⁻¹ = A * B * A⁻¹ * B⁻¹
  rw [hi, hi, mul_assoc ((s ua * A) * (s ub * B)), hpair, hpair, hpair]
  have h1 : ua * ub * (ua⁻¹ * ub⁻¹) = 1 := by
    rw [mul_assoc, mul_left_comm ub, mul_inv_cancel, mul_one, mul_inv_cancel]
  rw [h1, map_one, one_mul]; simp only [mul_assoc]

/-- `s4PiFour` is not a 3-coboundary over `ℂˣ` (even without normalization), witnessed by
evaluating the slant product at `(0 1)` and `(2 3)`. -/
theorem s4PiFour_not_coboundary :
    ¬ ∃ f : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℂˣ,
      ∀ g₁ g₂ g₃ g₄ : Equiv.Perm (Fin 4), coboundary₃ f g₁ g₂ g₃ g₄ = s4PiFour g₁ g₂ g₃ g₄ := by
  rintro ⟨f, hf⟩
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1; let b : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hcomm : a * b = b * a := by ext i; fin_cases i <;> simp [a, b, Equiv.swap_apply_def]
  have hsl : slantProduct s4PiFour a b = 1 := by
    simpa only [slantProduct, hf] using slant_coboundary₃_eq_one f hcomm (Equiv.swap_mul_self 2 3)
  have ha_sgn : permSignZMod2 a = 1 := by
    simp [permSignZMod2, a, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  have hb_sgn : permSignZMod2 b = 1 := by
    simp [permSignZMod2, b, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have hker (x : Equiv.Perm (Fin 4)) (g : GL (Fin 2) (ZMod 3)) (hg : gl2ZMod3ToPermFin4 g = x) :
      ∃ u, s4Section x = Matrix.GeneralLinearGroup.scalar (Fin 2) u * g := by
    have hm : s4Section x * g⁻¹ ∈ gl2ZMod3ToPermFin4.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, gl2ZMod3ToPermFin4_s4Section, hg, mul_inv_cancel]
    rw [gl2ZMod3ToPermFin4_ker_eq_range_scalar] at hm
    obtain ⟨u, hu⟩ := hm; exact ⟨u, eq_mul_of_mul_inv_eq hu.symm⟩
  obtain ⟨ua, hua⟩ := hker a gl2A0 gl2A0_toPerm; obtain ⟨ub, hub⟩ := hker b gl2B0 gl2B0_toPerm
  have hcomm_lift : s4Section a * s4Section b * (s4Section a)⁻¹ * (s4Section b)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ) := by
    rw [hua, hub, scalar_comm_commutator ua ub gl2A0 gl2B0, gl2A0_gl2B0_commutator]
  have hsec_mul := TauCeti.GroupExtension.section_mul s4SectionBundled
  have hab_sec : s4Section a * s4Section b =
      zmodTwoToGL2 (Multiplicative.ofAdd (s4Sigma2 (a, b))) * s4Section (a * b) := hsec_mul a b
  have hba_sec : s4Section b * s4Section a =
      zmodTwoToGL2 (Multiplicative.ofAdd (s4Sigma2 (b, a))) * s4Section (b * a) := hsec_mul b a
  have hcomm_sec : s4Section a * s4Section b * (s4Section a)⁻¹ * (s4Section b)⁻¹ =
      zmodTwoToGL2 (Multiplicative.ofAdd (s4Sigma2 (a, b) - s4Sigma2 (b, a))) := by
    have hmul : s4Section a * s4Section b =
        zmodTwoToGL2 (Multiplicative.ofAdd (s4Sigma2 (a, b) - s4Sigma2 (b, a))) *
          (s4Section b * s4Section a) := by
      rw [hab_sec, hba_sec, ← hcomm, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv,
        mul_assoc, inv_mul_cancel_left]
    rw [hmul, mul_assoc, mul_assoc, ← mul_inv_rev, mul_inv_cancel, mul_one]
  have hsig : s4Sigma2 (a, b) - s4Sigma2 (b, a) = 1 := by
    have hz : zmodTwoToGL2 (Multiplicative.ofAdd (s4Sigma2 (a, b) - s4Sigma2 (b, a))) =
        zmodTwoToGL2 (Multiplicative.ofAdd (1 : ZMod 2)) := by
      rw [← hcomm_sec, hcomm_lift]; have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [zmodTwoToGL2, zmodTwoEquivUnitsZMod3, h10]
    exact Multiplicative.ofAdd.injective (s4Gl2GroupExtension.inl_injective hz)
  have hnorm := s4PiFour_normalized
  have hsl_val : slantProduct s4PiFour a b = -1 := by
    simp only [slantProduct, hnorm.1, hnorm.2.1, hnorm.2.2.1, inv_one, mul_one]
    simp only [s4PiFour, cup₂₂, s4Sigma1, ha_sgn, hb_sgn, mul_one, mul_inv_cancel, one_mul]
    rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, hsig]
    simp [zmodTwoSignHom]
  rw [hsl_val] at hsl
  have hval : ((-1 : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ) := congrArg Units.val hsl; norm_num at hval

section DoubleCover
attribute [local instance] TauCeti.trivialMulDistribMulAction
/-- The `FactorSet` on `S₄` with values in `Multiplicative (ZMod 2)` associated to `s4Sigma2`. -/
noncomputable def s4ZMod2FactorSet :
    TauCeti.FactorSet (Equiv.Perm (Fin 4)) (Multiplicative (ZMod 2)) :=
  addCocycle₂ToFactorSet s4Sigma2 s4Sigma2_isAddCocycle₂ (s4Sigma2_one_left 1)
/-- The central double cover `ℤ/2 ×_{σ₂} S₄` constructed as `FactorSet.Extension`. -/
abbrev s4DoubleCover : Type := s4ZMod2FactorSet.Extension
/-- Surjective homomorphism `s4DoubleCover →* S₄`. -/
noncomputable def s4Proj : s4DoubleCover →* Equiv.Perm (Fin 4) :=
  TauCeti.FactorSet.rightHom s4ZMod2FactorSet
/-- The projection `s4Proj : s4DoubleCover →* S₄` is surjective. -/
theorem s4Proj_surjective : Function.Surjective s4Proj :=
  TauCeti.FactorSet.rightHom_surjective s4ZMod2FactorSet
/-- Equivalence identifying `s4Proj.ker` with `Multiplicative (ZMod 2)`. -/
noncomputable def s4ProjKerEquiv : s4Proj.ker ≃* Multiplicative (ZMod 2) :=
  let e := MulEquiv.ofBijective (TauCeti.FactorSet.inl s4ZMod2FactorSet).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr
      (TauCeti.FactorSet.inl_injective s4ZMod2FactorSet), MonoidHom.rangeRestrict_surjective _⟩
  (MulEquiv.subgroupCongr (TauCeti.FactorSet.range_inl_eq_ker_rightHom _).symm).trans e.symm
private noncomputable def s4OmegaFun (g₁ g₂ g₃ : s4DoubleCover) : ZMod 2 :=
  -(s4Sigma1 (s4Proj g₁, s4Proj g₂) * Multiplicative.toAdd g₃.left)
private lemma s4OmegaFun_fst (y z : s4DoubleCover) : s4OmegaFun 1 y z = 0 := by
  simp [s4OmegaFun, s4Sigma1]
private lemma s4OmegaFun_snd (x z : s4DoubleCover) : s4OmegaFun x 1 z = 0 := by
  simp [s4OmegaFun, s4Sigma1]
private lemma s4OmegaFun_thd (x y : s4DoubleCover) : s4OmegaFun x y 1 = 0 := by simp [s4OmegaFun]
/-- Explicit normalized 3-cochain `ω : s4DoubleCover³ → ℂˣ` trivializing `s4Proj^* s4PiFour`. -/
noncomputable def s4Omega : NormalizedCochain₃ s4DoubleCover ℂˣ :=
  pushforwardCochain₃ zmodTwoSignHom s4OmegaFun s4OmegaFun_fst s4OmegaFun_snd s4OmegaFun_thd
/-- The pullback `s4Proj^* s4PiFour` is trivialized by `s4Omega`. -/
theorem coboundary₃_s4Omega (g₁ g₂ g₃ g₄ : s4DoubleCover) :
    coboundary₃ s4Omega g₁ g₂ g₃ g₄ = s4PiFour (s4Proj g₁) (s4Proj g₂) (s4Proj g₃) (s4Proj g₄) := by
  simpa only [s4Omega, s4PiFour, s4Proj] using coboundary₃_pushforwardCochain₃ zmodTwoSignHom
    s4OmegaFun s4OmegaFun_fst s4OmegaFun_snd s4OmegaFun_thd s4Proj (cup₂₂ s4Sigma1 s4Sigma2)
    (addCoboundary₃_cupExtension s4Sigma2 s4Sigma1 s4Sigma2_isAddCocycle₂ (s4Sigma2_one_left 1)
      s4Sigma1_isAddCocycle₂) g₁ g₂ g₃ g₄
end DoubleCover
end SymmetricFourExample
end Papers.arxiv_2505_01826
