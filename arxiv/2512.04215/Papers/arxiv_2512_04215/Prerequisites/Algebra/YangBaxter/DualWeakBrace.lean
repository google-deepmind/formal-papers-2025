module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Paola Stefanelli,
   Magdalena Wiertel, "Quasi racks, quasi bijective and quasi non-degenerate set-theoretic
   solutions of the Yang-Baxter equation", arXiv:2512.04215 (v2),
   https://arxiv.org/abs/2512.04215, DOI: https://doi.org/10.1142/s0219498827501982. Original
   paper copyright (c) 2026 Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.YangBaxter.WeakBrace

import Mathlib.GroupTheory.Perm.Fin

/-!
# Dual Weak Braces, Clifford Subsemigroups, and Strong Semilattices of Skew Left Braces

This module develops the structure theory of **dual weak braces** (`YangBaxter.DualWeakBrace`,
Catino--Mazzotta--Stefanelli), including central idempotents, the Clifford inverse subsemigroups
of left ($\lambda$) and right ($\rho$) endofunctions, commuting relative invertibility and range
bijectivity of $\lambda_x$ and $\rho_x$, trivial dual weak braces on Clifford semigroups
(`YangBaxter.TrivialDualWeakBrace`), strong semilattices of skew left braces
(`YangBaxter.StrongSemilatticeSkewBrace`), and non-degenerate separation witnesses.

## Main declarations

- `YangBaxter.DualWeakBrace.idem`, `YangBaxter.DualWeakBrace.LambdaSubsemigroup`,
  `YangBaxter.DualWeakBrace.RhoSubsemigroup`,
  `YangBaxter.DualWeakBrace.isCliffordSemigroup_lambdaSubsemigroup`,
  `YangBaxter.DualWeakBrace.isCliffordSemigroup_rhoSubsemigroup`.
- `YangBaxter.DualWeakBrace.isRelInv_lambdaFun`, `YangBaxter.DualWeakBrace.hasRelInv_lambdaFun`,
  `YangBaxter.DualWeakBrace.isRelInv_rhoFun`, `YangBaxter.DualWeakBrace.hasRelInv_rhoFun`,
  `YangBaxter.DualWeakBrace.bijective_restrict_range_lambdaFun`,
  `YangBaxter.DualWeakBrace.bijective_restrict_range_rhoFun`.
- `YangBaxter.TrivialDualWeakBrace`, `YangBaxter.StrongSemilatticeSkewBraceBundle`,
  `YangBaxter.StrongSemilatticeSkewBrace`,
  `YangBaxter.DualWeakBrace.exists_nontrivial_non_skew`,
  `YangBaxter.DualWeakBrace.exists_nonabelian_non_skew`.
-/

@[expose] public section

namespace YangBaxter

open AddSemigroup

/-! ### 1. Dual Weak Braces, Clifford Subsemigroups, and Relative Inverses -/

section DualWeakBraceTheory
namespace DualWeakBrace
variable {S : Type*} [DualWeakBrace S]

/-- The central idempotent $e_x = x \cdot x^* = x^* \cdot x = -x + x = x + (-x)$ of $x$. -/
def idem (x : S) : S := x * star x

lemma idem_def (x : S) : idem x = x * star x := rfl

/-- In a dual weak brace, `idem x = star x * x`. -/
theorem idem_eq_star_mul (x : S) : idem x = star x * x :=
  (DualWeakBrace.isClifford_mul (S := S)).mul_star_eq_star_mul x

/-- In a dual weak brace, `idem x = -x + x`. -/
theorem idem_eq_neg_add (x : S) : idem x = -x + x := WeakBrace.mul_star_eq_neg_add x

/-- In a dual weak brace, `idem x = x + -x`. -/
theorem idem_eq_add_neg (x : S) : idem x = x + -x :=
  (idem_eq_neg_add x).trans (WeakBrace.add_neg_eq_neg_add x).symm

/-- For every $x$ in a dual weak brace, `idem x` is an idempotent. -/
theorem idem_mem_idempotents (x : S) : idem x ∈ InverseSemigroup.idempotents S :=
  InverseSemigroup.mul_star_self_mem_idempotents x

/-- In a dual weak brace, `idem x` is multiplicatively central. -/
theorem idem_mul_comm (x y : S) : idem x * y = y * idem x :=
  DualWeakBrace.isClifford_mul (idem x) (idem_mem_idempotents x) y

/-- In a dual weak brace, `idem x` is additively central. -/
theorem idem_add_comm (x y : S) : idem x + y = y + idem x :=
  WeakBrace.idempotent_add_comm (idem_mem_idempotents x) y

/-- Left multiplicative absorption `idem x * x = x`. -/
@[simp, grind =] theorem idem_mul_self (x : S) : idem x * x = x :=
  InverseSemigroup.mul_star_mul_self x

/-- Right multiplicative absorption `x * idem x = x`. -/
@[simp, grind =] theorem mul_idem_self (x : S) : x * idem x = x := by
  rw [← idem_mul_comm, idem_mul_self]

/-- Left additive absorption `idem x + x = x`. -/
@[simp, grind =] theorem idem_add_self (x : S) : idem x + x = x := by
  rw [idem_eq_neg_add, WeakBrace.add_neg_add_left]

/-- Right additive absorption `x + idem x = x`. -/
@[simp, grind =] theorem add_idem_self (x : S) : x + idem x = x := by
  rw [← idem_add_comm, idem_add_self]

/-- Multiplication by `idem x` coincides with addition by `idem x`. -/
theorem idem_mul_eq_add (x y : S) : idem x * y = idem x + y :=
  WeakBrace.idempotent_mul_eq_add (idem_mem_idempotents x) y

/-- In a dual weak brace, `idem (star x) = idem x`. -/
@[simp, grind =] theorem idem_star (x : S) : idem (star x) = idem x := by
  rw [idem_def, star_star, ← idem_eq_star_mul]

/-- Multiplicativity of `idem`: `idem (x * y) = idem x * idem y`. -/
theorem idem_mul (x y : S) : idem (x * y) = idem x * idem y :=
  (DualWeakBrace.isClifford_mul (S := S)).mul_star_mul x y

/-- Action of `idem x` under `lambdaFun`: $\lambda_{e_x}(y) = e_x + y$. -/
theorem lambdaFun_idem (x y : S) : WeakBrace.lambdaFun (idem x) y = idem x + y := by
  rw [WeakBrace.lambdaFun_apply, WeakBrace.neg_eq_self_of_mem_idempotents (idem_mem_idempotents x),
    idem_mul_eq_add, ← add_assoc, WeakBrace.add_self_of_mem_idempotents (idem_mem_idempotents x)]

/-- Multiplicative form of `lambdaFun_idem`: $\lambda_{e_x}(y) = e_x \cdot y$. -/
theorem lambdaFun_idem_eq_mul (x y : S) : WeakBrace.lambdaFun (idem x) y = idem x * y :=
  (lambdaFun_idem x y).trans (idem_mul_eq_add x y).symm

/-- Regularity law $\lambda_x \circ \lambda_{x^*} \circ \lambda_x = \lambda_x$. -/
theorem lambdaFun_comp_star_comp_self (x : S) :
    WeakBrace.lambdaFun x ∘ WeakBrace.lambdaFun (star x) ∘ WeakBrace.lambdaFun x =
      WeakBrace.lambdaFun x := funext fun y ↦ by
  change WeakBrace.lambdaFun x (WeakBrace.lambdaFun (star x) (WeakBrace.lambdaFun x y)) = _
  rw [← WeakBrace.lambdaFun_mul, ← WeakBrace.lambdaFun_mul, InverseSemigroup.mul_star_mul_self]

/-- Regularity law $\lambda_{x^*} \circ \lambda_x \circ \lambda_{x^*} = \lambda_{x^*}$. -/
theorem lambdaFun_star_comp_self_comp_star (x : S) :
    WeakBrace.lambdaFun (star x) ∘ WeakBrace.lambdaFun x ∘ WeakBrace.lambdaFun (star x) =
      WeakBrace.lambdaFun (star x) := funext fun y ↦ by
  change WeakBrace.lambdaFun (star x) (WeakBrace.lambdaFun x (WeakBrace.lambdaFun (star x) y)) = _
  rw [← WeakBrace.lambdaFun_mul, ← WeakBrace.lambdaFun_mul, InverseSemigroup.star_mul_self_mul_star]

/-- Commutativity $\lambda_x \circ \lambda_{x^*} = \lambda_{x^*} \circ \lambda_x$. -/
theorem lambdaFun_comp_star_eq (x : S) :
    WeakBrace.lambdaFun x ∘ WeakBrace.lambdaFun (star x) =
      WeakBrace.lambdaFun (star x) ∘ WeakBrace.lambdaFun x := funext fun y ↦ by
  change WeakBrace.lambdaFun x (WeakBrace.lambdaFun (star x) y) =
    WeakBrace.lambdaFun (star x) (WeakBrace.lambdaFun x y)
  rw [← WeakBrace.lambdaFun_mul, ← WeakBrace.lambdaFun_mul,
    (DualWeakBrace.isClifford_mul (S := S)).mul_star_eq_star_mul]

/-- Centrality: $\lambda_{e_x} \circ \lambda_y = \lambda_y \circ \lambda_{e_x}$. -/
theorem lambdaFun_idem_comm (x y : S) :
    WeakBrace.lambdaFun (idem x) ∘ WeakBrace.lambdaFun y =
      WeakBrace.lambdaFun y ∘ WeakBrace.lambdaFun (idem x) := funext fun z ↦ by
  change WeakBrace.lambdaFun (idem x) (WeakBrace.lambdaFun y z) =
    WeakBrace.lambdaFun y (WeakBrace.lambdaFun (idem x) z)
  rw [← WeakBrace.lambdaFun_mul, ← WeakBrace.lambdaFun_mul, idem_mul_comm]

/-- In a dual weak brace, $\lambda_{x^*}$ is the commuting relative inverse of $\lambda_x$. -/
theorem isRelInv_lambdaFun (x : S) :
    Function.IsRelInv (WeakBrace.lambdaFun x) (WeakBrace.lambdaFun (star x)) :=
  ⟨lambdaFun_comp_star_comp_self x, lambdaFun_star_comp_self_comp_star x, lambdaFun_comp_star_eq x⟩

/-- Every left map $\lambda_x$ in a dual weak brace admits a commuting relative inverse. -/
theorem hasRelInv_lambdaFun (x : S) : Function.HasRelInv (WeakBrace.lambdaFun x) :=
  ⟨WeakBrace.lambdaFun (star x), isRelInv_lambdaFun x⟩

/-- Action of `idem x` under `rhoFun`: $\rho_{e_x}(y) = e_x \cdot y$. -/
theorem rhoFun_idem (x y : S) : WeakBrace.rhoFun (idem x) y = idem x * y := by
  have hl : WeakBrace.lambdaFun y (idem x) = idem y * idem x := by
    calc WeakBrace.lambdaFun y (idem x) = WeakBrace.lambdaFun y (-x + x) := by
          rw [idem_eq_neg_add x]
      _ = -(y * x) + y * x := WeakBrace.lambdaFun_neg_add_self y x
      _ = idem y * idem x := by rw [← idem_eq_neg_add (y * x), idem_mul]
  have hstar : star (idem y * idem x) = idem y * idem x :=
    InverseSemigroup.star_eq_self_of_mem_idempotents
      (InverseSemigroup.mul_mem_idempotents (idem_mem_idempotents y) (idem_mem_idempotents x))
  calc WeakBrace.rhoFun (idem x) y = (idem y * y) * (idem x * idem x) := by
        rw [WeakBrace.rhoFun_apply, hl, hstar, mul_assoc (idem y), idem_mul_comm x y]
        simp only [mul_assoc]
    _ = idem x * y := by
        rw [idem_mul_self, InverseSemigroup.mem_idempotents_iff.mp (idem_mem_idempotents x),
          idem_mul_comm]

/-- Regularity law $\rho_x \circ \rho_{x^*} \circ \rho_x = \rho_x$. -/
theorem rhoFun_comp_star_comp_self (x : S) :
    WeakBrace.rhoFun x ∘ WeakBrace.rhoFun (star x) ∘ WeakBrace.rhoFun x =
      WeakBrace.rhoFun x := funext fun y ↦ by
  change WeakBrace.rhoFun x (WeakBrace.rhoFun (star x) (WeakBrace.rhoFun x y)) = _
  rw [← WeakBrace.rhoFun_mul, ← WeakBrace.rhoFun_mul, ← mul_assoc,
    InverseSemigroup.mul_star_mul_self]

/-- Regularity law $\rho_{x^*} \circ \rho_x \circ \rho_{x^*} = \rho_{x^*}$. -/
theorem rhoFun_star_comp_self_comp_star (x : S) :
    WeakBrace.rhoFun (star x) ∘ WeakBrace.rhoFun x ∘ WeakBrace.rhoFun (star x) =
      WeakBrace.rhoFun (star x) := funext fun y ↦ by
  change WeakBrace.rhoFun (star x) (WeakBrace.rhoFun x (WeakBrace.rhoFun (star x) y)) = _
  rw [← WeakBrace.rhoFun_mul, ← WeakBrace.rhoFun_mul, ← mul_assoc,
    InverseSemigroup.star_mul_self_mul_star]

/-- Commutativity $\rho_x \circ \rho_{x^*} = \rho_{x^*} \circ \rho_x$. -/
theorem rhoFun_comp_star_eq (x : S) :
    WeakBrace.rhoFun x ∘ WeakBrace.rhoFun (star x) =
      WeakBrace.rhoFun (star x) ∘ WeakBrace.rhoFun x := funext fun y ↦ by
  change WeakBrace.rhoFun x (WeakBrace.rhoFun (star x) y) =
    WeakBrace.rhoFun (star x) (WeakBrace.rhoFun x y)
  rw [← WeakBrace.rhoFun_mul, ← WeakBrace.rhoFun_mul,
    (DualWeakBrace.isClifford_mul (S := S)).mul_star_eq_star_mul]

/-- Centrality: $\rho_{e_x} \circ \rho_y = \rho_y \circ \rho_{e_x}$. -/
theorem rhoFun_idem_comm (x y : S) :
    WeakBrace.rhoFun (idem x) ∘ WeakBrace.rhoFun y =
      WeakBrace.rhoFun y ∘ WeakBrace.rhoFun (idem x) := funext fun z ↦ by
  change WeakBrace.rhoFun (idem x) (WeakBrace.rhoFun y z) =
    WeakBrace.rhoFun y (WeakBrace.rhoFun (idem x) z)
  rw [← WeakBrace.rhoFun_mul, ← WeakBrace.rhoFun_mul, idem_mul_comm]

/-- In a dual weak brace, $\rho_{x^*}$ is the commuting relative inverse of $\rho_x$. -/
theorem isRelInv_rhoFun (x : S) :
    Function.IsRelInv (WeakBrace.rhoFun x) (WeakBrace.rhoFun (star x)) :=
  ⟨rhoFun_comp_star_comp_self x, rhoFun_star_comp_self_comp_star x, rhoFun_comp_star_eq x⟩

/-- Every right map $\rho_x$ in a dual weak brace admits a commuting relative inverse. -/
theorem hasRelInv_rhoFun (x : S) : Function.HasRelInv (WeakBrace.rhoFun x) :=
  ⟨WeakBrace.rhoFun (star x), isRelInv_rhoFun x⟩

private theorem hasUniqueInverses_of_comm_central_inv {T : Type*} [Semigroup T]
    (h : ∀ a : T, ∃ b : T, IsSemigroupInverse a b ∧ a * b = b * a ∧
      ∀ c : T, (a * b) * c = c * (a * b)) : Semigroup.HasUniqueInverses T := by
  refine Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr ⟨fun a ↦ ?_, fun e f he _ ↦ ?_⟩
  · obtain ⟨b, hab, -, -⟩ := h a
    exact isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr ⟨b, hab⟩
  · obtain ⟨b, hab, hcomm, hcent⟩ := h e
    have heb : e = e * b := by
      calc e = e * b * e := (isSemigroupInverse_iff.mp hab).1.symm
        _ = e * (e * b) := by rw [mul_assoc, ← hcomm]
        _ = (e * e) * b := (mul_assoc e e b).symm
        _ = e * b := by rw [he.eq]
    rw [heb]; exact hcent f

/-- Construct an `InverseSemigroup T` instance from `HasUniqueInverses T` reusing the existing
`Semigroup T` instance verbatim. -/
@[instance_reducible]
noncomputable def inverseSemigroupOfHasUniqueInverses {T : Type*} [Semigroup T]
    (h : Semigroup.HasUniqueInverses T) : InverseSemigroup T :=
  let I := h.toInverseSemigroup
  { star := I.star, star_involutive := I.star_involutive, star_mul := I.star_mul,
    mul_star_mul_self := I.mul_star_mul_self, comm_of_idempotent := I.comm_of_idempotent }

variable (S) in
/-- The subsemigroup $\{\lambda_x \mid x \in S\} \le \mathrm{End}(S)$ of left maps of $S$. -/
def LambdaSubsemigroup : Subsemigroup (Function.End S) where
  carrier := {f : Function.End S | ∃ x : S, f = WeakBrace.lambdaFun x}
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, funext fun z ↦
    (WeakBrace.lambdaFun_mul x y z).symm⟩

variable (S) in
lemma lambdaSubsemigroup_def : (LambdaSubsemigroup S : Set (Function.End S)) =
    {f : Function.End S | ∃ x : S, f = WeakBrace.lambdaFun x} := rfl

@[simp, grind =] lemma mem_lambdaSubsemigroup_iff {f : Function.End S} :
    f ∈ LambdaSubsemigroup S ↔ ∃ x : S, f = WeakBrace.lambdaFun x := Iff.rfl

/-- Every element of `DualWeakBrace.LambdaSubsemigroup S` has a unique semigroup inverse. -/
theorem hasUniqueInverses_lambdaSubsemigroup :
    Semigroup.HasUniqueInverses (LambdaSubsemigroup S) :=
  hasUniqueInverses_of_comm_central_inv fun ⟨_, x, hx⟩ ↦ by
    subst hx
    refine ⟨⟨WeakBrace.lambdaFun (star x), ⟨star x, rfl⟩⟩,
      isSemigroupInverse_iff.mpr ⟨Subtype.ext (lambdaFun_comp_star_comp_self x),
        Subtype.ext (lambdaFun_star_comp_self_comp_star x)⟩,
      Subtype.ext (lambdaFun_comp_star_eq x), fun f ↦ ?_⟩
    rcases f with ⟨_, y, rfl⟩; refine Subtype.ext ?_
    have hl : WeakBrace.lambdaFun x ∘ WeakBrace.lambdaFun (star x) =
        WeakBrace.lambdaFun (idem x) :=
      funext fun z ↦ (WeakBrace.lambdaFun_mul x (star x) z).symm
    change (WeakBrace.lambdaFun x ∘ WeakBrace.lambdaFun (star x)) ∘ WeakBrace.lambdaFun y =
      WeakBrace.lambdaFun y ∘ (WeakBrace.lambdaFun x ∘ WeakBrace.lambdaFun (star x))
    rw [hl]; exact lambdaFun_idem_comm x y

/-- Canonical `InverseSemigroup` structure on `DualWeakBrace.LambdaSubsemigroup S`. -/
noncomputable instance instInverseSemigroupLambdaSubsemigroup :
    InverseSemigroup (LambdaSubsemigroup S) :=
  inverseSemigroupOfHasUniqueInverses (hasUniqueInverses_lambdaSubsemigroup (S := S))

/-- In `DualWeakBrace.LambdaSubsemigroup S`, the unique semigroup inverse of $\lambda_x$ is
$\lambda_{x^*}$. -/
@[simp, grind =] theorem star_mk_lambdaSubsemigroup (x : S) :
    star (⟨WeakBrace.lambdaFun x, ⟨x, rfl⟩⟩ : LambdaSubsemigroup S) =
      ⟨WeakBrace.lambdaFun (star x), ⟨star x, rfl⟩⟩ :=
  ((InverseSemigroup.isSemigroupInverse_iff_eq_star
    (⟨WeakBrace.lambdaFun x, ⟨x, rfl⟩⟩ : LambdaSubsemigroup S)
    ⟨WeakBrace.lambdaFun (star x), ⟨star x, rfl⟩⟩).mp
      (isSemigroupInverse_iff.mpr ⟨Subtype.ext (lambdaFun_comp_star_comp_self x),
        Subtype.ext (lambdaFun_star_comp_self_comp_star x)⟩)).symm

/-- For any dual weak brace $S$, `DualWeakBrace.LambdaSubsemigroup S` is a Clifford semigroup. -/
theorem isCliffordSemigroup_lambdaSubsemigroup :
    Semigroup.IsCliffordSemigroup (LambdaSubsemigroup S) :=
  ((Semigroup.isCliffordSemigroup_tfae (LambdaSubsemigroup S)).out 1 2).mpr fun f ↦ by
    rcases f with ⟨_, x, rfl⟩; rw [star_mk_lambdaSubsemigroup]
    exact Subtype.ext (lambdaFun_comp_star_eq x)

variable (S) in
/-- The subsemigroup $\{\rho_x \mid x \in S\} \le \mathrm{End}(S)$ of right maps of $S$. -/
def RhoSubsemigroup : Subsemigroup (Function.End S) where
  carrier := {f : Function.End S | ∃ x : S, f = WeakBrace.rhoFun x}
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨y * x, funext fun z ↦
    (WeakBrace.rhoFun_mul y x z).symm⟩

variable (S) in
lemma rhoSubsemigroup_def : (RhoSubsemigroup S : Set (Function.End S)) =
    {f : Function.End S | ∃ x : S, f = WeakBrace.rhoFun x} := rfl

@[simp, grind =] lemma mem_rhoSubsemigroup_iff {f : Function.End S} :
    f ∈ RhoSubsemigroup S ↔ ∃ x : S, f = WeakBrace.rhoFun x := Iff.rfl

/-- Every element of `DualWeakBrace.RhoSubsemigroup S` has a unique semigroup inverse. -/
theorem hasUniqueInverses_rhoSubsemigroup : Semigroup.HasUniqueInverses (RhoSubsemigroup S) :=
  hasUniqueInverses_of_comm_central_inv fun ⟨_, x, hx⟩ ↦ by
    subst hx
    refine ⟨⟨WeakBrace.rhoFun (star x), ⟨star x, rfl⟩⟩,
      isSemigroupInverse_iff.mpr ⟨Subtype.ext (rhoFun_comp_star_comp_self x),
        Subtype.ext (rhoFun_star_comp_self_comp_star x)⟩,
      Subtype.ext (rhoFun_comp_star_eq x), fun f ↦ ?_⟩
    rcases f with ⟨_, y, rfl⟩; refine Subtype.ext ?_
    have hr : WeakBrace.rhoFun x ∘ WeakBrace.rhoFun (star x) = WeakBrace.rhoFun (idem x) :=
      funext fun z ↦ by
        change WeakBrace.rhoFun x (WeakBrace.rhoFun (star x) z) = _
        rw [← WeakBrace.rhoFun_mul, ← idem_eq_star_mul]
    change (WeakBrace.rhoFun x ∘ WeakBrace.rhoFun (star x)) ∘ WeakBrace.rhoFun y =
      WeakBrace.rhoFun y ∘ (WeakBrace.rhoFun x ∘ WeakBrace.rhoFun (star x))
    rw [hr]; exact rhoFun_idem_comm x y

/-- Canonical `InverseSemigroup` structure on `DualWeakBrace.RhoSubsemigroup S`. -/
noncomputable instance instInverseSemigroupRhoSubsemigroup :
    InverseSemigroup (RhoSubsemigroup S) :=
  inverseSemigroupOfHasUniqueInverses (hasUniqueInverses_rhoSubsemigroup (S := S))

/-- In `DualWeakBrace.RhoSubsemigroup S`, the unique semigroup inverse of $\rho_x$ is
$\rho_{x^*}$. -/
@[simp, grind =] theorem star_mk_rhoSubsemigroup (x : S) :
    star (⟨WeakBrace.rhoFun x, ⟨x, rfl⟩⟩ : RhoSubsemigroup S) =
      ⟨WeakBrace.rhoFun (star x), ⟨star x, rfl⟩⟩ :=
  ((InverseSemigroup.isSemigroupInverse_iff_eq_star
    (⟨WeakBrace.rhoFun x, ⟨x, rfl⟩⟩ : RhoSubsemigroup S)
    ⟨WeakBrace.rhoFun (star x), ⟨star x, rfl⟩⟩).mp
      (isSemigroupInverse_iff.mpr ⟨Subtype.ext (rhoFun_comp_star_comp_self x),
        Subtype.ext (rhoFun_star_comp_self_comp_star x)⟩)).symm

/-- For any dual weak brace $S$, `DualWeakBrace.RhoSubsemigroup S` is a Clifford semigroup. -/
theorem isCliffordSemigroup_rhoSubsemigroup :
    Semigroup.IsCliffordSemigroup (RhoSubsemigroup S) :=
  ((Semigroup.isCliffordSemigroup_tfae (RhoSubsemigroup S)).out 1 2).mpr fun f ↦ by
    rcases f with ⟨_, x, rfl⟩; rw [star_mk_rhoSubsemigroup]
    exact Subtype.ext (rhoFun_comp_star_eq x)

private lemma bijective_restrict_range_of_comm_inv {T : Type*} {f g : T → T}
    (hcomm : f ∘ g = g ∘ f) (hinv : f ∘ g ∘ f = f) :
    Function.Bijective (fun y : Set.range f ↦ (⟨f y.val, y.val, rfl⟩ : Set.range f)) := by
  let invMap : Set.range f → Set.range f := fun y ↦
    ⟨g y.val, by rcases y.prop with ⟨z, hz⟩; exact ⟨g z, (congrFun hcomm z).trans (congrArg g hz)⟩⟩
  refine ⟨Function.LeftInverse.injective (g := invMap) ?_,
    Function.RightInverse.surjective (g := invMap) ?_⟩
  · rintro ⟨_, z, rfl⟩; exact Subtype.ext <| by
      change g (f (f z)) = f z
      rw [← Function.comp_apply (f := g) (g := f), ← hcomm, Function.comp_apply (f := f) (g := g)]
      exact congrFun hinv z
  · rintro ⟨_, z, rfl⟩; exact Subtype.ext (congrFun hinv z)

/-- The restriction of $\lambda_x$ to `Set.range (WeakBrace.lambdaFun x)` is bijective. -/
theorem bijective_restrict_range_lambdaFun (x : S) :
    Function.Bijective (fun y : Set.range (WeakBrace.lambdaFun x) ↦
      (⟨WeakBrace.lambdaFun x y.val, y.val, rfl⟩ : Set.range (WeakBrace.lambdaFun x))) :=
  bijective_restrict_range_of_comm_inv (lambdaFun_comp_star_eq x) (lambdaFun_comp_star_comp_self x)

/-- The restriction of $\rho_x$ to `Set.range (WeakBrace.rhoFun x)` is bijective. -/
theorem bijective_restrict_range_rhoFun (x : S) :
    Function.Bijective (fun y : Set.range (WeakBrace.rhoFun x) ↦
      (⟨WeakBrace.rhoFun x y.val, y.val, rfl⟩ : Set.range (WeakBrace.rhoFun x))) :=
  bijective_restrict_range_of_comm_inv (rhoFun_comp_star_eq x) (rhoFun_comp_star_comp_self x)

end DualWeakBrace
end DualWeakBraceTheory

/-! ### 2. Trivial Dual Weak Braces, Strong Semilattices of Skew Braces, and Witnesses -/

section ConcreteConstructors

/-- Wrapper equipping any Clifford inverse semigroup $S$ with the **trivial dual weak brace**
structure $x + y = x \cdot y$ and $-x = x^*$. -/
@[ext] structure TrivialDualWeakBrace (S : Type*) where
  /-- The underlying element of the inverse semigroup $S$. -/
  val : S

namespace TrivialDualWeakBrace
/-- Canonical equivalence between `TrivialDualWeakBrace S` and `S`. -/
def equiv (S : Type*) : TrivialDualWeakBrace S ≃ S := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (S : Type*) : equiv S = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma equiv_apply {S : Type*} (x : TrivialDualWeakBrace S) :
    equiv S x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply {S : Type*} (s : S) : (equiv S).symm s = ⟨s⟩ := rfl

/-- `TrivialDualWeakBrace S` inherits `Nontrivial` from `S`. -/
instance instNontrivial {S : Type*} [Nontrivial S] : Nontrivial (TrivialDualWeakBrace S) :=
  (equiv S).symm.injective.nontrivial

section InverseSemigroup
variable {S : Type*} [InverseSemigroup S]

/-- Additive inverse semigroup structure on `TrivialDualWeakBrace S` with `x + y = x * y`. -/
instance instAddInverseSemigroup : AddInverseSemigroup (TrivialDualWeakBrace S) where
  add x y := ⟨x.val * y.val⟩
  add_assoc x y z := TrivialDualWeakBrace.ext (mul_assoc x.val y.val z.val)
  neg x := ⟨star x.val⟩; neg_neg x := TrivialDualWeakBrace.ext (star_star x.val)
  neg_add_rev x y := TrivialDualWeakBrace.ext (star_mul x.val y.val)
  add_neg_add_self x := TrivialDualWeakBrace.ext (InverseSemigroup.mul_star_mul_self x.val)
  add_comm_of_idempotent he hf := TrivialDualWeakBrace.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val he) (congrArg val hf)

/-- Multiplicative inverse semigroup structure on `TrivialDualWeakBrace S`. -/
instance instInverseSemigroup : InverseSemigroup (TrivialDualWeakBrace S) where
  mul x y := ⟨x.val * y.val⟩
  mul_assoc x y z := TrivialDualWeakBrace.ext (mul_assoc x.val y.val z.val)
  star x := ⟨star x.val⟩; star_involutive x := TrivialDualWeakBrace.ext (star_star x.val)
  star_mul x y := TrivialDualWeakBrace.ext (star_mul x.val y.val)
  mul_star_mul_self x := TrivialDualWeakBrace.ext (InverseSemigroup.mul_star_mul_self x.val)
  comm_of_idempotent he hf := TrivialDualWeakBrace.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val he) (congrArg val hf)

@[simp, grind =] lemma val_add (x y : TrivialDualWeakBrace S) : (x + y).val = x.val * y.val := rfl

@[simp, grind =] lemma val_neg (x : TrivialDualWeakBrace S) : (-x).val = star x.val := rfl

@[simp, grind =] lemma val_mul (x y : TrivialDualWeakBrace S) : (x * y).val = x.val * y.val := rfl

@[simp, grind =] lemma val_star (x : TrivialDualWeakBrace S) : (star x).val = star x.val := rfl

/-- Any Clifford semigroup $S$ yields a trivial dual weak brace on `TrivialDualWeakBrace S`. -/
@[instance_reducible]
def dualWeakBrace (hC : Semigroup.IsCliffordSemigroup S) :
    DualWeakBrace (TrivialDualWeakBrace S) where
  mul_add x y z := TrivialDualWeakBrace.ext <| by
    change x.val * (y.val * z.val) = x.val * y.val * star x.val * (x.val * z.val)
    calc x.val * (y.val * z.val) = (x.val * star x.val * x.val) * (y.val * z.val) := by
          rw [InverseSemigroup.mul_star_mul_self]
      _ = x.val * ((star x.val * x.val) * y.val) * z.val := by simp only [mul_assoc]
      _ = x.val * y.val * star x.val * (x.val * z.val) := by
          rw [hC (star x.val * x.val) (InverseSemigroup.star_mul_self_mem_idempotents x.val) y.val]
          simp only [mul_assoc]
  mul_star_eq_neg_add x := TrivialDualWeakBrace.ext (hC.mul_star_eq_star_mul x.val)
  isClifford_mul e he x := TrivialDualWeakBrace.ext (hC e.val (congrArg val he) x.val)

end InverseSemigroup
end TrivialDualWeakBrace

/-- Strong semilattice family of skew left braces over a meet-semilattice $Y$. -/
structure StrongSemilatticeSkewBraceBundle (Y : Type*) [SemilatticeInf Y] (A : Y → Type*)
    [∀ α, SkewLeftBrace (A α)] where
  /-- Connecting skew left brace homomorphism $\phi_{\alpha, \beta} : A_\alpha \to A_\beta$. -/
  map : ∀ ⦃α β : Y⦄, β ≤ α → PaperLib.SkewLeftBraceHom (A α) (A β)
  /-- Identity law $\phi_{\alpha, \alpha} = \mathrm{id}_{A_\alpha}$. -/
  map_refl : ∀ (α : Y) (x : A α), map le_rfl x = x
  /-- Functoriality $\phi_{\beta, \gamma}(\phi_{\alpha, \beta}(x)) = \phi_{\alpha, \gamma}(x)$. -/
  map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : A α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x

attribute [simp, grind =] StrongSemilatticeSkewBraceBundle.map_refl
  StrongSemilatticeSkewBraceBundle.map_comp

namespace StrongSemilatticeSkewBraceBundle
/-- Constant strong semilattice family of skew left braces over $Y$ with fiber $A$. -/
def const (Y A : Type*) [SemilatticeInf Y] [SkewLeftBrace A] :
    StrongSemilatticeSkewBraceBundle Y (fun _ ↦ A) where
  map _ _ _ := PaperLib.SkewLeftBraceHom.id A
  map_refl _ _ := rfl; map_comp _ _ _ _ _ _ := rfl

@[simp, grind =] lemma const_map_apply {Y A : Type*} [SemilatticeInf Y] [SkewLeftBrace A]
    {α β : Y} (h : β ≤ α) (x : A) : (const Y A).map h x = x := rfl
end StrongSemilatticeSkewBraceBundle

/-- The total dual weak brace $\mathcal{S}(Y; A_\alpha; \phi_{\alpha, \beta})$ of a strong
semilattice of skew left braces. -/
@[ext] structure StrongSemilatticeSkewBrace {Y : Type*} [SemilatticeInf Y] {A : Y → Type*}
    [∀ α, SkewLeftBrace (A α)] (B : StrongSemilatticeSkewBraceBundle Y A) where
  /-- The semilattice index $\alpha \in Y$. -/
  idx : Y
  /-- The fiber element in $A_\alpha$. -/
  val : A idx

namespace StrongSemilatticeSkewBrace
private lemma bin_heq {Y : Type*} {A : Y → Type*} (op : ∀ α, A α → A α → A α) {α β : Y}
    (h : α = β) {a₁ a₂ : A α} {b₁ b₂ : A β} (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) :
    HEq (op α a₁ a₂) (op β b₁ b₂) := by subst h; cases h₁; cases h₂; rfl

private lemma un_heq {Y : Type*} {A : Y → Type*} (op : ∀ α, A α → A α) {α β : Y} (h : α = β)
    {a : A α} {b : A β} (h₁ : HEq a b) : HEq (op α a) (op β b) := by subst h; cases h₁; rfl

private lemma const_heq {Y : Type*} {A : Y → Type*} (c : ∀ α, A α) {α β : Y} (h : α = β) :
    HEq (c α) (c β) := by subst h; rfl

section Operations
variable {Y : Type*} [SemilatticeInf Y] {A : Y → Type*} [∀ α, SkewLeftBrace (A α)]
variable {B : StrongSemilatticeSkewBraceBundle Y A}

private lemma map_heq {α β γ : Y} (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : A α) :
    HEq (B.map h₁ x) (B.map h₂ x) := by subst h; rfl

/-- Same-fiber elements of `StrongSemilatticeSkewBrace B` are equal iff their values match. -/
theorem mk_inj_iff {α : Y} {a b : A α} :
    (⟨α, a⟩ : StrongSemilatticeSkewBrace B) = ⟨α, b⟩ ↔ a = b :=
  ⟨fun h ↦ by injection h, fun h ↦ congrArg (mk α) h⟩

/-- Addition on `StrongSemilatticeSkewBrace B`. -/
instance instAdd : Add (StrongSemilatticeSkewBrace B) :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, B.map inf_le_left x.val + B.map inf_le_right y.val⟩⟩

/-- Negation on `StrongSemilatticeSkewBrace B`. -/
instance instNeg : Neg (StrongSemilatticeSkewBrace B) := ⟨fun x ↦ ⟨x.idx, -x.val⟩⟩

/-- Multiplication on `StrongSemilatticeSkewBrace B`. -/
instance instMul : Mul (StrongSemilatticeSkewBrace B) :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, B.map inf_le_left x.val * B.map inf_le_right y.val⟩⟩

/-- Involution `star ⟨α, a⟩ = ⟨α, a⁻¹⟩` on `StrongSemilatticeSkewBrace B`. -/
instance instStar : Star (StrongSemilatticeSkewBrace B) := ⟨fun x ↦ ⟨x.idx, x.val⁻¹⟩⟩

@[simp, grind =] lemma add_idx (x y : StrongSemilatticeSkewBrace B) :
    (x + y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] lemma add_val (x y : StrongSemilatticeSkewBrace B) :
    (x + y).val = B.map inf_le_left x.val + B.map inf_le_right y.val := rfl

@[simp, grind =] lemma neg_idx (x : StrongSemilatticeSkewBrace B) : (-x).idx = x.idx := rfl

@[simp, grind =] lemma neg_val (x : StrongSemilatticeSkewBrace B) : (-x).val = -x.val := rfl

@[simp, grind =] lemma mul_idx (x y : StrongSemilatticeSkewBrace B) :
    (x * y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] lemma mul_val (x y : StrongSemilatticeSkewBrace B) :
    (x * y).val = B.map inf_le_left x.val * B.map inf_le_right y.val := rfl

@[simp, grind =] lemma star_idx (x : StrongSemilatticeSkewBrace B) : (star x).idx = x.idx := rfl

@[simp, grind =] lemma star_val (x : StrongSemilatticeSkewBrace B) : (star x).val = x.val⁻¹ := rfl

/-- Same-fiber addition in `StrongSemilatticeSkewBrace B`. -/
@[simp, grind =] theorem mk_add_mk {α : Y} (a b : A α) :
    (⟨α, a⟩ : StrongSemilatticeSkewBrace B) + ⟨α, b⟩ = ⟨α, a + b⟩ := by
  have hidx : α ⊓ α = α := inf_idem α
  refine StrongSemilatticeSkewBrace.ext hidx (bin_heq (fun _ ↦ HAdd.hAdd) hidx ?_ ?_)
  · simpa only [B.map_refl] using map_heq (B := B) (inf_le_left (a := α) (b := α)) le_rfl hidx a
  · simpa only [B.map_refl] using map_heq (B := B) (inf_le_right (a := α) (b := α)) le_rfl hidx b

/-- Same-fiber multiplication in `StrongSemilatticeSkewBrace B`. -/
@[simp, grind =] theorem mk_mul_mk {α : Y} (a b : A α) :
    (⟨α, a⟩ : StrongSemilatticeSkewBrace B) * ⟨α, b⟩ = ⟨α, a * b⟩ := by
  have hidx : α ⊓ α = α := inf_idem α
  refine StrongSemilatticeSkewBrace.ext hidx (bin_heq (fun _ ↦ HMul.hMul) hidx ?_ ?_)
  · simpa only [B.map_refl] using map_heq (B := B) (inf_le_left (a := α) (b := α)) le_rfl hidx a
  · simpa only [B.map_refl] using map_heq (B := B) (inf_le_right (a := α) (b := α)) le_rfl hidx b

/-- Additive inverse semigroup structure on `StrongSemilatticeSkewBrace B`. -/
instance instAddInverseSemigroup : AddInverseSemigroup (StrongSemilatticeSkewBrace B) where
  add_assoc x y z := by
    have hidx : (x.idx ⊓ y.idx) ⊓ z.idx = x.idx ⊓ (y.idx ⊓ z.idx) := inf_assoc _ _ _
    refine StrongSemilatticeSkewBrace.ext hidx ?_
    simp only [add_val, map_add, B.map_comp, add_assoc]
    exact bin_heq (fun _ ↦ HAdd.hAdd) hidx (map_heq _ _ hidx x.val)
      (bin_heq (fun _ ↦ HAdd.hAdd) hidx (map_heq _ _ hidx y.val) (map_heq _ _ hidx z.val))
  neg_neg x := by rcases x with ⟨α, a⟩; exact congrArg (mk α) (neg_neg a)
  neg_add_rev x y := by
    have hidx : x.idx ⊓ y.idx = y.idx ⊓ x.idx := inf_comm _ _
    refine StrongSemilatticeSkewBrace.ext hidx ?_
    change HEq (-(B.map inf_le_left x.val + B.map inf_le_right y.val))
      (B.map inf_le_left (-y.val) + B.map inf_le_right (-x.val))
    rw [neg_add_rev, ← map_neg, ← map_neg]
    exact bin_heq (fun _ ↦ HAdd.hAdd) hidx (map_heq _ _ hidx (-y.val)) (map_heq _ _ hidx (-x.val))
  add_neg_add_self x := by
    rcases x with ⟨α, a⟩
    change (⟨α, a⟩ : StrongSemilatticeSkewBrace B) + ⟨α, -a⟩ + ⟨α, a⟩ = ⟨α, a⟩
    rw [mk_add_mk, mk_add_mk, add_neg_cancel, zero_add]
  add_comm_of_idempotent {e f} he hf := by
    rcases e with ⟨α, a⟩; rcases f with ⟨β, b⟩
    have ha : a = 0 := add_left_cancel ((mk_inj_iff.mp (by rwa [mk_add_mk] at he)).trans
      (add_zero a).symm)
    have hb : b = 0 := add_left_cancel ((mk_inj_iff.mp (by rwa [mk_add_mk] at hf)).trans
      (add_zero b).symm)
    subst ha; subst hb
    have hidx : α ⊓ β = β ⊓ α := inf_comm α β
    refine StrongSemilatticeSkewBrace.ext hidx ?_
    change HEq (B.map inf_le_left 0 + B.map inf_le_right 0)
      (B.map inf_le_left 0 + B.map inf_le_right 0)
    simp only [map_zero, add_zero]; exact const_heq (fun α ↦ (0 : A α)) hidx

/-- Multiplicative inverse semigroup structure on `StrongSemilatticeSkewBrace B`. -/
instance instInverseSemigroup : InverseSemigroup (StrongSemilatticeSkewBrace B) where
  mul_assoc x y z := by
    have hidx : (x.idx ⊓ y.idx) ⊓ z.idx = x.idx ⊓ (y.idx ⊓ z.idx) := inf_assoc _ _ _
    refine StrongSemilatticeSkewBrace.ext hidx ?_
    simp only [mul_val, map_mul, B.map_comp, mul_assoc]
    exact bin_heq (fun _ ↦ HMul.hMul) hidx (map_heq _ _ hidx x.val)
      (bin_heq (fun _ ↦ HMul.hMul) hidx (map_heq _ _ hidx y.val) (map_heq _ _ hidx z.val))
  star_involutive x := by rcases x with ⟨α, a⟩; exact congrArg (mk α) (inv_inv a)
  star_mul x y := by
    have hidx : x.idx ⊓ y.idx = y.idx ⊓ x.idx := inf_comm _ _
    refine StrongSemilatticeSkewBrace.ext hidx ?_
    change HEq ((B.map inf_le_left x.val * B.map inf_le_right y.val)⁻¹)
      (B.map inf_le_left y.val⁻¹ * B.map inf_le_right x.val⁻¹)
    rw [mul_inv_rev, ← map_inv, ← map_inv]
    exact bin_heq (fun _ ↦ HMul.hMul) hidx (map_heq _ _ hidx y.val⁻¹) (map_heq _ _ hidx x.val⁻¹)
  mul_star_mul_self x := by
    rcases x with ⟨α, a⟩
    change (⟨α, a⟩ : StrongSemilatticeSkewBrace B) * ⟨α, a⁻¹⟩ * ⟨α, a⟩ = ⟨α, a⟩
    rw [mk_mul_mk, mk_mul_mk, mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    rcases e with ⟨α, a⟩; rcases f with ⟨β, b⟩
    have ha : a = 1 := mul_left_cancel ((mk_inj_iff.mp (by rwa [mk_mul_mk] at he)).trans
      (mul_one a).symm)
    have hb : b = 1 := mul_left_cancel ((mk_inj_iff.mp (by rwa [mk_mul_mk] at hf)).trans
      (mul_one b).symm)
    subst ha; subst hb
    have hidx : α ⊓ β = β ⊓ α := inf_comm α β
    refine StrongSemilatticeSkewBrace.ext hidx ?_
    change HEq (B.map inf_le_left 1 * B.map inf_le_right 1)
      (B.map inf_le_left 1 * B.map inf_le_right 1)
    simp only [map_one, mul_one]; exact const_heq (fun α ↦ (1 : A α)) hidx

/-- Every strong semilattice of skew left braces carries a canonical `DualWeakBrace` structure. -/
instance instDualWeakBrace : DualWeakBrace (StrongSemilatticeSkewBrace B) where
  mul_add x y z := by
    have hidx : x.idx ⊓ (y.idx ⊓ z.idx) = ((x.idx ⊓ y.idx) ⊓ x.idx) ⊓ (x.idx ⊓ z.idx) := by
      rw [inf_right_comm x.idx y.idx x.idx, inf_idem, inf_assoc x.idx y.idx,
        ← inf_assoc y.idx x.idx z.idx, inf_comm y.idx x.idx, inf_assoc x.idx y.idx z.idx,
        ← inf_assoc x.idx x.idx, inf_idem]
    refine StrongSemilatticeSkewBrace.ext hidx ?_
    simp only [mul_val, add_val, neg_val, map_add, map_mul, map_neg, B.map_comp,
      SkewLeftBrace.mul_add, sub_eq_add_neg]
    exact bin_heq (fun _ ↦ HAdd.hAdd) hidx
      (bin_heq (fun _ ↦ HAdd.hAdd) hidx
        (bin_heq (fun _ ↦ HMul.hMul) hidx (map_heq _ _ hidx x.val) (map_heq _ _ hidx y.val))
        (un_heq (fun _ ↦ Neg.neg) hidx (map_heq _ _ hidx x.val)))
      (bin_heq (fun _ ↦ HMul.hMul) hidx (map_heq _ _ hidx x.val) (map_heq _ _ hidx z.val))
  mul_star_eq_neg_add x := by
    rcases x with ⟨α, a⟩
    change (⟨α, a⟩ : StrongSemilatticeSkewBrace B) * ⟨α, a⁻¹⟩ = ⟨α, -a⟩ + ⟨α, a⟩
    rw [mk_mul_mk, mk_add_mk, mul_inv_cancel, neg_add_cancel, SkewLeftBrace.one_eq_zero]
  isClifford_mul :=
    ((Semigroup.isCliffordSemigroup_tfae (StrongSemilatticeSkewBrace B)).out 1 2).mpr fun x ↦ by
      rcases x with ⟨α, a⟩
      change (⟨α, a⟩ : StrongSemilatticeSkewBrace B) * ⟨α, a⁻¹⟩ = ⟨α, a⁻¹⟩ * ⟨α, a⟩
      rw [mk_mul_mk, mk_mul_mk, mul_inv_cancel, inv_mul_cancel]

/-- An element of `StrongSemilatticeSkewBrace B` is idempotent iff its fiber value equals $1$. -/
theorem mem_idempotents_iff {x : StrongSemilatticeSkewBrace B} :
    x ∈ InverseSemigroup.idempotents (StrongSemilatticeSkewBrace B) ↔ x.val = 1 := by
  rcases x with ⟨α, a⟩
  change (⟨α, a⟩ : StrongSemilatticeSkewBrace B) * ⟨α, a⟩ = ⟨α, a⟩ ↔ a = 1
  rw [mk_mul_mk, mk_inj_iff]
  exact ⟨fun h ↦ mul_left_cancel (h.trans (mul_one a).symm), fun h ↦ by rw [h, mul_one]⟩

end Operations
end StrongSemilatticeSkewBrace
end ConcreteConstructors

section Witnesses
namespace DualWeakBrace

/-- Concrete witness of a nontrivial, non-skew, non-trivial dual weak brace over `Bool` with fiber
`ZMod4LeftBrace`. -/
theorem exists_nontrivial_non_skew :
    ∃ (S : Type) (_ : DualWeakBrace S),
      Nontrivial S ∧
      (∃ e f : S, e ∈ InverseSemigroup.idempotents S ∧ f ∈ InverseSemigroup.idempotents S ∧
        e ≠ f) ∧
      (∃ x y : S, x * y ≠ x + y) := by
  let B := StrongSemilatticeSkewBraceBundle.const Bool ZMod4LeftBrace
  refine ⟨StrongSemilatticeSkewBrace B, inferInstance,
    ⟨⟨⟨false, 1⟩, ⟨true, 1⟩,
      fun h ↦ Bool.false_ne_true (congrArg StrongSemilatticeSkewBrace.idx h)⟩⟩,
    ⟨⟨false, 1⟩, ⟨true, 1⟩,
      StrongSemilatticeSkewBrace.mem_idempotents_iff.mpr rfl,
      StrongSemilatticeSkewBrace.mem_idempotents_iff.mpr rfl,
      fun h ↦ Bool.false_ne_true (congrArg StrongSemilatticeSkewBrace.idx h)⟩, ?_⟩
  refine ⟨⟨true, ZMod4LeftBrace.mk 1⟩, ⟨true, ZMod4LeftBrace.mk 1⟩, fun h ↦ ?_⟩
  rw [StrongSemilatticeSkewBrace.mk_mul_mk, StrongSemilatticeSkewBrace.mk_add_mk,
    StrongSemilatticeSkewBrace.mk_inj_iff] at h
  have hval := congrArg ZMod4LeftBrace.val h
  rw [ZMod4LeftBrace.val_mul, ZMod4LeftBrace.val_add] at hval; revert hval; decide

/-- Concrete witness of a non-abelian, non-skew dual weak brace built via `TrivialDualWeakBrace`
on the strong semilattice of groups over `Bool` with fiber `Equiv.Perm (Fin 3)`. -/
theorem exists_nonabelian_non_skew :
    ∃ (S : Type) (_ : DualWeakBrace S),
      Nontrivial S ∧
      (∃ e f : S, e ∈ InverseSemigroup.idempotents S ∧ f ∈ InverseSemigroup.idempotents S ∧
        e ≠ f) ∧
      (∃ x y : S, x + y ≠ y + x) := by
  let B := Semigroup.StrongSemilatticeBundle.const Bool (Equiv.Perm (Fin 3))
  let inst : DualWeakBrace (TrivialDualWeakBrace (Semigroup.StrongSemilattice B.toGroupInverse)) :=
    TrivialDualWeakBrace.dualWeakBrace (Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B)
  let e : TrivialDualWeakBrace (Semigroup.StrongSemilattice B.toGroupInverse) := ⟨⟨false, ⟨1⟩⟩⟩
  let f : TrivialDualWeakBrace (Semigroup.StrongSemilattice B.toGroupInverse) := ⟨⟨true, ⟨1⟩⟩⟩
  have he : e ∈ InverseSemigroup.idempotents _ := TrivialDualWeakBrace.ext <|
    (Semigroup.StrongSemilattice.mk_mul_mk (B := B.toGroupInverse) _ _).trans <|
      congrArg (Semigroup.StrongSemilattice.mk false)
        (Semigroup.GroupAsInverseSemigroup.ext (mul_one (1 : Equiv.Perm (Fin 3))))
  have hf : f ∈ InverseSemigroup.idempotents _ := TrivialDualWeakBrace.ext <|
    (Semigroup.StrongSemilattice.mk_mul_mk (B := B.toGroupInverse) _ _).trans <|
      congrArg (Semigroup.StrongSemilattice.mk true)
        (Semigroup.GroupAsInverseSemigroup.ext (mul_one (1 : Equiv.Perm (Fin 3))))
  have hef : e ≠ f := fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ x.val.idx) h)
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨TrivialDualWeakBrace (Semigroup.StrongSemilattice B.toGroupInverse), inst,
    ⟨⟨e, f, hef⟩⟩, ⟨e, f, he, hf, hef⟩, ⟨⟨⟨true, ⟨s1⟩⟩⟩, ⟨⟨true, ⟨s2⟩⟩⟩, fun h ↦ ?_⟩⟩
  have hmul : (⟨true, ⟨s1⟩⟩ : Semigroup.StrongSemilattice B.toGroupInverse) * ⟨true, ⟨s2⟩⟩ =
      ⟨true, ⟨s2⟩⟩ * ⟨true, ⟨s1⟩⟩ := congrArg TrivialDualWeakBrace.val h
  rw [Semigroup.StrongSemilattice.mk_mul_mk, Semigroup.StrongSemilattice.mk_mul_mk,
    Semigroup.StrongSemilattice.mk_inj_iff] at hmul
  have h0 : (s1 * s2) 0 = (s2 * s1) 0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
    (congrArg Semigroup.GroupAsInverseSemigroup.val hmul)
  revert h0; decide

end DualWeakBrace
end Witnesses

end YangBaxter
