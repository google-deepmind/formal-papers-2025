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

public import Papers.arxiv_2512_04215.QuasiRackExamples

/-!
# Derived Maps of Quasi Racks and Conditions ($\ast$)--($\ast\ast\ast$)

This module formalizes Section 2, Part 2a (lines 836–1115) of Mazzotta, Stefanelli, and Wiertel,
*Quasi racks, quasi bijective and quasi non-degenerate set-theoretic solutions of the Yang--Baxter
equation* (`arXiv:2512.04215v2`).

## Main declarations

- `Papers.arxiv_2512_04215.QuasiRack.leftMul_leftMulIdem_of_condStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isYBESolution_derivedMap_of_condStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isQuasiNondegenerate_derivedMap_of_condStar`: under
  condition ($\ast$), `derivedMap X` is a quasi non-degenerate set-theoretic YBE solution.
- `Papers.arxiv_2512_04215.QuasiRack.isYBESolution_derivedMap_of_condDoubleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isQuasiNondegenerate_derivedMap_of_condDoubleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.condDoubleStar_of_condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isYBESolution_derivedMap_of_condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isQuasiNondegenerate_derivedMap_of_condTripleStar`:
  under ($\ast\ast$) or ($\ast\ast\ast$), `derivedMap X` is a quasi non-degenerate YBE solution.
- `Papers.arxiv_2512_04215.exists_condStar_and_condDoubleStar_not_condTripleStar`,
  `Papers.arxiv_2512_04215.exists_condStar_not_condDoubleStar`,
  `Papers.arxiv_2512_04215.exists_condTripleStar_not_condStar`,
  `Papers.arxiv_2512_04215.exists_isYBESolution_derivedMap_not_conds`: separation witnesses for
  ($\ast$), ($\ast\ast$), ($\ast\ast\ast$), and the 4-element quasi rack whose derived map is a
  solution despite failing all three conditions.
- `Papers.arxiv_2512_04215.QuasiRack.act_eq_derivedShelfOp_of_condDoubleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.act_eq_derivedShelfOp_of_condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isYBESolution_and_isLeftNondegenerate_derivedMap_iff`,
  `Papers.arxiv_2512_04215.QuasiRack.isYBESolution_and_isLeftNondegenerate_derivedMap_iff_rack`:
  recovery of $\triangleright$ from `derivedShelfOp (derivedMap X)` and left non-degeneracy
  characterization via racks.

## Source correspondence

- `arXiv:2512.04215v2`, Section 2 (lines 836–1115):
  - Theorem 2.15 (lines 836–872):
    `QuasiRack.leftMul_leftMulIdem_of_condStar`,
    `QuasiRack.isYBESolution_derivedMap_of_condStar`,
    `QuasiRack.isQuasiNondegenerate_derivedMap_of_condStar`.
  - Theorem 2.16 (lines 933–1038):
    `QuasiRack.isYBESolution_derivedMap_of_condDoubleStar`,
    `QuasiRack.isQuasiNondegenerate_derivedMap_of_condDoubleStar`.
  - Corollary 2.17 (lines 1049–1058):
    `QuasiRack.condDoubleStar_of_condTripleStar`,
    `QuasiRack.isYBESolution_derivedMap_of_condTripleStar`,
    `QuasiRack.isQuasiNondegenerate_derivedMap_of_condTripleStar`.
  - Remarks 2.18 (lines 1063–1071):
    `CliffordDeformedQuasiRack.condStar`, `CliffordDeformedQuasiRack.condDoubleStar`,
    `isCliffordSemigroup_infSemigroup`, `not_condTripleStar_deformed_infSemigroup_bool`,
    `exists_condStar_and_condDoubleStar_not_condTripleStar`, `Rem218Two`,
    `exists_condStar_not_condDoubleStar`, `Rem218Three`, `exists_condTripleStar_not_condStar`.
  - Remark 2.19 (lines 1076–1078): `Rem219Four`, `exists_isYBESolution_derivedMap_not_conds`.
  - Remark 2.20 (lines 1092–1103): `QuasiRack.act_eq_derivedShelfOp_of_condDoubleStar`,
    `QuasiRack.act_eq_derivedShelfOp_of_condTripleStar`.
  - Corollary 2.21 (lines 1108–1114):
    `QuasiRack.isYBESolution_and_isLeftNondegenerate_derivedMap_iff`,
    `QuasiRack.isYBESolution_and_isLeftNondegenerate_derivedMap_iff_rack`.

## Formalization Notes

None.
-/

public section
open scoped Quandles
namespace Papers.arxiv_2512_04215
open YangBaxter

/-! ### 1. Theorems 2.15, 2.16, and Corollary 2.17 -/

namespace QuasiRack
section DerivedSolutions
variable {X : Type*} [QuasiRack X]

private lemma idem_idem_apply (x y : X) : leftMulIdem x (leftMulIdem x y) = leftMulIdem x y :=
  congrFun (leftMulIdem_idem x) y
private lemma idem_comm_idem_apply (x y z : X) :
    leftMulIdem x (leftMulIdem y z) = leftMulIdem y (leftMulIdem x z) :=
  congrFun (leftMulIdem_comm_idem x y) z
private lemma idem_comm_act (x y z : X) :
    leftMulIdem x (y ◃ z) = y ◃ leftMulIdem x z := congrFun (leftMulIdem_comm_leftMul x y) z
private lemma idem_act_self (x y : X) : leftMulIdem x (x ◃ y) = x ◃ y :=
  congrFun (idem_comp_leftMul x) y
private lemma act_idem_self (x y : X) : x ◃ leftMulIdem x y = x ◃ y :=
  congrFun (leftMul_comp_idem x) y
private lemma idem_act_eq (x y z : X) :
    leftMulIdem x (y ◃ z) = leftMulIdem x (leftMulIdem x y ◃ z) :=
  congrFun (leftMulIdem_comp_leftMul_eq x y) z
private lemma act_act_eq (x y z : X) : x ◃ (y ◃ z) = leftMulIdem y x ◃ (y ◃ z) :=
  congrFun (leftMul_comp_leftMul_eq x y) z
private lemma idem_act_eq_act (x y z : X) :
    leftMulIdem x (y ◃ z) = leftMulIdem (y ◃ x) (y ◃ z) :=
  congrFun (leftMulIdem_comp_leftMul_eq_act x y) z

/-- Helper identity (3) (line 847): under ($\ast$), $L_{L_x^0(y)} = L_x^0 \circ L_y$. -/
theorem leftMul_leftMulIdem_of_condStar (h : CondStar X) (x y : X) :
    Shelf.leftMul (leftMulIdem x y) = leftMulIdem x ∘ Shelf.leftMul y := by
  have hstar := (condStar_iff X).mp h x (QuasiRack.leftMulInv x y)
  calc Shelf.leftMul (leftMulIdem x y)
      = Shelf.leftMul (leftMulIdem x y) ∘ leftMulIdem (leftMulIdem x y) :=
        (leftMul_comp_idem (leftMulIdem x y)).symm
    _ = Shelf.leftMul (leftMulIdem x y) ∘ (leftMulIdem x ∘ leftMulIdem y) := by
        rw [leftMulIdem_apply x y, hstar, leftMulIdem_comp_leftMulIdem_inv]
    _ = leftMulIdem x ∘ Shelf.leftMul y := by
        rw [← Function.comp_assoc, ← leftMulIdem_comm_leftMul x (leftMulIdem x y),
          ← leftMulIdem_comp_leftMul_eq x y, Function.comp_assoc, leftMul_comp_idem]

private lemma y1_of_y3
    (hy3 : ∀ x y : X, Shelf.leftMul (y ◃ x) ∘ Shelf.leftMul (leftMulIdem x y) =
      Shelf.leftMul y ∘ Shelf.leftMul x)
    (x y z : X) :
    leftMulIdem x (leftMulIdem y z) =
      leftMulIdem (leftMulIdem x y) (leftMulIdem (y ◃ x) z) := by
  have hcomp : leftMulIdem x ∘ leftMulIdem y =
      leftMulIdem (leftMulIdem x y) ∘ leftMulIdem (y ◃ x) := by
    rw [leftMulIdem_comm_idem x y, ← relIdem_leftMul_comp y x, ← hy3 x y,
      relIdem_leftMul_comp (y ◃ x) (leftMulIdem x y), leftMulIdem_comm_idem]
  exact congrFun hcomp z

/-- Theorem 2.15: under ($\ast$), `derivedMap X` satisfies the YBE. -/
theorem isYBESolution_derivedMap_of_condStar (h : CondStar X) :
    IsYBESolution (derivedMap X) := by
  have hcons : ∀ x y z : X, leftMulIdem x y ◃ z = leftMulIdem x (y ◃ z) :=
    fun x y z ↦ congrFun (leftMul_leftMulIdem_of_condStar h x y) z
  have hstar : ∀ x y z : X, leftMulIdem (x ◃ y) z = leftMulIdem x (leftMulIdem y z) :=
    fun x y z ↦ congrFun ((condStar_iff X).mp h x y) z
  have hy3 : ∀ x y : X, Shelf.leftMul (y ◃ x) ∘ Shelf.leftMul (leftMulIdem x y) =
      Shelf.leftMul y ∘ Shelf.leftMul x := fun x y ↦ funext fun z ↦ by
    simp only [Function.comp_apply, Shelf.leftMul_apply]
    rw [hcons x y z, ← idem_comm_act x (y ◃ x), ← Shelf.self_distrib, idem_comm_act x y,
      idem_act_self]
  rw [isYBESolution_iff_y1_y2_y3]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa only [ybeLeft_derivedMap, ybeRight_derivedMap, Shelf.leftMul_apply] using
      y1_of_y3 hy3 x y z
  · simp only [ybeLeft_derivedMap, ybeRight_derivedMap, Shelf.leftMul_apply]
    have hL0yz : leftMulIdem (leftMulIdem y z) (z ◃ y) = leftMulIdem y (z ◃ y) := by
      have hidem_yz : leftMulIdem (leftMulIdem y z) = leftMulIdem y ∘ leftMulIdem z := by
        rw [leftMulIdem_apply y z, (condStar_iff X).mp h y _, leftMulIdem_comp_leftMulIdem_inv]
      rw [congrFun hidem_yz (z ◃ y), Function.comp_apply, idem_act_self]
    calc leftMulIdem (leftMulIdem y z ◃ x) (z ◃ y)
        = leftMulIdem x (leftMulIdem y (z ◃ y)) := by
          rw [hstar, idem_comm_idem_apply, hL0yz]
      _ = leftMulIdem (y ◃ x) (leftMulIdem x (z ◃ y)) := by
          rw [← idem_idem_apply x (leftMulIdem y _), idem_comm_idem_apply x y, ← hstar y x,
            idem_comm_idem_apply x (y ◃ x)]
      _ = leftMulIdem (y ◃ x) z ◃ leftMulIdem x y := by
          rw [idem_comm_act x z y, ← hcons (y ◃ x) z (leftMulIdem x y)]
  · simpa only [ybeLeft_derivedMap, ybeRight_derivedMap, Function.comp_apply,
      Shelf.leftMul_apply] using (congrFun (hy3 y z) x).symm

/-- Theorem 2.15: under ($\ast$), `derivedMap X` is quasi
non-degenerate. -/
theorem isQuasiNondegenerate_derivedMap_of_condStar (h : CondStar X) :
    IsQuasiNondegenerate (derivedMap X) :=
  derivedMap_quasiNondegenerate_of_isYBESolution (isYBESolution_derivedMap_of_condStar h)

/-- Theorem 2.16: under ($\ast\ast$), `derivedMap X` satisfies the YBE. -/
theorem isYBESolution_derivedMap_of_condDoubleStar (h : CondDoubleStar X) :
    IsYBESolution (derivedMap X) := by
  have hd := (condDoubleStar_iff X).mp h
  have hy3 : ∀ x y : X, Shelf.leftMul (y ◃ x) ∘ Shelf.leftMul (leftMulIdem x y) =
      Shelf.leftMul y ∘ Shelf.leftMul x := fun x y ↦ by
    rw [hd x y, ← Shelf.leftMul_comp_leftMul (leftMulIdem x y) x, ← leftMul_comp_leftMul_eq y x]
  rw [isYBESolution_iff_y1_y2_y3]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa only [ybeLeft_derivedMap, ybeRight_derivedMap, Shelf.leftMul_apply] using
      y1_of_y3 hy3 x y z
  · simp only [ybeLeft_derivedMap, ybeRight_derivedMap, Shelf.leftMul_apply]
    have hlhs : leftMulIdem (leftMulIdem y z ◃ x) (z ◃ y) = leftMulIdem x (z ◃ y) := by
      rw [hd y z, ← idem_act_eq_act x (leftMulIdem y z) y, ← hd y z]
    have hrhs : leftMulIdem (y ◃ x) z ◃ leftMulIdem x y = leftMulIdem x (z ◃ y) := by
      calc leftMulIdem (y ◃ x) z ◃ leftMulIdem x y
          = leftMulIdem (leftMulIdem x y) (leftMulIdem (y ◃ x) z) ◃ leftMulIdem x y :=
            hd (leftMulIdem x y) (leftMulIdem (y ◃ x) z)
        _ = leftMulIdem x (leftMulIdem y z) ◃ leftMulIdem x y := by rw [← y1_of_y3 hy3 x y z]
        _ = leftMulIdem x (z ◃ y) := by
            rw [← idem_comm_act x (leftMulIdem x (leftMulIdem y z)) y,
              ← idem_act_eq x (leftMulIdem y z) y, ← hd y z]
    exact hlhs.trans hrhs.symm
  · simpa only [ybeLeft_derivedMap, ybeRight_derivedMap, Function.comp_apply,
      Shelf.leftMul_apply] using (congrFun (hy3 y z) x).symm

/-- Theorem 2.16: under ($\ast\ast$), `derivedMap X` is quasi
non-degenerate. -/
theorem isQuasiNondegenerate_derivedMap_of_condDoubleStar (h : CondDoubleStar X) :
    IsQuasiNondegenerate (derivedMap X) :=
  derivedMap_quasiNondegenerate_of_isYBESolution (isYBESolution_derivedMap_of_condDoubleStar h)

/-- Remark 2.18 / Proof of Corollary 2.17: ($\ast\ast\ast$) implies
($\ast\ast$). -/
theorem condDoubleStar_of_condTripleStar (h : CondTripleStar X) : CondDoubleStar X := by
  rw [condDoubleStar_iff]
  intro x y
  calc y ◃ x
      = leftMulIdem x (y ◃ x) := by rw [idem_comm_act, (condTripleStar_iff X).mp h x]
    _ = leftMulIdem x y ◃ x := by
        rw [idem_act_eq x y x, idem_comm_act, (condTripleStar_iff X).mp h x]

/-- Corollary 2.17: under ($\ast\ast\ast$), `derivedMap X` satisfies the
YBE. -/
theorem isYBESolution_derivedMap_of_condTripleStar (h : CondTripleStar X) :
    IsYBESolution (derivedMap X) :=
  isYBESolution_derivedMap_of_condDoubleStar (condDoubleStar_of_condTripleStar h)

/-- Corollary 2.17: under ($\ast\ast\ast$), `derivedMap X` is quasi
non-degenerate. -/
theorem isQuasiNondegenerate_derivedMap_of_condTripleStar (h : CondTripleStar X) :
    IsQuasiNondegenerate (derivedMap X) :=
  isQuasiNondegenerate_derivedMap_of_condDoubleStar (condDoubleStar_of_condTripleStar h)

end DerivedSolutions
end QuasiRack

/-! ### 2. Remarks 2.18 and Remark 2.19: Independence of ($\ast$), ($\ast\ast$), ($\ast\ast\ast$) -/

namespace CliffordDeformedQuasiRack
variable {X : Type*} [InverseSemigroup X]

private lemma mul_idem_right_comm (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (a b : X) : a * e * b = a * b * e := by
  rw [mul_assoc, hC e he b, ← mul_assoc]

private lemma absorb_idem_right {e : X} (he : IsIdempotentElem e) (a : X) : a * e * e = a * e := by
  rw [mul_assoc, he.eq]

/-- Remark 2.18(1): `CliffordDeformedQuasiRack X e` satisfies
condition ($\ast$). -/
theorem condStar (hC : Semigroup.IsCliffordSemigroup X) {e : X} (he : IsIdempotentElem e) :
    @QuasiRack.CondStar _ (quasiRack hC he) := by
  let _ := quasiRack hC he
  rw [QuasiRack.condStar_iff]
  intro x y; apply funext; intro z; ext
  have hex : IsIdempotentElem (x.val * star x.val) :=
    InverseSemigroup.mul_star_self_mem_idempotents x.val
  have hey : IsIdempotentElem (y.val * star y.val) :=
    InverseSemigroup.mul_star_self_mem_idempotents y.val
  have hse : star e = e := InverseSemigroup.star_eq_self_of_mem_idempotents he
  rw [leftMulIdem_val hC he, act_val hC he, Function.comp_apply,
    leftMulIdem_val hC he, leftMulIdem_val hC he]
  rw [hC.mul_star_mul, hC.mul_star_mul, hC.mul_star_mul, star_star, hse,
    ← hC.mul_star_eq_star_mul x.val, he.eq, mul_assoc (x.val * star x.val),
    hC _ hey (x.val * star x.val), ← mul_assoc (x.val * star x.val), hex.eq,
    mul_idem_right_comm hC he _ z.val, absorb_idem_right he]
  simp only [mul_assoc, he.eq]

/-- Remark 2.18(1): `CliffordDeformedQuasiRack X e` satisfies
condition ($\ast\ast$). -/
theorem condDoubleStar (hC : Semigroup.IsCliffordSemigroup X) {e : X} (he : IsIdempotentElem e) :
    @QuasiRack.CondDoubleStar _ (quasiRack hC he) := by
  let _ := quasiRack hC he
  rw [QuasiRack.condDoubleStar_iff]
  intro x y; ext
  rw [act_val hC he, act_val hC he, leftMulIdem_val hC he]
  have hex : IsIdempotentElem (x.val * star x.val) :=
    InverseSemigroup.mul_star_self_mem_idempotents x.val
  have hse : star e = e := InverseSemigroup.star_eq_self_of_mem_idempotents he
  have hsx : star (x.val * star x.val) = x.val * star x.val :=
    InverseSemigroup.star_eq_self_of_mem_idempotents hex
  rw [star_mul, star_mul, hse, hsx, hC e he (star y.val * (x.val * star x.val)),
    mul_assoc _ e x.val, hC e he x.val, ← mul_assoc _ x.val e,
    mul_assoc (star y.val) (x.val * star x.val) x.val, InverseSemigroup.mul_star_mul_self]
  calc star y.val * x.val * y.val * e
      = star y.val * (x.val * (x.val * star x.val)) * y.val * e := by
        rw [hC.mul_star_eq_star_mul x.val, ← mul_assoc x.val, InverseSemigroup.mul_star_mul_self]
    _ = star y.val * x.val * e * (x.val * star x.val * y.val * e) * e := by
        rw [mul_idem_right_comm hC he (star y.val * x.val), absorb_idem_right he]
        simp only [mul_assoc, he.eq]

end CliffordDeformedQuasiRack

/-- Any meet-semilattice viewed as `Semigroup.InfSemigroup Y` is a Clifford semigroup. -/
theorem isCliffordSemigroup_infSemigroup (Y : Type*) [SemilatticeInf Y] :
    Semigroup.IsCliffordSemigroup (Semigroup.InfSemigroup Y) :=
  fun e _ x ↦ mul_comm e x

/-- `CliffordDeformedQuasiRack (Semigroup.InfSemigroup Bool) ⟨false⟩` fails ($\ast\ast\ast$) at
`⟨true⟩`. -/
theorem not_condTripleStar_deformed_infSemigroup_bool :
    ¬ @QuasiRack.CondTripleStar _
      (CliffordDeformedQuasiRack.quasiRack (isCliffordSemigroup_infSemigroup Bool)
        (Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool))) := by
  let hC := isCliffordSemigroup_infSemigroup Bool
  let he := Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool)
  let _ := CliffordDeformedQuasiRack.quasiRack hC he
  rw [QuasiRack.condTripleStar_iff]
  intro h
  have ht := congrArg (fun z ↦ z.val.val) (h ⟨⟨true⟩⟩)
  rw [CliffordDeformedQuasiRack.leftMulIdem_val hC he] at ht
  simp only [Semigroup.InfSemigroup.mul_val, Semigroup.InfSemigroup.star_eq] at ht
  revert ht; decide

/-- Remark 2.18(1): ($\ast$) and ($\ast\ast$) jointly do not
imply ($\ast\ast\ast$). -/
theorem exists_condStar_and_condDoubleStar_not_condTripleStar :
    ∃ (X : Type) (_ : QuasiRack X),
      QuasiRack.CondStar X ∧ QuasiRack.CondDoubleStar X ∧ ¬ QuasiRack.CondTripleStar X :=
  ⟨CliffordDeformedQuasiRack (Semigroup.InfSemigroup Bool) ⟨false⟩,
    CliffordDeformedQuasiRack.quasiRack (isCliffordSemigroup_infSemigroup Bool)
      (Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool)),
    CliffordDeformedQuasiRack.condStar (isCliffordSemigroup_infSemigroup Bool)
      (Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool)),
    CliffordDeformedQuasiRack.condDoubleStar (isCliffordSemigroup_infSemigroup Bool)
      (Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool)),
    not_condTripleStar_deformed_infSemigroup_bool⟩

/-- Explicit 3-element quasi rack of Remark 2.18(2) (`L_0 = L_1 = const 0`, `L_2 = id`). -/
@[ext] structure Rem218Two where
  /-- Underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace Rem218Two
/-- Equivalence with `Fin 3`. -/
def equiv : Rem218Two ≃ Fin 3 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `Fintype` instance on `Rem218Two`. -/
instance instFintype : Fintype Rem218Two := Fintype.ofEquiv (Fin 3) equiv.symm

/-- Quasi rack instance on `Rem218Two` (`27` triples). -/
instance instQuasiRack : QuasiRack Rem218Two where
  act x y := ⟨if x.val = 2 then y.val else 0⟩
  self_distrib {x y z} := Rem218Two.ext (by revert x y z; decide)
  leftMulInv x y := ⟨if x.val = 2 then y.val else 0⟩
  isRelInv_leftMul x := ⟨funext fun y ↦ Rem218Two.ext (by revert x y; decide),
    funext fun y ↦ Rem218Two.ext (by revert x y; decide), rfl⟩
  leftMulIdem_comm x y := funext fun z ↦ Rem218Two.ext (by revert x y z; decide)

/-- `Rem218Two` satisfies condition ($\ast$). -/
theorem condStar : QuasiRack.CondStar Rem218Two := by
  rw [QuasiRack.condStar_iff]
  intro x y; apply funext; intro z
  simp only [Function.comp_apply, QuasiRack.leftMulIdem_apply]
  revert x y z; decide

/-- `Rem218Two` fails condition ($\ast\ast$) (at $x = 1, y = 2$). -/
theorem not_condDoubleStar : ¬ QuasiRack.CondDoubleStar Rem218Two := by
  rw [QuasiRack.condDoubleStar_iff]
  intro h; have h12 := h ⟨1⟩ ⟨2⟩; simp only [QuasiRack.leftMulIdem_apply] at h12; revert h12; decide
end Rem218Two

/-- Remark 2.18(2): ($\ast$) does not imply ($\ast\ast$). -/
theorem exists_condStar_not_condDoubleStar :
    ∃ (X : Type) (_ : Fintype X) (_ : QuasiRack X),
      QuasiRack.CondStar X ∧ ¬ QuasiRack.CondDoubleStar X :=
  ⟨Rem218Two, inferInstance, inferInstance, Rem218Two.condStar, Rem218Two.not_condDoubleStar⟩

/-- Explicit 3-element quasi rack of Remark 2.18(3) (`L_0 = ![0, 0, 2]`, `L_1 = L_2 = id`). -/
@[ext] structure Rem218Three where
  /-- Underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace Rem218Three
/-- Equivalence with `Fin 3`. -/
def equiv : Rem218Three ≃ Fin 3 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `Fintype` instance on `Rem218Three`. -/
instance instFintype : Fintype Rem218Three := Fintype.ofEquiv (Fin 3) equiv.symm

/-- Quasi rack instance on `Rem218Three` (`27` triples). -/
instance instQuasiRack : QuasiRack Rem218Three where
  act x y := ⟨if x.val = 0 ∧ y.val = 1 then 0 else y.val⟩
  self_distrib {x y z} := Rem218Three.ext (by revert x y z; decide)
  leftMulInv x y := ⟨if x.val = 0 ∧ y.val = 1 then 0 else y.val⟩
  isRelInv_leftMul x := ⟨funext fun y ↦ Rem218Three.ext (by revert x y; decide),
    funext fun y ↦ Rem218Three.ext (by revert x y; decide), rfl⟩
  leftMulIdem_comm x y := funext fun z ↦ Rem218Three.ext (by revert x y z; decide)

/-- `Rem218Three` satisfies condition ($\ast\ast\ast$). -/
theorem condTripleStar : QuasiRack.CondTripleStar Rem218Three := by
  rw [QuasiRack.condTripleStar_iff]; intro x; simp only [QuasiRack.leftMulIdem_apply]
  revert x; decide

/-- `Rem218Three` satisfies condition ($\ast\ast$). -/
theorem condDoubleStar : QuasiRack.CondDoubleStar Rem218Three :=
  QuasiRack.condDoubleStar_of_condTripleStar condTripleStar

/-- `Rem218Three` fails condition ($\ast$) (`L_{0 ◃ 2}^0 (1) = 1 ≠ 0 = L_0^0(L_2^0 1)`). -/
theorem not_condStar : ¬ QuasiRack.CondStar Rem218Three := by
  rw [QuasiRack.condStar_iff]
  intro h; have h02 := congrFun (h ⟨0⟩ ⟨2⟩) ⟨1⟩
  simp only [Function.comp_apply, QuasiRack.leftMulIdem_apply] at h02; revert h02; decide
end Rem218Three

/-- Remark 2.18(3): ($\ast\ast\ast$) (and hence ($\ast\ast$))
does not imply ($\ast$). -/
theorem exists_condTripleStar_not_condStar :
    ∃ (X : Type) (_ : Fintype X) (_ : QuasiRack X),
      QuasiRack.CondTripleStar X ∧ QuasiRack.CondDoubleStar X ∧ ¬ QuasiRack.CondStar X :=
  ⟨Rem218Three, inferInstance, inferInstance, Rem218Three.condTripleStar,
    Rem218Three.condDoubleStar, Rem218Three.not_condStar⟩

/-- Explicit 4-element quasi rack of Remark 2.19 (`L_0 = L_3 = const 0`, `L_1 = id`,
`L_2 = ![0, 1, 2, 0]`). -/
@[ext] structure Rem219Four where
  /-- Underlying index in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

namespace Rem219Four
/-- Equivalence with `Fin 4`. -/
def equiv : Rem219Four ≃ Fin 4 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `Fintype` instance on `Rem219Four`. -/
instance instFintype : Fintype Rem219Four := Fintype.ofEquiv (Fin 4) equiv.symm

/-- Binary operation of `Rem219Four`. -/
def op (x y : Fin 4) : Fin 4 :=
  match x with
  | 0 => 0
  | 1 => y
  | 2 => if y = 3 then 0 else y
  | 3 => 0

/-- Quasi rack instance on `Rem219Four` (`64` triples). -/
instance instQuasiRack : QuasiRack Rem219Four where
  act x y := ⟨op x.val y.val⟩
  self_distrib {x y z} := Rem219Four.ext (by revert x y z; decide)
  leftMulInv x y := ⟨op x.val y.val⟩
  isRelInv_leftMul x := ⟨funext fun y ↦ Rem219Four.ext (by revert x y; decide),
    funext fun y ↦ Rem219Four.ext (by revert x y; decide), rfl⟩
  leftMulIdem_comm x y := funext fun z ↦ Rem219Four.ext (by revert x y z; decide)

/-- The derived map of `Rem219Four` satisfies the YBE (`64` triples). -/
theorem isYBESolution_derivedMap : IsYBESolution (QuasiRack.derivedMap Rem219Four) := by
  rw [isYBESolution_iff_forall]
  intro x y z
  simp only [map12_apply, map23_apply, QuasiRack.derivedMap_apply, QuasiRack.leftMulIdem_apply]
  revert x y z; decide

/-- The derived map of `Rem219Four` is quasi non-degenerate. -/
theorem isQuasiNondegenerate_derivedMap :
    IsQuasiNondegenerate (QuasiRack.derivedMap Rem219Four) :=
  QuasiRack.derivedMap_quasiNondegenerate_of_isYBESolution isYBESolution_derivedMap

/-- `Rem219Four` fails ($\ast$), ($\ast\ast$), and ($\ast\ast\ast$). -/
theorem not_conds :
    ¬ QuasiRack.CondStar Rem219Four ∧
    ¬ QuasiRack.CondDoubleStar Rem219Four ∧
    ¬ QuasiRack.CondTripleStar Rem219Four := by
  refine ⟨?_, ?_, ?_⟩
  · rw [QuasiRack.condStar_iff]
    intro h
    have h2 : ¬ ∀ x y z : Rem219Four,
        (x ◃ y) ◃ QuasiRack.leftMulInv (x ◃ y) z =
          x ◃ QuasiRack.leftMulInv x (y ◃ QuasiRack.leftMulInv y z) := by decide
    exact h2 fun x y z ↦ by
      simpa only [Function.comp_apply, QuasiRack.leftMulIdem_apply] using congrFun (h x y) z
  · rw [QuasiRack.condDoubleStar_iff]
    intro h
    have h2 : ¬ ∀ x y : Rem219Four, y ◃ x = (x ◃ QuasiRack.leftMulInv x y) ◃ x := by decide
    exact h2 fun x y ↦ by simpa only [QuasiRack.leftMulIdem_apply] using h x y
  · rw [QuasiRack.condTripleStar_iff]
    intro h; have h0 := h ⟨3⟩; simp only [QuasiRack.leftMulIdem_apply] at h0; revert h0; decide
end Rem219Four

/-- Remark 2.19: there exists a quasi rack failing ($\ast$), ($\ast\ast$), and ($\ast\ast\ast$)
whose derived map is nevertheless a quasi non-degenerate YBE solution. -/
theorem exists_isYBESolution_derivedMap_not_conds :
    ∃ (X : Type) (_ : Fintype X) (_ : QuasiRack X),
      IsQuasiNondegenerate (QuasiRack.derivedMap X) ∧
      ¬ QuasiRack.CondStar X ∧ ¬ QuasiRack.CondDoubleStar X ∧ ¬ QuasiRack.CondTripleStar X :=
  ⟨Rem219Four, inferInstance, inferInstance, Rem219Four.isQuasiNondegenerate_derivedMap,
    Rem219Four.not_conds⟩

/-! ### 3. Remark 2.20 and Corollary 2.21 -/

namespace QuasiRack
section RemarkAndCor
variable {X : Type*} [QuasiRack X]

/-- Remark 2.20: under ($\ast\ast$), the shelf operation coincides with the derived shelf
operation $x \triangleright y = \lambda_x(\rho_{\lambda_y^-(x)}(y))$ of `derivedMap X`. -/
theorem act_eq_derivedShelfOp_of_condDoubleStar (h : CondDoubleStar X) (x y : X) :
    x ◃ y = derivedShelfOp (derivedMap X) x y := by
  have hinv : Function.relInv (leftMulIdem y) = leftMulIdem y :=
    (Function.IsRelInv.of_idem (leftMulIdem_idem y)).eq_relInv.symm
  rw [derivedShelfOp_apply, ybeLeft_derivedMap, ybeRight_derivedMap, ybeLeft_derivedMap, hinv,
    Shelf.leftMul_apply, ← (condDoubleStar_iff X).mp h y x, idem_act_self]

/-- Remark 2.20: under ($\ast$) and ($\ast\ast\ast$) (indeed under ($\ast\ast\ast$) alone), the
shelf operation coincides with `derivedShelfOp (derivedMap X)`. -/
theorem act_eq_derivedShelfOp_of_condTripleStar (h : CondTripleStar X) (x y : X) :
    x ◃ y = derivedShelfOp (derivedMap X) x y :=
  act_eq_derivedShelfOp_of_condDoubleStar (condDoubleStar_of_condTripleStar h) x y

/-- Corollary 2.21: the derived map `derivedMap X` of a quasi rack is a left non-degenerate YBE
solution if and only if every $L_x$ is bijective (i.e., $X$ is a rack) and
`derivedMap X (x, y) = (y, y ◃ x)`. -/
theorem isYBESolution_and_isLeftNondegenerate_derivedMap_iff :
    (IsYBESolution (derivedMap X) ∧ IsLeftNondegenerate (derivedMap X)) ↔
      (∀ x : X, Function.Bijective (Shelf.leftMul x)) ∧
        ∀ x y : X, derivedMap X (x, y) = (y, y ◃ x) := by
  constructor
  · rintro ⟨_, hL⟩
    have hidem : ∀ x : X, leftMulIdem x = id := fun x ↦ funext fun y ↦ by
      have hLx := hL x
      rw [ybeLeft_derivedMap] at hLx
      exact hLx.1 (idem_idem_apply x y)
    refine ⟨fun x ↦ Function.bijective_iff_has_inverse.mpr ⟨QuasiRack.leftMulInv x,
      fun y ↦ by
        change (QuasiRack.leftMulInv x ∘ Shelf.leftMul x) y = y
        rw [← leftMulIdem_eq_inv_comp, hidem x]; rfl,
      fun y ↦ by
        rw [Shelf.leftMul_apply, ← leftMulIdem_apply, hidem x]; rfl⟩,
      fun x y ↦ by rw [derivedMap_apply, hidem x, id_eq]⟩
  · rintro ⟨hbij, hform⟩
    have hsol : derivedMap X = fun p ↦ (p.2, p.2 ◃ p.1) :=
      funext fun ⟨x, y⟩ ↦ hform x y
    refine ⟨?_, ?_⟩
    · rw [isYBESolution_iff_forall]
      intro x y z
      simp only [map12_apply, map23_apply, hsol]
      exact Prod.ext rfl (Prod.ext rfl Shelf.self_distrib)
    · rw [isLeftNondegenerate_iff]
      intro x
      have hLx : ybeLeft (derivedMap X) x = id := funext fun y ↦ by
        rw [ybeLeft_apply, hform x y]; rfl
      rw [hLx]; exact Function.bijective_id

/-- Bundled rack form of Corollary 2.21: `derivedMap X` is a left non-degenerate YBE solution if
and only if `X` admits a `Rack` structure extending its `Shelf` structure and
`derivedMap X (x, y) = (y, y ◃ x)`. -/
theorem isYBESolution_and_isLeftNondegenerate_derivedMap_iff_rack :
    (IsYBESolution (derivedMap X) ∧ IsLeftNondegenerate (derivedMap X)) ↔
      (∃ inst : Rack X, inst.toShelf = ‹QuasiRack X›.toShelf) ∧
        ∀ x y : X, derivedMap X (x, y) = (y, y ◃ x) := by
  rw [isYBESolution_and_isLeftNondegenerate_derivedMap_iff]
  refine and_congr_left fun _ ↦ ⟨fun hbij ↦ ?_, fun ⟨inst, hto⟩ x ↦ ?_⟩
  · have hidem : ∀ x : X, leftMulIdem x = id := fun x ↦ funext fun y ↦
      (hbij x).1 (by
        change (Shelf.leftMul x ∘ leftMulIdem x) y = Shelf.leftMul x y
        rw [leftMul_comp_idem])
    refine ⟨{ toShelf := ‹QuasiRack X›.toShelf
              invAct := QuasiRack.leftMulInv
              left_inv := fun x y ↦ by
                change (QuasiRack.leftMulInv x ∘ Shelf.leftMul x) y = y
                rw [← leftMulIdem_eq_inv_comp, hidem x]; rfl
              right_inv := fun x y ↦ by
                rw [← leftMulIdem_apply, hidem x]; rfl }, rfl⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨inst.invAct x, fun y ↦ ?_, fun y ↦ ?_⟩
    · have hact : x ◃ y = @Shelf.act X inst.toShelf x y := by rw [hto]
      rw [Shelf.leftMul_apply, hact]; exact inst.left_inv x y
    · have hact : x ◃ inst.invAct x y = @Shelf.act X inst.toShelf x (inst.invAct x y) := by
        rw [hto]
      rw [Shelf.leftMul_apply, hact]; exact inst.right_inv x y

end RemarkAndCor
end QuasiRack

end Papers.arxiv_2512_04215
