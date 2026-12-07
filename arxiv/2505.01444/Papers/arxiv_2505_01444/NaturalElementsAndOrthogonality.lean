module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_01444.SimpleIdealsAndOrthogonality
public import PaperLib.Algebra.EvolutionAlgebra.NaturalVector
public import Mathlib.Data.Set.Card
public import Mathlib.Order.SupIndep

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Natural Elements, Separating Bases, and Orthogonal Idempotent Families

This module formalizes the middle part of Section 4.2 (`main.tex` lines 1070–1104) of Alejandro
González Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`) under
standard Lean axioms: coherent choices of minimal elements and socle dimension bounds, separating
bases, natural elements and idempotents, and orthogonal minimal and natural idempotent families.

## Main declarations

- **Coherent choices and socle bounds**: `MinId`, `MinIdSet`, `IsCoherentChoice`,
  `coherentChoiceSpan`, `socle_eq_iSup_minId`, `socle_eq_iSup_tidSpan_of_isCoherentChoice`,
  `prop82CounterAlg`, `prop82CounterIdeal`, `finrank_socle_prop82CounterAlg`,
  `prop82CounterAlg_not_bound`, `iSupIndep_minId_of_isSemiprimeAlg`,
  `card_nonLinear_minId_le_of_iSupIndep`, `card_nonLinear_minId_le_of_isSemiprimeAlg`.
- **Basis separation, natural elements, and orthogonal families**: `BasisSeparates`,
  `basisSeparates_iff_disjoint_support`, `IsNaturalElement`, `IsNaturalIdempotent`,
  `isNaturalElement_of_basis`, `IsNaturalElement.ne_zero`, `not_isNaturalElement_zero`,
  `leftMulRange`, `rightMulRange`, `leftRightMulRange`, `rightLeftMulRange`,
  `isMinimalIdempotent_of_isNaturalIdempotent`,
  `exists_smul_self_isMinimalIdempotent_of_mul_mem_span`,
  `prop85NotNaturalAlg_witness`, `isNonzeroIdempotent_add_of_isMinimalIdempotent_ne`,
  `mem_span_compl_and_basisSeparates_of_isMinimalIdempotent`,
  `mem_iInter_span_compl_of_naturalIdempotents`,
  `algSpan_eq_span_and_isEvolutionIdeal_of_naturalIdempotents`,
  `algSpan_eq_span_and_isEvolutionSubalgebra_of_minimalIdempotents`,
  `minimalIdempotents_algSpan_ne_tidSpan_witness`.

## Source correspondence

`main.tex`, Section 4.2 (lines 1070–1104): Def 81 & Prop
82 L1070–1078 (`MinId`, `IsCoherentChoice`, `prop82CounterAlg`,
`iSupIndep_minId_of_isSemiprimeAlg`, `card_nonLinear_minId_le_of_isSemiprimeAlg`); Defs
83–84 & Prop 85 L1080–1098 (`BasisSeparates`, `IsNaturalElement`,
`IsNaturalIdempotent`, `isMinimalIdempotent_of_isNaturalIdempotent`,
`exists_smul_self_isMinimalIdempotent_of_mul_mem_span`); discussion L1100–1104
(`isNonzeroIdempotent_add_of_isMinimalIdempotent_ne`,
`mem_span_compl_and_basisSeparates_of_isMinimalIdempotent`,
`mem_iInter_span_compl_of_naturalIdempotents`,
`algSpan_eq_span_and_isEvolutionIdeal_of_naturalIdempotents`,
`algSpan_eq_span_and_isEvolutionSubalgebra_of_minimalIdempotents`). Note: lines 1106–1129
(`elemDim`, Defs 86–87, and Theorem 88) continue in
`Papers.arxiv_2505_01444.OrthogonalBipartiteBases`.

## Formalization notes

- Definition 83 (lines 1080–1082): writes `B = C ∪ D` without explicitly requiring
  `C ∩ D = ∅`; the disjointness condition `Disjoint C D` is required for separation (as used in
  line 1100 where `D = B \ {e₁}`) and makes `BasisSeparates b c d` equivalent to disjoint basis
  supports (`basisSeparates_iff_disjoint_support`).
- Proposition 82 (lines 1072–1078): pairwise trivial intersections `I ∩ J = ⊥` among
  distinct minimal ideals do not imply supremum independence (`iSupIndep`), so the dimension bound
  `#(non-linear minimal ideals) ≤ dim(soc(A)) - dim(span(range f))` fails in general even for
  finite-dimensional commutative associative algebras. On the 6D commutative associative `ℚ`-algebra
  `prop82CounterAlg = ℚ[i] ⋉ (ℚ[i] ⊕ ℚ[i])`, `dim(soc(A)) = 4` while infinitely many 2D minimal
  ideals satisfy `∃ a, a * f I ∉ ℚ ∙ f I` for every coherent choice `f`
  (`prop82CounterAlg_not_bound`). Supremum independence of minimal ideals holds under
  semiprimeness (`iSupIndep_minId_of_isSemiprimeAlg`), yielding the sharp repaired bound
  (`card_nonLinear_minId_le_of_isSemiprimeAlg`).
- Note on Proposition 85 (lines 1090–1092): an idempotent `a ≠ 0` satisfying `A a = K a`
  is a minimal idempotent but need not be natural over fields of characteristic `2`
  (`prop85NotNaturalAlg_witness` over `ZMod 2`).
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 1. Coherent choices of minimal elements and socle dimension bounds -/

section CoherentChoices

section CoherentDefs

section MinIdDefs

variable (K A : Type*) [Semiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- The subtype of all minimal two-sided ideals of `A`. -/
abbrev MinId : Type _ :=
  {I : Submodule K A // IsMinimalIdeal K I}

/-- The set of all minimal two-sided ideals of `A`. -/
def MinIdSet : Set (Submodule K A) :=
  {I | IsMinimalIdeal K I}

theorem minIdSet_def :
    MinIdSet K A = {I : Submodule K A | IsMinimalIdeal K I} := by rfl

@[simp, grind =] theorem mem_minIdSet_iff
    {I : Submodule K A} : I ∈ MinIdSet K A ↔ IsMinimalIdeal K I := Iff.rfl

end MinIdDefs

variable (K : Type*) {A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- A function `f : MinId K A → A` is a coherent choice of minimal elements if each `f I`
generates the minimal two-sided ideal `I`. -/
def IsCoherentChoice (f : MinId K A → A) : Prop :=
  ∀ I : MinId K A, tidSpan K {f I} = I.1

theorem isCoherentChoice_def (f : MinId K A → A) :
    IsCoherentChoice K f = (∀ I : MinId K A, tidSpan K {f I} = I.1) := by rfl

@[grind =] theorem isCoherentChoice_iff (f : MinId K A → A) :
    IsCoherentChoice K f ↔ ∀ I : MinId K A, tidSpan K {f I} = I.1 := Iff.rfl

/-- The `K`-linear subspace spanned by the range of a choice `f : MinId K A → A`. -/
def coherentChoiceSpan (f : MinId K A → A) : Submodule K A :=
  Submodule.span K (Set.range f)

theorem coherentChoiceSpan_def (f : MinId K A → A) :
    coherentChoiceSpan K f = Submodule.span K (Set.range f) := by rfl

variable {K}

theorem IsCoherentChoice.mem {f : MinId K A → A} (hf : IsCoherentChoice K f) (I : MinId K A) :
    f I ∈ I.1 := by
  rw [← hf I]; exact mem_tidSpan_of_mem (Set.mem_singleton (f I))

theorem IsCoherentChoice.ne_zero {f : MinId K A → A} (hf : IsCoherentChoice K f)
    (I : MinId K A) : f I ≠ 0 := by
  intro h0
  apply ((isMinimalIdeal_iff K _).mp I.2).1
  rw [← hf I, h0, tidSpan_singleton_zero]

theorem IsCoherentChoice.injective {f : MinId K A → A} (hf : IsCoherentChoice K f) :
    Function.Injective f := fun I J h ↦ by
  apply Subtype.ext
  rw [← hf I, ← hf J, h]

end CoherentDefs

section SocleDecomp

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

theorem IsCoherentChoice.le_socle {f : MinId K A → A} (hf : IsCoherentChoice K f) :
    coherentChoiceSpan K f ≤ socle K A := by
  rw [coherentChoiceSpan_def, Submodule.span_le]
  rintro _ ⟨I, rfl⟩
  exact le_socle_of_isMinimalIdeal I.2 (hf.mem I)

/-- The socle of `A` equals the supremum over `MinId K A`. -/
theorem socle_eq_iSup_minId : socle K A = ⨆ I : MinId K A, I.1 := by
  refine le_antisymm ?_ (iSup_le fun I ↦ le_socle_of_isMinimalIdeal I.2)
  rw [socle_def]
  exact iSup₂_le fun I hI ↦ le_iSup (fun J : MinId K A ↦ J.1) ⟨I, hI⟩

/-- For every coherent choice `f` of minimal elements, the socle of `A` equals the supremum of
the two-sided ideals generated by `f I`. -/
theorem socle_eq_iSup_tidSpan_of_isCoherentChoice {f : MinId K A → A}
    (hf : IsCoherentChoice K f) : socle K A = ⨆ I : MinId K A, tidSpan K {f I} := by
  rw [socle_eq_iSup_minId]
  exact iSup_congr fun I ↦ (hf I).symm

end SocleDecomp

section Prop82Counterexample

private def qIMul (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private lemma qIMul_one_mul (z : ℚ × ℚ) : qIMul (1, 0) z = z := by
  ext <;> simp [qIMul]

private lemma qIMul_inv_mul {z : ℚ × ℚ} (hz : z ≠ 0) :
    qIMul (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2)) z = (1, 0) := by
  have hd : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := fun h ↦ hz <| Prod.ext
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1)))
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2)))
  ext <;> simp only [qIMul]
  · field_simp [hd]; ring
  · field_simp [hd]; ring

private lemma qIMul_assoc (z w u : ℚ × ℚ) : qIMul (qIMul z w) u = qIMul z (qIMul w u) := by
  ext <;> simp only [qIMul] <;> ring

private lemma qIMul_comm (z w : ℚ × ℚ) : qIMul z w = qIMul w z := by
  ext <;> simp only [qIMul] <;> ring

private lemma qIMul_smul_right (r : ℚ) (z w : ℚ × ℚ) : qIMul z (r • w) = r • qIMul z w := by
  ext <;> simp only [qIMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- 6D commutative associative `ℚ`-algebra `ℚ[i] ⋉ (ℚ[i] ⊕ ℚ[i])` refuting the general
dimension bound without supremum independence. -/
@[ext] structure prop82CounterAlg : Type where
  /-- Base `ℚ[i]` coordinate. -/
  z : ℚ × ℚ
  /-- First module `ℚ[i]` coordinate. -/
  u : ℚ × ℚ
  /-- Second module `ℚ[i]` coordinate. -/
  v : ℚ × ℚ

instance : Zero prop82CounterAlg where
  zero := ⟨(0, 0), (0, 0), (0, 0)⟩

instance : Add prop82CounterAlg where
  add x y := ⟨x.z + y.z, x.u + y.u, x.v + y.v⟩

instance : Neg prop82CounterAlg where
  neg x := ⟨-x.z, -x.u, -x.v⟩

instance : Sub prop82CounterAlg where
  sub x y := ⟨x.z - y.z, x.u - y.u, x.v - y.v⟩

instance : Mul prop82CounterAlg where
  mul x y :=
    ⟨(x.z.1 * y.z.1 - x.z.2 * y.z.2, x.z.1 * y.z.2 + x.z.2 * y.z.1),
     (x.z.1 * y.u.1 - x.z.2 * y.u.2, x.z.1 * y.u.2 + x.z.2 * y.u.1) +
       (y.z.1 * x.u.1 - y.z.2 * x.u.2, y.z.1 * x.u.2 + y.z.2 * x.u.1),
     (x.z.1 * y.v.1 - x.z.2 * y.v.2, x.z.1 * y.v.2 + x.z.2 * y.v.1) +
       (y.z.1 * x.v.1 - y.z.2 * x.v.2, y.z.1 * x.v.2 + y.z.2 * x.v.1)⟩

instance : SMul ℚ prop82CounterAlg where
  smul r x := ⟨r • x.z, r • x.u, r • x.v⟩

@[simp] private lemma prop82CounterAlg_zero_z : (0 : prop82CounterAlg).z = 0 := rfl
@[simp] private lemma prop82CounterAlg_zero_u : (0 : prop82CounterAlg).u = 0 := rfl
@[simp] private lemma prop82CounterAlg_zero_v : (0 : prop82CounterAlg).v = 0 := rfl
@[simp] private lemma prop82CounterAlg_add_z (x y : prop82CounterAlg) :
    (x + y).z = x.z + y.z := rfl
@[simp] private lemma prop82CounterAlg_add_u (x y : prop82CounterAlg) :
    (x + y).u = x.u + y.u := rfl
@[simp] private lemma prop82CounterAlg_add_v (x y : prop82CounterAlg) :
    (x + y).v = x.v + y.v := rfl
@[simp] private lemma prop82CounterAlg_neg_z (x : prop82CounterAlg) : (-x).z = -x.z := rfl
@[simp] private lemma prop82CounterAlg_neg_u (x : prop82CounterAlg) : (-x).u = -x.u := rfl
@[simp] private lemma prop82CounterAlg_neg_v (x : prop82CounterAlg) : (-x).v = -x.v := rfl
@[simp] private lemma prop82CounterAlg_sub_z (x y : prop82CounterAlg) :
    (x - y).z = x.z - y.z := rfl
@[simp] private lemma prop82CounterAlg_sub_u (x y : prop82CounterAlg) :
    (x - y).u = x.u - y.u := rfl
@[simp] private lemma prop82CounterAlg_sub_v (x y : prop82CounterAlg) :
    (x - y).v = x.v - y.v := rfl
@[simp] private lemma prop82CounterAlg_smul_z (r : ℚ) (x : prop82CounterAlg) :
    (r • x).z = r • x.z := rfl
@[simp] private lemma prop82CounterAlg_smul_u (r : ℚ) (x : prop82CounterAlg) :
    (r • x).u = r • x.u := rfl
@[simp] private lemma prop82CounterAlg_smul_v (r : ℚ) (x : prop82CounterAlg) :
    (r • x).v = r • x.v := rfl
@[simp] private lemma prop82CounterAlg_mul_z (x y : prop82CounterAlg) :
    (x * y).z = qIMul x.z y.z := rfl
@[simp] private lemma prop82CounterAlg_mul_u (x y : prop82CounterAlg) :
    (x * y).u = qIMul x.z y.u + qIMul y.z x.u := rfl
@[simp] private lemma prop82CounterAlg_mul_v (x y : prop82CounterAlg) :
    (x * y).v = qIMul x.z y.v + qIMul y.z x.v := rfl

instance : AddCommGroup prop82CounterAlg where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext <;> simp
  zsmul := zsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : NonUnitalCommRing prop82CounterAlg where
  left_distrib x y z := by ext <;> simp [qIMul] <;> ring
  right_distrib x y z := by ext <;> simp [qIMul] <;> ring
  zero_mul x := by ext <;> simp [qIMul]
  mul_zero x := by ext <;> simp [qIMul]
  mul_assoc x y z := by ext <;> simp [qIMul] <;> ring
  mul_comm x y := by ext <;> simp [qIMul] <;> ring

instance : Module ℚ prop82CounterAlg where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

instance : IsScalarTower ℚ prop82CounterAlg prop82CounterAlg where
  smul_assoc r x y := by ext <;> simp [qIMul] <;> ring

instance : SMulCommClass ℚ prop82CounterAlg prop82CounterAlg where
  smul_comm r x y := by ext <;> simp [qIMul] <;> ring

theorem isAssociativeAlg_prop82CounterAlg : IsAssociativeAlg prop82CounterAlg := by
  rw [isAssociativeAlg_def]; exact mul_assoc

theorem isCommutativeAlg_prop82CounterAlg : IsCommutativeAlg prop82CounterAlg := by
  rw [isCommutativeAlg_def]; exact mul_comm

theorem finrank_prop82CounterAlg : Module.finrank ℚ prop82CounterAlg = 6 := by
  let e : prop82CounterAlg ≃ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) :=
    { toFun := fun x ↦ (x.z, x.u, x.v)
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  simp only [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Minimal 2D ideal `{(0, x, (q : ℚ) • x) | x : ℚ × ℚ}` in `prop82CounterAlg`. -/
def prop82CounterIdeal (q : Fin 5) : Submodule ℚ prop82CounterAlg where
  carrier := {w | w.z = 0 ∧ w.v = (q : ℚ) • w.u}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2, smul_add]⟩
  zero_mem' := ⟨rfl, (smul_zero _).symm⟩
  smul_mem' r {a} ha := ⟨by simp [ha.1], by
    simp only [prop82CounterAlg_smul_v, prop82CounterAlg_smul_u]
    rw [ha.2, smul_comm]⟩

@[grind =] theorem mem_prop82CounterIdeal_iff (q : Fin 5) {w : prop82CounterAlg} :
    w ∈ prop82CounterIdeal q ↔ w.z = 0 ∧ w.v = (q : ℚ) • w.u := Iff.rfl

theorem prop82CounterIdeal_injective : Function.Injective prop82CounterIdeal := by
  intro p q hpq
  let w : prop82CounterAlg := ⟨(0, 0), (1, 0), ((p : ℚ), 0)⟩
  have hw : w ∈ prop82CounterIdeal p := ⟨rfl, by ext <;> simp [w]⟩
  rw [hpq] at hw
  have h1 : (p : ℚ) = (q : ℚ) := by simpa [w] using congrArg Prod.fst hw.2
  exact Fin.ext (by exact_mod_cast h1)

theorem isMinimalIdeal_prop82CounterIdeal (q : Fin 5) :
    IsMinimalIdeal ℚ (prop82CounterIdeal q) := by
  rw [isMinimalIdeal_iff]
  refine ⟨fun hbot ↦ ?_, ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩, fun J hJ hJne hJI ↦
    le_antisymm hJI fun y hy ↦ ?_⟩
  · have hm : (⟨(0, 0), (1, 0), ((q : ℚ), 0)⟩ : prop82CounterAlg) ∈ prop82CounterIdeal q :=
      ⟨rfl, by ext <;> simp⟩
    rw [hbot, Submodule.mem_bot] at hm
    have h0 := congrArg (fun x : prop82CounterAlg ↦ x.u.1) hm
    simp at h0
  · rw [mem_prop82CounterIdeal_iff] at hx ⊢
    refine ⟨by simp [hx.1, qIMul], ?_⟩
    rw [prop82CounterAlg_mul_v, prop82CounterAlg_mul_u, hx.1, hx.2]
    ext <;> simp [qIMul] <;> ring
  · rw [mem_prop82CounterIdeal_iff] at hx ⊢
    refine ⟨by simp [hx.1, qIMul], ?_⟩
    rw [prop82CounterAlg_mul_v, prop82CounterAlg_mul_u, hx.1, hx.2]
    ext <;> simp [qIMul] <;> ring
  · have hex : ∃ w ∈ J, w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hJne (le_bot_iff.mp fun u hu ↦ (Submodule.mem_bot ℚ).mpr (hall u hu))
    obtain ⟨w, hwJ, hw0⟩ := hex
    obtain ⟨hw1, hw2⟩ := (mem_prop82CounterIdeal_iff q).mp (hJI hwJ)
    obtain ⟨hy1, hy2⟩ := (mem_prop82CounterIdeal_iff q).mp hy
    have hwu : w.u ≠ 0 := fun h ↦ hw0 (by ext <;> simp_all)
    let zInv : ℚ × ℚ :=
      (w.u.1 / (w.u.1 ^ 2 + w.u.2 ^ 2), -w.u.2 / (w.u.1 ^ 2 + w.u.2 ^ 2))
    let a : prop82CounterAlg := ⟨qIMul y.u zInv, (0, 0), (0, 0)⟩
    have hfst : qIMul a.z w.u = y.u := by
      dsimp only [a]; rw [qIMul_assoc, qIMul_inv_mul hwu, qIMul_comm, qIMul_one_mul]
    have hmul : a * w = y := prop82CounterAlg.ext
      (by simp [a, hw1, hy1, qIMul])
      (by
        rw [prop82CounterAlg_mul_u, hw1]
        change qIMul a.z w.u + qIMul (0, 0) (0, 0) = y.u
        rw [hfst]
        simp [qIMul])
      (by
        rw [prop82CounterAlg_mul_v, hw1, hw2, hy2]
        change qIMul a.z ((q : ℚ) • w.u) + qIMul (0, 0) (0, 0) = (q : ℚ) • y.u
        rw [qIMul_smul_right, hfst]
        simp [qIMul])
    exact hmul ▸ hJ.1 a w hwJ

private def prop82SocleIdeal : Submodule ℚ prop82CounterAlg where
  carrier := {w | w.z = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, prop82CounterAlg_add_z]; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r {a} ha := by
    simp only [Set.mem_ofPred_eq, prop82CounterAlg_smul_z]; rw [ha, smul_zero]

private lemma mem_prop82SocleIdeal_iff {w : prop82CounterAlg} :
    w ∈ prop82SocleIdeal ↔ w.z = 0 := Iff.rfl

private lemma socle_prop82CounterAlg_eq : socle ℚ prop82CounterAlg = prop82SocleIdeal := by
  refine le_antisymm ?_ ?_
  · rw [socle_eq_iSup_minId]
    refine iSup_le fun I x hx ↦ ?_
    have hI := (isMinimalIdeal_iff ℚ _).mp I.2
    by_contra hx1
    rw [mem_prop82SocleIdeal_iff] at hx1
    let zInv : ℚ × ℚ :=
      (x.z.1 / (x.z.1 ^ 2 + x.z.2 ^ 2), -x.z.2 / (x.z.1 ^ 2 + x.z.2 ^ 2))
    have hM_le : prop82SocleIdeal ≤ I.1 := fun y hy ↦ by
      rw [mem_prop82SocleIdeal_iff] at hy
      let b : prop82CounterAlg := ⟨(0, 0), qIMul y.u zInv, qIMul y.v zInv⟩
      have hu : qIMul x.z (qIMul y.u zInv) = y.u := by
        rw [← qIMul_assoc, qIMul_comm x.z y.u, qIMul_assoc, qIMul_comm x.z zInv,
          qIMul_inv_mul hx1, qIMul_comm, qIMul_one_mul]
      have hv : qIMul x.z (qIMul y.v zInv) = y.v := by
        rw [← qIMul_assoc, qIMul_comm x.z y.v, qIMul_assoc, qIMul_comm x.z zInv,
          qIMul_inv_mul hx1, qIMul_comm, qIMul_one_mul]
      have hmul : x * b = y := prop82CounterAlg.ext
        (by simp [b, hy, qIMul])
        (by
          rw [prop82CounterAlg_mul_u]
          change qIMul x.z (qIMul y.u zInv) + qIMul (0, 0) x.u = y.u
          rw [hu]; simp [qIMul])
        (by
          rw [prop82CounterAlg_mul_v]
          change qIMul x.z (qIMul y.v zInv) + qIMul (0, 0) x.v = y.v
          rw [hv]; simp [qIMul])
      exact hmul ▸ hI.2.1.2 x hx b
    have hM_ne : prop82SocleIdeal ≠ ⊥ := fun hbot ↦ by
      have hm : (⟨(0, 0), (1, 0), (0, 0)⟩ : prop82CounterAlg) ∈ prop82SocleIdeal := rfl
      rw [hbot, Submodule.mem_bot] at hm
      have h0 := congrArg (fun x : prop82CounterAlg ↦ x.u.1) hm
      simp at h0
    have hM_eq := hI.2.2 prop82SocleIdeal
      ⟨fun a u hu ↦ by rw [mem_prop82SocleIdeal_iff] at hu ⊢; simp [hu, qIMul],
       fun u hu a ↦ by rw [mem_prop82SocleIdeal_iff] at hu ⊢; simp [hu, qIMul]⟩
      hM_ne hM_le
    exact hx1 (mem_prop82SocleIdeal_iff.mp (hM_eq ▸ hx))
  · intro x hx
    rw [mem_prop82SocleIdeal_iff] at hx
    let x₀ : prop82CounterAlg := ⟨(0, 0), x.u - x.v, (0, 0)⟩
    let x₁ : prop82CounterAlg := ⟨(0, 0), x.v, x.v⟩
    have hx₀ : x₀ ∈ prop82CounterIdeal 0 := ⟨rfl, by ext <;> simp [x₀]⟩
    have hx₁ : x₁ ∈ prop82CounterIdeal 1 := ⟨rfl, by ext <;> simp [x₁]⟩
    have hx_sum : x = x₀ + x₁ := prop82CounterAlg.ext
      (by ext <;> simp [hx, x₀, x₁]) (by simp [x₀, x₁]) (by simp [x₀, x₁])
    rw [hx_sum]
    exact Submodule.add_mem _
      (le_socle_of_isMinimalIdeal (isMinimalIdeal_prop82CounterIdeal 0) hx₀)
      (le_socle_of_isMinimalIdeal (isMinimalIdeal_prop82CounterIdeal 1) hx₁)

theorem finrank_socle_prop82CounterAlg :
    Module.finrank ℚ (socle ℚ prop82CounterAlg) = 4 := by
  rw [socle_prop82CounterAlg_eq]
  let e : ↥prop82SocleIdeal ≃ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
    { toFun := fun x ↦ (x.1.u, x.1.v)
      invFun := fun p ↦ ⟨⟨(0, 0), p.1, p.2⟩, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <|
        prop82CounterAlg.ext (by simp [mem_prop82SocleIdeal_iff.mp hx]) rfl rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

theorem prop82CounterAlg_not_bound (f : MinId ℚ prop82CounterAlg → prop82CounterAlg)
    (hf : IsCoherentChoice ℚ f) :
    let T : Finset (MinId ℚ prop82CounterAlg) :=
      Finset.univ.image fun q : Fin 5 ↦
        ⟨prop82CounterIdeal q, isMinimalIdeal_prop82CounterIdeal q⟩
    T.card = 5 ∧ (∀ I ∈ T, ∃ a : prop82CounterAlg, a * f I ∉ ℚ ∙ f I) ∧
      Module.finrank ℚ (socle ℚ prop82CounterAlg) -
        Module.finrank ℚ (coherentChoiceSpan ℚ f) < T.card := by
  intro T
  have hT_card : T.card = 5 := by
    rw [Finset.card_image_of_injective _ fun p q h ↦
      prop82CounterIdeal_injective (congrArg Subtype.val h), Finset.card_univ, Fintype.card_fin]
  refine ⟨hT_card, fun I _ ↦ ?_, ?_⟩
  · let a : prop82CounterAlg := ⟨(0, 1), (0, 0), (0, 0)⟩
    refine ⟨a, fun hmem ↦ ?_⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hI1 : (f I).z = 0 :=
      mem_prop82SocleIdeal_iff.mp (socle_prop82CounterAlg_eq ▸ hf.le_socle (Submodule.subset_span
        ⟨I, rfl⟩))
    have hmul_u : qIMul (0, 1) (f I).u = r • (f I).u := by
      have h := congrArg prop82CounterAlg.u hr
      simpa [a, hI1, qIMul] using h.symm
    have hmul_v : qIMul (0, 1) (f I).v = r • (f I).v := by
      have h := congrArg prop82CounterAlg.v hr
      simpa [a, hI1, qIMul] using h.symm
    have hzero_pair : ∀ p : ℚ × ℚ, qIMul (0, 1) p = r • p → p = 0 := fun p hp ↦ by
      have h0 : -p.2 = r * p.1 := by simpa [qIMul] using congrArg Prod.fst hp
      have h1 : p.1 = r * p.2 := by simpa [qIMul] using congrArg Prod.snd hp
      have hp1 : (1 + r ^ 2) * p.1 = 0 := by linear_combination h1 - r * h0
      have hp2 : (1 + r ^ 2) * p.2 = 0 := by linear_combination -h0 - r * h1
      have hpos : (1 : ℚ) + r ^ 2 ≠ 0 := by nlinarith [sq_nonneg r]
      exact Prod.ext ((mul_eq_zero.mp hp1).resolve_left hpos)
        ((mul_eq_zero.mp hp2).resolve_left hpos)
    exact hf.ne_zero I <| prop82CounterAlg.ext (by simp [hI1])
      (hzero_pair _ hmul_u) (hzero_pair _ hmul_v)
  · rw [finrank_socle_prop82CounterAlg, hT_card]; omega

end Prop82Counterexample

section Prop82Repaired

private lemma disjoint_of_ne_minId {K A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] {I J : MinId K A} (hIJ : I ≠ J) : Disjoint I.1 J.1 := by
  rw [disjoint_iff]
  by_contra hne
  have hI := (isMinimalIdeal_iff K _).mp I.2
  have hJ := (isMinimalIdeal_iff K _).mp J.2
  have hinf_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (I.1 ⊓ J.1) :=
    ⟨fun a x hx ↦ ⟨hI.2.1.1 a x hx.1, hJ.2.1.1 a x hx.2⟩,
     fun x hx a ↦ ⟨hI.2.1.2 x hx.1 a, hJ.2.1.2 x hx.2 a⟩⟩
  have hI_eq : I.1 ⊓ J.1 = I.1 := hI.2.2 (I.1 ⊓ J.1) hinf_id hne inf_le_left
  have hJ_eq : I.1 ⊓ J.1 = J.1 := hJ.2.2 (I.1 ⊓ J.1) hinf_id hne inf_le_right
  exact hIJ (Subtype.ext (hI_eq.symm.trans hJ_eq))

/-- In any semiprime `K`-algebra `A`, the family of all minimal two-sided ideals is supremum
independent (`iSupIndep`). -/
theorem iSupIndep_minId_of_isSemiprimeAlg {K A : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] (hsemi : IsSemiprimeAlg K A) :
    iSupIndep (fun I : MinId K A ↦ I.1) := by
  rw [iSupIndep_def]
  intro I
  rw [disjoint_iff]
  let S : Submodule K A := ⨆ (J : MinId K A) (_ : J ≠ I), J.1
  change I.1 ⊓ S = ⊥
  have hI := (isMinimalIdeal_iff K _).mp I.2
  have hS_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K S :=
    isTwoSidedIdealSubmodule_iSup fun J ↦
      isTwoSidedIdealSubmodule_iSup fun _ ↦ ((isMinimalIdeal_iff K _).mp J.2).2.1
  have hinf_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (I.1 ⊓ S) :=
    ⟨fun a x hx ↦ ⟨hI.2.1.1 a x hx.1, hS_id.1 a x hx.2⟩,
     fun x hx a ↦ ⟨hI.2.1.2 x hx.1 a, hS_id.2 x hx.2 a⟩⟩
  refine (isSemiprimeAlg_iff K A).mp hsemi (I.1 ⊓ S) hinf_id ?_
  rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx y hy
  rw [Submodule.mem_bot]
  have hxI : x ∈ I.1 := hx.1
  have hyS : y ∈ S := hy.2
  clear hx hy
  induction hyS using Submodule.iSup_induction' with
  | mem J z hz =>
    induction hz using Submodule.iSup_induction' with
    | mem hJI w hw =>
      exact (Submodule.mem_bot K).mp <| (disjoint_of_ne_minId hJI.symm).eq_bot ▸
        ⟨hI.2.1.2 x hxI w, ((isMinimalIdeal_iff K _).mp J.2).2.1.1 x w hw⟩
    | zero => exact mul_zero x
    | add _ _ _ _ hu hv => rw [mul_add, hu, hv, add_zero]
  | zero => exact mul_zero x
  | add _ _ _ _ hu hv => rw [mul_add, hu, hv, add_zero]

theorem linearIndependent_of_isCoherentChoice_of_iSupIndep {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] (hIndep : iSupIndep (fun I : MinId K A ↦ I.1))
    {f : MinId K A → A} (hf : IsCoherentChoice K f) : LinearIndependent K f :=
  hIndep.linearIndependent (fun I ↦ I.1) hf.mem hf.ne_zero

private lemma finrank_finset_sup_of_supIndep {K A ι : Type*} [Field K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] {p : ι → Submodule K A} (s : Finset ι)
    (hs : s.SupIndep p) :
    Module.finrank K (s.sup p : Submodule K A) = ∑ i ∈ s, Module.finrank K (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hdisj : Disjoint (p a) (t.sup p) :=
      hs (Finset.subset_insert a t) (Finset.mem_insert_self a t) ha
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (p a) (t.sup p)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [Finset.sup_insert, hadd, Finset.sum_insert ha,
      ih (hs.subset (Finset.subset_insert a t))]

/-- Sharp repaired dimension bound for non-linear minimal ideals under `iSupIndep`. -/
theorem card_nonLinear_minId_le_of_iSupIndep {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    (hIndep : iSupIndep (fun I : MinId K A ↦ I.1)) {f : MinId K A → A}
    (hf : IsCoherentChoice K f) (T : Finset (MinId K A))
    (hT : ∀ I ∈ T, ∃ a : A, a * f I ∉ K ∙ f I ∨ f I * a ∉ K ∙ f I) :
    T.card ≤ Module.finrank K (socle K A) - Module.finrank K (coherentChoiceSpan K f) := by
  classical
  have hli : LinearIndependent K f := linearIndependent_of_isCoherentChoice_of_iSupIndep hIndep hf
  have hfin_minId : Finite (MinId K A) := hli.finite
  let _ : Fintype (MinId K A) := Fintype.ofFinite (MinId K A)
  have hchoose : ∀ I : T, ∃ x : A, x ∈ I.1.1 ∧ x ∉ K ∙ f I.1 := fun I ↦ by
    have hI := (isMinimalIdeal_iff K _).mp I.1.2
    obtain ⟨a, ha⟩ := hT I.1 I.2
    rcases ha with hal | har
    · exact ⟨a * f I.1, hI.2.1.1 a (f I.1) (hf.mem I.1), hal⟩
    · exact ⟨f I.1 * a, hI.2.1.2 (f I.1) (hf.mem I.1) a, har⟩
  choose x hx_mem hx_not using hchoose
  let P : MinId K A → Submodule K A := fun I ↦
    (K ∙ f I) ⊔ ⨆ (h : I ∈ T), K ∙ x ⟨I, h⟩
  have hP_le : ∀ I : MinId K A, P I ≤ I.1 := fun I ↦
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hf.mem I)))
      (iSup_le fun h ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hx_mem ⟨I, h⟩)))
  have hP_indep : iSupIndep P := hIndep.mono hP_le
  have hP_dim : ∀ I : MinId K A,
      Module.finrank K (P I) = 1 + if I ∈ T then 1 else 0 := fun I ↦ by
    by_cases h : I ∈ T
    · have hPi : P I = (K ∙ f I) ⊔ (K ∙ x ⟨I, h⟩) := by
        simp only [P, iSup_pos h]
      rw [hPi, Submodule.finrank_sup_span_singleton (hx_not ⟨I, h⟩),
        finrank_span_singleton (hf.ne_zero I), ite_eq_left h]
    · have hPi : P I = K ∙ f I := by
        simp only [P, iSup_neg h, sup_bot_eq]
      rw [hPi, finrank_span_singleton (hf.ne_zero I), ite_eq_right h, add_zero]
  have hsup_le : (Finset.univ.sup P : Submodule K A) ≤ socle K A := by
    rw [Finset.sup_eq_iSup, socle_eq_iSup_minId]
    exact iSup₂_le fun I _ ↦ le_trans (hP_le I) (le_iSup (fun J : MinId K A ↦ J.1) I)
  have hfin_sup : Module.finrank K (Finset.univ.sup P : Submodule K A) =
      Fintype.card (MinId K A) + T.card := by
    rw [finrank_finset_sup_of_supIndep _ (hP_indep.supIndep' Finset.univ)]
    simp_rw [hP_dim, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  have hfin_span : Module.finrank K (coherentChoiceSpan K f) = Fintype.card (MinId K A) := by
    rw [coherentChoiceSpan_def, finrank_span_eq_card hli]
  have hle_socle : Fintype.card (MinId K A) + T.card ≤ Module.finrank K (socle K A) :=
    hfin_sup ▸ Submodule.finrank_mono hsup_le
  rw [← hfin_span] at hle_socle
  omega

/-- Sharp repaired dimension bound for non-linear minimal ideals in any finite-dimensional
semiprime algebra. -/
theorem card_nonLinear_minId_le_of_isSemiprimeAlg {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    (hsemi : IsSemiprimeAlg K A) {f : MinId K A → A} (hf : IsCoherentChoice K f)
    (T : Finset (MinId K A))
    (hT : ∀ I ∈ T, ∃ a : A, a * f I ∉ K ∙ f I ∨ f I * a ∉ K ∙ f I) :
    T.card ≤ Module.finrank K (socle K A) - Module.finrank K (coherentChoiceSpan K f) :=
  card_nonLinear_minId_le_of_iSupIndep (iSupIndep_minId_of_isSemiprimeAlg hsemi) hf T hT

end Prop82Repaired

end CoherentChoices

/-! ### 2. Basis separation (Definition 83) -/

section BasisSeparation

section Def83

variable {ι K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- A basis `b` separates `c` and `d` if there is a disjoint partition `C ⊔ D = Set.univ`
with `c ∈ Submodule.span K (b '' C)` and `d ∈ Submodule.span K (b '' D)`. -/
def BasisSeparates (b : Module.Basis ι K A) (c d : A) : Prop :=
  ∃ C D : Set ι, Disjoint C D ∧ C ∪ D = Set.univ ∧
    c ∈ Submodule.span K (b '' C) ∧ d ∈ Submodule.span K (b '' D)

theorem basisSeparates_def (b : Module.Basis ι K A) (c d : A) :
    BasisSeparates b c d =
      (∃ C D : Set ι, Disjoint C D ∧ C ∪ D = Set.univ ∧
        c ∈ Submodule.span K (b '' C) ∧ d ∈ Submodule.span K (b '' D)) := by rfl

@[grind =] theorem basisSeparates_iff (b : Module.Basis ι K A) (c d : A) :
    BasisSeparates b c d ↔
      ∃ C D : Set ι, Disjoint C D ∧ C ∪ D = Set.univ ∧
        c ∈ Submodule.span K (b '' C) ∧ d ∈ Submodule.span K (b '' D) := Iff.rfl

/-- `b` separates `c` and `d` if and only if `c` and `d` have disjoint `b`-coordinate supports. -/
theorem basisSeparates_iff_disjoint_support (b : Module.Basis ι K A) (c d : A) :
    BasisSeparates b c d ↔
      Disjoint (EvolutionAlgebra.support b c) (EvolutionAlgebra.support b d) := by
  constructor
  · rintro ⟨C, D, hCD, _, hc, hd⟩
    rw [EvolutionAlgebra.mem_span_image_iff_support_subset] at hc hd
    exact Finset.disjoint_left.mpr fun i hic hid ↦
      Set.disjoint_left.mp hCD (hc hic) (hd hid)
  · intro hdisj
    refine ⟨(EvolutionAlgebra.support b c : Set ι), (EvolutionAlgebra.support b c : Set ι)ᶜ,
      disjoint_compl_right, Set.union_compl_self _, ?_, ?_⟩
    · exact (EvolutionAlgebra.mem_span_image_iff_support_subset b _ c).mpr Set.Subset.rfl
    · rw [EvolutionAlgebra.mem_span_image_iff_support_subset]
      intro i hi hci
      exact Finset.disjoint_left.mp hdisj hci hi

end Def83

end BasisSeparation

/-! ### 3. Natural elements, natural idempotents, and Proposition 85 -/

section NaturalElementsAndProp85

section NaturalDefs

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- An element `a : A` is a natural element if it belongs to some natural basis of `A`
(reusing `PaperLib.Algebra.EvolutionAlgebra.IsNaturalVector`). -/
abbrev IsNaturalElement (a : A) : Prop :=
  EvolutionAlgebra.IsNaturalVector K A a

theorem isNaturalElement_def (a : A) :
    IsNaturalElement K a =
      (∃ (s : Set A) (b : Module.Basis s K A),
        EvolutionAlgebra.IsNaturalBasis b ∧ a ∈ Set.range b) := by
  apply propext
  constructor
  · rintro ⟨T, b, hb, hval, haT⟩
    exact ⟨T, b, hb, ⟨⟨a, haT⟩, hval ⟨a, haT⟩⟩⟩
  · rintro ⟨s, b, hb, i, rfl⟩
    exact EvolutionAlgebra.IsNaturalVector.of_basis b hb i

@[grind =] theorem isNaturalElement_iff (a : A) :
    IsNaturalElement K a ↔
      ∃ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b ∧ a ∈ Set.range b :=
  (isNaturalElement_def K a).to_iff

/-- An element `e : A` is a natural idempotent if `e * e = e` and `e` is a natural element. -/
def IsNaturalIdempotent (e : A) : Prop :=
  e * e = e ∧ IsNaturalElement K e

theorem isNaturalIdempotent_def (e : A) :
    IsNaturalIdempotent K e = (e * e = e ∧ IsNaturalElement K e) := by rfl

@[grind =] theorem isNaturalIdempotent_iff (e : A) :
    IsNaturalIdempotent K e ↔ e * e = e ∧ IsNaturalElement K e := Iff.rfl

variable {K}

theorem isNaturalElement_of_basis {ι : Type*} (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) (i : ι) :
    IsNaturalElement K (b i) :=
  EvolutionAlgebra.IsNaturalVector.of_basis b hb i

theorem IsNaturalElement.ne_zero [Nontrivial K] {a : A} (ha : IsNaturalElement K a) : a ≠ 0 :=
  EvolutionAlgebra.IsNaturalVector.ne_zero ha

theorem not_isNaturalElement_zero [Nontrivial K] : ¬ IsNaturalElement K (0 : A) := fun h ↦
  h.ne_zero rfl

theorem IsNaturalElement.isEvolutionAlgebra {a : A} (ha : IsNaturalElement K a) :
    EvolutionAlgebra.IsEvolutionAlgebra K A :=
  EvolutionAlgebra.IsNaturalVector.isEvolutionAlgebra ha

theorem IsNaturalIdempotent.ne_zero [Nontrivial K] {e : A} (he : IsNaturalIdempotent K e) :
    e ≠ 0 :=
  he.2.ne_zero

theorem IsNaturalIdempotent.isNonzeroIdempotent [Nontrivial K] {e : A}
    (he : IsNaturalIdempotent K e) : NonAssocAlgebra.IsNonzeroIdempotent e :=
  ⟨he.ne_zero, he.1⟩

end NaturalDefs

section MulRangeDefs

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- The left-multiplication range `A a = {x * a | x : A}` as a `K`-submodule of `A`. -/
def leftMulRange [IsScalarTower K A A] (a : A) : Submodule K A :=
  LinearMap.range (LinearMap.mulRight K a)

/-- The right-multiplication range `a A = {a * x | x : A}` as a `K`-submodule of `A`. -/
def rightMulRange [SMulCommClass K A A] (a : A) : Submodule K A :=
  LinearMap.range (LinearMap.mulLeft K a)

/-- The iterated submodule `a (A a) = {a * (x * a) | x : A}`. -/
def leftRightMulRange [IsScalarTower K A A] [SMulCommClass K A A] (a : A) : Submodule K A :=
  LinearMap.range ((LinearMap.mulLeft K a).comp (LinearMap.mulRight K a))

/-- The iterated submodule `(a A) a = {(a * x) * a | x : A}`. -/
def rightLeftMulRange [IsScalarTower K A A] [SMulCommClass K A A] (a : A) : Submodule K A :=
  LinearMap.range ((LinearMap.mulRight K a).comp (LinearMap.mulLeft K a))

variable {K}

@[grind =] theorem mem_leftMulRange_iff [IsScalarTower K A A] {a y : A} :
    y ∈ leftMulRange K a ↔ ∃ x : A, x * a = y := Iff.rfl

@[grind =] theorem mem_rightMulRange_iff [SMulCommClass K A A] {a y : A} :
    y ∈ rightMulRange K a ↔ ∃ x : A, a * x = y := Iff.rfl

@[grind =] theorem mem_leftRightMulRange_iff [IsScalarTower K A A] [SMulCommClass K A A]
    {a y : A} :
    y ∈ leftRightMulRange K a ↔ ∃ x : A, a * (x * a) = y := Iff.rfl

@[grind =] theorem mem_rightLeftMulRange_iff [IsScalarTower K A A] [SMulCommClass K A A]
    {a y : A} :
    y ∈ rightLeftMulRange K a ↔ ∃ x : A, (a * x) * a = y := Iff.rfl

end MulRangeDefs

section Prop85

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private lemma isMinimalIdeal_of_twoSided_eq_span_singleton {I : Submodule K A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) {w : A} (hw0 : w ≠ 0) (hwI : I = K ∙ w) :
    IsMinimalIdeal K I := by
  rw [isMinimalIdeal_iff]
  refine ⟨fun hbot ↦ hw0 ?_, hI, fun J _ hJne hJI ↦ le_antisymm hJI ?_⟩
  · exact (Submodule.mem_bot K).mp (hbot ▸ hwI ▸ Submodule.mem_span_singleton_self w)
  · have hex : ∃ x ∈ J, x ≠ 0 := by
      by_contra h; push Not at h
      exact hJne (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot K).mpr (h y hy))
    obtain ⟨x, hxJ, hx0⟩ := hex
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hwI ▸ hJI hxJ)
    have hc0 : c ≠ 0 := fun hc0 ↦ hx0 (by rw [← hc, hc0, zero_smul])
    have hwJ : w ∈ J := by
      rw [show w = c⁻¹ • x by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]]
      exact J.smul_mem c⁻¹ hxJ
    rw [hwI, Submodule.span_le, Set.singleton_subset_iff]
    exact hwJ

/-- Proposition 85 (part 1): every natural idempotent `e` of an evolution algebra over a
field `K` is a minimal idempotent, and `tidSpan K {e} = A e = e A = e (A e) = (e A) e = K ∙ e`
has dimension `1`. -/
theorem isMinimalIdempotent_of_isNaturalIdempotent {e : A} (he : IsNaturalIdempotent K e) :
    IsMinimalIdempotent K e ∧ IsMinimalIdeal K (tidSpan K {e}) ∧
      Module.finrank K (tidSpan K {e}) = 1 ∧
      tidSpan K {e} = K ∙ e ∧
      leftMulRange K e = K ∙ e ∧
      rightMulRange K e = K ∙ e ∧
      leftRightMulRange K e = K ∙ e ∧
      rightLeftMulRange K e = K ∙ e := by
  rw [isNaturalIdempotent_def, isNaturalElement_iff] at he
  rcases he with ⟨hesq, s, b, hb, i₀, hi₀⟩
  rw [← hi₀] at hesq ⊢
  have he_ne : b i₀ ≠ 0 := b.ne_zero i₀
  have hmul_left : ∀ x : A, x * b i₀ = b.repr x i₀ • b i₀ := fun x ↦ by
    rw [hb.mul_basis_eq_smul_mul_self x i₀, hesq]
  have hmul_right : ∀ x : A, b i₀ * x = b.repr x i₀ • b i₀ := fun x ↦ by
    rw [hb.comm, hmul_left x]
  have hL : leftMulRange K (b i₀) = K ∙ b i₀ := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨b i₀, hesq⟩))
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mulRight_apply, hmul_left x]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hR : rightMulRange K (b i₀) = K ∙ b i₀ := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨b i₀, hesq⟩))
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mulLeft_apply, hmul_right x]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hLR : leftRightMulRange K (b i₀) = K ∙ b i₀ := by
    refine le_antisymm ?_
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨b i₀, by simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, hesq]⟩))
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      hmul_left x, mul_smul_comm, hesq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hRL : rightLeftMulRange K (b i₀) = K ∙ b i₀ := by
    refine le_antisymm ?_
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨b i₀, by simp only [LinearMap.comp_apply, LinearMap.mulRight_apply,
          LinearMap.mulLeft_apply, hesq]⟩))
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      hmul_right x, smul_mul_assoc, hesq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hspan_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (K ∙ b i₀) := by
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
    exact ⟨fun a ↦ by
        rw [hmul_left a]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      fun a ↦ by
        rw [hmul_right a]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
  have htid : tidSpan K {b i₀} = K ∙ b i₀ :=
    le_antisymm
      (tidSpan_le hspan_id (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton_self _)))
      (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (mem_tidSpan_of_mem (Set.mem_singleton _))))
  have hdim : Module.finrank K (tidSpan K {b i₀}) = 1 := by
    rw [htid]; exact finrank_span_singleton he_ne
  have hmin : IsMinimalIdeal K (tidSpan K {b i₀}) :=
    isMinimalIdeal_of_twoSided_eq_span_singleton
      (isTwoSidedIdealSubmodule_tidSpan {b i₀}) he_ne htid
  exact ⟨(isMinimalIdempotent_iff K _).mpr ⟨hesq, hmin⟩, hmin, hdim, htid, hL, hR, hLR, hRL⟩

/-- Proposition 85 (part 2): in an evolution algebra `A` over a field `K`, if `a ≠ 0`
satisfies `A a = K ∙ a`, then `a * a = r • a` for some `r : K`, and whenever `r ≠ 0`, `r⁻¹ • a`
is a minimal idempotent generating `tidSpan K {r⁻¹ • a} = K ∙ a`. -/
theorem exists_smul_self_isMinimalIdempotent_of_mul_mem_span
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) {a : A} (ha0 : a ≠ 0)
    (hmul : leftMulRange K a = K ∙ a) :
    ∃ r : K, a * a = r • a ∧
      (r ≠ 0 → IsMinimalIdempotent K (r⁻¹ • a) ∧ tidSpan K {r⁻¹ • a} = K ∙ a) := by
  have haa : a * a ∈ K ∙ a := hmul ▸ ⟨a, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp haa
  refine ⟨r, hr.symm, fun hr0 ↦ ?_⟩
  have hcomm := (isCommutativeAlg_def A).mp (isCommutativeAlg_of_isEvolutionAlgebra hA)
  have hspan_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (K ∙ a) := by
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [← hmul]; exact ⟨x, rfl⟩
    · rw [hcomm a x, ← hmul]; exact ⟨x, rfl⟩
  have hspan_eq : K ∙ (r⁻¹ • a) = K ∙ a :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 r⁻¹ (inv_ne_zero hr0)) a
  have htid : tidSpan K {r⁻¹ • a} = K ∙ a := by
    refine le_antisymm ?_ ?_
    · exact tidSpan_le hspan_id
        (Set.singleton_subset_iff.mpr
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
    · rw [← hspan_eq, Submodule.span_le, Set.singleton_subset_iff]
      exact mem_tidSpan_of_mem (Set.mem_singleton _)
  have hmin : IsMinimalIdeal K (tidSpan K {r⁻¹ • a}) :=
    isMinimalIdeal_of_twoSided_eq_span_singleton (isTwoSidedIdealSubmodule_tidSpan {r⁻¹ • a})
      ha0 htid
  have hsq : (r⁻¹ • a) * (r⁻¹ • a) = r⁻¹ • a := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← hr, smul_smul,
      mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  exact ⟨(isMinimalIdempotent_iff K _).mpr ⟨hsq, hmin⟩, htid⟩

private lemma zmod2_prop85_check (u₀ u₁ u₂ v₀ v₁ v₂ : ZMod 2)
    (hu0 : ¬ (u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0))
    (hv0 : ¬ (v₀ = 0 ∧ v₁ = 0 ∧ v₂ = 0))
    (huv : ¬ (u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂))
    (hsumu : u₀ + u₁ + u₂ = 0) (hsumv : v₀ + v₁ + v₂ = 0)
    (hdot : u₀ * v₀ + u₁ * v₁ + u₂ * v₂ = 0) : False := by
  fin_cases u₀ <;> fin_cases u₁ <;> fin_cases u₂ <;>
    (try exact hu0 ⟨rfl, rfl, rfl⟩) <;>
    (try exact absurd hsumu (by decide)) <;>
    fin_cases v₀ <;> fin_cases v₁ <;> fin_cases v₂ <;>
    (try exact hv0 ⟨rfl, rfl, rfl⟩) <;>
    (try exact absurd hsumv (by decide)) <;>
    (try exact huv ⟨rfl, rfl, rfl⟩) <;>
    exact absurd hdot (by decide)

/-- Witness for the caveat in Proposition 85 ("not necessarily natural"): over `ZMod 2`,
the 3D evolution algebra with `e_i² = e₀ + e₁ + e₂` has `a = e₀ + e₁ + e₂` satisfying `A a = K ∙ a`
and `a * a = a ≠ 0` (so `a` is a minimal idempotent), yet `a` belongs to no natural basis. -/
theorem prop85NotNaturalAlg_witness :
    let ω : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    let a : EvolutionAlgebra.OfMatrix ω := fun _ ↦ 1
    a ≠ 0 ∧ leftMulRange (ZMod 2) a = (ZMod 2) ∙ a ∧ a * a = (1 : ZMod 2) • a ∧
      IsMinimalIdempotent (ZMod 2) a ∧ ¬ IsNaturalElement (ZMod 2) a := by
  intro ω a
  have ha0 : a ≠ 0 := fun h ↦ by simpa [a, EvolutionAlgebra.ofMatrix_zero_apply] using congrFun h 0
  have hmul_eq : ∀ x : EvolutionAlgebra.OfMatrix ω,
      x * a = (x 0 + x 1 + x 2) • a := fun x ↦ funext fun k ↦ by
    rw [EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_smul_apply,
      Fin.sum_univ_three]
    simp [ω, a, add_assoc]
  have hL : leftMulRange (ZMod 2) a = (ZMod 2) ∙ a := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨EvolutionAlgebra.stdBasis ω 0, by
        rw [LinearMap.mulRight_apply, hmul_eq]
        refine funext fun k ↦ ?_
        rw [EvolutionAlgebra.ofMatrix_smul_apply]
        simp [a, EvolutionAlgebra.stdBasis_apply]⟩))
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mulRight_apply, hmul_eq x]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨r, hr, hmin_imp⟩ := exists_smul_self_isMinimalIdempotent_of_mul_mem_span
    (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix ω) ha0 hL
  have haa : a * a = a := funext fun k ↦ by
    rw [hmul_eq, EvolutionAlgebra.ofMatrix_smul_apply]
    change ((1 : ZMod 2) + 1 + 1) * 1 = 1
    decide
  have hr1 : r = 1 := by
    have h0 := congrFun (hr.symm.trans haa) 0
    rw [EvolutionAlgebra.ofMatrix_smul_apply] at h0
    simpa [a] using h0
  have hmin : IsMinimalIdempotent (ZMod 2) a := by
    have h := (hmin_imp (hr1 ▸ one_ne_zero)).1
    simpa [hr1] using h
  refine ⟨ha0, hL, by simp [haa], hmin, ?_⟩
  rintro ⟨s, b, hb, hval, ha_mem⟩
  let i₀ : s := ⟨a, ha_mem⟩
  have hi₀ : b i₀ = a := hval i₀
  classical
  have : Module.Finite (ZMod 2) (EvolutionAlgebra.OfMatrix ω) :=
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis ω)
  have hfin : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = 3 := by
    rw [← Module.finrank_eq_card_basis b, EvolutionAlgebra.finrank_ofMatrix, Fintype.card_fin]
  have hge : 1 < Fintype.card s := by omega
  have : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp hge
  obtain ⟨j₁, hj₁⟩ := exists_ne i₀
  have hne0 : ∃ j₂ : s, j₂ ≠ i₀ ∧ j₂ ≠ j₁ := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset s) ⊆ ({i₀, j₁} : Finset s) := fun x _ ↦ by
      by_cases hx : x = i₀
      · simp [hx]
      · simp [hall x hx]
    have hle := Finset.card_le_card hsub
    have hle2 : Fintype.card s ≤ 2 := hle.trans Finset.card_le_two
    omega
  obtain ⟨j₂, hj₂, hj₁₂⟩ := hne0
  have h1a : b j₁ * a = 0 := hi₀ ▸ hb j₁ i₀ hj₁
  have h2a : b j₂ * a = 0 := hi₀ ▸ hb j₂ i₀ hj₂
  have h12 : b j₁ * b j₂ = 0 := hb j₁ j₂ hj₁₂.symm
  have h1a' : b j₁ 0 + b j₁ 1 + b j₁ 2 = 0 := by
    have h := congrFun h1a 0
    rw [hmul_eq, EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h
    simpa [a] using h
  have h2a' : b j₂ 0 + b j₂ 1 + b j₂ 2 = 0 := by
    have h := congrFun h2a 0
    rw [hmul_eq, EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h
    simpa [a] using h
  have h12' : b j₁ 0 * b j₂ 0 + b j₁ 1 * b j₂ 1 + b j₁ 2 * b j₂ 2 = 0 := by
    have h := congrFun h12 0
    rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_three] at h
    simpa [ω, EvolutionAlgebra.ofMatrix_zero_apply, add_assoc] using h
  exact zmod2_prop85_check (b j₁ 0) (b j₁ 1) (b j₁ 2) (b j₂ 0) (b j₂ 1) (b j₂ 2)
    (fun ⟨h0, h1, h2⟩ ↦ b.ne_zero j₁ (funext fun k ↦ by
      rw [EvolutionAlgebra.ofMatrix_zero_apply]; fin_cases k <;> assumption))
    (fun ⟨h0, h1, h2⟩ ↦ b.ne_zero j₂ (funext fun k ↦ by
      rw [EvolutionAlgebra.ofMatrix_zero_apply]; fin_cases k <;> assumption))
    (fun ⟨h0, h1, h2⟩ ↦ hj₁₂ (b.injective (funext fun k ↦ by
      fin_cases k
      · exact h0.symm
      · exact h1.symm
      · exact h2.symm)))
    h1a' h2a' h12'

end Prop85

end NaturalElementsAndProp85

/-! ### 4. Orthogonal minimal and natural idempotent families (`main.tex` lines 1100–1104) -/

section OrthogonalMinimalIdempotents

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Two minimal idempotents generating distinct minimal ideals multiply to zero on both sides,
and their sum is again a nonzero idempotent. -/
theorem isNonzeroIdempotent_add_of_isMinimalIdempotent_ne {e u : A}
    (he : IsMinimalIdempotent K e) (hu : IsMinimalIdempotent K u)
    (hne : tidSpan K {e} ≠ tidSpan K {u}) :
    e * u = 0 ∧ u * e = 0 ∧ NonAssocAlgebra.IsNonzeroIdempotent (e + u) := by
  have he' := (isMinimalIdempotent_iff K e).mp he
  have hu' := (isMinimalIdempotent_iff K u).mp hu
  have heMin := (isMinimalIdeal_iff K _).mp he'.2
  have huMin := (isMinimalIdeal_iff K _).mp hu'.2
  have hdisj : Disjoint (tidSpan K {e}) (tidSpan K {u}) := by
    rw [disjoint_iff]
    by_contra hbot
    have hinf_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (tidSpan K {e} ⊓ tidSpan K {u}) :=
      ⟨fun a x hx ↦ ⟨(isTwoSidedIdealSubmodule_tidSpan {e}).1 a x hx.1,
          (isTwoSidedIdealSubmodule_tidSpan {u}).1 a x hx.2⟩,
       fun x hx a ↦ ⟨(isTwoSidedIdealSubmodule_tidSpan {e}).2 x hx.1 a,
          (isTwoSidedIdealSubmodule_tidSpan {u}).2 x hx.2 a⟩⟩
    have h1 := heMin.2.2 _ hinf_id hbot inf_le_left
    have h2 := huMin.2.2 _ hinf_id hbot inf_le_right
    exact hne (h1.symm.trans h2)
  have he_mem : e ∈ tidSpan K {e} := mem_tidSpan_of_mem (Set.mem_singleton e)
  have hu_mem : u ∈ tidSpan K {u} := mem_tidSpan_of_mem (Set.mem_singleton u)
  have heu : e * u = 0 := (Submodule.mem_bot K).mp <| hdisj.eq_bot ▸
    ⟨(isTwoSidedIdealSubmodule_tidSpan {e}).2 e he_mem u,
     (isTwoSidedIdealSubmodule_tidSpan {u}).1 e u hu_mem⟩
  have hue : u * e = 0 := (Submodule.mem_bot K).mp <| hdisj.eq_bot ▸
    ⟨(isTwoSidedIdealSubmodule_tidSpan {e}).1 u e he_mem,
     (isTwoSidedIdealSubmodule_tidSpan {u}).2 u hu_mem e⟩
  have hsum_ne : e + u ≠ 0 := fun h0 ↦ by
    have hueq : u = -e := eq_neg_of_add_eq_zero_right h0
    have hu_in_E : u ∈ tidSpan K {e} := hueq ▸ (tidSpan K {e}).neg_mem he_mem
    exact hne (tidSpan_singleton_eq_of_isMinimalIdeal he'.2 hu_in_E hu.ne_zero).symm
  have hsum_sq : (e + u) * (e + u) = e + u := by
    rw [add_mul, mul_add, mul_add, he'.1, hu'.1, heu, hue, add_zero, zero_add]
  exact ⟨heu, hue, hsum_ne, hsum_sq⟩

/-- Any natural idempotent `e = b i₀` and any minimal idempotent `u` generating a distinct minimal
ideal satisfy `u ∈ span (b '' {i | i ≠ i₀})`, so the natural basis `b` separates `e` and `u`. -/
theorem mem_span_compl_and_basisSeparates_of_isMinimalIdempotent {ι : Type*}
    (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b) {i₀ : ι}
    (hesq : b i₀ * b i₀ = b i₀) {u : A} (hu : IsMinimalIdempotent K u)
    (hne : tidSpan K {b i₀} ≠ tidSpan K {u}) :
    u ∈ Submodule.span K (b '' {i : ι | i ≠ i₀}) ∧ BasisSeparates b (b i₀) u := by
  have henat : IsNaturalIdempotent K (b i₀) := ⟨hesq, isNaturalElement_of_basis b hb i₀⟩
  have hemin : IsMinimalIdempotent K (b i₀) :=
    (isMinimalIdempotent_of_isNaturalIdempotent henat).1
  have heu : b i₀ * u = 0 := (isNonzeroIdempotent_add_of_isMinimalIdempotent_ne hemin hu hne).1
  have hrepr0 : b.repr u i₀ = 0 := by
    have hmul : b i₀ * u = b.repr u i₀ • b i₀ := by
      rw [hb.comm, hb.mul_basis_eq_smul_mul_self u i₀, hesq]
    rw [heu] at hmul
    exact (smul_eq_zero.mp hmul.symm).resolve_right (b.ne_zero i₀)
  have hu_mem : u ∈ Submodule.span K (b '' {i : ι | i ≠ i₀}) := by
    rw [EvolutionAlgebra.mem_span_image_iff_support_subset]
    intro i hi hreq
    subst hreq
    exact (EvolutionAlgebra.mem_support_iff.mp hi) hrepr0
  refine ⟨hu_mem, {i₀}, {i : ι | i ≠ i₀}, ?_, ?_, ?_, hu_mem⟩
  · rw [Set.disjoint_left]; rintro _ rfl hne0; exact hne0 rfl
  · ext i; simp [em (i = i₀)]
  · exact Submodule.subset_span ⟨i₀, rfl, rfl⟩

/-- Confinement of a minimal idempotent `u` by `m` natural bases `b k` each containing a distinct
natural idempotent `b k (idx k)` generating a distinct minimal ideal from `tidSpan K {u}`. -/
theorem mem_iInter_span_compl_of_naturalIdempotents {m : ℕ} {ι : Fin m → Type*}
    (b : ∀ k : Fin m, Module.Basis (ι k) K A)
    (hb : ∀ k : Fin m, EvolutionAlgebra.IsNaturalBasis (b k))
    (idx : Fin m → Σ k : Fin m, ι k) (hidx : ∀ k, (idx k).1 = k)
    (hsq : ∀ k : Fin m, b k (cast (congrArg ι (hidx k)) (idx k).2) *
      b k (cast (congrArg ι (hidx k)) (idx k).2) = b k (cast (congrArg ι (hidx k)) (idx k).2))
    {u : A} (hu : IsMinimalIdempotent K u)
    (hne : ∀ k : Fin m, tidSpan K {b k (cast (congrArg ι (hidx k)) (idx k).2)} ≠ tidSpan K {u}) :
    u ∈ ⋂ k : Fin m,
      (Submodule.span K (b k '' {i : ι k | i ≠ cast (congrArg ι (hidx k)) (idx k).2}) : Set A) :=
  Set.mem_iInter.mpr fun k ↦
    (mem_span_compl_and_basisSeparates_of_isMinimalIdempotent (b k) (hb k) (hsq k) hu (hne k)).1

omit [IsScalarTower K A A] in
private lemma linearIndependent_of_orthogonal_idempotents {m : ℕ} (e : Fin m → A)
    (hsq : ∀ i : Fin m, e i * e i = e i) (hne : ∀ i : Fin m, e i ≠ 0)
    (horth : ∀ i j : Fin m, i ≠ j → e i * e j = 0) :
    LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hmul : e j * ∑ i : Fin m, c i • e i = c j • e j := by
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [mul_smul_comm, hsq j]
    · intro i _ hij; rw [mul_smul_comm, horth j i hij.symm, smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hc, mul_zero] at hmul
  exact (smul_eq_zero.mp hmul.symm).resolve_right (hne j)

/-- Any `m` distinct natural idempotents `e : Fin m → A` span an `m`-dimensional evolution ideal
`tidSpan K (Set.range e) = (algSpan K (Set.range e)).toSubmodule = Submodule.span K (Set.range e)`
with natural basis `e`. -/
theorem algSpan_eq_span_and_isEvolutionIdeal_of_naturalIdempotents {m : ℕ} (e : Fin m → A)
    (he : ∀ i : Fin m, IsNaturalIdempotent K (e i)) (he_inj : Function.Injective e) :
    LinearIndependent K e ∧
      (algSpan K (Set.range e)).toSubmodule = Submodule.span K (Set.range e) ∧
      tidSpan K (Set.range e) = Submodule.span K (Set.range e) ∧
      IsEvolutionIdeal K (tidSpan K (Set.range e)) ∧
      Module.finrank K (tidSpan K (Set.range e)) = m := by
  have he_sq : ∀ i : Fin m, e i * e i = e i :=
    fun i ↦ ((isNaturalIdempotent_iff K _).mp (he i)).1
  have hne_id : ∀ i j : Fin m, i ≠ j → tidSpan K {e i} ≠ tidSpan K {e j} := by
    intro i j hij heq
    have hprop := isMinimalIdempotent_of_isNaturalIdempotent (he i)
    have hj_mem : e j ∈ K ∙ e i := by
      rw [← hprop.2.2.2.1, heq]
      exact mem_tidSpan_of_mem (Set.mem_singleton (e j))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hj_mem
    have hsq : r • e i = (r * r) • e i := by
      calc r • e i = e j := hr
        _ = e j * e j := (he_sq j).symm
        _ = (r • e i) * (r • e i) := by rw [← hr]
        _ = (r * r) • e i := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, he_sq i]
    have hr_sq : r = r * r := by
      have h0 : (r - r * r) • e i = 0 := by rw [sub_smul, hsq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (he i).ne_zero)
    have hr0 : r ≠ 0 := fun h0 ↦ (he j).ne_zero (by rw [← hr, h0, zero_smul])
    have hr1 : r = 1 := mul_right_cancel₀ hr0 (hr_sq.symm.trans (one_mul r).symm)
    exact hij (he_inj (by rw [← hr, hr1, one_smul]))
  have horth : ∀ i j : Fin m, i ≠ j → e i * e j = 0 := fun i j hij ↦
    (isNonzeroIdempotent_add_of_isMinimalIdempotent_ne
      (isMinimalIdempotent_of_isNaturalIdempotent (he i)).1
      (isMinimalIdempotent_of_isNaturalIdempotent (he j)).1
      (hne_id i j hij)).1
  have hli : LinearIndependent K e :=
    linearIndependent_of_orthogonal_idempotents e he_sq (fun i ↦ (he i).ne_zero) horth
  have hsp_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (Submodule.span K (Set.range e)) := by
    have hsingle : ∀ i : Fin m, NonAssocAlgebra.IsTwoSidedIdealSubmodule K (K ∙ e i) := fun i ↦ by
      rw [← (isMinimalIdempotent_of_isNaturalIdempotent (he i)).2.2.2.1]
      exact isTwoSidedIdealSubmodule_tidSpan {e i}
    have hsup : Submodule.span K (Set.range e) = ⨆ i : Fin m, K ∙ e i := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun i ↦ Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩; exact Submodule.mem_iSup_of_mem i (Submodule.mem_span_singleton_self _)
      · rintro _ rfl; exact Submodule.subset_span ⟨i, rfl⟩
    rw [hsup]
    exact isTwoSidedIdealSubmodule_iSup hsingle
  have htid : tidSpan K (Set.range e) = Submodule.span K (Set.range e) :=
    le_antisymm (tidSpan_le hsp_id Submodule.subset_span)
      (Submodule.span_le.mpr fun _ hx ↦ mem_tidSpan_of_mem hx)
  have halg : (algSpan K (Set.range e)).toSubmodule = Submodule.span K (Set.range e) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr subset_algSpan)
    change algSpan K (Set.range e) ≤ idealToSubalgebra hsp_id
    rw [algSpan_le_iff]
    exact Submodule.subset_span
  have hev : IsEvolutionIdeal K (tidSpan K (Set.range e)) := by
    rw [htid, isEvolutionIdeal_def]
    refine ⟨hsp_id, ?_⟩
    let e' : Fin m → idealToSubalgebra hsp_id := fun i ↦ ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hli' : LinearIndependent K e' := LinearIndependent.of_comp
      (idealToSubalgebra hsp_id).toSubmodule.subtype hli
    have hsp' : ⊤ ≤ Submodule.span K (Set.range e') := by
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span K (Set.range e) := hx
      refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : idealToSubalgebra hsp_id) ∈
          Submodule.span K (Set.range e')) ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v hu hv ihu ihv
        exact Submodule.add_mem _ ihu ihv
      · intro r u hu ihu
        exact Submodule.smul_mem _ r ihu
    rw [isEvolutionSubalgebra_iff]
    refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli' hsp') fun i j hij ↦
      Subtype.ext ?_
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    exact horth i j hij
  have hdim : Module.finrank K (tidSpan K (Set.range e)) = m := by
    rw [htid, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hli, halg, htid, hev, hdim⟩

/-- Any `m` minimal idempotents `e : Fin m → A` generating distinct minimal ideals span an
`m`-dimensional evolution subalgebra `algSpan K (Set.range e)` with natural basis `e`. -/
theorem algSpan_eq_span_and_isEvolutionSubalgebra_of_minimalIdempotents {m : ℕ} (e : Fin m → A)
    (he : ∀ i : Fin m, IsMinimalIdempotent K (e i))
    (hne : ∀ i j : Fin m, i ≠ j → tidSpan K {e i} ≠ tidSpan K {e j}) :
    LinearIndependent K e ∧
      (algSpan K (Set.range e)).toSubmodule = Submodule.span K (Set.range e) ∧
      IsEvolutionSubalgebra K (algSpan K (Set.range e)) ∧
      Module.finrank K (algSpan K (Set.range e)) = m := by
  have he_sq : ∀ i : Fin m, e i * e i = e i :=
    fun i ↦ ((isMinimalIdempotent_iff K _).mp (he i)).1
  have horth : ∀ i j : Fin m, i ≠ j → e i * e j = 0 := fun i j hij ↦
    (isNonzeroIdempotent_add_of_isMinimalIdempotent_ne (he i) (he j) (hne i j hij)).1
  have hli : LinearIndependent K e :=
    linearIndependent_of_orthogonal_idempotents e he_sq (fun i ↦ (he i).ne_zero) horth
  let S : NonUnitalSubalgebra K A :=
    { carrier := Submodule.span K (Set.range e)
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r _ hx ↦ (Submodule.span K (Set.range e)).smul_mem r hx
      mul_mem' := by
        intro x y hx hy
        refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ Submodule.span K (Set.range e))
          ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
          (fun r u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) hx
        rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction (p := fun w _ ↦ e i * w ∈ Submodule.span K (Set.range e))
          ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
          (fun r u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hy
        rintro _ ⟨j, rfl⟩
        by_cases hij : i = j
        · subst hij; rw [he_sq i]; exact Submodule.subset_span ⟨i, rfl⟩
        · rw [horth i j hij]; exact Submodule.zero_mem _ }
  have halg_eq : algSpan K (Set.range e) = S :=
    le_antisymm (algSpan_le_iff.mpr Submodule.subset_span)
      (by intro x hx
          change x ∈ (algSpan K (Set.range e) : Set A)
          refine Submodule.span_induction (p := fun u _ ↦ u ∈ algSpan K (Set.range e))
            (fun y hy ↦ mem_algSpan_of_mem hy) (zero_mem _)
            (fun u v _ _ hu hv ↦ add_mem hu hv) (fun r u _ hu ↦ SMulMemClass.smul_mem r hu) hx)
  have halg_sub : (algSpan K (Set.range e)).toSubmodule = Submodule.span K (Set.range e) :=
    congrArg NonUnitalSubalgebra.toSubmodule halg_eq
  have hev : IsEvolutionSubalgebra K (algSpan K (Set.range e)) := by
    let e' : Fin m → algSpan K (Set.range e) := fun i ↦ ⟨e i, mem_algSpan_of_mem ⟨i, rfl⟩⟩
    have hli' : LinearIndependent K e' := LinearIndependent.of_comp
      (algSpan K (Set.range e)).toSubmodule.subtype hli
    have hsp' : ⊤ ≤ Submodule.span K (Set.range e') := by
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span K (Set.range e) := halg_sub ▸ hx
      refine Submodule.span_induction (p := fun y hy ↦
          (⟨y, by change y ∈ (algSpan K (Set.range e)).toSubmodule; rw [halg_sub]; exact hy⟩ :
            algSpan K (Set.range e)) ∈ Submodule.span K (Set.range e'))
        ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v hu hv ihu ihv; exact Submodule.add_mem _ ihu ihv
      · intro r u hu ihu; exact Submodule.smul_mem _ r ihu
    rw [isEvolutionSubalgebra_iff]
    refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli' hsp') fun i j hij ↦
      Subtype.ext ?_
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    exact horth i j hij
  have hdim : Module.finrank K (algSpan K (Set.range e)) = m := by
    change Module.finrank K (algSpan K (Set.range e)).toSubmodule = m
    rw [halg_sub, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hli, halg_sub, hev, hdim⟩

/-- Witness for line 1104: for a minimal non-natural idempotent `u`, `algSpan ℚ {u} = ℚ ∙ u` can
have strictly smaller dimension than `tidSpan ℚ {u}` (`1 < 2`). Here `A = OfMatrix !![2, 1; -1, 0]`
is simple over `ℚ` and `u = e₀ + e₁` is a minimal idempotent with `tidSpan ℚ {u} = ⊤`. -/
theorem minimalIdempotents_algSpan_ne_tidSpan_witness :
    let ω : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; -1, 0]
    let u : EvolutionAlgebra.OfMatrix ω :=
      EvolutionAlgebra.stdBasis ω 0 + EvolutionAlgebra.stdBasis ω 1
    IsMinimalIdempotent ℚ u ∧
      (algSpan ℚ {u}).toSubmodule ≠ tidSpan ℚ {u} ∧
      Module.finrank ℚ (algSpan ℚ {u}) = 1 ∧
      Module.finrank ℚ (tidSpan ℚ {u}) = 2 := by
  intro ω u
  have hdet : ω.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [ω]
  have hsc : (EvolutionAlgebra.matrixDigraph ω).IsStronglyConnected := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [ω])
    · exact Relation.ReflTransGen.single (by simp [ω])
    · exact Relation.ReflTransGen.head (b := (0 : Fin 2)) (by simp [ω])
        (Relation.ReflTransGen.single (by simp [ω]))
  have hS : NonAssocAlgebra.IsSimple ℚ (EvolutionAlgebra.OfMatrix ω) :=
    (EvolutionAlgebra.isSimple_ofMatrix_iff ω).mpr ⟨inferInstance, hdet, hsc⟩
  have hu_ne : u ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [u, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.ofMatrix_zero_apply] at h0
  have hu_sq : u * u = u := funext fun j ↦ by
    rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two]
    fin_cases j
    · simp [u, ω, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply]
      norm_num
    · simp [u, ω, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply]
  obtain ⟨hmin, htid⟩ := isMinimalIdempotent_of_isSimple_of_isNonzeroIdempotent hS ⟨hu_ne, hu_sq⟩
  have hev := algSpan_eq_span_and_isEvolutionSubalgebra_of_minimalIdempotents (K := ℚ)
    (e := fun _ : Fin 1 ↦ u) (fun _ ↦ hmin) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  have hrange : Set.range (fun _ : Fin 1 ↦ u) = {u} := by ext x; simp
  rw [hrange] at hev
  have hdim_tid : Module.finrank ℚ (tidSpan ℚ {u}) = 2 := by
    rw [htid, finrank_top, EvolutionAlgebra.finrank_ofMatrix, Fintype.card_fin]
  have hne : (algSpan ℚ {u}).toSubmodule ≠ tidSpan ℚ {u} := fun h ↦ by
    have h1 := hev.2.2.2
    have hd : Module.finrank ℚ (algSpan ℚ {u}).toSubmodule = Module.finrank ℚ (tidSpan ℚ {u}) :=
      congrArg (fun S : Submodule ℚ (EvolutionAlgebra.OfMatrix ω) ↦ Module.finrank ℚ S) h
    change Module.finrank ℚ (algSpan ℚ {u}).toSubmodule = 1 at h1
    omega
  exact ⟨hmin, hne, hev.2.2.2, hdim_tid⟩

end OrthogonalMinimalIdempotents

end Papers.arxiv_2505_01444
