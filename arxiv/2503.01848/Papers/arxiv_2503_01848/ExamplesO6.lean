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

public import Papers.arxiv_2503_01848.BooleanCenter
public import Papers.arxiv_2503_01848.SasakiSets

/-!
# Examples Based on the Six-Element Benzene Implicative Ortholattice $O_6$

This module formalizes all seven examples based on the six-element benzene implicative
ortholattice $O_6 = \{0, a, b, c, d, 1\}$ in Lavinia Corina Ciungu,
*Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v5`), together with its
canonical isomorphism to `BenzeneO6`, its associated orthogonality space $(X', \perp)$ and
orthoclosed-set lattice $\mathcal{CL}(X', \perp)$, and verified counterexamples to two
discrepancies in the compiled source. All proofs use only standard Lean axioms.

## Source correspondence

Corresponds to the $O_6$-based examples in
`Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Example 2.22 (`Implicative-ortholattices_as_orthogonality_spaces.tex:553`): `ExO6`,
  `ExO6.instImplicativeOrtholattice`, `exO6EquivBenzeneO6`, `ExO6.bCompl_table`,
  `ExO6.cap_eq_capTable`, `not_ioml_exO6`, `not_forall_cap_imp_self_exO6`,
  `exO6_dioml60_remark1`, `exO6_dioml60_remark2`.
- Example 3.10 (`:857`): `nzA`, `nzB`, `nzC`, `nzD`, `nzOne`, `perpSingleton_nzA`,
  `perpSingleton_nzB`, `perpSingleton_nzC`, `perpSingleton_nzD`, `perpSingleton_nzOne`,
  `clA`, `clB`, `clC`, `clD`, `exO6_orthoclosed_eq_six`, `exO6_ooml60_part2`,
  `exO6_ooml60_part3`, `exO6EquivOrthoclosed`, `exO6_ooml60_table_checks`,
  `not_ioml_orthoclosed_exO6`, `not_forall_cap_imp_self_orthoclosed_exO6`.
- Example 4.17 (`:1220`): `exO6_cioml60_60_part1_literal_refutation`,
  `exO6_cioml60_60_part1_sasakiProj_a_holds`, `exO6_cioml60_60_part1_repaired`,
  `not_forall_iolOrtho_sasakiProj_exO6`, `exO6_cioml60_60_part2`, `exO6_cioml60_60_part3`.
- Example 5.15 (`:1470`): `exO6_cioml140_10_part1`, `exO6_cioml140_10_part2`,
  `exO6_cioml140_10_part3`.
- Example 6.10 (`:1679`): `not_exists_isFullSasakiProjSet_exO6`.
- Example 7.11 (`:1979`): `not_isDaceySpace_exO6`, `isEmpty_sasakiMap_clC`,
  `not_isSasakiSpace_exO6`.
- Example 7.13 (`:2063`): `isBlock_exO6_ad`, `isBlock_exO6_ac`, `isBlock_exO6_bd`,
  `isBlock_exO6_one`, `exO6_block_ac_unique_decomp`, `exO6_block_ad_two_decomps`,
  `not_isNormal_exO6`.

## Formalization Notes

1. In `arXiv:2503.01848v5`, Example 4.17(1)
   (`Implicative-ortholattices_as_orthogonality_spaces.tex:1223`) states that in $O_6$ we have
   $\varphi_a b \perp c$ while $b \not\perp \varphi_a c$. However, from the $\wedge_Q$ table in
   Example 2.22 (`:553`) and Definition 4.1 (`:909`), $\varphi_a c = c \Cap a = 0$, and
   $b \perp 0$ holds in every implicative ortholattice (in fact
   $\varphi_a x \perp z \implies x \perp \varphi_a z$ holds for all $x, z \in O_6$; see
   `exO6_cioml60_60_part1_literal_refutation` and `exO6_cioml60_60_part1_sasakiProj_a_holds`).
   The intended conclusion—that $O_6$ witnesses the necessity of the i-OML hypothesis in
   Theorem 4.5 (`:1022`)—is valid and witnessed by $(b, c, a)$:
   $\varphi_b c = 0 \perp a$, whereas $\varphi_b a = b$ and $c \not\perp b$ (see
   `exO6_cioml60_60_part1_repaired` and `not_forall_iolOrtho_sasakiProj_exO6`).
2. In `arXiv:2503.01848v5`, Example 7.13 (`:2063-2071`) claims that the associated orthogonality
   space $(X', \perp)$ of $O_6$ is normal. While the block partition $(\{a\}, \{c\})$ of
   $\{a, c\}$ admits the unique decomposition $(\{a\}, \{c, d\})$ (`exO6_block_ac_unique_decomp`),
   the block partition $(\{a\}, \{d\})$ of $\{a, d\}$ admits two distinct decompositions,
   $(\{a\}, \{c, d\})$ and $(\{a, b\}, \{d\})$ (`exO6_block_ad_two_decomps`), so $(X', \perp)$
   is not normal (`not_isNormal_exO6`).
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra
open PaperLib.Orthoposet PaperLib.Orthoposet.OrthogonalitySpace

/-! ### The six-element benzene implicative ortholattice `ExO6` -/

/-- The six-element carrier $O_6 = \{0, a, b, c, d, 1\}$ from Example 2.22. -/
inductive ExO6 : Type
  /-- Bottom element `0`. -/ | zero
  /-- Lower-left element `a`. -/ | a
  /-- Upper-left element `b`. -/ | b
  /-- Upper-right element `c = a^*`. -/ | c
  /-- Lower-right element `d = b^*`. -/ | d
  /-- Top element `1`. -/ | one
  deriving DecidableEq, Repr

namespace ExO6

/-- Explicit six-element `Fintype` enumeration of `ExO6`. -/
instance instFintype : Fintype ExO6 where
  elems := ⟨([zero, a, b, c, d, one] : List ExO6), by decide⟩
  complete x := by cases x <;> decide

/-- `ExO6` is nontrivial. -/
instance instNontrivial : Nontrivial ExO6 := ⟨⟨zero, one, by decide⟩⟩
/-- Bottom element `0` of `ExO6`. -/
instance instZero : Zero ExO6 := ⟨zero⟩
/-- Top element `1` of `ExO6`. -/
instance instOne : One ExO6 := ⟨one⟩

/-- Zero equals `ExO6.zero`. -/
@[simp, grind =] lemma zero_eq : (0 : ExO6) = zero := by rfl
/-- One equals `ExO6.one`. -/
@[simp, grind =] lemma one_eq : (1 : ExO6) = one := by rfl

/-- Implication operation table of $O_6$ from Example 2.22. -/
def impTable : ExO6 → ExO6 → ExO6
  | zero, _ => one
  | a, zero | a, c | a, d => c
  | a, a | a, b | a, one => one
  | b, zero | b, d => d
  | b, c => c
  | b, a | b, b | b, one => one
  | c, zero | c, a => a
  | c, b => b
  | c, c | c, d | c, one => one
  | d, zero | d, a | d, b => b
  | d, c | d, d | d, one => one
  | one, y => y

/-- BE preorder on `ExO6`: $x \le y \iff x \to y = 1$. -/
instance instLE : LE ExO6 := ⟨fun x y ↦ impTable x y = one⟩
/-- Decidability of the BE preorder on `ExO6`. -/
instance instDecidableLE (x y : ExO6) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = one))

/-- `BEAlgebra` structure on `ExO6`. -/
instance instBEAlgebra : BEAlgebra ExO6 where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `BoundedBEAlgebra` structure on `ExO6`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra ExO6 where zero_le x := by cases x <;> rfl
/-- `InvolutiveBEAlgebra` structure on `ExO6`. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra ExO6 where
  bCompl_bCompl x := by rw [bCompl_def, bCompl_def]; cases x <;> rfl
/-- `ImplicativeBEAlgebra` structure on `ExO6`. -/
instance instImplicativeBEAlgebra : ImplicativeBEAlgebra ExO6 where
  imp_imp_self_left x y := by cases x <;> cases y <;> rfl
/-- `ImplicativeOrtholattice` structure on `ExO6`. -/
instance instImplicativeOrtholattice : ImplicativeOrtholattice ExO6 where

/-- Evaluation of `imp` on `ExO6` via `impTable`. -/
@[simp, grind =] lemma imp_eq_impTable (x y : ExO6) : imp x y = impTable x y := by rfl
/-- Evaluation of `bCompl` on `ExO6` via `impTable`. -/
@[simp, grind =] lemma bCompl_eq_impTable (x : ExO6) : bCompl x = impTable x zero := by
  rw [bCompl_def, imp_eq_impTable, zero_eq]
/-- Evaluation of `cup` on `ExO6` via `impTable`. -/
@[simp, grind =] lemma cup_eq_impTable (x y : ExO6) : cup x y = impTable (impTable x y) y := by
  rw [cup_def, imp_eq_impTable, imp_eq_impTable]

/-- Explicit $\wedge_Q$ table of $O_6$ from Example 2.22. -/
def capTable : ExO6 → ExO6 → ExO6
  | zero, _ | _, zero => zero
  | a, a | a, one | b, a => a
  | a, b | b, b | b, one => b
  | a, c | a, d | b, c | b, d | c, a | c, b | d, a | d, b => zero
  | c, c | c, one | d, c => c
  | c, d | d, d | d, one => d
  | one, y => y

/-- Explicit complement table on `ExO6`:
$0^* = 1$, $a^* = c$, $b^* = d$, $c^* = a$, $d^* = b$, $1^* = 0$. -/
theorem bCompl_table :
    bCompl zero = one ∧ bCompl a = c ∧ bCompl b = d ∧
    bCompl c = a ∧ bCompl d = b ∧ bCompl one = zero := by
  simp only [bCompl_eq_impTable]; decide

/-- The derived operation $\wedge_Q$ (`cap`) on `ExO6` agrees with `capTable`. -/
@[simp, grind =] theorem cap_eq_capTable (x y : ExO6) : cap x y = capTable x y := by
  rw [cap_def]; simp only [bCompl_eq_impTable, imp_eq_impTable]; cases x <;> cases y <;> rfl

/-- Decidable characterization of `leL` on `ExO6`. -/
lemma leL_iff_table (x y : ExO6) :
    leL x y ↔ x = impTable (impTable x (impTable y zero)) zero := by
  rw [leL_iff, bCompl_eq_impTable, imp_eq_impTable, bCompl_eq_impTable]
/-- Decidable characterization of `leQ` on `ExO6`. -/
lemma leQ_iff_table (x y : ExO6) : leQ x y ↔ x = capTable x y := by
  rw [leQ_iff, cap_eq_capTable]
/-- Decidable characterization of `iolOrtho` on `ExO6`. -/
lemma iolOrtho_iff_table (x y : ExO6) : iolOrtho x y ↔ impTable x zero = impTable x y := by
  rw [iolOrtho_iff, bCompl_eq_impTable, imp_eq_impTable]

end ExO6

private def exO6ToBenzene : ExO6 → BenzeneO6
  | .zero => .bot | .a => .a | .b => .bCompl
  | .c => .aCompl | .d => .b | .one => .top

private def benzeneToExO6 : BenzeneO6 → ExO6
  | .bot => .zero | .a => .a | .b => .d
  | .bCompl => .b | .aCompl => .c | .top => .one

/-- Canonical isomorphism between `ExO6` and `BenzeneO6` (equipped with its canonical
implicative ortholattice structure `Ortholattice.toImplicativeOrtholattice`). -/
def exO6EquivBenzeneO6 :
    @ImplicativeOrtholatticeEquiv ExO6 BenzeneO6 _
      (QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance) :=
  @ImplicativeOrtholatticeEquiv.mk ExO6 BenzeneO6 _
    (QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance)
    { toFun := exO6ToBenzene, invFun := benzeneToExO6
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }
    (fun x y ↦ by
      change exO6ToBenzene (imp x y) =
        @imp BenzeneO6
          (QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance).toBEAlgebra
          (exO6ToBenzene x) (exO6ToBenzene y)
      rw [QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup]
      cases x <;> cases y <;> decide)
    (by
      change exO6ToBenzene 0 =
        @Zero.zero BenzeneO6
          (QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance).toZero
      rw [QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_zero]; rfl)

/-- Evaluation of `exO6EquivBenzeneO6` on all six elements. -/
theorem exO6EquivBenzeneO6_table :
    exO6EquivBenzeneO6 .zero = .bot ∧ exO6EquivBenzeneO6 .a = .a ∧
    exO6EquivBenzeneO6 .b = .bCompl ∧ exO6EquivBenzeneO6 .c = .aCompl ∧
    exO6EquivBenzeneO6 .d = .b ∧ exO6EquivBenzeneO6 .one = .top := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Example 2.22: $a \Cap (d \to a) = b \ne a$, witnessing that `ExO6` is not an
implicative orthomodular lattice. -/
theorem not_ioml_exO6 : cap ExO6.a (imp ExO6.d ExO6.a) = ExO6.b ∧ ExO6.b ≠ ExO6.a := by
  simp only [ExO6.cap_eq_capTable, ExO6.imp_eq_impTable]; decide

/-- `ExO6` violates the implicative orthomodular identity $x \Cap (y \to x) = x$. -/
theorem not_forall_cap_imp_self_exO6 : ¬ ∀ x y : ExO6, cap x (imp y x) = x := fun h ↦
  not_ioml_exO6.2 (not_ioml_exO6.1 ▸ h ExO6.a ExO6.d)

/-- Example 2.22 Remark (1): $a \le_L b$, $a \not\le_Q b$, and
$b \Cup a = a \ne b$, confirming the necessity of i-OML in Theorem 2.16. -/
theorem exO6_dioml60_remark1 :
    leL ExO6.a ExO6.b ∧ ¬ leQ ExO6.a ExO6.b ∧
    cup ExO6.b ExO6.a = ExO6.a ∧ ExO6.a ≠ ExO6.b := by
  simp only [ExO6.leL_iff_table, ExO6.leQ_iff_table, ExO6.cup_eq_impTable]; decide

/-- Example 2.22 Remark (2): the four displayed witnesses confirming the necessity
of the i-OML hypothesis in Theorem 2.20. -/
theorem exO6_dioml60_remark2 :
    (imp (imp ExO6.b ExO6.c) (cap ExO6.c ExO6.b) = ExO6.a ∧ ExO6.a ≠ ExO6.b) ∧
    (ExO6.b ≤ ExO6.a ∧ leL ExO6.a ExO6.b ∧ ExO6.a ≠ ExO6.b) ∧
    (cap ExO6.a (bCompl ExO6.b) = 0 ∧ cap ExO6.a ExO6.b = ExO6.b ∧ ExO6.b ≠ ExO6.a) ∧
    (imp ExO6.b (cap ExO6.b ExO6.c) = ExO6.d ∧ imp ExO6.b ExO6.c = ExO6.c ∧
      ExO6.d ≠ ExO6.c) := by
  simp only [ExO6.imp_eq_impTable, ExO6.cap_eq_capTable, ExO6.bCompl_eq_impTable,
    ExO6.leL_iff_table, ExO6.zero_eq]
  decide

/-! ### Associated orthogonality space and orthoclosed subsets -/

/-- Nonzero element `a` of `Nonzero ExO6`. -/
def nzA : Nonzero ExO6 := ⟨.a, by decide⟩
/-- Nonzero element `b` of `Nonzero ExO6`. -/
def nzB : Nonzero ExO6 := ⟨.b, by decide⟩
/-- Nonzero element `c` of `Nonzero ExO6`. -/
def nzC : Nonzero ExO6 := ⟨.c, by decide⟩
/-- Nonzero element `d` of `Nonzero ExO6`. -/
def nzD : Nonzero ExO6 := ⟨.d, by decide⟩
/-- Nonzero element `1` of `Nonzero ExO6`. -/
def nzOne : Nonzero ExO6 := ⟨.one, by decide⟩

@[simp, grind =] lemma nzA_val : nzA.val = ExO6.a := by rfl
@[simp, grind =] lemma nzB_val : nzB.val = ExO6.b := by rfl
@[simp, grind =] lemma nzC_val : nzC.val = ExO6.c := by rfl
@[simp, grind =] lemma nzD_val : nzD.val = ExO6.d := by rfl
@[simp, grind =] lemma nzOne_val : nzOne.val = ExO6.one := by rfl

/-- Exhaustion of the five elements of `Nonzero ExO6`. -/
lemma exO6_nonzero_cases (u : Nonzero ExO6) :
    u = nzA ∨ u = nzB ∨ u = nzC ∨ u = nzD ∨ u = nzOne := by
  rcases u with ⟨x, hx⟩
  cases x
  · exact (hx rfl).elim
  all_goals simp [nzA, nzB, nzC, nzD, nzOne]

private lemma exO6_nonzero_ortho_iff (u v : Nonzero ExO6) :
    ortho u v ↔
      (u = nzA ∧ (v = nzC ∨ v = nzD)) ∨ (u = nzB ∧ v = nzD) ∨
      (u = nzC ∧ v = nzA) ∨ (u = nzD ∧ (v = nzA ∨ v = nzB)) := by
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases exO6_nonzero_cases v with rfl | rfl | rfl | rfl | rfl <;>
    simp only [ortho_nonzero_iff, ExO6.iolOrtho_iff_table, nzA_val, nzB_val, nzC_val, nzD_val,
      nzOne_val, Nonzero.ext_iff] <;>
    decide

/-- Example 3.10(1): $a^\perp = \{c, d\}$. -/
theorem perpSingleton_nzA : perpSingleton nzA = ({nzC, nzD} : Set (Nonzero ExO6)) := by
  ext u; rw [mem_perpSingleton, exO6_nonzero_ortho_iff]
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [nzA, nzB, nzC, nzD, nzOne]
/-- Example 3.10(1): $b^\perp = \{d\}$. -/
theorem perpSingleton_nzB : perpSingleton nzB = ({nzD} : Set (Nonzero ExO6)) := by
  ext u; rw [mem_perpSingleton, exO6_nonzero_ortho_iff]
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [nzA, nzB, nzC, nzD, nzOne]
/-- Example 3.10(1): $c^\perp = \{a\}$. -/
theorem perpSingleton_nzC : perpSingleton nzC = ({nzA} : Set (Nonzero ExO6)) := by
  ext u; rw [mem_perpSingleton, exO6_nonzero_ortho_iff]
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [nzA, nzB, nzC, nzD, nzOne]
/-- Example 3.10(1): $d^\perp = \{a, b\}$. -/
theorem perpSingleton_nzD : perpSingleton nzD = ({nzA, nzB} : Set (Nonzero ExO6)) := by
  ext u; rw [mem_perpSingleton, exO6_nonzero_ortho_iff]
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [nzA, nzB, nzC, nzD, nzOne]
/-- Example 3.10(1): $1^\perp = \emptyset$. -/
theorem perpSingleton_nzOne : perpSingleton nzOne = (∅ : Set (Nonzero ExO6)) := by
  ext u; rw [mem_perpSingleton, exO6_nonzero_ortho_iff]
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [nzA, nzB, nzC, nzD, nzOne]

private lemma perpSet_clC_set : perpSet ({nzA, nzB} : Set (Nonzero ExO6)) = {nzD} := by
  rw [Set.insert_eq nzA {nzB}, perpSet_union, ← perpSingleton_def, ← perpSingleton_def,
    perpSingleton_nzA, perpSingleton_nzB]
  ext u
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;>
    simp [nzA, nzB, nzC, nzD, nzOne]

private lemma perpSet_clD_set : perpSet ({nzC, nzD} : Set (Nonzero ExO6)) = {nzA} := by
  rw [Set.insert_eq nzC {nzD}, perpSet_union, ← perpSingleton_def, ← perpSingleton_def,
    perpSingleton_nzC, perpSingleton_nzD]
  ext u
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;>
    simp [nzA, nzB, nzC, nzD, nzOne]

/-- The orthoclosed subset $A = \{a\} \in \mathcal{CL}(X', \perp)$. -/
def clA : Orthoclosed (Nonzero ExO6) :=
  ⟨{nzA}, by rw [isOrthoclosed_iff, ← perpSingleton_def, perpSingleton_nzA, perpSet_clD_set]⟩
/-- The orthoclosed subset $B = \{d\} \in \mathcal{CL}(X', \perp)$. -/
def clB : Orthoclosed (Nonzero ExO6) :=
  ⟨{nzD}, by rw [isOrthoclosed_iff, ← perpSingleton_def, perpSingleton_nzD, perpSet_clC_set]⟩
/-- The orthoclosed subset $C = \{a, b\} \in \mathcal{CL}(X', \perp)$. -/
def clC : Orthoclosed (Nonzero ExO6) :=
  ⟨{nzA, nzB}, by rw [isOrthoclosed_iff, perpSet_clC_set, ← perpSingleton_def, perpSingleton_nzD]⟩
/-- The orthoclosed subset $D = \{c, d\} \in \mathcal{CL}(X', \perp)$. -/
def clD : Orthoclosed (Nonzero ExO6) :=
  ⟨{nzC, nzD}, by rw [isOrthoclosed_iff, perpSet_clD_set, ← perpSingleton_def, perpSingleton_nzA]⟩

@[simp, grind =] lemma coe_clA : (clA : Set (Nonzero ExO6)) = {nzA} := by rfl
@[simp, grind =] lemma coe_clB : (clB : Set (Nonzero ExO6)) = {nzD} := by rfl
@[simp, grind =] lemma coe_clC : (clC : Set (Nonzero ExO6)) = {nzA, nzB} := by rfl
@[simp, grind =] lemma coe_clD : (clD : Set (Nonzero ExO6)) = {nzC, nzD} := by rfl

private lemma perpSet_exO6_cases (S : Set (Nonzero ExO6)) :
    perpSet S = ∅ ∨ perpSet S = {nzA} ∨ perpSet S = {nzD} ∨
    perpSet S = {nzA, nzB} ∨ perpSet S = {nzC, nzD} ∨ perpSet S = Set.univ := by
  by_cases h1 : nzOne ∈ S
  · exact Or.inl <| Set.subset_empty_iff.mp <| (perpSingleton_def nzOne ▸ perpSingleton_nzOne) ▸
      perpSet_anti (Set.singleton_subset_iff.mpr h1)
  · by_cases hc : nzC ∈ S
    · rcases Set.subset_singleton_iff_eq.mp ((perpSingleton_def nzC ▸ perpSingleton_nzC) ▸
        perpSet_anti (Set.singleton_subset_iff.mpr hc)) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · by_cases hb : nzB ∈ S
      · rcases Set.subset_singleton_iff_eq.mp ((perpSingleton_def nzB ▸ perpSingleton_nzB) ▸
          perpSet_anti (Set.singleton_subset_iff.mpr hb)) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · by_cases ha : nzA ∈ S
        · by_cases hd : nzD ∈ S
          · refine Or.inl (Set.eq_empty_of_subset_empty fun u hu ↦ ?_)
            have huA : u ∈ ({nzC, nzD} : Set (Nonzero ExO6)) :=
              (perpSingleton_def nzA ▸ perpSingleton_nzA) ▸
                perpSet_anti (Set.singleton_subset_iff.mpr ha) hu
            have huD : u ∈ ({nzA, nzB} : Set (Nonzero ExO6)) :=
              (perpSingleton_def nzD ▸ perpSingleton_nzD) ▸
                perpSet_anti (Set.singleton_subset_iff.mpr hd) hu
            rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;>
              simp [nzA, nzB, nzC, nzD, nzOne] at huA huD
          · right; right; right; right; left
            have hS : S = {nzA} := Set.Subset.antisymm (fun u hu ↦ by
              rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp_all)
              (Set.singleton_subset_iff.mpr ha)
            rw [hS, ← perpSingleton_def, perpSingleton_nzA]
        · by_cases hd : nzD ∈ S
          · right; right; right; left
            have hS : S = {nzD} := Set.Subset.antisymm (fun u hu ↦ by
              rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp_all)
              (Set.singleton_subset_iff.mpr hd)
            rw [hS, ← perpSingleton_def, perpSingleton_nzD]
          · right; right; right; right; right
            have hS : S = ∅ := Set.eq_empty_of_subset_empty fun u hu ↦ by
              rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;> simp_all
            rw [hS, perpSet_empty]

private lemma orthoclosed_eq_of_coe {U V : Orthoclosed (Nonzero ExO6)}
    (h : (U : Set (Nonzero ExO6)) = V) : U = V :=
  Orthoclosed.ext fun _ ↦ by rw [← SetLike.mem_coe, ← SetLike.mem_coe, h]

/-- Example 3.10(1): the orthoclosed subsets of `(Nonzero ExO6, ⊥)` are precisely
$\{\emptyset, A, B, C, D, X'\}$. -/
theorem exO6_orthoclosed_eq_six (U : Orthoclosed (Nonzero ExO6)) :
    U = ⊥ ∨ U = clA ∨ U = clB ∨ U = clC ∨ U = clD ∨ U = ⊤ := by
  have hU : (U : Set (Nonzero ExO6)) = perpSet (perpSet (U : Set (Nonzero ExO6))) :=
    U.perpSet_perpSet.symm
  rcases perpSet_exO6_cases (perpSet (U : Set (Nonzero ExO6))) with h | h | h | h | h | h
  · exact Or.inl (orthoclosed_eq_of_coe (hU.trans (h.trans Orthoclosed.coe_bot.symm)))
  · exact Or.inr (Or.inl (orthoclosed_eq_of_coe (hU.trans h)))
  · exact Or.inr (Or.inr (Or.inl (orthoclosed_eq_of_coe (hU.trans h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (orthoclosed_eq_of_coe (hU.trans h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (orthoclosed_eq_of_coe (hU.trans h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (orthoclosed_eq_of_coe (hU.trans (h.trans Orthoclosed.coe_top.symm)))))))

/-- Example 3.10(2): $b \Cap c = 0$ while $b \not\perp c$, showing the i-OML
hypothesis in Proposition 3.5 is essential. -/
theorem exO6_ooml60_part2 : cap ExO6.b ExO6.c = 0 ∧ ¬ iolOrtho ExO6.b ExO6.c := by
  simp only [ExO6.cap_eq_capTable, ExO6.iolOrtho_iff_table, ExO6.zero_eq]; decide

/-- Example 3.10(3): $a \perp d$ and $a \Cap d^* = b \ne a$, confirming
Proposition 3.6. -/
theorem exO6_ooml60_part3 :
    iolOrtho ExO6.a ExO6.d ∧ cap ExO6.a (bCompl ExO6.d) = ExO6.b ∧ ExO6.b ≠ ExO6.a := by
  simp only [ExO6.iolOrtho_iff_table, ExO6.cap_eq_capTable, ExO6.bCompl_eq_impTable]; decide

private def exO6ToOrthoclosed : ExO6 → Orthoclosed (Nonzero ExO6)
  | .zero => ⊥ | .a => clA | .b => clC
  | .c => clD | .d => clB | .one => ⊤

private lemma exO6_leL_iff_explicit (x y : ExO6) :
    leL x y ↔ x = .zero ∨ y = .one ∨ x = y ∨ (x = .a ∧ y = .b) ∨ (x = .d ∧ y = .c) := by
  rw [ExO6.leL_iff_table]; revert x y; decide

private lemma mem_exO6ToOrthoclosed_iff (x : ExO6) (u : Nonzero ExO6) :
    u ∈ (exO6ToOrthoclosed x : Set (Nonzero ExO6)) ↔ leL u.val x := by
  rw [exO6_leL_iff_explicit]
  rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;>
    cases x <;> simp [exO6ToOrthoclosed, nzA, nzB, nzC, nzD, nzOne]

private lemma exO6ToOrthoclosed_injective : Function.Injective exO6ToOrthoclosed := by
  intro x y hxy
  have hmem : ∀ u : Nonzero ExO6, leL u.val x ↔ leL u.val y := fun u ↦ by
    rw [← mem_exO6ToOrthoclosed_iff, ← mem_exO6ToOrthoclosed_iff, hxy]
  by_cases hx : x = 0
  · subst hx; by_cases hy : y = 0
    · exact hy.symm
    · exact (hy (leL_antisymm ((hmem ⟨y, hy⟩).mpr (ImplicativeOrtholattice.leL_refl y))
        (zero_leL y))).elim
  · by_cases hy : y = 0
    · subst hy; exact (hx (leL_antisymm ((hmem ⟨x, hx⟩).mp (ImplicativeOrtholattice.leL_refl x))
        (zero_leL x))).elim
    · exact leL_antisymm ((hmem ⟨x, hx⟩).mp (ImplicativeOrtholattice.leL_refl x))
        ((hmem ⟨y, hy⟩).mpr (ImplicativeOrtholattice.leL_refl y))

private lemma exO6ToOrthoclosed_surjective : Function.Surjective exO6ToOrthoclosed := fun U ↦
  match exO6_orthoclosed_eq_six U with
  | .inl h => ⟨.zero, h.symm⟩ | .inr (.inl h) => ⟨.a, h.symm⟩
  | .inr (.inr (.inl h)) => ⟨.d, h.symm⟩ | .inr (.inr (.inr (.inl h))) => ⟨.b, h.symm⟩
  | .inr (.inr (.inr (.inr (.inl h)))) => ⟨.c, h.symm⟩
  | .inr (.inr (.inr (.inr (.inr h)))) => ⟨.one, h.symm⟩

private lemma exO6_leL_imp_iff_ortho (x y u : ExO6) (hu : u ≠ 0) :
    leL u (imp x y) ↔
      ∀ v : ExO6, v ≠ 0 → leL v x →
        (∀ w : ExO6, w ≠ 0 → leL w y → iolOrtho v w) → iolOrtho u v := by
  simp only [ExO6.leL_iff_table, ExO6.imp_eq_impTable, ExO6.iolOrtho_iff_table, ExO6.zero_eq]
  revert x y u hu; decide

/-- Canonical implicative ortholattice isomorphism between `ExO6` and
$\mathcal{CL}(X', \perp)$ (`orthoclosedImplicativeOrtholattice ExO6`), matching
$0 \mapsto \emptyset$, $a \mapsto A$, $b \mapsto C$, $c \mapsto D$, $d \mapsto B$, $1 \mapsto X'$.
-/
noncomputable def exO6EquivOrthoclosed :
    @ImplicativeOrtholatticeEquiv ExO6 (Orthoclosed (Nonzero ExO6)) _
      (orthoclosedImplicativeOrtholattice ExO6) :=
  @ImplicativeOrtholatticeEquiv.mk ExO6 (Orthoclosed (Nonzero ExO6)) _
    (orthoclosedImplicativeOrtholattice ExO6)
    (Equiv.ofBijective exO6ToOrthoclosed
      ⟨exO6ToOrthoclosed_injective, exO6ToOrthoclosed_surjective⟩)
    (fun x y ↦ by
      apply Orthoclosed.ext; intro u
      change u ∈ (exO6ToOrthoclosed (imp x y) : Set (Nonzero ExO6)) ↔
        u ∈ ((@imp _ (orthoclosedImplicativeOrtholattice ExO6).toBEAlgebra
          (exO6ToOrthoclosed x) (exO6ToOrthoclosed y) : Orthoclosed (Nonzero ExO6)) :
            Set (Nonzero ExO6))
      rw [orthoclosedIOL_imp_coe, mem_exO6ToOrthoclosed_iff, mem_perpSet,
        exO6_leL_imp_iff_ortho x y u.val u.ne_zero]
      constructor
      · intro h v ⟨hvx, hvperp⟩
        exact h v.val v.ne_zero ((mem_exO6ToOrthoclosed_iff x v).mp hvx) fun w hw hwy ↦
          (mem_perpSet.mp hvperp) ⟨w, hw⟩ ((mem_exO6ToOrthoclosed_iff y _).mpr hwy)
      · intro h v hv hvx hvperp
        refine h ⟨v, hv⟩ ⟨(mem_exO6ToOrthoclosed_iff x _).mpr hvx, mem_perpSet.mpr fun w hw ↦ ?_⟩
        exact hvperp w.val w.ne_zero ((mem_exO6ToOrthoclosed_iff y w).mp hw))
    (by
      change exO6ToOrthoclosed 0 = @Zero.zero _ (orthoclosedImplicativeOrtholattice ExO6).toZero
      exact orthoclosed_eq_of_coe (by rw [orthoclosedIOL_zero_coe]; rfl))

/-- Evaluation of `exO6EquivOrthoclosed` on all six elements. -/
theorem exO6EquivOrthoclosed_table :
    exO6EquivOrthoclosed .zero = ⊥ ∧ exO6EquivOrthoclosed .a = clA ∧
    exO6EquivOrthoclosed .b = clC ∧ exO6EquivOrthoclosed .c = clD ∧
    exO6EquivOrthoclosed .d = clB ∧ exO6EquivOrthoclosed .one = ⊤ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit table checks for Example 3.10(4) on $\mathcal{CL}(X', \perp)$. -/
theorem exO6_ooml60_table_checks :
    let _ : ImplicativeOrtholattice (Orthoclosed (Nonzero ExO6)) :=
      orthoclosedImplicativeOrtholattice ExO6
    imp clA clB = clD ∧ imp clB clA = clC ∧ imp clC clD = clD ∧ imp clD clC = clC ∧
    cap clA clC = clC ∧ cap clC clA = clA ∧ cap clB clD = clD ∧ cap clD clB = clB := by
  let _ : ImplicativeOrtholattice (Orthoclosed (Nonzero ExO6)) :=
    orthoclosedImplicativeOrtholattice ExO6
  have h := exO6EquivOrthoclosed_table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.2.1, ← h.2.2.2.2.1, ← exO6EquivOrthoclosed.map_imp]; exact h.2.2.2.1
  · rw [← h.2.2.2.2.1, ← h.2.1, ← exO6EquivOrthoclosed.map_imp]; exact h.2.2.1
  · rw [← h.2.2.1, ← h.2.2.2.1, ← exO6EquivOrthoclosed.map_imp]; exact h.2.2.2.1
  · rw [← h.2.2.2.1, ← h.2.2.1, ← exO6EquivOrthoclosed.map_imp]; exact h.2.2.1
  · rw [← h.2.1, ← h.2.2.1, ← exO6EquivOrthoclosed.map_cap, ExO6.cap_eq_capTable]; exact h.2.2.1
  · rw [← h.2.2.1, ← h.2.1, ← exO6EquivOrthoclosed.map_cap, ExO6.cap_eq_capTable]; exact h.2.1
  · rw [← h.2.2.2.2.1, ← h.2.2.2.1, ← exO6EquivOrthoclosed.map_cap, ExO6.cap_eq_capTable]
    exact h.2.2.2.1
  · rw [← h.2.2.2.1, ← h.2.2.2.2.1, ← exO6EquivOrthoclosed.map_cap, ExO6.cap_eq_capTable]
    exact h.2.2.2.2.1

/-- Example 3.10(4): in $\mathcal{CL}(X', \perp)$, $A \Cap (B \to A) = C \ne A$,
showing $(\mathcal{CL}(X', \perp), \to, ^*, X')$ is not an implicative orthomodular lattice. -/
theorem not_ioml_orthoclosed_exO6 :
    @cap _ (orthoclosedImplicativeOrtholattice ExO6).toInvolutiveBEAlgebra clA
      (@imp _ (orthoclosedImplicativeOrtholattice ExO6).toBEAlgebra clB clA) = clC ∧
    clC ≠ clA := by
  let _ : ImplicativeOrtholattice (Orthoclosed (Nonzero ExO6)) :=
    orthoclosedImplicativeOrtholattice ExO6
  refine ⟨by have h := exO6_ooml60_table_checks; rw [h.2.1, h.2.2.2.2.1], fun heq ↦ ?_⟩
  have hmem : nzB ∈ (clC : Set (Nonzero ExO6)) := by simp
  rw [heq, coe_clA, Set.mem_singleton_iff] at hmem
  have hval := congrArg Nonzero.val hmem; nomatch hval

/-- $(\mathcal{CL}(X', \perp), \to, ^*, X')$ fails the implicative orthomodular identity
$U \Cap (V \to U) = U$. -/
theorem not_forall_cap_imp_self_orthoclosed_exO6 :
    ¬ ∀ U V : Orthoclosed (Nonzero ExO6),
      @cap _ (orthoclosedImplicativeOrtholattice ExO6).toInvolutiveBEAlgebra U
        (@imp _ (orthoclosedImplicativeOrtholattice ExO6).toBEAlgebra V U) = U := fun h ↦
  not_ioml_orthoclosed_exO6.2 (not_ioml_orthoclosed_exO6.1 ▸ h clA clB)

/-! ### Sasaki projections and commutativity on `ExO6` -/

/-- Counterexample refuting Example 4.17(1): the literal claim $b \not\perp
\varphi_a c$ is false in `ExO6`, since $\varphi_a c = c \Cap a = 0$ and $b \perp 0$. -/
theorem exO6_cioml60_60_part1_literal_refutation :
    iolOrtho (sasakiProj ExO6.a ExO6.b) ExO6.c ∧
    iolOrtho ExO6.b (sasakiProj ExO6.a ExO6.c) := by
  simp only [ExO6.iolOrtho_iff_table, sasakiProj_apply, ExO6.cap_eq_capTable]; decide

/-- Clarification for Example 4.17(1): for $y = a$,
$\varphi_a x \perp z \implies x \perp \varphi_a z$ actually holds for all $x, z \in O_6$. -/
theorem exO6_cioml60_60_part1_sasakiProj_a_holds :
    ∀ x z : ExO6, iolOrtho (sasakiProj ExO6.a x) z → iolOrtho x (sasakiProj ExO6.a z) := by
  simp only [ExO6.iolOrtho_iff_table, sasakiProj_apply, ExO6.cap_eq_capTable]; decide

/-- Repaired witness for Example 4.17(1): $\varphi_b c \perp a$ while
$c \not\perp \varphi_b a$ ($\varphi_b c = 0$, $\varphi_b a = b$), confirming that the i-OML
hypothesis in Theorem 4.5 is necessary. -/
theorem exO6_cioml60_60_part1_repaired :
    iolOrtho (sasakiProj ExO6.b ExO6.c) ExO6.a ∧
    ¬ iolOrtho ExO6.c (sasakiProj ExO6.b ExO6.a) := by
  simp only [ExO6.iolOrtho_iff_table, sasakiProj_apply, ExO6.cap_eq_capTable]; decide

/-- `ExO6` violates the self-adjointness condition of Theorem 4.5. -/
theorem not_forall_iolOrtho_sasakiProj_exO6 :
    ¬ ∀ x y z : ExO6, iolOrtho (sasakiProj y x) z → iolOrtho x (sasakiProj y z) := fun h ↦
  exO6_cioml60_60_part1_repaired.2 (h ExO6.c ExO6.b ExO6.a exO6_cioml60_60_part1_repaired.1)

/-- Example 4.17(2): $a \mathrel{\mathcal{C}} b$ while
$\neg(b \mathrel{\mathcal{C}} a)$, confirming Theorem 4.8 and
Corollary 4.14. -/
theorem exO6_cioml60_60_part2 : iolComm ExO6.a ExO6.b ∧ ¬ iolComm ExO6.b ExO6.a := by
  simp only [iolComm_iff, sasakiProj_apply, ExO6.cap_eq_capTable, ExO6.bCompl_eq_impTable,
    ExO6.imp_eq_impTable]
  decide

/-- Example 4.17(3): $\varphi_a(\varphi_b(a)) = a$,
$\varphi_b(\varphi_a(a)) = b$, $\varphi_{a \Cap b}(a) = b$, and
$\varphi_a \circ \varphi_b \ne \varphi_b \circ \varphi_a$ (Theorem 4.15). -/
theorem exO6_cioml60_60_part3 :
    sasakiProj ExO6.a (sasakiProj ExO6.b ExO6.a) = ExO6.a ∧
    sasakiProj ExO6.b (sasakiProj ExO6.a ExO6.a) = ExO6.b ∧
    sasakiProj (cap ExO6.a ExO6.b) ExO6.a = ExO6.b ∧
    sasakiProj ExO6.a ∘ sasakiProj ExO6.b ≠ sasakiProj ExO6.b ∘ sasakiProj ExO6.a := by
  have h1 : sasakiProj ExO6.a (sasakiProj ExO6.b ExO6.a) = ExO6.a := by
    simp only [sasakiProj_apply, ExO6.cap_eq_capTable]; decide
  have h2 : sasakiProj ExO6.b (sasakiProj ExO6.a ExO6.a) = ExO6.b := by
    simp only [sasakiProj_apply, ExO6.cap_eq_capTable]; decide
  refine ⟨h1, h2, by simp only [sasakiProj_apply, ExO6.cap_eq_capTable]; decide, fun heq ↦ ?_⟩
  have ha : sasakiProj ExO6.a (sasakiProj ExO6.b ExO6.a) =
    sasakiProj ExO6.b (sasakiProj ExO6.a ExO6.a) := congrFun heq ExO6.a
  rw [h1, h2] at ha; nomatch ha

/-! ### Divisibility and Boolean subalgebras on `ExO6` -/

/-- Example 5.15(1): $a \perp d$ in `ExO6`, yet no implicative Boolean
subalgebra of `ExO6` contains both $a$ and $d$ (confirming Theorem 5.14). -/
theorem exO6_cioml140_10_part1 :
    iolOrtho ExO6.a ExO6.d ∧
    ¬ ∃ S : ImplicativeSubalgebra ExO6, S.IsImplicativeBoolean ∧ ExO6.a ∈ S ∧ ExO6.d ∈ S := by
  refine ⟨by simp only [ExO6.iolOrtho_iff_table]; decide, ?_⟩
  rintro ⟨S, hBool, ha, hd⟩
  have hne : imp (imp (bCompl ExO6.d) ExO6.a) ExO6.d ≠ imp ExO6.a ExO6.d := by
    simp only [ExO6.imp_eq_impTable, ExO6.bCompl_eq_impTable]; decide
  exact hne ((ImplicativeSubalgebra.isImplicativeBoolean_iff S).mp hBool ExO6.a ha ExO6.d hd)

/-- Example 5.15(2): $a \mathrel{\mathcal{D}} b$ while
$\neg(b \mathrel{\mathcal{D}} a)$, confirming Corollary 5.3. -/
theorem exO6_cioml140_10_part2 : iolDiv ExO6.a ExO6.b ∧ ¬ iolDiv ExO6.b ExO6.a := by
  simp only [iolDiv_iff, ExO6.imp_eq_impTable, ExO6.bCompl_eq_impTable]; decide

/-- Example 5.15(3): $b \le a$ while $b \not\le_L a$, in accordance with
Theorem 5.8. -/
theorem exO6_cioml140_10_part3 : ExO6.b ≤ ExO6.a ∧ ¬ leL ExO6.b ExO6.a := by
  simp only [ExO6.leL_iff_table]; decide

/-! ### Non-existence of a full Sasaki set of projections -/

/-- Example 6.10: `ExO6` admits no full Sasaki set of projections, proved by
following the paper's direct argument on $\varphi^a, \varphi^b$. -/
theorem not_exists_isFullSasakiProjSet_exO6 :
    ¬ ∃ S : Set (ExO6 → ExO6), IsFullSasakiProjSet S := by
  rintro ⟨S, hS⟩
  have hSset : IsSasakiProjSet S := (isFullSasakiProjSet_iff.mp hS).1
  have hφa1 : fullSasakiMap hS ExO6.a 1 = ExO6.a := fullSasakiMap_apply_one hS ExO6.a
  have hφb1 : fullSasakiMap hS ExO6.b 1 = ExO6.b := fullSasakiMap_apply_one hS ExO6.b
  have hab : leL ExO6.a ExO6.b := by simp only [ExO6.leL_iff_table]; decide
  have hφba : fullSasakiMap hS ExO6.b ExO6.a = ExO6.a := by
    simpa only [hφa1] using hSset.apply_apply_one (fullSasakiMap_mem hS ExO6.a)
      (fullSasakiMap_mem hS ExO6.b) (by rwa [hφa1, hφb1])
  have hba0 : fullSasakiMap hS ExO6.b (bCompl ExO6.a) = 0 := by
    have h' := fullSasakiMap_apply_bCompl_apply_bCompl hS ExO6.b (bCompl ExO6.a)
    rw [bCompl_bCompl, hφba] at h'
    exact h'.trans (by
      simp only [ExO6.bCompl_eq_impTable, ExO6.imp_eq_impTable, ExO6.zero_eq]; decide)
  have hle_bCompl : leL (bCompl ExO6.a) (bCompl ExO6.b) := by
    have h' := (hSset.apply_eq_zero_iff (fullSasakiMap_mem hS ExO6.b) (bCompl ExO6.a)).mp hba0
    rwa [hφb1] at h'
  have heq : ExO6.a = ExO6.b := leL_antisymm hab (iol_leL_iff_bCompl.mpr hle_bCompl)
  nomatch heq

/-! ### Failure of Dacey and Sasaki space properties -/

/-- Example 7.11: the associated orthogonality space `(Nonzero ExO6, ⊥)` is not a
Dacey space (witnessed by `clA ≤ clC` with `clA ⊔ (clC ⊓ clAᶜ) = clA ≠ clC`). -/
theorem not_isDaceySpace_exO6 : ¬ IsDaceySpace (Nonzero ExO6) := by
  intro hDacey
  have hle : clA ≤ clC := Orthoclosed.coe_le_iff.mpr fun u hu ↦ by
    rw [coe_clA, Set.mem_singleton_iff] at hu; simp [hu]
  have hEq := (isDaceySpace_iff.mp hDacey) hle
  have hinf : clC ⊓ clAᶜ = ⊥ := Orthoclosed.ext fun u ↦ by
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, Orthoclosed.coe_inf, Orthoclosed.coe_compl,
      Orthoclosed.coe_bot, coe_clC, coe_clA, ← perpSingleton_def, perpSingleton_nzA]
    rcases exO6_nonzero_cases u with rfl | rfl | rfl | rfl | rfl <;>
      simp [nzA, nzB, nzC, nzD, nzOne]
  rw [hinf, sup_bot_eq] at hEq
  exact not_ioml_orthoclosed_exO6.2 hEq

/-- Example 7.11: there is no Sasaki map onto $C = \{a, b\}$ in
`(Nonzero ExO6, ⊥)`. -/
theorem isEmpty_sasakiMap_clC : IsEmpty (SasakiMap clC) := by
  refine ⟨fun φ ↦ ?_⟩
  have hperp : perpSet (clC : Set (Nonzero ExO6)) = {nzD} := by rw [coe_clC, perpSet_clC_set]
  have ha_mem : nzA ∈ clC := by rw [← SetLike.mem_coe, coe_clC]; simp
  have ha_nperp : nzA ∉ perpSet (clC : Set (Nonzero ExO6)) := fun h ↦ by
    rw [hperp, Set.mem_singleton_iff] at h; have hv := congrArg Nonzero.val h; nomatch hv
  have hc_nperp : nzC ∉ perpSet (clC : Set (Nonzero ExO6)) := fun h ↦ by
    rw [hperp, Set.mem_singleton_iff] at h; have hv := congrArg Nonzero.val h; nomatch hv
  have hac : ortho (φ ⟨nzA, ha_nperp⟩ : Nonzero ExO6) nzC := by
    rw [φ.map_mem ha_mem]; exact (exO6_nonzero_ortho_iff nzA nzC).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hφc_ortho : ortho nzA (φ ⟨nzC, hc_nperp⟩ : Nonzero ExO6) :=
    (φ.ortho_map_iff ⟨nzA, ha_nperp⟩ ⟨nzC, hc_nperp⟩).mp hac
  rcases (φ ⟨nzC, hc_nperp⟩).2 with hA | hB
  · rw [hA] at hφc_ortho; exact ortho_irrefl nzA hφc_ortho
  · rw [hB, exO6_nonzero_ortho_iff] at hφc_ortho; simp [nzA, nzB, nzC, nzD] at hφc_ortho

/-- Example 7.11: `(Nonzero ExO6, ⊥)` is not a Sasaki space. -/
theorem not_isSasakiSpace_exO6 : ¬ IsSasakiSpace (Nonzero ExO6) := fun hSas ↦
  isEmpty_sasakiMap_clC.false ((isSasakiSpace_iff.mp hSas clC).some)

/-! ### Blocks and non-normality of `(Nonzero ExO6, ⊥)` (Example 7.13) -/

private lemma isBlock_of_ortho_pair {u v : Nonzero ExO6} (huv : ortho u v)
    (hmax : ∀ w : Nonzero ExO6, ortho w u → ortho w v → False) :
    IsBlock ({u, v} : Set (Nonzero ExO6)) := by
  rw [isBlock_iff]
  refine ⟨isOrthoSet_iff.mpr fun x hx y hy hxy ↦ ?_, fun E hE hsub w hw ↦ ?_⟩
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact ortho_symm huv
    · exact (hxy rfl).elim
  · have hE' := isOrthoSet_iff.mp hE
    by_contra hwnot
    exact hmax w (hE' hw (hsub (by simp)) fun h ↦ hwnot (by simp [h]))
      (hE' hw (hsub (by simp)) fun h ↦ hwnot (by simp [h]))

/-- Example 7.13: $\{a, d\}$ is a block of `(Nonzero ExO6, ⊥)`. -/
theorem isBlock_exO6_ad : IsBlock ({nzA, nzD} : Set (Nonzero ExO6)) :=
  isBlock_of_ortho_pair ((exO6_nonzero_ortho_iff nzA nzD).mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
    fun w h1 h2 ↦ by
      rw [exO6_nonzero_ortho_iff] at h1 h2
      rcases exO6_nonzero_cases w with rfl | rfl | rfl | rfl | rfl <;>
        simp [nzA, nzB, nzC, nzD, nzOne] at h1 h2
/-- Example 7.13: $\{a, c\}$ is a block of `(Nonzero ExO6, ⊥)`. -/
theorem isBlock_exO6_ac : IsBlock ({nzA, nzC} : Set (Nonzero ExO6)) :=
  isBlock_of_ortho_pair ((exO6_nonzero_ortho_iff nzA nzC).mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
    fun w h1 h2 ↦ by
      rw [exO6_nonzero_ortho_iff] at h1 h2
      rcases exO6_nonzero_cases w with rfl | rfl | rfl | rfl | rfl <;>
        simp [nzA, nzB, nzC, nzD, nzOne] at h1 h2
/-- Example 7.13: $\{b, d\}$ is a block of `(Nonzero ExO6, ⊥)`. -/
theorem isBlock_exO6_bd : IsBlock ({nzB, nzD} : Set (Nonzero ExO6)) :=
  isBlock_of_ortho_pair ((exO6_nonzero_ortho_iff nzB nzD).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    fun w h1 h2 ↦ by
      rw [exO6_nonzero_ortho_iff] at h1 h2
      rcases exO6_nonzero_cases w with rfl | rfl | rfl | rfl | rfl <;>
        simp [nzA, nzB, nzC, nzD, nzOne] at h1 h2
/-- The isolated vertex $\{1\}$ is also a singleton block of `(Nonzero ExO6, ⊥)`. -/
theorem isBlock_exO6_one : IsBlock ({nzOne} : Set (Nonzero ExO6)) := by
  rw [isBlock_iff]
  refine ⟨isOrthoSet_iff.mpr fun x hx y hy hxy ↦ ?_, fun E hE hsub w hw ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hx hy; exact (hxy (hx.trans hy.symm)).elim
  · by_contra hwnot
    have h1 : ortho w nzOne :=
      (isOrthoSet_iff.mp hE) hw (hsub (by simp)) fun h ↦ hwnot (by simp [h])
    rw [exO6_nonzero_ortho_iff] at h1
    rcases exO6_nonzero_cases w with rfl | rfl | rfl | rfl | rfl <;>
      simp [nzA, nzB, nzC, nzD, nzOne] at h1

private lemma isDecomposition_clA_clD :
    IsDecomposition ({nzA} : Set (Nonzero ExO6)) {nzC, nzD} :=
  isDecomposition_iff.mpr ⟨⟨nzA, by simp⟩, ⟨nzC, by simp⟩, perpSet_clD_set.symm,
    (perpSingleton_def nzA ▸ perpSingleton_nzA).symm⟩
private lemma isDecomposition_clC_clB :
    IsDecomposition ({nzA, nzB} : Set (Nonzero ExO6)) {nzD} :=
  isDecomposition_iff.mpr ⟨⟨nzA, by simp⟩, ⟨nzD, by simp⟩,
    (perpSingleton_def nzD ▸ perpSingleton_nzD).symm, perpSet_clC_set.symm⟩

/-- Positive computation from Example 7.13: for the block partition
$(\{a\}, \{c\})$ of $\{a, c\}$, the pair $(\{a\}, \{c, d\})$ is the unique decomposition
extending $(\{a\}, \{c\})$. -/
theorem exO6_block_ac_unique_decomp :
    IsBlockPartition ({nzA} : Set (Nonzero ExO6)) {nzC} ∧
    (∀ p : Set (Nonzero ExO6) × Set (Nonzero ExO6),
      (IsDecomposition p.1 p.2 ∧
        ({nzA} : Set (Nonzero ExO6)) ⊆ p.1 ∧ ({nzC} : Set (Nonzero ExO6)) ⊆ p.2) ↔
      p = ({nzA}, {nzC, nzD})) := by
  refine ⟨?_, fun ⟨A₁, A₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [isBlockPartition_iff]
    refine ⟨⟨nzA, by simp⟩, ⟨nzC, by simp⟩, ?_, by rw [← Set.insert_eq]; exact isBlock_exO6_ac⟩
    rw [Set.disjoint_singleton]; intro h; have hv := congrArg Nonzero.val h; nomatch hv
  · rintro ⟨hD, h1, h2⟩
    dsimp only at hD h1 h2
    have hD' := isDecomposition_iff.mp hD
    have hA1 : A₁ = {nzA} := Set.Subset.antisymm
      (hD'.2.2.1 ▸ (perpSingleton_def nzC ▸ perpSingleton_nzC) ▸ perpSet_anti h2) h1
    have hA2 : A₂ = {nzC, nzD} := by
      rw [hD'.2.2.2, hA1, ← perpSingleton_def, perpSingleton_nzA]
    exact Prod.ext hA1 hA2
  · rintro ⟨rfl, rfl⟩
    exact ⟨isDecomposition_clA_clD, Set.Subset.rfl, fun _ hu ↦ by simp_all⟩

/-- Counterexample witness for Example 7.13: for the block partition $(\{a\}, \{d\})$ of
the block $\{a, d\}$, both $(\{a\}, \{c, d\})$ and $(\{a, b\}, \{d\})$ are distinct decompositions
extending $(\{a\}, \{d\})$. -/
theorem exO6_block_ad_two_decomps :
    IsBlockPartition ({nzA} : Set (Nonzero ExO6)) {nzD} ∧
    (IsDecomposition ({nzA} : Set (Nonzero ExO6)) {nzC, nzD} ∧
      ({nzA} : Set (Nonzero ExO6)) ⊆ {nzA} ∧ ({nzD} : Set (Nonzero ExO6)) ⊆ {nzC, nzD}) ∧
    (IsDecomposition ({nzA, nzB} : Set (Nonzero ExO6)) {nzD} ∧
      ({nzA} : Set (Nonzero ExO6)) ⊆ {nzA, nzB} ∧ ({nzD} : Set (Nonzero ExO6)) ⊆ {nzD}) ∧
    (({nzA}, {nzC, nzD}) : Set (Nonzero ExO6) × Set (Nonzero ExO6)) ≠ ({nzA, nzB}, {nzD}) := by
  refine ⟨?_, ⟨isDecomposition_clA_clD, Set.Subset.rfl, fun _ hu ↦ by simp_all⟩,
    ⟨isDecomposition_clC_clB, fun _ hu ↦ by simp_all, Set.Subset.rfl⟩, fun heq ↦ ?_⟩
  · rw [isBlockPartition_iff]
    refine ⟨⟨nzA, by simp⟩, ⟨nzD, by simp⟩, ?_, by rw [← Set.insert_eq]; exact isBlock_exO6_ad⟩
    rw [Set.disjoint_singleton]; intro h; have hv := congrArg Nonzero.val h; nomatch hv
  · have h1 : ({nzA} : Set (Nonzero ExO6)) = {nzA, nzB} := congrArg Prod.fst heq
    have hmem : nzB ∈ ({nzA, nzB} : Set (Nonzero ExO6)) := by simp
    rw [← h1, Set.mem_singleton_iff] at hmem
    have hv := congrArg Nonzero.val hmem; nomatch hv

/-- Counterexample refuting Example 7.13: the associated orthogonality space
`(Nonzero ExO6, ⊥)` of $O_6$ is not normal. -/
theorem not_isNormal_exO6 : ¬ IsNormal (Nonzero ExO6) := by
  intro hNorm
  have hW := exO6_block_ad_two_decomps
  rcases (isNormal_iff.mp hNorm) hW.1 with ⟨p, _, hpuniq⟩
  exact hW.2.2.2 ((hpuniq _ hW.2.1).trans (hpuniq _ hW.2.2.1).symm)

attribute [nolint defsWithUnderscore]
  instDecidableEqExO6 instReprExO6 instReprExO6.repr ExO6.instFintype ExO6.instZero
  ExO6.instOne ExO6.impTable ExO6.instLE ExO6.instDecidableLE ExO6.instBEAlgebra
  ExO6.instBoundedBEAlgebra ExO6.instInvolutiveBEAlgebra ExO6.instImplicativeBEAlgebra
  ExO6.instImplicativeOrtholattice ExO6.capTable exO6EquivBenzeneO6 nzA nzB nzC nzD nzOne
  clA clB clC clD exO6EquivOrthoclosed

end Papers.arxiv_2503_01848

end
