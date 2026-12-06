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
# Concrete Implicative Orthomodular Lattice Examples

This module formalizes the four concrete implicative orthomodular lattice examples in Lavinia
Corina Ciungu, *Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v1`),
together with the counterexample refuting the literal symmetry characterization of implicative
Boolean algebras on a six-element non-Boolean implicative orthomodular lattice. All proofs use
only standard Lean axioms.

## Source correspondence

Corresponds to the implicative orthomodular lattice examples in
`Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Example 2.23 (`Implicative-ortholattices_as_orthogonality_spaces.tex:618`): `Ex10`, `ex10Imp`,
  `Ex10.instImplicativeOrthomodularLattice`, `ex10CapExpected`, `ex10_cap_table`.
- Example 4.18 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1233`):
  `ex10_comm_a_f_not_ortho`, `ex10_cap_a_e`, `ex10SasakiAEExpected`, `ex10_sasakiProj_a_e_table`,
  `ex10_sasakiProj_a_e_comm`, `ex10_sasakiProj_a_e_comp_eq`.
- Example 6.11 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1693`): `ExMO2`,
  `exMO2Imp`, `ExMO2.instImplicativeOrthomodularLattice`, `exMO2CapExpected`, `exMO2_cap_table`,
  `exMO2SasakiExpected`, `exMO2_sasakiProj_table`, `exMO2_sasakiProjSet_eq`,
  `exMO2_isFullSasakiProjSet`.
- Theorem 5.6(e)–(f) (`Implicative-ortholattices_as_orthogonality_spaces.tex:1329-1330`) and
  Corollary 5.13 (`:1423-1426`) counterexample witness: `not_cioml100_literal_symm_exMO2`.
- Example 7.12 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1993`): `ExMO2Alt`,
  `exMO2AltImp`, `ExMO2Alt.instImplicativeOrthomodularLattice`, `exMO2AltCapExpected`,
  `exMO2Alt_cap_table`, `exMO2EquivAlt`, `altA`, `altB`, `altC`, `altD`, `altOne`,
  `exMO2Alt_perpSingleton_a`, `exMO2Alt_perpSingleton_b`, `exMO2Alt_perpSingleton_c`,
  `exMO2Alt_perpSingleton_d`, `exMO2Alt_perpSingleton_one`, `altClA`, `altClB`, `altClC`,
  `altClD`, `exMO2Alt_orthoclosed_eq_six`, `sasakiMapAltBot`, `sasakiMapAltA`, `sasakiMapAltB`,
  `sasakiMapAltC`, `sasakiMapAltD`, `sasakiMapAltTop`, `exMO2Alt_isSasakiSpace`,
  `exMO2Alt_isDaceySpace`.

## Formalization Notes

In `arXiv:2503.01848v1`, Theorem 5.6(e)–(f)
(`Implicative-ortholattices_as_orthogonality_spaces.tex:1329-1330`) and Corollary 5.13
(`:1423-1426`) state $x \mathrel{\mathcal{C}} y = y \mathrel{\mathcal{C}} x$ and
$x \mathrel{\mathcal{D}} y = y \mathrel{\mathcal{D}} x$ as conditions equivalent to an
implicative orthomodular lattice being an implicative Boolean algebra. Under the literal
equivalence reading $\iff$, `not_cioml100_literal_symm_exMO2` proves that both symmetry laws hold
on the genuine six-element implicative orthomodular lattice `ExMO2`, yet `ExMO2` fails the
implicative Boolean axiom `SatisfiesAt`, fails commutativity and divisibility on $(a, c)$, and
has strict center $\mathcal{CC}(X) \neq X$.
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra
open PaperLib.Orthoposet PaperLib.Orthoposet.OrthogonalitySpace

/-! ### Ten-element implicative orthomodular lattice `Ex10` -/

/-- Underlying ten-element carrier $\{0, a, b, c, d, e, f, g, h, 1\}$ of the implicative
orthomodular lattice `Ex10`. -/
inductive Ex10 : Type
  | zero | a | b | c | d | e | f | g | h | one
  deriving DecidableEq, Repr

/-- Implication table $\to$ on `Ex10`. -/
def ex10Imp (x y : Ex10) : Ex10 :=
  match x with
  | .zero => .one
  | .a => match y with
    | .zero | .b => .b | .e | .h => .h | .f | .g => .f | _ => .one
  | .b => match y with | .zero | .a | .e | .g => .a | _ => .one
  | .c => match y with | .zero | .d => .d | _ => .one
  | .d => match y with | .zero | .c => .c | _ => .one
  | .e => match y with | .zero | .b | .f | .g => .f | _ => .one
  | .f => match y with
    | .zero | .e => .e | .a | .g => .a | .b | .h => .h | _ => .one
  | .g => match y with | .zero | .b | .e | .h => .h | _ => .one
  | .h => match y with
    | .zero | .g => .g | .a | .e => .a | .b | .f => .f | _ => .one
  | .one => y

namespace Ex10

/-- Finite enumeration of all ten elements of `Ex10`. -/
instance instFintype : Fintype Ex10 where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .h, .one}
  complete x := by cases x <;> simp

/-- Top element `1` of `Ex10`. -/
instance instOne : One Ex10 := ⟨.one⟩

/-- Bottom element `0` of `Ex10`. -/
instance instZero : Zero Ex10 := ⟨.zero⟩

/-- BE preorder $x \le y \iff x \to y = 1$ on `Ex10`. -/
instance instLE : LE Ex10 := ⟨fun x y ↦ ex10Imp x y = .one⟩

/-- Decidability of `≤` on `Ex10`. -/
instance instDecidableLE (x y : Ex10) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (ex10Imp x y = .one))

/-- `Ex10` is a BE algebra under `ex10Imp`. -/
instance instBEAlgebra : BEAlgebra Ex10 where
  imp := ex10Imp
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by revert y z; cases x <;> decide
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `Ex10` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra Ex10 := ⟨fun x ↦ by cases x <;> rfl⟩

/-- `Ex10` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra Ex10 :=
  ⟨fun x ↦ by rw [bCompl_def, bCompl_def]; cases x <;> rfl⟩

/-- `Ex10` is an implicative BE algebra. -/
instance instImplicativeBEAlgebra : ImplicativeBEAlgebra Ex10 :=
  ⟨fun x y ↦ by revert x y; decide⟩

/-- `Ex10` is an implicative ortholattice. -/
instance instImplicativeOrtholattice : ImplicativeOrtholattice Ex10 where

/-- `Ex10` is an implicative orthomodular lattice. -/
instance instImplicativeOrthomodularLattice : ImplicativeOrthomodularLattice Ex10 :=
  ⟨fun x y ↦ by rw [cap_def, bCompl_def, bCompl_def, bCompl_def]; revert x y; decide⟩

/-- Evaluation of `imp` on `Ex10`. -/
@[simp]
lemma imp_eq (x y : Ex10) : imp x y = ex10Imp x y := by
  rfl

/-- Evaluation of `bCompl` on `Ex10`. -/
@[simp]
lemma bCompl_eq (x : Ex10) : bCompl x = ex10Imp x .zero := by
  rw [bCompl_def]; rfl

end Ex10

/-- Expected $\wedge_Q$ table on `Ex10`. -/
def ex10CapExpected (x y : Ex10) : Ex10 :=
  match x with
  | .zero => .zero
  | .a => match y with
    | .zero | .b => .zero | .a | .one => .a | .c => .c | .d => .d
    | .e | .h => .e | .f | .g => .g
  | .b => match y with
    | .zero | .a | .e | .g => .zero | .c => .c | .d => .d | _ => .b
  | .c => match y with | .d => .zero | .one => .c | _ => y
  | .d => match y with | .c => .zero | .one => .d | _ => y
  | .e => match y with
    | .zero | .b | .f | .g => .zero | .c => .c | .d => .d | _ => .e
  | .f => match y with
    | .zero | .e => .zero | .a | .g => .g | .b | .h => .b | .c => .c
    | .d => .d | .f | .one => .f
  | .g => match y with
    | .zero | .b | .e | .h => .zero | .c => .c | .d => .d | _ => .g
  | .h => match y with
    | .zero | .g => .zero | .a | .e => .e | .b | .f => .b | .c => .c
    | .d => .d | .h | .one => .h
  | .one => y

/-- Verification of the $\wedge_Q$ operation table on `Ex10`. -/
theorem ex10_cap_table : ∀ x y : Ex10, cap x y = ex10CapExpected x y := by
  intro x y
  rw [cap_def, Ex10.bCompl_eq, Ex10.bCompl_eq, Ex10.bCompl_eq, Ex10.imp_eq, Ex10.imp_eq]
  revert x y
  decide

/-- In `Ex10`, $a$ commutes with $f$ while $a \not\perp f$, showing that commutativity does not
imply orthogonality. -/
theorem ex10_comm_a_f_not_ortho :
    iolComm Ex10.a Ex10.f ∧ ¬ iolOrtho Ex10.a Ex10.f := by
  rw [iolComm_iff, sasakiProj_apply, ex10_cap_table, iolOrtho_iff]
  simp only [Ex10.bCompl_eq, Ex10.imp_eq]
  decide

/-- In `Ex10`, $a \Cap e = e \Cap a = e$ and $a \mathrel{\mathcal{C}} e$. -/
theorem ex10_cap_a_e :
    cap Ex10.a Ex10.e = Ex10.e ∧
    cap Ex10.e Ex10.a = Ex10.e ∧
    iolComm Ex10.a Ex10.e := by
  rw [iolComm_iff, sasakiProj_apply, ex10_cap_table, ex10_cap_table]
  simp only [Ex10.bCompl_eq, Ex10.imp_eq]
  decide

/-- Expected common values of $\varphi_a \circ \varphi_e$, $\varphi_e \circ \varphi_a$, and
$\varphi_{a \Cap e}$ on `Ex10`. -/
def ex10SasakiAEExpected : Ex10 → Ex10
  | .zero | .b | .f | .g => .zero
  | .a | .c | .d | .e | .h | .one => .e

/-- Tabular verification of $\varphi_a(\varphi_e(x))$, $\varphi_e(\varphi_a(x))$, and
$\varphi_{a \Cap e}(x)$ on `Ex10`. -/
theorem ex10_sasakiProj_a_e_table :
    ∀ x : Ex10,
      sasakiProj Ex10.a (sasakiProj Ex10.e x) = ex10SasakiAEExpected x ∧
      sasakiProj Ex10.e (sasakiProj Ex10.a x) = ex10SasakiAEExpected x ∧
      sasakiProj (cap Ex10.a Ex10.e) x = ex10SasakiAEExpected x := by
  intro x
  simp only [sasakiProj_apply, ex10_cap_table]
  revert x
  decide

/-- Pointwise commutativity of the Sasaki projections $\varphi_a$ and $\varphi_e$ on `Ex10`:
$\varphi_a(\varphi_e(x)) = \varphi_e(\varphi_a(x)) = \varphi_{a \Cap e}(x)$. -/
theorem ex10_sasakiProj_a_e_comm :
    ∀ x : Ex10,
      sasakiProj Ex10.a (sasakiProj Ex10.e x) = sasakiProj Ex10.e (sasakiProj Ex10.a x) ∧
      sasakiProj Ex10.e (sasakiProj Ex10.a x) = sasakiProj (cap Ex10.a Ex10.e) x := by
  intro x
  obtain ⟨h1, h2, h3⟩ := ex10_sasakiProj_a_e_table x
  exact ⟨h1.trans h2.symm, h2.trans h3.symm⟩

/-- Functional equality $\varphi_a \circ \varphi_e = \varphi_e \circ \varphi_a$ on `Ex10`. -/
theorem ex10_sasakiProj_a_e_comp_eq :
    sasakiProj Ex10.a ∘ sasakiProj Ex10.e = sasakiProj Ex10.e ∘ sasakiProj Ex10.a :=
  funext fun x ↦ (ex10_sasakiProj_a_e_comm x).1

/-! ### Six-element modular ortholattice `ExMO2` and counterexample witness -/

/-- Underlying six-element carrier $\{0, a, b, c, d, 1\}$ of the modular implicative orthomodular
lattice `ExMO2` with $a^* = b$ and $c^* = d$. -/
inductive ExMO2 : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

/-- Implication table $\to$ on `ExMO2`. -/
def exMO2Imp : ExMO2 → ExMO2 → ExMO2
  | .zero, _ => .one
  | .a, .zero | .a, .b => .b
  | .a, _ => .one
  | .b, .zero | .b, .a => .a
  | .b, _ => .one
  | .c, .zero | .c, .d => .d
  | .c, _ => .one
  | .d, .zero | .d, .c => .c
  | .d, _ => .one
  | .one, y => y

namespace ExMO2

/-- Finite enumeration of all six elements of `ExMO2`. -/
instance instFintype : Fintype ExMO2 where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp

/-- Top element `1` of `ExMO2`. -/
instance instOne : One ExMO2 := ⟨.one⟩

/-- Bottom element `0` of `ExMO2`. -/
instance instZero : Zero ExMO2 := ⟨.zero⟩

/-- BE preorder $x \le y \iff x \to y = 1$ on `ExMO2`. -/
instance instLE : LE ExMO2 := ⟨fun x y ↦ exMO2Imp x y = .one⟩

/-- Decidability of `≤` on `ExMO2`. -/
instance instDecidableLE (x y : ExMO2) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (exMO2Imp x y = .one))

/-- `ExMO2` is a BE algebra under `exMO2Imp`. -/
instance instBEAlgebra : BEAlgebra ExMO2 where
  imp := exMO2Imp
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by revert x y z; decide
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `ExMO2` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra ExMO2 := ⟨fun x ↦ by cases x <;> rfl⟩

/-- `ExMO2` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra ExMO2 :=
  ⟨fun x ↦ by rw [bCompl_def, bCompl_def]; cases x <;> rfl⟩

/-- `ExMO2` is an implicative BE algebra. -/
instance instImplicativeBEAlgebra : ImplicativeBEAlgebra ExMO2 :=
  ⟨fun x y ↦ by revert x y; decide⟩

/-- `ExMO2` is an implicative ortholattice. -/
instance instImplicativeOrtholattice : ImplicativeOrtholattice ExMO2 where

/-- `ExMO2` is an implicative orthomodular lattice. -/
instance instImplicativeOrthomodularLattice : ImplicativeOrthomodularLattice ExMO2 :=
  ⟨fun x y ↦ by rw [cap_def, bCompl_def, bCompl_def, bCompl_def]; revert x y; decide⟩

/-- Evaluation of `imp` on `ExMO2`. -/
@[simp]
lemma imp_eq (x y : ExMO2) : imp x y = exMO2Imp x y := by
  rfl

/-- Evaluation of `bCompl` on `ExMO2`. -/
@[simp]
lemma bCompl_eq (x : ExMO2) : bCompl x = exMO2Imp x .zero := by
  rw [bCompl_def]; rfl

end ExMO2

/-- Expected $\wedge_Q$ table on `ExMO2`. -/
def exMO2CapExpected : ExMO2 → ExMO2 → ExMO2
  | .zero, _ => .zero
  | .a, .b => .zero | .a, .one => .a | .a, y => y
  | .b, .a => .zero | .b, .one => .b | .b, y => y
  | .c, .d => .zero | .c, .one => .c | .c, y => y
  | .d, .c => .zero | .d, .one => .d | .d, y => y
  | .one, y => y

/-- Verification of the $\wedge_Q$ operation table on `ExMO2`. -/
theorem exMO2_cap_table : ∀ x y : ExMO2, cap x y = exMO2CapExpected x y := by
  intro x y
  rw [cap_def, ExMO2.bCompl_eq, ExMO2.bCompl_eq, ExMO2.bCompl_eq, ExMO2.imp_eq, ExMO2.imp_eq]
  revert x y
  decide

/-- Expected table of the six Sasaki projections $\varphi_u(x) = x \Cap u$ on `ExMO2`. -/
def exMO2SasakiExpected : ExMO2 → ExMO2 → ExMO2
  | .zero, _ => .zero
  | .a, .zero | .a, .b => .zero | .a, _ => .a
  | .b, .zero | .b, .a => .zero | .b, _ => .b
  | .c, .zero | .c, .d => .zero | .c, _ => .c
  | .d, .zero | .d, .c => .zero | .d, _ => .d
  | .one, x => x

/-- Tabular verification of all six Sasaki projections on `ExMO2`. -/
theorem exMO2_sasakiProj_table :
    ∀ u x : ExMO2, sasakiProj u x = exMO2SasakiExpected u x := by
  intro u x
  rw [sasakiProj_apply, exMO2_cap_table]
  revert u x
  decide

/-- Explicit enumeration of `sasakiProjSet ExMO2` as the six Sasaki projections. -/
theorem exMO2_sasakiProjSet_eq :
    sasakiProjSet ExMO2 =
      {sasakiProj ExMO2.zero, sasakiProj ExMO2.a, sasakiProj ExMO2.b,
        sasakiProj ExMO2.c, sasakiProj ExMO2.d, sasakiProj ExMO2.one} := by
  ext f
  simp only [mem_sasakiProjSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    cases u <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.zero, rfl⟩
    · exact ⟨.a, rfl⟩
    · exact ⟨.b, rfl⟩
    · exact ⟨.c, rfl⟩
    · exact ⟨.d, rfl⟩
    · exact ⟨.one, rfl⟩

/-- The set `sasakiProjSet ExMO2` of all six Sasaki projections on `ExMO2` is a full Sasaki set
of projections. -/
theorem exMO2_isFullSasakiProjSet : IsFullSasakiProjSet (sasakiProjSet ExMO2) := by
  simp only [isFullSasakiProjSet_iff, isSasakiProjSet_iff, mem_sasakiProjSet_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, rfl⟩ x y hxy
    exact sasakiProj_mono_leL u hxy
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
    have hle : leL u v := by
      simpa only [sasakiProj_right_one] using huv
    funext x
    simp only [Function.comp_apply, sasakiProj_apply]
    exact ioml_cap_cap_of_leL_right hle x
  · rintro _ ⟨u, rfl⟩ x
    exact sasakiProj_bCompl_sasakiProj_leL u x
  · intro x
    exact ⟨sasakiProj x, ⟨x, rfl⟩, sasakiProj_right_one x⟩

/-- Counterexample on the genuine non-Boolean implicative orthomodular lattice `ExMO2` refuting
the literal symmetry reading of the implicative Boolean characterizations: both
$x \mathrel{\mathcal{C}} y \iff y \mathrel{\mathcal{C}} x$ and
$x \mathrel{\mathcal{D}} y \iff y \mathrel{\mathcal{D}} x$ hold for all $x, y \in \mathrm{ExMO2}$,
yet `ExMO2` fails `SatisfiesAt`, fails commutativity and divisibility on $(a, c)$, and has center
strictly smaller than `Set.univ`. -/
theorem not_cioml100_literal_symm_exMO2 :
    (∀ x y : ExMO2, iolComm x y ↔ iolComm y x) ∧
    (∀ x y : ExMO2, iolDiv x y ↔ iolDiv y x) ∧
    ¬ SatisfiesAt ExMO2 ∧
    ¬ iolComm ExMO2.a ExMO2.c ∧
    ¬ iolDiv ExMO2.a ExMO2.c ∧
    centerSet ExMO2 ≠ Set.univ := by
  have hnc : ¬ iolComm ExMO2.a ExMO2.c := by
    rw [iolComm_iff, sasakiProj_apply, exMO2_cap_table]
    simp only [ExMO2.bCompl_eq, ExMO2.imp_eq]
    decide
  have hnd : ¬ iolDiv ExMO2.a ExMO2.c := fun h ↦
    hnc ((iolComm_iff_iolDiv ExMO2.a ExMO2.c).mpr h)
  have hnat : ¬ SatisfiesAt ExMO2 := by
    intro h
    have hdiv : SatisfiesIdiv ExMO2 := (satisfiesIdiv_iff_satisfiesAt (X := ExMO2)).mpr h
    exact hnd (iolDiv_iff.mpr ((satisfiesIdiv_iff (X := ExMO2)).mp hdiv ExMO2.a ExMO2.c))
  have hcenter : centerSet ExMO2 ≠ Set.univ := by
    intro h
    have ha : ExMO2.a ∈ centerSet ExMO2 := h.symm ▸ Set.mem_univ ExMO2.a
    exact hnc (mem_centerSet_iff.mp ha ExMO2.c)
  exact ⟨fun x y ↦ iolComm_comm, fun x y ↦ iolDiv_comm, hnat, hnc, hnd, hcenter⟩

/-! ### Alternative labeling `ExMO2Alt` and its Sasaki and Dacey orthogonality space -/

/-- Underlying six-element carrier $\{0, a, b, c, d, 1\}$ of the alternatively labeled modular
implicative orthomodular lattice `ExMO2Alt` with $a^* = d$ and $b^* = c$. -/
inductive ExMO2Alt : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

/-- Implication table $\to$ on `ExMO2Alt`. -/
def exMO2AltImp : ExMO2Alt → ExMO2Alt → ExMO2Alt
  | .zero, _ => .one
  | .a, .zero | .a, .d => .d | .a, _ => .one
  | .b, .zero | .b, .c => .c | .b, _ => .one
  | .c, .zero | .c, .b => .b | .c, _ => .one
  | .d, .zero | .d, .a => .a | .d, _ => .one
  | .one, y => y

namespace ExMO2Alt

/-- Finite enumeration of all six elements of `ExMO2Alt`. -/
instance instFintype : Fintype ExMO2Alt where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp

/-- Top element `1` of `ExMO2Alt`. -/
instance instOne : One ExMO2Alt := ⟨.one⟩

/-- Bottom element `0` of `ExMO2Alt`. -/
instance instZero : Zero ExMO2Alt := ⟨.zero⟩

/-- BE preorder $x \le y \iff x \to y = 1$ on `ExMO2Alt`. -/
instance instLE : LE ExMO2Alt := ⟨fun x y ↦ exMO2AltImp x y = .one⟩

/-- Decidability of `≤` on `ExMO2Alt`. -/
instance instDecidableLE (x y : ExMO2Alt) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (exMO2AltImp x y = .one))

/-- `ExMO2Alt` is a BE algebra under `exMO2AltImp`. -/
instance instBEAlgebra : BEAlgebra ExMO2Alt where
  imp := exMO2AltImp
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by revert x y z; decide
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `ExMO2Alt` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra ExMO2Alt := ⟨fun x ↦ by cases x <;> rfl⟩

/-- `ExMO2Alt` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra ExMO2Alt :=
  ⟨fun x ↦ by rw [bCompl_def, bCompl_def]; cases x <;> rfl⟩

/-- `ExMO2Alt` is an implicative BE algebra. -/
instance instImplicativeBEAlgebra : ImplicativeBEAlgebra ExMO2Alt :=
  ⟨fun x y ↦ by revert x y; decide⟩

/-- `ExMO2Alt` is an implicative ortholattice. -/
instance instImplicativeOrtholattice : ImplicativeOrtholattice ExMO2Alt where

/-- `ExMO2Alt` is an implicative orthomodular lattice. -/
instance instImplicativeOrthomodularLattice : ImplicativeOrthomodularLattice ExMO2Alt :=
  ⟨fun x y ↦ by rw [cap_def, bCompl_def, bCompl_def, bCompl_def]; revert x y; decide⟩

/-- Evaluation of `imp` on `ExMO2Alt`. -/
@[simp]
lemma imp_eq (x y : ExMO2Alt) : imp x y = exMO2AltImp x y := by
  rfl

/-- Evaluation of `bCompl` on `ExMO2Alt`. -/
@[simp]
lemma bCompl_eq (x : ExMO2Alt) : bCompl x = exMO2AltImp x .zero := by
  rw [bCompl_def]; rfl

end ExMO2Alt

/-- Expected $\wedge_Q$ table on `ExMO2Alt`. -/
def exMO2AltCapExpected : ExMO2Alt → ExMO2Alt → ExMO2Alt
  | .zero, _ => .zero
  | .a, .d => .zero | .a, .one => .a | .a, y => y
  | .b, .c => .zero | .b, .one => .b | .b, y => y
  | .c, .b => .zero | .c, .one => .c | .c, y => y
  | .d, .a => .zero | .d, .one => .d | .d, y => y
  | .one, y => y

/-- Verification of the $\wedge_Q$ operation table on `ExMO2Alt`. -/
theorem exMO2Alt_cap_table : ∀ x y : ExMO2Alt, cap x y = exMO2AltCapExpected x y := by
  intro x y
  rw [cap_def, ExMO2Alt.bCompl_eq, ExMO2Alt.bCompl_eq, ExMO2Alt.bCompl_eq, ExMO2Alt.imp_eq,
    ExMO2Alt.imp_eq]
  revert x y
  decide

private def exMO2ToAltFun : ExMO2 → ExMO2Alt
  | .zero => .zero | .a => .a | .b => .d | .c => .b | .d => .c | .one => .one

private def exMO2AltToFun : ExMO2Alt → ExMO2
  | .zero => .zero | .a => .a | .b => .c | .c => .d | .d => .b | .one => .one

/-- Explicit isomorphism of implicative ortholattices between `ExMO2` and `ExMO2Alt`,
relabeling $(a, b, c, d) \mapsto (a, d, b, c)$. -/
def exMO2EquivAlt : ImplicativeOrtholatticeEquiv ExMO2 ExMO2Alt where
  toFun := exMO2ToAltFun
  invFun := exMO2AltToFun
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_imp' x y := by
    rw [ExMO2.imp_eq, ExMO2Alt.imp_eq]
    revert x y
    decide
  map_zero' := rfl

/-- The nonzero atom $a \in (\mathrm{ExMO2Alt})'$. -/
def altA : Nonzero ExMO2Alt := ⟨.a, by decide⟩

/-- The nonzero atom $b \in (\mathrm{ExMO2Alt})'$. -/
def altB : Nonzero ExMO2Alt := ⟨.b, by decide⟩

/-- The nonzero atom $c \in (\mathrm{ExMO2Alt})'$. -/
def altC : Nonzero ExMO2Alt := ⟨.c, by decide⟩

/-- The nonzero atom $d \in (\mathrm{ExMO2Alt})'$. -/
def altD : Nonzero ExMO2Alt := ⟨.d, by decide⟩

/-- The top element $1 \in (\mathrm{ExMO2Alt})'$. -/
def altOne : Nonzero ExMO2Alt := ⟨.one, by decide⟩

private lemma nonzero_exMO2Alt_cases (u : Nonzero ExMO2Alt) :
    u = altA ∨ u = altB ∨ u = altC ∨ u = altD ∨ u = altOne := by
  rcases u with ⟨x, hx⟩
  cases x with
  | zero => exact absurd rfl hx
  | a => left; rfl
  | b => right; left; rfl
  | c => right; right; left; rfl
  | d => right; right; right; left; rfl
  | one => right; right; right; right; rfl

private lemma ortho_alt_iff (u v : Nonzero ExMO2Alt) :
    ortho u v ↔ exMO2AltImp u.val .zero = exMO2AltImp u.val v.val := by
  rw [ortho_nonzero_iff, iolOrtho_iff, ExMO2Alt.bCompl_eq, ExMO2Alt.imp_eq]

/-- Orthogonal complement of $\{a\}$ in $(\mathrm{ExMO2Alt})'$ is $\{d\}$. -/
theorem exMO2Alt_perpSingleton_a : perpSingleton altA = {altD} := by
  ext u
  rw [mem_perpSingleton, ortho_alt_iff, Set.mem_singleton_iff]
  rcases nonzero_exMO2Alt_cases u with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Orthogonal complement of $\{b\}$ in $(\mathrm{ExMO2Alt})'$ is $\{c\}$. -/
theorem exMO2Alt_perpSingleton_b : perpSingleton altB = {altC} := by
  ext u
  rw [mem_perpSingleton, ortho_alt_iff, Set.mem_singleton_iff]
  rcases nonzero_exMO2Alt_cases u with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Orthogonal complement of $\{c\}$ in $(\mathrm{ExMO2Alt})'$ is $\{b\}$. -/
theorem exMO2Alt_perpSingleton_c : perpSingleton altC = {altB} := by
  ext u
  rw [mem_perpSingleton, ortho_alt_iff, Set.mem_singleton_iff]
  rcases nonzero_exMO2Alt_cases u with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Orthogonal complement of $\{d\}$ in $(\mathrm{ExMO2Alt})'$ is $\{a\}$. -/
theorem exMO2Alt_perpSingleton_d : perpSingleton altD = {altA} := by
  ext u
  rw [mem_perpSingleton, ortho_alt_iff, Set.mem_singleton_iff]
  rcases nonzero_exMO2Alt_cases u with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Orthogonal complement of $\{1\}$ in $(\mathrm{ExMO2Alt})'$ is $\emptyset$. -/
theorem exMO2Alt_perpSingleton_one : perpSingleton altOne = ∅ := by
  ext u
  rw [mem_perpSingleton, ortho_alt_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  rcases nonzero_exMO2Alt_cases u with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Singleton orthoclosed subset $\{a\}$ of $(\mathrm{ExMO2Alt})'$. -/
def altClA : Orthoclosed (Nonzero ExMO2Alt) where
  carrier := {altA}
  orthoclosed' := by
    rw [isOrthoclosed_iff, ← perpSingleton_def, exMO2Alt_perpSingleton_a,
      ← perpSingleton_def, exMO2Alt_perpSingleton_d]

/-- Singleton orthoclosed subset $\{b\}$ of $(\mathrm{ExMO2Alt})'$. -/
def altClB : Orthoclosed (Nonzero ExMO2Alt) where
  carrier := {altB}
  orthoclosed' := by
    rw [isOrthoclosed_iff, ← perpSingleton_def, exMO2Alt_perpSingleton_b,
      ← perpSingleton_def, exMO2Alt_perpSingleton_c]

/-- Singleton orthoclosed subset $\{c\}$ of $(\mathrm{ExMO2Alt})'$. -/
def altClC : Orthoclosed (Nonzero ExMO2Alt) where
  carrier := {altC}
  orthoclosed' := by
    rw [isOrthoclosed_iff, ← perpSingleton_def, exMO2Alt_perpSingleton_c,
      ← perpSingleton_def, exMO2Alt_perpSingleton_b]

/-- Singleton orthoclosed subset $\{d\}$ of $(\mathrm{ExMO2Alt})'$. -/
def altClD : Orthoclosed (Nonzero ExMO2Alt) where
  carrier := {altD}
  orthoclosed' := by
    rw [isOrthoclosed_iff, ← perpSingleton_def, exMO2Alt_perpSingleton_d,
      ← perpSingleton_def, exMO2Alt_perpSingleton_a]

/-- Underlying carrier of `altClA`. -/
@[simp]
lemma altClA_coe : (altClA : Set (Nonzero ExMO2Alt)) = {altA} := by
  rfl

/-- Underlying carrier of `altClB`. -/
@[simp]
lemma altClB_coe : (altClB : Set (Nonzero ExMO2Alt)) = {altB} := by
  rfl

/-- Underlying carrier of `altClC`. -/
@[simp]
lemma altClC_coe : (altClC : Set (Nonzero ExMO2Alt)) = {altC} := by
  rfl

/-- Underlying carrier of `altClD`. -/
@[simp]
lemma altClD_coe : (altClD : Set (Nonzero ExMO2Alt)) = {altD} := by
  rfl

private lemma perpSet_eq_empty_of_two_mem {S : Set (Nonzero ExMO2Alt)}
    {x y : Nonzero ExMO2Alt} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : perpSet S = ∅ := by
  ext u
  simp only [mem_perpSet, Set.mem_empty_iff_false, iff_false]
  intro hu
  have hux : ortho u x := hu x hx
  have huy : ortho u y := hu y hy
  rw [ortho_alt_iff] at hux huy
  rcases nonzero_exMO2Alt_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases nonzero_exMO2Alt_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases nonzero_exMO2Alt_cases y with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | revert hux huy; decide

private lemma perpSet_exMO2Alt_cases (S : Set (Nonzero ExMO2Alt)) :
    perpSet S = ∅ ∨ perpSet S = {altA} ∨ perpSet S = {altB} ∨
      perpSet S = {altC} ∨ perpSet S = {altD} ∨ perpSet S = Set.univ := by
  classical
  by_cases hsub : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · rcases hsub with ⟨x, hx, y, hy, hxy⟩
    exact Or.inl (perpSet_eq_empty_of_two_mem hx hy hxy)
  · by_cases hne : S.Nonempty
    · rcases hne with ⟨x, hx⟩
      have hS : S = {x} := by
        ext y
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hy ↦ Classical.byContradiction fun h ↦ hsub ⟨y, hy, x, hx, h⟩,
          fun h ↦ h ▸ hx⟩
      rw [hS, ← perpSingleton_def]
      rcases nonzero_exMO2Alt_cases x with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl exMO2Alt_perpSingleton_a))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl exMO2Alt_perpSingleton_b)))
      · exact Or.inr (Or.inr (Or.inl exMO2Alt_perpSingleton_c))
      · exact Or.inr (Or.inl exMO2Alt_perpSingleton_d)
      · exact Or.inl exMO2Alt_perpSingleton_one
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        rw [Set.not_nonempty_iff_eq_empty.mp hne, perpSet_empty])))))

/-- Complete classification of the orthoclosed subsets of $(\mathrm{ExMO2Alt})'$:
$\mathcal{CL}((\mathrm{ExMO2Alt})', \perp) = \{\emptyset, \{a\}, \{b\}, \{c\}, \{d\}, X'\}$. -/
theorem exMO2Alt_orthoclosed_eq_six :
    ∀ U : Orthoclosed (Nonzero ExMO2Alt),
      U = ⊥ ∨ U = altClA ∨ U = altClB ∨ U = altClC ∨ U = altClD ∨ U = ⊤ := by
  intro U
  have hU : (U : Set (Nonzero ExMO2Alt)) = perpSet (perpSet (U : Set (Nonzero ExMO2Alt))) :=
    U.perpSet_perpSet.symm
  rcases perpSet_exMO2Alt_cases (perpSet (U : Set (Nonzero ExMO2Alt))) with
    h | h | h | h | h | h
  · exact Or.inl (SetLike.coe_injective (hU.trans (h.trans Orthoclosed.coe_bot.symm)))
  · exact Or.inr (Or.inl (SetLike.coe_injective (hU.trans (h.trans altClA_coe.symm))))
  · exact Or.inr (Or.inr (Or.inl (SetLike.coe_injective (hU.trans (h.trans altClB_coe.symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (SetLike.coe_injective (hU.trans (h.trans altClC_coe.symm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (SetLike.coe_injective (hU.trans (h.trans altClD_coe.symm)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (SetLike.coe_injective (hU.trans (h.trans Orthoclosed.coe_top.symm)))))))

private def sasakiMapSingleton {u : Nonzero ExMO2Alt} {A : Orthoclosed (Nonzero ExMO2Alt)}
    (hA : (A : Set (Nonzero ExMO2Alt)) = {u}) : SasakiMap A where
  toFun _ := ⟨u, SetLike.mem_coe.mp (hA.symm ▸ Set.mem_singleton u)⟩
  map_mem' x hx := Subtype.ext (Set.mem_singleton_iff.mp (hA ▸ SetLike.mem_coe.mpr hx)).symm
  ortho_map_iff' x y := by
    have hx : ¬ ortho x.1 u := fun h ↦
      x.2 (mem_perpSet.mpr fun a ha ↦ by
        have hau : a = u := Set.mem_singleton_iff.mp (hA ▸ ha)
        exact hau ▸ h)
    have hy : ¬ ortho u y.1 := fun h ↦
      y.2 (mem_perpSet.mpr fun a ha ↦ by
        have hau : a = u := Set.mem_singleton_iff.mp (hA ▸ ha)
        exact hau ▸ ortho_symm h)
    exact iff_of_false hy hx

private lemma not_mem_perpSet_bot_absurd
    (x : {u : Nonzero ExMO2Alt // u ∉ perpSet ((⊥ : Orthoclosed (Nonzero ExMO2Alt)) : Set _)}) :
    False :=
  x.2 (mem_perpSet.mpr fun a ha ↦ False.elim (by rw [Orthoclosed.coe_bot] at ha; exact ha))

/-- Empty-domain Sasaki map onto $\bot = \emptyset$ in $(\mathrm{ExMO2Alt})'$. -/
def sasakiMapAltBot : SasakiMap (⊥ : Orthoclosed (Nonzero ExMO2Alt)) where
  toFun x := False.elim (not_mem_perpSet_bot_absurd x)
  map_mem' _ hx := False.elim hx
  ortho_map_iff' x _ := False.elim (not_mem_perpSet_bot_absurd x)

/-- Constant Sasaki map $\varphi^a : \complement a^\perp \to \{a\}$ sending every element to $a$. -/
def sasakiMapAltA : SasakiMap altClA := sasakiMapSingleton altClA_coe

/-- Constant Sasaki map $\varphi^b : \complement b^\perp \to \{b\}$ sending every element to $b$. -/
def sasakiMapAltB : SasakiMap altClB := sasakiMapSingleton altClB_coe

/-- Constant Sasaki map $\varphi^c : \complement c^\perp \to \{c\}$ sending every element to $c$. -/
def sasakiMapAltC : SasakiMap altClC := sasakiMapSingleton altClC_coe

/-- Constant Sasaki map $\varphi^d : \complement d^\perp \to \{d\}$ sending every element to $d$. -/
def sasakiMapAltD : SasakiMap altClD := sasakiMapSingleton altClD_coe

/-- Evaluation of the constant Sasaki map `sasakiMapAltA`. -/
@[simp]
lemma sasakiMapAltA_apply (x : {u : Nonzero ExMO2Alt // u ∉ perpSet (altClA : Set _)}) :
    (sasakiMapAltA x : Nonzero ExMO2Alt) = altA := by
  rfl

/-- Evaluation of the constant Sasaki map `sasakiMapAltB`. -/
@[simp]
lemma sasakiMapAltB_apply (x : {u : Nonzero ExMO2Alt // u ∉ perpSet (altClB : Set _)}) :
    (sasakiMapAltB x : Nonzero ExMO2Alt) = altB := by
  rfl

/-- Evaluation of the constant Sasaki map `sasakiMapAltC`. -/
@[simp]
lemma sasakiMapAltC_apply (x : {u : Nonzero ExMO2Alt // u ∉ perpSet (altClC : Set _)}) :
    (sasakiMapAltC x : Nonzero ExMO2Alt) = altC := by
  rfl

/-- Evaluation of the constant Sasaki map `sasakiMapAltD`. -/
@[simp]
lemma sasakiMapAltD_apply (x : {u : Nonzero ExMO2Alt // u ∉ perpSet (altClD : Set _)}) :
    (sasakiMapAltD x : Nonzero ExMO2Alt) = altD := by
  rfl

/-- Identity Sasaki map onto $\top = (\mathrm{ExMO2Alt})'$. -/
def sasakiMapAltTop : SasakiMap (⊤ : Orthoclosed (Nonzero ExMO2Alt)) where
  toFun x := ⟨x.1, trivial⟩
  map_mem' _ _ := rfl
  ortho_map_iff' _ _ := Iff.rfl

/-- The associated orthogonality space $(\mathrm{ExMO2Alt})'$ is a Sasaki space. -/
theorem exMO2Alt_isSasakiSpace : IsSasakiSpace (Nonzero ExMO2Alt) := by
  rw [isSasakiSpace_iff]
  intro U
  rcases exMO2Alt_orthoclosed_eq_six U with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨sasakiMapAltBot⟩
  · exact ⟨sasakiMapAltA⟩
  · exact ⟨sasakiMapAltB⟩
  · exact ⟨sasakiMapAltC⟩
  · exact ⟨sasakiMapAltD⟩
  · exact ⟨sasakiMapAltTop⟩

/-- The associated orthogonality space $(\mathrm{ExMO2Alt})'$ is a Dacey space. -/
theorem exMO2Alt_isDaceySpace : IsDaceySpace (Nonzero ExMO2Alt) :=
  isDaceySpace_of_isSasakiSpace exMO2Alt_isSasakiSpace

attribute [nolint defsWithUnderscore]
  instDecidableEqEx10 instReprEx10 instReprEx10.repr ex10Imp Ex10.instFintype Ex10.instOne
  Ex10.instZero Ex10.instLE Ex10.instDecidableLE Ex10.instBEAlgebra Ex10.instBoundedBEAlgebra
  Ex10.instInvolutiveBEAlgebra Ex10.instImplicativeBEAlgebra Ex10.instImplicativeOrtholattice
  Ex10.instImplicativeOrthomodularLattice ex10CapExpected ex10SasakiAEExpected
  instDecidableEqExMO2 instReprExMO2 instReprExMO2.repr exMO2Imp ExMO2.instFintype ExMO2.instOne
  ExMO2.instZero ExMO2.instLE ExMO2.instDecidableLE ExMO2.instBEAlgebra ExMO2.instBoundedBEAlgebra
  ExMO2.instInvolutiveBEAlgebra ExMO2.instImplicativeBEAlgebra ExMO2.instImplicativeOrtholattice
  ExMO2.instImplicativeOrthomodularLattice exMO2CapExpected exMO2SasakiExpected
  instDecidableEqExMO2Alt instReprExMO2Alt instReprExMO2Alt.repr exMO2AltImp ExMO2Alt.instFintype
  ExMO2Alt.instOne ExMO2Alt.instZero ExMO2Alt.instLE ExMO2Alt.instDecidableLE
  ExMO2Alt.instBEAlgebra ExMO2Alt.instBoundedBEAlgebra ExMO2Alt.instInvolutiveBEAlgebra
  ExMO2Alt.instImplicativeBEAlgebra ExMO2Alt.instImplicativeOrtholattice
  ExMO2Alt.instImplicativeOrthomodularLattice exMO2AltCapExpected exMO2EquivAlt altA altB altC
  altD altOne altClA altClB altClC altClD sasakiMapAltBot sasakiMapAltA sasakiMapAltB
  sasakiMapAltC sasakiMapAltD sasakiMapAltTop

end Papers.arxiv_2503_01848

end
