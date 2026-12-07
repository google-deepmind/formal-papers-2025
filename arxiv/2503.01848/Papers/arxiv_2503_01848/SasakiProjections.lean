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
public import Mathlib.Data.List.TFAE
import Papers.arxiv_2503_01848.Preliminaries
import Mathlib.Tactic.TFAE

/-!
# Sasaki Projections and Commutativity on Implicative Ortholattices

This module formalizes Section 4 of Lavinia Corina Ciungu,
*Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v5`), introducing Sasaki
projections $\varphi_a(x) = x \Cap a$, dual Sasaki projections $\bar{\varphi}_a(x) =
(\varphi_a(x^*))^*$, and the commutativity relation $x \mathrel{\mathcal{C}} y$ on implicative
ortholattices, together with characterizations of implicative orthomodular lattices and of
commutativity via Sasaki projections. All proofs use only standard Lean axioms.

## Source correspondence

Corresponds to Section 4 of `Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Definition 4.1 (`Implicative-ortholattices_as_orthogonality_spaces.tex:909`): `sasakiProj`,
  `sasakiProj_def`, `sasakiProj_apply`, `sasakiProjSet`, `sasakiProjSet_def`,
  `mem_sasakiProjSet_iff`, `dualSasakiProj`, `dualSasakiProj_def`, `dualSasakiProj_apply`,
  `dualSasakiProj_eq_cup`.
- Proposition 4.2 (`Implicative-ortholattices_as_orthogonality_spaces.tex:920`): `sasakiProj_self`,
  `sasakiProj_one`, `sasakiProj_right_one`, `sasakiProj_zero`, `sasakiProj_right_zero`,
  `sasakiProj_bCompl_right`, `sasakiProj_bCompl_left`, `sasakiProj_eq_self_of_leL`,
  `sasakiProj_sasakiProj_self`, `sasakiProj_eq_of_leQ`, `sasakiProj_mono_leL`.
- Proposition 4.3 (`Implicative-ortholattices_as_orthogonality_spaces.tex:941`):
  `sasakiProj_cap_eq_one`, `sasakiProj_idem`, `sasakiProj_comp_self`,
  `sasakiProj_bCompl_sasakiProj`, `sasakiProj_bCompl_sasakiProj_leL`,
  `sasakiProj_leL_bCompl_iff`, `sasakiProj_sasakiProj_self_right`,
  `sasakiProj_eq_comp_of_eq_cap`.
- Proposition 4.4 (`Implicative-ortholattices_as_orthogonality_spaces.tex:976`):
  `sasakiProj_eq_self_iff`, `sasakiProj_eq_zero_iff`, `sasakiProj_comp_of_leL`,
  `bCompl_sasakiProj_eq_imp_iff`, `sasakiProj_comp_self_eq_zero_iff`, `iolOrtho_sasakiProj_iff`,
  `iolOrtho_iff_sasakiProj_eq_zero`, `iolOrtho_sasakiProj_bCompl`, `sasakiProj_leL`,
  `dualSasakiProj_mono_leL`, `dualSasakiProj_idem`, `dualSasakiProj_comp_self`,
  `bCompl_leL_dualSasakiProj`, `dualSasakiProj_eq_self_iff`.
- Theorem 4.5 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1022`):
  `ioml_iff_iolOrtho_sasakiProj`.
- Definition 4.6 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1061`): `iolComm`,
  `iolComm_def`, `iolComm_iff`, `instDecidableIolComm`.
- Lemma 4.7 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1068`): `iolComm_self`,
  `iolComm_zero_right`, `iolComm_zero_left`, `iolComm_one_right`, `iolComm_one_left`,
  `iolComm_bCompl_right`, `iolComm_bCompl_left`, `iolComm_of_leL`, `iolComm_of_leL_bCompl`,
  `iolComm_of_leL_or_leL_bCompl`, `iolComm_imp_left`, `iolComm_bCompl_imp_left`,
  `iolComm_bCompl_imp_right`.
- Theorem 4.8 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1089`):
  `ioml_iff_iolComm_symm`, `iolComm_symm`, `iolComm_comm`.
- Corollary 4.9 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1107`):
  `ioml_iff_iolComm_imp_cap_comm`.
- Lemma 4.10 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1120`): `iolComm_bCompl`.
- Proposition 4.11 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1132`):
  `iolComm_iff_imp_imp_bCompl`.
- Remark 4.12 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1154`):
  `iolComm_of_iolOrtho`.
- Proposition 4.13 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1162`):
  `iolComm_iff_cap_eq_bCompl_imp`.
- Corollary 4.14 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1173`): `iolComm_tfae`.
- Theorem 4.15 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1190`):
  `iolComm_sasakiProj_tfae`.
- Corollary 4.16 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1216`):
  `sasakiProj_comp_comm_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra

/-! ### Sasaki projections and dual Sasaki projections -/

section SasakiDefinitions

variable {X : Type*} [ImplicativeOrtholattice X]

/-- The Sasaki projection $\varphi_a : X \to X$ associated with $a \in X$, defined by
$\varphi_a(x) = x \Cap a$. -/
def sasakiProj (a x : X) : X :=
  cap x a

/-- Function-level unfolding of `sasakiProj`. -/
lemma sasakiProj_def (a : X) : sasakiProj a = fun x ↦ cap x a := by
  rfl

/-- Evaluation of a Sasaki projection: $\varphi_a(x) = x \Cap a$. -/
@[simp, grind =]
lemma sasakiProj_apply (a x : X) : sasakiProj a x = cap x a := by
  rfl

variable (X) in
/-- The set $\mathcal{SP}(X) = \{ \varphi_a \mid a \in X \}$ of all Sasaki projections on an
implicative ortholattice. -/
def sasakiProjSet : Set (X → X) :=
  Set.range sasakiProj

variable (X) in
/-- Unfolded definition of `sasakiProjSet`. -/
lemma sasakiProjSet_def :
    sasakiProjSet X = Set.range sasakiProj := by
  rfl

/-- Membership characterization of `sasakiProjSet`. -/
@[simp, grind =]
lemma mem_sasakiProjSet_iff {f : X → X} :
    f ∈ sasakiProjSet X ↔ ∃ a : X, sasakiProj a = f :=
  Iff.rfl

/-- The dual Sasaki projection $\bar{\varphi}_a : X \to X$, defined by
$\bar{\varphi}_a(x) = (\varphi_a(x^*))^*$. -/
def dualSasakiProj (a x : X) : X :=
  bCompl (sasakiProj a (bCompl x))

/-- Function-level unfolding of `dualSasakiProj`. -/
lemma dualSasakiProj_def (a : X) :
    dualSasakiProj a = fun x ↦ bCompl (sasakiProj a (bCompl x)) := by
  rfl

/-- Pointwise evaluation of `dualSasakiProj`. -/
lemma dualSasakiProj_apply (a x : X) :
    dualSasakiProj a x = bCompl (sasakiProj a (bCompl x)) := by
  rfl

/-- Expression of the dual Sasaki projection via $\Cup$:
$\bar{\varphi}_a(x) = x \Cup a^*$. -/
theorem dualSasakiProj_eq_cup (a x : X) :
    dualSasakiProj a x = cup x (bCompl a) := by
  rw [dualSasakiProj_apply, sasakiProj_apply, bCompl_cap, bCompl_bCompl]

end SasakiDefinitions

/-! ### Basic properties of Sasaki projections on implicative ortholattices -/

section SasakiIOL

variable {X : Type*} [ImplicativeOrtholattice X]

/-- Self-evaluation of a Sasaki projection: $\varphi_x(x) = x$. -/
theorem sasakiProj_self (x : X) : sasakiProj x x = x :=
  cap_self x

/-- The Sasaki projection at $1$ is the identity: $\varphi_1(x) = x$. -/
theorem sasakiProj_one (x : X) : sasakiProj (1 : X) x = x :=
  cap_one x

/-- Evaluating any Sasaki projection at $1$ recovers its parameter: $\varphi_x(1) = x$. -/
theorem sasakiProj_right_one (x : X) : sasakiProj x (1 : X) = x :=
  one_cap x

/-- The Sasaki projection at $0$ is identically $0$: $\varphi_0(x) = 0$. -/
theorem sasakiProj_zero (x : X) : sasakiProj (0 : X) x = 0 :=
  cap_zero x

/-- Every Sasaki projection fixes $0$: $\varphi_x(0) = 0$. -/
theorem sasakiProj_right_zero (x : X) : sasakiProj x (0 : X) = 0 :=
  zero_cap x

/-- Every Sasaki projection annihilates the complement of its parameter:
$\varphi_x(x^*) = 0$. -/
theorem sasakiProj_bCompl_right (x : X) : sasakiProj x (bCompl x) = 0 := by
  rw [sasakiProj_apply, cap_def, bCompl_bCompl, iol_imp_bCompl_self, BEAlgebra.imp_self,
    bCompl_one]

/-- The complementary Sasaki projection annihilates $x$: $\varphi_{x^*}(x) = 0$. -/
theorem sasakiProj_bCompl_left (x : X) : sasakiProj (bCompl x) x = 0 :=
  iol_cap_bCompl_eq_zero_of_leL (ImplicativeOrtholattice.leL_refl x)

/-- If $a \le_L x$, then $\varphi_a(x) = a$. -/
theorem sasakiProj_eq_self_of_leL {a x : X} (h : leL a x) : sasakiProj a x = a := by
  rw [sasakiProj_apply, cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one a x).mp (le_of_leL h),
    one_imp, bCompl_bCompl]

/-- Absorption of a Sasaki projection in its parameter:
$\varphi_{\varphi_a(x)}(x) = \varphi_a(x)$. -/
theorem sasakiProj_sasakiProj_self (a x : X) :
    sasakiProj (sasakiProj a x) x = sasakiProj a x :=
  cap_cap_left x a

/-- If $a \le_Q x$, then $\varphi_x(a) = a$. -/
theorem sasakiProj_eq_of_leQ {a x : X} (h : leQ a x) : sasakiProj x a = a :=
  ((leQ_iff a x).mp h).symm

/-- Every Sasaki projection is monotone with respect to $\le_L$. -/
theorem sasakiProj_mono_leL (a : X) {x₁ x₂ : X} (h : leL x₁ x₂) :
    leL (sasakiProj a x₁) (sasakiProj a x₂) :=
  (iol_cup_cap_leL_of_leL h a).2

/-- Every dual Sasaki projection is monotone with respect to $\le_L$. -/
theorem dualSasakiProj_mono_leL (a : X) {x₁ x₂ : X} (h : leL x₁ x₂) :
    leL (dualSasakiProj a x₁) (dualSasakiProj a x₂) := by
  rw [dualSasakiProj_apply, dualSasakiProj_apply, ← iol_leL_iff_bCompl]
  exact sasakiProj_mono_leL a (iol_leL_iff_bCompl.mp h)

end SasakiIOL

/-! ### Sasaki projections on implicative orthomodular lattices -/

section SasakiIOML

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- If $\varphi_a = \varphi_1$ and $\varphi_b = \varphi_1$, then
$\varphi_{a \Cap b} = \varphi_1$. -/
theorem sasakiProj_cap_eq_one {a b : X} (ha : sasakiProj a = sasakiProj (1 : X))
    (hb : sasakiProj b = sasakiProj (1 : X)) :
    sasakiProj (cap a b) = sasakiProj (1 : X) := by
  funext x
  have hxa : leL x a := by
    apply iol_leL_of_leQ
    rw [leQ_iff]
    have h := congrFun ha x
    simpa only [sasakiProj_apply, cap_one] using h.symm
  have hxb : leL x b := by
    apply iol_leL_of_leQ
    rw [leQ_iff]
    have h := congrFun hb x
    simpa only [sasakiProj_apply, cap_one] using h.symm
  have hxab : leQ x (cap a b) := ioml_leQ_iff_leL.mpr (ioml_leL_cap hxa hxb)
  rw [sasakiProj_one]
  exact sasakiProj_eq_of_leQ hxab

/-- Idempotence of Sasaki projections in an implicative orthomodular lattice:
$\varphi_a(\varphi_a(x)) = \varphi_a(x)$. -/
theorem sasakiProj_idem (a x : X) : sasakiProj a (sasakiProj a x) = sasakiProj a x :=
  ioml_cap_cap_of_leL_right (ImplicativeOrtholattice.leL_refl a) x

/-- Function-level idempotence of Sasaki projections: $\varphi_a \circ \varphi_a = \varphi_a$. -/
theorem sasakiProj_comp_self (a : X) : sasakiProj a ∘ sasakiProj a = sasakiProj a :=
  funext (sasakiProj_idem a)

/-- Complemented iteration identity in an implicative orthomodular lattice:
$\varphi_a((\varphi_a(x))^*) = (a \to x)^*$. -/
theorem sasakiProj_bCompl_sasakiProj (a x : X) :
    sasakiProj a (bCompl (sasakiProj a x)) = bCompl (imp a x) := by
  calc sasakiProj a (bCompl (sasakiProj a x))
      = cap (bCompl (cap x a)) a := rfl
    _ = bCompl (imp (imp a (bCompl (cap x a))) (bCompl a)) := cap_eq_bCompl_imp_imp _ _
    _ = bCompl (imp (imp a (imp (imp (bCompl x) (bCompl a)) (bCompl a))) (bCompl a)) := by
        rw [cap_def, bCompl_bCompl]
    _ = bCompl (imp (imp (imp (bCompl x) (bCompl a)) (imp a (bCompl a))) (bCompl a)) := by
        rw [imp_left_comm]
    _ = bCompl (imp (imp (imp (bCompl x) (bCompl a)) (bCompl a)) (bCompl a)) := by
        rw [iol_imp_bCompl_self]
    _ = bCompl (imp (bCompl (cap x a)) (bCompl a)) := by rw [cap_def, bCompl_bCompl]
    _ = bCompl (imp a (cap x a)) := by rw [bCompl_imp_bCompl]
    _ = bCompl (imp a x) := by rw [ioml_imp_cap_right]

/-- Upper bound for the complemented iteration: $\varphi_a((\varphi_a(x))^*) \le_L x^*$. -/
theorem sasakiProj_bCompl_sasakiProj_leL (a x : X) :
    leL (sasakiProj a (bCompl (sasakiProj a x))) (bCompl x) := by
  rw [sasakiProj_bCompl_sasakiProj]
  exact iol_leL_iff_bCompl.mp (iol_leL_imp x a).1

/-- Adjoint symmetry of Sasaki projections with respect to $\le_L$ and complementation:
$\varphi_a(x) \le_L y^* \iff \varphi_a(y) \le_L x^*$. -/
theorem sasakiProj_leL_bCompl_iff (a x y : X) :
    leL (sasakiProj a x) (bCompl y) ↔ leL (sasakiProj a y) (bCompl x) := by
  have fwd : ∀ u v : X, leL (sasakiProj a u) (bCompl v) → leL (sasakiProj a v) (bCompl u) := by
    intro u v h
    have hv : leL v (bCompl (sasakiProj a u)) := by
      simpa only [bCompl_bCompl] using iol_leL_iff_bCompl.mp h
    exact leL_trans (sasakiProj_mono_leL a hv) (sasakiProj_bCompl_sasakiProj_leL a u)
  exact ⟨fwd x y, fwd y x⟩

/-- Mixed composition identity: $\varphi_a(\varphi_b(a)) = \varphi_a(b)$. -/
theorem sasakiProj_sasakiProj_self_right (a b : X) :
    sasakiProj a (sasakiProj b a) = sasakiProj a b := by
  calc sasakiProj a (sasakiProj b a)
      = bCompl (imp (imp a (cap a b)) (bCompl a)) := cap_eq_bCompl_imp_imp _ _
    _ = bCompl (imp (imp a b) (bCompl a)) := by rw [ioml_imp_cap_left]
    _ = sasakiProj a b := (cap_eq_bCompl_imp_imp b a).symm

/-- If $a = a \Cap b$, then $\varphi_a = \varphi_a \circ \varphi_b$. -/
theorem sasakiProj_eq_comp_of_eq_cap {a b : X} (h : a = cap a b) :
    sasakiProj a = sasakiProj a ∘ sasakiProj b := by
  funext x
  have hab : leL a b := iol_leL_of_leQ ((leQ_iff a b).mpr h)
  exact (ioml_cap_cap_of_leL_right hab x).symm

/-- Fixed points of $\varphi_a$ are precisely the elements below $a$:
$\varphi_a(x) = x \iff x \le_L a$. -/
theorem sasakiProj_eq_self_iff {a x : X} : sasakiProj a x = x ↔ leL x a := by
  rw [sasakiProj_apply, eq_comm, ← leQ_iff, ioml_leQ_iff_leL]

/-- Kernel of $\varphi_a$: $\varphi_a(x) = 0 \iff x \le_L a^*$. -/
theorem sasakiProj_eq_zero_iff {a x : X} : sasakiProj a x = 0 ↔ leL x (bCompl a) := by
  rw [sasakiProj_apply, ioml_leL_iff_cap_bCompl_eq_zero, bCompl_bCompl]

/-- Absorption of Sasaki projections along $\le_L$: if $a \le_L b$, then
$\varphi_a(\varphi_b(x)) = \varphi_a(x)$. -/
theorem sasakiProj_comp_of_leL {a b : X} (h : leL a b) (x : X) :
    sasakiProj a (sasakiProj b x) = sasakiProj a x :=
  ioml_cap_cap_of_leL_right h x

/-- Symmetric implication identity for Sasaki projections:
$(\varphi_a(x))^* = \varphi_a(x) \to y \iff (\varphi_a(y))^* = \varphi_a(y) \to x$. -/
theorem bCompl_sasakiProj_eq_imp_iff (a x y : X) :
    bCompl (sasakiProj a x) = imp (sasakiProj a x) y ↔
      bCompl (sasakiProj a y) = imp (sasakiProj a y) x := by
  rw [← iolOrtho_iff, ← iolOrtho_iff, iolOrtho_iff_leL_bCompl, iolOrtho_iff_leL_bCompl]
  exact sasakiProj_leL_bCompl_iff a x y

/-- Characterization of nilpotent Sasaki projections:
$\varphi_a \circ \varphi_a = \varphi_0 \iff \varphi_a(1) \le_L (\varphi_a(1))^*$. -/
theorem sasakiProj_comp_self_eq_zero_iff (a : X) :
    sasakiProj a ∘ sasakiProj a = sasakiProj (0 : X) ↔
      leL (sasakiProj a 1) (bCompl (sasakiProj a 1)) := by
  constructor
  · intro h
    have h1 : sasakiProj a (sasakiProj a 1) = 0 := by
      have h' := congrFun h 1
      simpa only [Function.comp_apply, sasakiProj_zero] using h'
    have hle : leL (sasakiProj a 1) (bCompl a) := sasakiProj_eq_zero_iff.mp h1
    simpa only [sasakiProj_right_one] using hle
  · intro h
    funext x
    have h1 : leL (sasakiProj a (sasakiProj a x)) (sasakiProj a (sasakiProj a 1)) :=
      sasakiProj_mono_leL a (sasakiProj_mono_leL a (leL_one x))
    have h2 : leL (sasakiProj a (sasakiProj a 1))
        (sasakiProj a (bCompl (sasakiProj a 1))) :=
      sasakiProj_mono_leL a h
    have h3 : leL (sasakiProj a (bCompl (sasakiProj a 1))) 0 := by
      simpa only [bCompl_one] using sasakiProj_bCompl_sasakiProj_leL a (1 : X)
    have hle0 : leL (sasakiProj a (sasakiProj a x)) 0 :=
      leL_trans (leL_trans h1 h2) h3
    rw [Function.comp_apply, sasakiProj_zero]
    exact leL_antisymm hle0 (zero_leL _)

/-- Self-adjointness of Sasaki projections with respect to orthogonality:
$\varphi_a(x) \perp y \iff x \perp \varphi_a(y)$. -/
theorem iolOrtho_sasakiProj_iff (a x y : X) :
    iolOrtho (sasakiProj a x) y ↔ iolOrtho x (sasakiProj a y) := by
  rw [iolOrtho_comm (x := x), iolOrtho_iff, iolOrtho_iff]
  exact bCompl_sasakiProj_eq_imp_iff a x y

/-- Orthogonality characterized by Sasaki projections: $x \perp y \iff \varphi_x(y) = 0$. -/
theorem iolOrtho_iff_sasakiProj_eq_zero {x y : X} :
    iolOrtho x y ↔ sasakiProj x y = 0 := by
  rw [iolOrtho_comm, ioml_iolOrtho_iff_cap_eq_zero, sasakiProj_apply]

/-- If $x \perp a$, then $\varphi_a(x) \perp a^*$. -/
theorem iolOrtho_sasakiProj_bCompl {a x : X} (h : iolOrtho x a) :
    iolOrtho (sasakiProj a x) (bCompl a) := by
  have h0 : sasakiProj a x = 0 :=
    sasakiProj_eq_zero_iff.mpr (iolOrtho_iff_leL_bCompl.mp h)
  rw [h0]
  exact iolOrtho_zero (bCompl a)

/-- The image of $\varphi_a$ lies in $[0, a]$: $\varphi_a(x) \le_L a$. -/
theorem sasakiProj_leL (a x : X) : leL (sasakiProj a x) a :=
  (ioml_cap_leL_and_leL_cup x a).1

/-- Idempotence of the dual Sasaki projection in an implicative orthomodular lattice:
$\bar{\varphi}_a(\bar{\varphi}_a(x)) = \bar{\varphi}_a(x)$. -/
theorem dualSasakiProj_idem (a x : X) :
    dualSasakiProj a (dualSasakiProj a x) = dualSasakiProj a x := by
  rw [dualSasakiProj_apply, dualSasakiProj_apply, bCompl_bCompl, sasakiProj_idem]

/-- Function-level idempotence of the dual Sasaki projection:
$\bar{\varphi}_a \circ \bar{\varphi}_a = \bar{\varphi}_a$. -/
theorem dualSasakiProj_comp_self (a : X) :
    dualSasakiProj a ∘ dualSasakiProj a = dualSasakiProj a :=
  funext (dualSasakiProj_idem a)

/-- The image of $\bar{\varphi}_a$ lies in $[a^*, 1]$: $a^* \le_L \bar{\varphi}_a(x)$. -/
theorem bCompl_leL_dualSasakiProj (a x : X) : leL (bCompl a) (dualSasakiProj a x) := by
  rw [dualSasakiProj_eq_cup]
  exact (ioml_cap_leL_and_leL_cup x (bCompl a)).2

/-- Fixed points of $\bar{\varphi}_a$ are precisely the elements in $[a^*, 1]$:
$\bar{\varphi}_a(x) = x \iff a^* \le_L x$. -/
theorem dualSasakiProj_eq_self_iff {a x : X} :
    dualSasakiProj a x = x ↔ leL (bCompl a) x := by
  rw [dualSasakiProj_apply, ← bCompl_inj, bCompl_bCompl, sasakiProj_eq_self_iff,
    iol_leL_iff_bCompl, bCompl_bCompl]

end SasakiIOML

/-! ### Orthogonality-Sasaki characterization of implicative orthomodular lattices -/

/-- Characterization of implicative orthomodular lattices via orthogonality and Sasaki
projections: an implicative ortholattice is orthomodular if and only if
$\varphi_y(x) \perp z \implies x \perp \varphi_y(z)$ for all $x, y, z$. -/
theorem ioml_iff_iolOrtho_sasakiProj {X : Type*} [ImplicativeOrtholattice X] :
    (∀ x y : X, cap x (imp y x) = x) ↔
      (∀ x y z : X, iolOrtho (sasakiProj y x) z → iolOrtho x (sasakiProj y z)) := by
  constructor
  · intro hiom x y z h
    let _ : ImplicativeOrthomodularLattice X := ⟨hiom⟩
    exact (iolOrtho_sasakiProj_iff y x z).mp h
  · intro h
    refine (ioml_tfae_order.out 3 1).mp (fun x y hxy ↦ ?_)
    have hx : x = bCompl (imp x (bCompl y)) := leL_iff.mp hxy
    have hphi : sasakiProj (bCompl x) y = bCompl (imp y x) := by
      calc sasakiProj (bCompl x) y
          = bCompl (imp (imp (bCompl y) (bCompl (bCompl x))) (bCompl (bCompl x))) :=
            cap_def y (bCompl x)
        _ = bCompl (imp (imp (bCompl y) x) x) := by rw [bCompl_bCompl]
        _ = bCompl (imp (imp (bCompl y) (bCompl (imp x (bCompl y)))) x) := by
            conv_lhs => arg 1; arg 1; arg 2; rw [hx]
        _ = bCompl (imp (imp (imp x (bCompl y)) y) x) := by rw [bCompl_imp_bCompl]
        _ = bCompl (imp (imp (imp y (bCompl x)) y) x) := by rw [imp_bCompl_comm x y]
        _ = bCompl (imp y x) := by rw [ImplicativeBEAlgebra.imp_imp_self_left]
    have hortho : iolOrtho (sasakiProj (bCompl x) y) (imp y x) := by
      rw [iolOrtho_iff, hphi, bCompl_bCompl, iol_bCompl_imp_self]
    have hsymm : iolOrtho (sasakiProj (bCompl x) (imp y x)) y :=
      iolOrtho_symm (h y (bCompl x) (imp y x) hortho)
    have hcup : bCompl (sasakiProj (bCompl x) (imp y x)) = cup y x := by
      calc bCompl (sasakiProj (bCompl x) (imp y x))
          = cup (bCompl (imp y x)) (bCompl (bCompl x)) := bCompl_cap (imp y x) (bCompl x)
        _ = cup (bCompl (imp y x)) x := by rw [bCompl_bCompl]
        _ = imp (imp (bCompl (imp y x)) x) x := cup_def _ _
        _ = imp (imp (bCompl x) (imp y x)) x := by rw [bCompl_imp_comm]
        _ = imp (imp (bCompl x) (imp (bCompl x) (bCompl y))) x := by rw [← bCompl_imp_bCompl x y]
        _ = imp (imp (bCompl x) (bCompl y)) x := by rw [iol_imp_imp_eq_imp]
        _ = imp (imp y x) x := by rw [bCompl_imp_bCompl]
        _ = cup y x := (cup_def y x).symm
    have hle1 : leL y (cup y x) := by
      rw [← hcup, iolOrtho_iff.mp hsymm]
      exact (iol_leL_imp y (sasakiProj (bCompl x) (imp y x))).1
    have hle2 : leL (cup y x) y := by
      rw [cup_def]
      simpa only [ImplicativeBEAlgebra.imp_imp_self_left] using
        (iol_imp_leL_of_leL hxy (imp y x)).2
    exact leL_antisymm hle1 hle2

/-! ### Commutativity relation on implicative ortholattices -/

section CommutativityIOL

variable {X : Type*} [ImplicativeOrtholattice X]

/-- The commutativity relation $x \mathrel{\mathcal{C}} y$ on an implicative ortholattice,
defined by $\varphi_x(y) = (x \to y^*)^*$. -/
def iolComm (x y : X) : Prop :=
  sasakiProj x y = bCompl (imp x (bCompl y))

/-- Unfolded definition of `iolComm`. -/
lemma iolComm_def (x y : X) :
    iolComm x y = (sasakiProj x y = bCompl (imp x (bCompl y))) := by
  rfl

/-- Characterization of `iolComm`. -/
@[simp, grind =]
lemma iolComm_iff {x y : X} :
    iolComm x y ↔ sasakiProj x y = bCompl (imp x (bCompl y)) :=
  Iff.rfl

/-- Decidability of `iolComm` when equality on `X` is decidable. -/
instance instDecidableIolComm [DecidableEq X] (x y : X) : Decidable (iolComm x y) :=
  inferInstanceAs (Decidable (sasakiProj x y = bCompl (imp x (bCompl y))))

/-- Reflexivity of commutativity: $x \mathrel{\mathcal{C}} x$. -/
theorem iolComm_self (x : X) : iolComm x x := by
  rw [iolComm_iff, sasakiProj_self, iol_imp_bCompl_self, bCompl_bCompl]

/-- Every element commutes with $0$: $x \mathrel{\mathcal{C}} 0$. -/
theorem iolComm_zero_right (x : X) : iolComm x (0 : X) := by
  rw [iolComm_iff, sasakiProj_right_zero, bCompl_zero, imp_one, bCompl_one]

/-- Zero commutes with every element: $0 \mathrel{\mathcal{C}} x$. -/
theorem iolComm_zero_left (x : X) : iolComm (0 : X) x := by
  rw [iolComm_iff, sasakiProj_zero, zero_imp, bCompl_one]

/-- Every element commutes with $1$: $x \mathrel{\mathcal{C}} 1$. -/
theorem iolComm_one_right (x : X) : iolComm x (1 : X) := by
  rw [iolComm_iff, sasakiProj_right_one, bCompl_one, ← bCompl_def, bCompl_bCompl]

/-- Top commutes with every element: $1 \mathrel{\mathcal{C}} x$. -/
theorem iolComm_one_left (x : X) : iolComm (1 : X) x := by
  rw [iolComm_iff, sasakiProj_one, one_imp, bCompl_bCompl]

/-- Every element commutes with its complement: $x \mathrel{\mathcal{C}} x^*$. -/
theorem iolComm_bCompl_right (x : X) : iolComm x (bCompl x) := by
  rw [iolComm_iff, sasakiProj_bCompl_right, bCompl_bCompl, BEAlgebra.imp_self, bCompl_one]

/-- Every complement commutes with its element: $x^* \mathrel{\mathcal{C}} x$. -/
theorem iolComm_bCompl_left (x : X) : iolComm (bCompl x) x := by
  rw [iolComm_iff, sasakiProj_bCompl_left, BEAlgebra.imp_self, bCompl_one]

/-- If $x \le_L y$, then $x \mathrel{\mathcal{C}} y$. -/
theorem iolComm_of_leL {x y : X} (h : leL x y) : iolComm x y := by
  rw [iolComm_iff, sasakiProj_eq_self_of_leL h, ← leL_iff.mp h]

/-- If $x \le_L y^*$, then $x \mathrel{\mathcal{C}} y$. -/
theorem iolComm_of_leL_bCompl {x y : X} (h : leL x (bCompl y)) : iolComm x y := by
  have hx : bCompl x = imp x y := by
    simpa only [bCompl_bCompl] using leL_iff_bCompl.mp h
  have h1 : imp x (bCompl y) = 1 := (le_iff_imp_eq_one x (bCompl y)).mp (le_of_leL h)
  rw [iolComm_iff, sasakiProj_apply, cap_eq_bCompl_imp_imp, ← hx, BEAlgebra.imp_self, h1]

/-- If $x \le_L y$ or $x \le_L y^*$, then $x \mathrel{\mathcal{C}} y$. -/
theorem iolComm_of_leL_or_leL_bCompl {x y : X} (h : leL x y ∨ leL x (bCompl y)) :
    iolComm x y :=
  h.elim iolComm_of_leL iolComm_of_leL_bCompl

/-- Every element commutes with $y \to x$: $x \mathrel{\mathcal{C}} (y \to x)$. -/
theorem iolComm_imp_left (x y : X) : iolComm x (imp y x) :=
  iolComm_of_leL (iol_leL_imp x y).1

/-- Every element commutes with $x^* \to y$: $x \mathrel{\mathcal{C}} (x^* \to y)$. -/
theorem iolComm_bCompl_imp_left (x y : X) : iolComm x (imp (bCompl x) y) :=
  iolComm_of_leL (iol_leL_imp x y).2

/-- Every element $y$ commutes with $x^* \to y$: $y \mathrel{\mathcal{C}} (x^* \to y)$. -/
theorem iolComm_bCompl_imp_right (x y : X) : iolComm y (imp (bCompl x) y) :=
  iolComm_of_leL (iol_leL_imp y (bCompl x)).1

end CommutativityIOL

/-! ### Commutativity characterizations of implicative orthomodular lattices -/

/-- Symmetry of the commutativity relation characterizes implicative orthomodular lattices
among implicative ortholattices. -/
theorem ioml_iff_iolComm_symm {X : Type*} [ImplicativeOrtholattice X] :
    (∀ x y : X, cap x (imp y x) = x) ↔ (∀ x y : X, iolComm x y → iolComm y x) := by
  constructor
  · intro hiom x y hxy
    let _ : ImplicativeOrthomodularLattice X := ⟨hiom⟩
    have hle : cap x y ≤ bCompl (imp x (bCompl y)) := by
      rw [← iolComm_iff.mp hxy, sasakiProj_apply, le_iff_imp_eq_one]
      exact ioml_imp_cap_comm_eq_one x y
    have hleL : leL (bCompl (imp x (bCompl y))) (cap x y) :=
      ioml_leL_cap (iol_odot_leL x y).1 (iol_odot_leL x y).2
    have heq : cap x y = bCompl (imp x (bCompl y)) := ioml_eq_of_le_of_leL hle hleL
    rw [iolComm_iff, sasakiProj_apply, heq, imp_bCompl_comm]
  · intro hsymm
    refine (ioml_tfae_order.out 2 1).mp (fun x y hxy ↦ ?_)
    have hyx : iolComm y x := hsymm x y (iolComm_of_leL hxy)
    rw [leQ_iff]
    calc x = bCompl (imp x (bCompl y)) := leL_iff.mp hxy
      _ = bCompl (imp y (bCompl x)) := by rw [imp_bCompl_comm]
      _ = cap x y := (iolComm_iff.mp hyx).symm

/-- Commutativity implying symmetry of $\Cap$ characterizes implicative orthomodular lattices
among implicative ortholattices. -/
theorem ioml_iff_iolComm_imp_cap_comm {X : Type*} [ImplicativeOrtholattice X] :
    (∀ x y : X, cap x (imp y x) = x) ↔ (∀ x y : X, iolComm x y → cap x y = cap y x) := by
  constructor
  · intro hiom x y hxy
    have hyx : iolComm y x := (ioml_iff_iolComm_symm.mp hiom) x y hxy
    calc cap x y = bCompl (imp y (bCompl x)) := iolComm_iff.mp hyx
      _ = bCompl (imp x (bCompl y)) := by rw [imp_bCompl_comm]
      _ = cap y x := (iolComm_iff.mp hxy).symm
  · intro hcap
    refine ioml_iff_iolComm_symm.mpr (fun x y hxy ↦ ?_)
    rw [iolComm_iff, sasakiProj_apply, hcap x y hxy, ← sasakiProj_apply, iolComm_iff.mp hxy,
      imp_bCompl_comm]

/-! ### Commutativity in implicative orthomodular lattices -/

section CommutativityIOML

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- In an implicative orthomodular lattice, commutativity is symmetric. -/
theorem iolComm_symm {x y : X} (h : iolComm x y) : iolComm y x :=
  (ioml_iff_iolComm_symm.mp ImplicativeOrthomodularLattice.cap_imp_self) x y h

/-- Equivalence form of symmetry of commutativity in an implicative orthomodular lattice. -/
theorem iolComm_comm {x y : X} : iolComm x y ↔ iolComm y x :=
  ⟨iolComm_symm, iolComm_symm⟩

private lemma iolComm_bCompl_right_of_iolComm {x y : X} (h : iolComm x y) :
    iolComm x (bCompl y) := by
  have himp : imp x (bCompl y) = bCompl (cap y x) := by
    have h' := congrArg bCompl (iolComm_iff.mp h)
    simpa only [sasakiProj_apply, bCompl_bCompl] using h'.symm
  rw [iolComm_iff]
  calc sasakiProj x (bCompl y)
      = bCompl (imp (imp x (bCompl y)) (bCompl x)) := cap_eq_bCompl_imp_imp (bCompl y) x
    _ = bCompl (imp (bCompl (cap y x)) (bCompl x)) := by rw [himp]
    _ = bCompl (imp x (cap y x)) := by rw [bCompl_imp_bCompl]
    _ = bCompl (imp x y) := by rw [ioml_imp_cap_right]
    _ = bCompl (imp x (bCompl (bCompl y))) := by rw [bCompl_bCompl]

/-- Closure of commutativity under complementation in an implicative orthomodular lattice:
$x \mathrel{\mathcal{C}} y$ implies $x \mathrel{\mathcal{C}} y^*$,
$x^* \mathrel{\mathcal{C}} y$, and $x^* \mathrel{\mathcal{C}} y^*$. -/
theorem iolComm_bCompl {x y : X} (h : iolComm x y) :
    iolComm x (bCompl y) ∧ iolComm (bCompl x) y ∧ iolComm (bCompl x) (bCompl y) := by
  have h1 : iolComm x (bCompl y) := iolComm_bCompl_right_of_iolComm h
  have h2 : iolComm (bCompl x) y :=
    iolComm_symm (iolComm_bCompl_right_of_iolComm (iolComm_symm h))
  have h3 : iolComm (bCompl x) (bCompl y) :=
    iolComm_symm (iolComm_bCompl_right_of_iolComm (iolComm_symm h1))
  exact ⟨h1, h2, h3⟩

/-- Implicational characterization of commutativity in an implicative orthomodular lattice:
$x \mathrel{\mathcal{C}} y \iff (x \to y^*) \to (x \to y)^* = x$. -/
theorem iolComm_iff_imp_imp_bCompl {x y : X} :
    iolComm x y ↔ imp (imp x (bCompl y)) (bCompl (imp x y)) = x := by
  constructor
  · intro h
    have himp : imp x (bCompl y) = bCompl (cap y x) := by
      have h' := congrArg bCompl (iolComm_iff.mp h)
      simpa only [sasakiProj_apply, bCompl_bCompl] using h'.symm
    calc imp (imp x (bCompl y)) (bCompl (imp x y))
        = imp (bCompl (cap y x)) (bCompl (imp x y)) := by rw [himp]
      _ = imp (imp x y) (cap y x) := bCompl_imp_bCompl _ _
      _ = x := ioml_imp_imp_cap x y
  · intro heq
    apply iolComm_symm
    rw [iolComm_iff]
    calc sasakiProj y x
        = bCompl (imp (imp y x) (bCompl y)) := cap_eq_bCompl_imp_imp x y
      _ = bCompl (imp (imp y (imp (imp x (bCompl y)) (bCompl (imp x y)))) (bCompl y)) := by
          conv_lhs => arg 1; arg 1; arg 2; rw [← heq]
      _ = bCompl (imp (imp (imp x (bCompl y)) (imp y (bCompl (imp x y)))) (bCompl y)) := by
          rw [imp_left_comm]
      _ = bCompl (imp (imp (imp x (bCompl y)) (imp (imp x y) (bCompl y))) (bCompl y)) := by
          rw [imp_bCompl_comm y (imp x y)]
      _ = bCompl (imp (imp (imp x (bCompl y))
            (imp (imp (bCompl y) (bCompl x)) (bCompl y))) (bCompl y)) := by
          rw [← bCompl_imp_bCompl y x]
      _ = bCompl (imp (imp (imp x (bCompl y)) (bCompl y)) (bCompl y)) := by
          rw [ImplicativeBEAlgebra.imp_imp_self_left]
      _ = bCompl (imp (cup x (bCompl y)) (bCompl y)) := by rw [← cup_def x (bCompl y)]
      _ = bCompl (imp y (bCompl (cup x (bCompl y)))) := by rw [imp_bCompl_comm]
      _ = bCompl (imp y (cap (bCompl x) y)) := by rw [bCompl_cup, bCompl_bCompl]
      _ = bCompl (imp y (bCompl x)) := by rw [ioml_imp_cap_right]

/-- Orthogonal elements commute in an implicative orthomodular lattice. -/
theorem iolComm_of_iolOrtho {x y : X} (h : iolOrtho x y) : iolComm x y :=
  iolComm_of_leL_bCompl (iolOrtho_iff_leL_bCompl.mp h)

/-- Symmetric meet characterization of commutativity in an implicative orthomodular lattice:
$x \mathrel{\mathcal{C}} y \iff x \Cap y = (x \to y^*)^*$. -/
theorem iolComm_iff_cap_eq_bCompl_imp {x y : X} :
    iolComm x y ↔ cap x y = bCompl (imp x (bCompl y)) := by
  rw [iolComm_comm, iolComm_iff, sasakiProj_apply, imp_bCompl_comm]

/-- Four-way equivalence for commutativity in an implicative orthomodular lattice. -/
theorem iolComm_tfae (x y : X) :
    [ iolComm x y,
      cap x y = cap y x,
      cup x y = cup y x,
      sasakiProj x y = sasakiProj y x ].TFAE := by
  tfae_have 1 → 2 :=
    (ioml_iff_iolComm_imp_cap_comm.mp ImplicativeOrthomodularLattice.cap_imp_self) x y
  tfae_have 2 → 1 := by
    intro hcap
    have hle1 : leL (cap x y) x := by
      rw [hcap]
      exact (ioml_cap_leL_and_leL_cup y x).1
    have hle2 : leL (cap x y) y := (ioml_cap_leL_and_leL_cup x y).1
    have h1 : leL (cap x y) (bCompl (imp x (bCompl y))) := invBE_leL_odot_of_leL hle1 hle2
    have h2 : leL (bCompl (imp x (bCompl y))) (cap x y) :=
      ioml_leL_cap (iol_odot_leL x y).1 (iol_odot_leL x y).2
    exact iolComm_iff_cap_eq_bCompl_imp.mpr (leL_antisymm h1 h2)
  tfae_have 1 → 3 := by
    intro h
    have hbc : iolComm (bCompl x) (bCompl y) := (iolComm_bCompl h).2.2
    have hcap : cap (bCompl x) (bCompl y) = cap (bCompl y) (bCompl x) :=
      (ioml_iff_iolComm_imp_cap_comm.mp ImplicativeOrthomodularLattice.cap_imp_self)
        (bCompl x) (bCompl y) hbc
    rw [← bCompl_inj, bCompl_cup, bCompl_cup]
    exact hcap
  tfae_have 3 → 1 := by
    intro hcup
    have hcap : cap (bCompl x) (bCompl y) = cap (bCompl y) (bCompl x) := by
      rw [← bCompl_cup, ← bCompl_cup, hcup]
    have hle1 : leL (cap (bCompl x) (bCompl y)) (bCompl x) := by
      rw [hcap]
      exact (ioml_cap_leL_and_leL_cup (bCompl y) (bCompl x)).1
    have hle2 : leL (cap (bCompl x) (bCompl y)) (bCompl y) :=
      (ioml_cap_leL_and_leL_cup (bCompl x) (bCompl y)).1
    have h1 : leL (cap (bCompl x) (bCompl y))
        (bCompl (imp (bCompl x) (bCompl (bCompl y)))) :=
      invBE_leL_odot_of_leL hle1 hle2
    have h2 : leL (bCompl (imp (bCompl x) (bCompl (bCompl y))))
        (cap (bCompl x) (bCompl y)) :=
      ioml_leL_cap (iol_odot_leL (bCompl x) (bCompl y)).1
        (iol_odot_leL (bCompl x) (bCompl y)).2
    have hbc : iolComm (bCompl x) (bCompl y) :=
      iolComm_iff_cap_eq_bCompl_imp.mpr (leL_antisymm h1 h2)
    simpa only [bCompl_bCompl] using (iolComm_bCompl hbc).2.2
  tfae_have 2 ↔ 4 := by
    rw [sasakiProj_apply, sasakiProj_apply, eq_comm]
  tfae_finish

/-- Characterization of commutativity in an implicative orthomodular lattice via Sasaki
projections and invariance of principal order ideals. -/
theorem iolComm_sasakiProj_tfae (a b : X) :
    [ iolComm a b,
      ∀ x : X, sasakiProj a (sasakiProj b x) = sasakiProj (cap a b) x ∧
        sasakiProj b (sasakiProj a x) = sasakiProj (cap a b) x,
      (∀ x : X, leL x a → leL (sasakiProj b x) a) ∧
        (∀ x : X, leL x b → leL (sasakiProj a x) b) ].TFAE := by
  tfae_have 1 → 2 := by
    intro hab x
    have hcap : cap a b = cap b a := ((iolComm_tfae a b).out 1 2).mp hab
    have h1 : sasakiProj a (sasakiProj b x) = sasakiProj (cap a b) x := by
      calc sasakiProj a (sasakiProj b x)
          = cap (cap x b) a := rfl
        _ = cap (cap x b) (cap b a) := (ioml_cap_cap_right x b a).symm
        _ = cap (cap x b) (cap a b) := by rw [← hcap]
        _ = sasakiProj (cap a b) (sasakiProj b x) := rfl
        _ = sasakiProj (cap a b) x :=
          sasakiProj_comp_of_leL (ioml_cap_leL_and_leL_cup a b).1 x
    have h2 : sasakiProj b (sasakiProj a x) = sasakiProj (cap a b) x := by
      calc sasakiProj b (sasakiProj a x)
          = cap (cap x a) b := rfl
        _ = cap (cap x a) (cap a b) := (ioml_cap_cap_right x a b).symm
        _ = cap (cap x a) (cap b a) := by rw [hcap]
        _ = sasakiProj (cap b a) (sasakiProj a x) := rfl
        _ = sasakiProj (cap b a) x :=
          sasakiProj_comp_of_leL (ioml_cap_leL_and_leL_cup b a).1 x
        _ = sasakiProj (cap a b) x := by rw [← hcap]
    exact ⟨h1, h2⟩
  tfae_have 2 → 3 := by
    intro h
    have hcap : cap b a = cap a b := by
      simpa only [sasakiProj_apply, one_cap] using (h 1).1
    refine ⟨fun x hxa ↦ ?_, fun x hxb ↦ ?_⟩
    · have hfx : sasakiProj a x = x := sasakiProj_eq_self_iff.mpr hxa
      rw [← hfx, (h x).2, ← hcap]
      exact leL_trans (sasakiProj_leL (cap b a) x) (ioml_cap_leL_and_leL_cup b a).1
    · have hfx : sasakiProj b x = x := sasakiProj_eq_self_iff.mpr hxb
      rw [← hfx, (h x).1]
      exact leL_trans (sasakiProj_leL (cap a b) x) (ioml_cap_leL_and_leL_cup a b).1
  tfae_have 3 → 1 := by
    rintro ⟨ha, hb⟩
    have hab_a : leL (cap a b) a := ha a (ImplicativeOrtholattice.leL_refl a)
    have hab_b : leL (cap a b) b := (ioml_cap_leL_and_leL_cup a b).1
    have h1 : leL (cap a b) (cap b a) := ioml_leL_cap hab_b hab_a
    have hba_b : leL (cap b a) b := hb b (ImplicativeOrtholattice.leL_refl b)
    have hba_a : leL (cap b a) a := (ioml_cap_leL_and_leL_cup b a).1
    have h2 : leL (cap b a) (cap a b) := ioml_leL_cap hba_a hba_b
    exact ((iolComm_tfae a b).out 2 1).mp (leL_antisymm h1 h2)
  tfae_finish

/-- Two Sasaki projections on an implicative orthomodular lattice commute under composition if
and only if their parameters commute:
$\varphi_a \circ \varphi_b = \varphi_b \circ \varphi_a \iff a \mathrel{\mathcal{C}} b$. -/
theorem sasakiProj_comp_comm_iff {a b : X} :
    sasakiProj a ∘ sasakiProj b = sasakiProj b ∘ sasakiProj a ↔ iolComm a b := by
  constructor
  · intro h
    have h1 : cap b a = cap a b := by
      have h' := congrFun h 1
      simpa only [Function.comp_apply, sasakiProj_apply, one_cap] using h'
    exact ((iolComm_tfae a b).out 2 1).mp h1.symm
  · intro hab
    funext x
    have h12 : iolComm a b ↔
        (∀ y : X, sasakiProj a (sasakiProj b y) = sasakiProj (cap a b) y ∧
          sasakiProj b (sasakiProj a y) = sasakiProj (cap a b) y) :=
      (iolComm_sasakiProj_tfae a b).out 1 2
    have hx := h12.mp hab x
    exact hx.1.trans hx.2.symm

end CommutativityIOML

attribute [nolint defsWithUnderscore]
  sasakiProj sasakiProjSet dualSasakiProj iolComm instDecidableIolComm

end Papers.arxiv_2503_01848

end
