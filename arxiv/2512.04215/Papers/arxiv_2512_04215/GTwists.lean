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

public import Papers.arxiv_2512_04215.DerivedShelves

/-!
# Generalized Twists and Quasi Left Non-Degenerate Solutions

This module formalizes Section 4 (lines 2055–2305) of Mazzotta, Stefanelli,
and Wiertel, *Quasi racks, quasi bijective and quasi non-degenerate set-theoretic solutions of the
Yang--Baxter equation* (`arXiv:2512.04215v2`), characterizing quasi left non-degenerate
set-theoretic solutions satisfying conditions (A), (B), and (C) via generalized twists (`g`-twists)
on shelves.

## Main declarations

- `Papers.arxiv_2512_04215.relIdem_map_act`, `Papers.arxiv_2512_04215.relInv_map_act`,
  `Papers.arxiv_2512_04215.relIdemHom`, `Papers.arxiv_2512_04215.relInvHom`: preservation of
  $\triangleright$ by $\varphi_a^0$ and $\varphi_a^-$ when idempotents commute with $L_b$.
- `Papers.arxiv_2512_04215.IsGTwistPrecond`, `Papers.arxiv_2512_04215.IsGTwist`,
  `Papers.arxiv_2512_04215.gTwistMap`, `Papers.arxiv_2512_04215.ybeLeft_gTwistMap`,
  `Papers.arxiv_2512_04215.ybeRight_gTwistMap`: precondition equations, `g`-twists on a shelf,
  and the induced map $r_\varphi$.
- `Papers.arxiv_2512_04215.exists_unamended_gtwist_not_isQuasiLeftNondegenerate`: 2-element
  trivial-shelf witness showing that omitting $\varphi_a^0 \circ \varphi_b =
  \varphi_b \circ \varphi_a^0$ allows $r_\varphi$ to fail quasi left non-degeneracy.
- `Papers.arxiv_2512_04215.isQuasiLeftNondegenerate_condABC_gTwistMap_iff`,
  `Papers.arxiv_2512_04215.derivedShelfOp_gTwistMap`,
  `Papers.arxiv_2512_04215.DerivedShelf.leftTwist`,
  `Papers.arxiv_2512_04215.DerivedShelf.isGTwist_leftTwist`,
  `Papers.arxiv_2512_04215.DerivedShelf.gTwistMap_leftTwist`,
  `Papers.arxiv_2512_04215.exists_gTwist_of_condABC`,
  `Papers.arxiv_2512_04215.exists_nontrivial_non_rack_isGTwist`: equivalence between `IsGTwist`
  and quasi left non-degenerate solutions satisfying (A), (B), and (C), realization from the
  derived shelf, and a nontrivial non-rack `g`-twist witness.
- `Papers.arxiv_2512_04215.QuasiRack.isGTwist_leftMul`,
  `Papers.arxiv_2512_04215.QuasiRack.gTwistMap_leftMul_apply`,
  `Papers.arxiv_2512_04215.QuasiRack.gTwistMap_leftMul_ne_derivedMap_dihedral3`,
  `Papers.arxiv_2512_04215.QuasiRack.isGTwist_leftMulIdem`,
  `Papers.arxiv_2512_04215.QuasiRack.gTwistMap_leftMulIdem_eq_derivedMap`: `g`-twist properties
  of $L_x$ and $L_x^0$ on quasi racks satisfying ($\ast$) and ($\ast\ast$).

## Source correspondence

- `arXiv:2512.04215v2`, Section 4 (lines 2055–2305):
  - Lemma 4.1 (lines 2066–2086): `relIdem_map_act`, `relInv_map_act`,
    `relIdemHom`, `relInvHom`.
  - Definition 4.2 (lines 2092–2103): `IsGTwistPrecond`, `IsGTwist`, `gTwistMap`,
    `exists_unamended_gtwist_not_isQuasiLeftNondegenerate`.
  - Theorem 4.3 (lines 2119–2276):
    `isQuasiLeftNondegenerate_condABC_gTwistMap_iff`, `derivedShelfOp_gTwistMap`,
    `DerivedShelf.leftTwist`, `DerivedShelf.isGTwist_leftTwist`,
    `DerivedShelf.gTwistMap_leftTwist`, `exists_gTwist_of_condABC`,
    `exists_nontrivial_non_rack_isGTwist`.
  - Remark 4.4 (lines 2282–2300): `QuasiRack.isGTwist_leftMul`, `QuasiRack.gTwistMap_leftMul_apply`,
    `QuasiRack.gTwistMap_leftMul_ne_derivedMap_dihedral3`, `QuasiRack.isGTwist_leftMulIdem`,
    `QuasiRack.gTwistMap_leftMulIdem_eq_derivedMap`.

## Formalization Notes

1. In Definition 4.2 (lines 2092–2103) and Theorem 4.3
   (lines 2119–2129), the printed hypotheses omit
   $\varphi_a^0 \circ \varphi_b = \varphi_b \circ \varphi_a^0$ for all $a, b \in X$, which is part
   of `IsQuasiLeftNondegenerate` for $r_\varphi$ and is used implicitly on line 2131;
   `exists_unamended_gtwist_not_isQuasiLeftNondegenerate` refutes the unamended converse on
   `Shelf.Trivial Bool`, and `IsGTwist` includes pairwise idempotent commutativity.
2. In Remark 4.4 (lines 2282–2300), $\varphi_x = L_x$ gives a `g`-twist with
   $r_L(x, y) = (x \triangleright y, L_{x \triangleright y}^0(x))$, which differs from
   `QuasiRack.derivedMap` on `Quandle.Dihedral 3`
   (`QuasiRack.gTwistMap_leftMul_ne_derivedMap_dihedral3`), whereas $\varphi_x = L_x^0$ recovers
   `QuasiRack.derivedMap` (`QuasiRack.gTwistMap_leftMulIdem_eq_derivedMap`).
See `README.md#formalization-notes`.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2512_04215

open YangBaxter

/-! ### 1. Shelf Endomorphisms and Relative Inverses -/

section RelInvHom
variable {X : Type*} [Shelf X] {φ : X → X → X}

/-- Helper identity $\varphi_a^-(b) \triangleright \varphi_a^-(z) =
\varphi_a^-(\varphi_a^0(b) \triangleright z)$ for shelf endomorphisms with central idempotents. -/
private lemma relInv_act_relInv_eq
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a b z : X) :
    Function.relInv (φ a) b ◃ Function.relInv (φ a) z =
      Function.relInv (φ a) (Function.relIdem (φ a) b ◃ z) := by
  have hz : Function.relIdem (φ a) (Function.relInv (φ a) z) = Function.relInv (φ a) z :=
    congr_fun (hrel a).relIdem_comp_relInv z
  have hc1 := (congr_fun (hcomm a (Function.relInv (φ a) b)) (Function.relInv (φ a) z)).symm
  have hc2 := (congr_fun (hcomm a (Function.relIdem (φ a) b)) z).symm
  simp only [Function.comp_apply, Shelf.leftMul_apply] at hc1 hc2
  calc Function.relInv (φ a) b ◃ Function.relInv (φ a) z
      = Function.relIdem (φ a) (Function.relInv (φ a) b ◃ Function.relInv (φ a) z) := by
        rw [← hc1, hz]
    _ = Function.relInv (φ a) (Function.relIdem (φ a) b ◃ Function.relIdem (φ a) z) := by
        rw [Function.relIdem_apply (φ a) b, Function.relIdem_apply (φ a) z, ← hhom a,
          ← Function.comp_apply (f := Function.relInv (φ a)), ← (hrel a).relIdem_eq_relInv_comp]
    _ = Function.relInv (φ a) (Function.relIdem (φ a) b ◃ z) := by
        rw [hc2, ← Function.comp_apply (f := Function.relInv (φ a)),
          (hrel a).relInv_comp_relIdem]

/-- If each $\varphi_a : X \to X$ is a shelf endomorphism admitting a commuting relative inverse
whose idempotent commutes with every $L_b$, then $\varphi_a^0$ preserves $\triangleright$. -/
theorem relIdem_map_act
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a x y : X) :
    Function.relIdem (φ a) (x ◃ y) = Function.relIdem (φ a) x ◃ Function.relIdem (φ a) y := by
  have hx : Function.relIdem (φ a) (φ a x) = φ a x := congr_fun (hrel a).relIdem_comp x
  calc Function.relIdem (φ a) (x ◃ y)
      = Function.relInv (φ a) (Function.relIdem (φ a) (φ a x) ◃ φ a y) := by
        nth_rw 1 [(hrel a).relIdem_eq_relInv_comp]
        rw [Function.comp_apply, hhom a x y, hx]
    _ = Function.relInv (φ a) (φ a x) ◃ Function.relInv (φ a) (φ a y) :=
        (relInv_act_relInv_eq hhom hrel hcomm a (φ a x) (φ a y)).symm
    _ = Function.relIdem (φ a) x ◃ Function.relIdem (φ a) y := by
        rw [(hrel a).relIdem_eq_relInv_comp]; rfl

/-- If each $\varphi_a : X \to X$ is a shelf endomorphism admitting a commuting relative inverse
whose idempotent commutes with every $L_b$, then $\varphi_a^-$ preserves $\triangleright$. -/
theorem relInv_map_act
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a x y : X) :
    Function.relInv (φ a) (x ◃ y) = Function.relInv (φ a) x ◃ Function.relInv (φ a) y := by
  have hy : Function.relIdem (φ a) (Function.relInv (φ a) y) = Function.relInv (φ a) y :=
    congr_fun (hrel a).relIdem_comp_relInv y
  have hc := congr_fun (hcomm a (Function.relInv (φ a) x)) (Function.relInv (φ a) y)
  simp only [Function.comp_apply, Shelf.leftMul_apply] at hc
  calc Function.relInv (φ a) (x ◃ y)
      = Function.relInv (φ a) (φ a (Function.relInv (φ a) x) ◃ φ a (Function.relInv (φ a) y)) := by
        rw [← congr_fun (hrel a).relInv_comp_relIdem (x ◃ y), Function.comp_apply,
          relIdem_map_act hhom hrel hcomm a x y, Function.relIdem_apply, Function.relIdem_apply]
    _ = Function.relIdem (φ a) (Function.relInv (φ a) x ◃ Function.relInv (φ a) y) := by
        rw [← hhom a, ← Function.comp_apply (f := Function.relInv (φ a)),
          ← (hrel a).relIdem_eq_relInv_comp]
    _ = Function.relInv (φ a) x ◃ Function.relInv (φ a) y := by rw [hc, hy]

/-- Bundled shelf endomorphism `X →◃ X` given by $\varphi_a^0 = \mathrm{relIdem}(\varphi_a)$. -/
noncomputable def relIdemHom
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a : X) : X →◃ X :=
  ⟨Function.relIdem (φ a), fun {x y} ↦ relIdem_map_act hhom hrel hcomm a x y⟩

lemma relIdemHom_def
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a : X) : relIdemHom hhom hrel hcomm a =
      ⟨Function.relIdem (φ a), fun {x y} ↦ relIdem_map_act hhom hrel hcomm a x y⟩ := by rfl

@[simp, grind =] lemma relIdemHom_apply
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a x : X) : relIdemHom hhom hrel hcomm a x = Function.relIdem (φ a) x := by rfl

/-- Bundled shelf endomorphism `X →◃ X` given by $\varphi_a^- = \mathrm{relInv}(\varphi_a)$. -/
noncomputable def relInvHom
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a : X) : X →◃ X :=
  ⟨Function.relInv (φ a), fun {x y} ↦ relInv_map_act hhom hrel hcomm a x y⟩

lemma relInvHom_def
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a : X) : relInvHom hhom hrel hcomm a =
      ⟨Function.relInv (φ a), fun {x y} ↦ relInv_map_act hhom hrel hcomm a x y⟩ := by rfl

@[simp, grind =] lemma relInvHom_apply
    (hhom : ∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) (hrel : ∀ a : X, Function.HasRelInv (φ a))
    (hcomm : ∀ a b : X,
      Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a))
    (a x : X) : relInvHom hhom hrel hcomm a x = Function.relInv (φ a) x := by rfl

end RelInvHom

/-! ### 2. Generalized Twists (`g`-Twists) and Induced Maps -/

section GTwistDefs
variable {X : Type*} [Shelf X]

/-- Precondition (4) (Definition 4.2, lines 2092–2097) on $\varphi : X \to X \to X$ over a shelf
$(X, \triangleright)$: each $\varphi_a$ admits a commuting relative inverse,
$\varphi_a^0 \circ L_b = L_b \circ \varphi_a^0$,
$\varphi_{\varphi_a(b)}^0 = \varphi_a^0 \circ \varphi_b^0$, and
$\varphi_{\varphi_a^0(b)}^0(\varphi_a^0(b) \triangleright a) = b \triangleright a$. -/
def IsGTwistPrecond (φ : X → X → X) : Prop :=
  (∀ a : X, Function.HasRelInv (φ a)) ∧
  (∀ a b : X,
    Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a)) ∧
  (∀ a b : X,
    Function.relIdem (φ (φ a b)) = Function.relIdem (φ a) ∘ Function.relIdem (φ b)) ∧
  (∀ a b : X,
    Function.relIdem (φ (Function.relIdem (φ a) b)) (Function.relIdem (φ a) b ◃ a) = b ◃ a)

lemma isGTwistPrecond_def (φ : X → X → X) :
    IsGTwistPrecond φ =
      ((∀ a : X, Function.HasRelInv (φ a)) ∧
        (∀ a b : X,
          Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a)) ∧
        (∀ a b : X,
          Function.relIdem (φ (φ a b)) = Function.relIdem (φ a) ∘ Function.relIdem (φ b)) ∧
        (∀ a b : X,
          Function.relIdem (φ (Function.relIdem (φ a) b)) (Function.relIdem (φ a) b ◃ a) =
            b ◃ a)) := by rfl

@[simp, grind =] lemma isGTwistPrecond_iff (φ : X → X → X) :
    IsGTwistPrecond φ ↔
      (∀ a : X, Function.HasRelInv (φ a)) ∧
      (∀ a b : X,
        Function.relIdem (φ a) ∘ Shelf.leftMul b = Shelf.leftMul b ∘ Function.relIdem (φ a)) ∧
      (∀ a b : X,
        Function.relIdem (φ (φ a b)) = Function.relIdem (φ a) ∘ Function.relIdem (φ b)) ∧
      (∀ a b : X,
        Function.relIdem (φ (Function.relIdem (φ a) b)) (Function.relIdem (φ a) b ◃ a) =
          b ◃ a) := by rfl

/-- A family $\varphi : X \to X \to X$ on a shelf $(X, \triangleright)$ is a *generalized twist*
(*`g`-twist*) if `IsGTwistPrecond φ` holds, every $\varphi_a^0$
commutes with every $\varphi_b$, each $\varphi_a$ is a shelf endomorphism, and
$\varphi_a \circ \varphi_b = \varphi_{\varphi_a(b)} \circ
\varphi_{\varphi_{\varphi_a(b)}^-(\varphi_a(b) \triangleright a)}$ for all $a, b \in X$. -/
def IsGTwist (φ : X → X → X) : Prop :=
  IsGTwistPrecond φ ∧
  (∀ a b : X, Function.relIdem (φ a) ∘ φ b = φ b ∘ Function.relIdem (φ a)) ∧
  (∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) ∧
  (∀ a b : X, φ a ∘ φ b = φ (φ a b) ∘ φ (Function.relInv (φ (φ a b)) (φ a b ◃ a)))

lemma isGTwist_def (φ : X → X → X) :
    IsGTwist φ =
      (IsGTwistPrecond φ ∧
        (∀ a b : X, Function.relIdem (φ a) ∘ φ b = φ b ∘ Function.relIdem (φ a)) ∧
        (∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) ∧
        (∀ a b : X, φ a ∘ φ b = φ (φ a b) ∘ φ (Function.relInv (φ (φ a b)) (φ a b ◃ a)))) := by
  rfl

@[simp, grind =] lemma isGTwist_iff (φ : X → X → X) :
    IsGTwist φ ↔
      IsGTwistPrecond φ ∧
      (∀ a b : X, Function.relIdem (φ a) ∘ φ b = φ b ∘ Function.relIdem (φ a)) ∧
      (∀ a x y : X, φ a (x ◃ y) = φ a x ◃ φ a y) ∧
      (∀ a b : X, φ a ∘ φ b = φ (φ a b) ∘ φ (Function.relInv (φ (φ a b)) (φ a b ◃ a))) := by rfl

/-- The map $r_\varphi(a, b) = (\varphi_a(b), \varphi_{\varphi_a(b)}^-(\varphi_a(b) \triangleright
a))$ associated with a family $\varphi : X \to X \to X$ on a shelf. -/
noncomputable def gTwistMap (φ : X → X → X) (p : X × X) : X × X :=
  (φ p.1 p.2, Function.relInv (φ (φ p.1 p.2)) (φ p.1 p.2 ◃ p.1))

lemma gTwistMap_def (φ : X → X → X) :
    gTwistMap φ = fun p ↦ (φ p.1 p.2, Function.relInv (φ (φ p.1 p.2)) (φ p.1 p.2 ◃ p.1)) := by rfl

@[simp, grind =] lemma gTwistMap_apply (φ : X → X → X) (a b : X) :
    gTwistMap φ (a, b) = (φ a b, Function.relInv (φ (φ a b)) (φ a b ◃ a)) := by rfl

/-- Left component maps of `gTwistMap φ` are the maps $\varphi_a$. -/
@[simp, grind =] theorem ybeLeft_gTwistMap (φ : X → X → X) (a : X) :
    ybeLeft (gTwistMap φ) a = φ a := by rfl

/-- Right component maps of `gTwistMap φ` send $a \mapsto
\varphi_{\varphi_a(b)}^-(\varphi_a(b) \triangleright a)$. -/
@[simp, grind =] theorem ybeRight_gTwistMap (φ : X → X → X) (b : X) :
    ybeRight (gTwistMap φ) b = fun a ↦ Function.relInv (φ (φ a b)) (φ a b ◃ a) := by rfl

private lemma ybeRight_gTwistMap_apply (φ : X → X → X) (b a : X) :
    ybeRight (gTwistMap φ) b a = Function.relInv (φ (φ a b)) (φ a b ◃ a) := by rfl

end GTwistDefs

/-- Counterexample on the 2-element trivial shelf `Shelf.Trivial Bool`: the constant-left family
$\varphi_a(b) = a$ satisfies `IsGTwistPrecond φ`, preserves $\triangleright$, and satisfies
equation (5) (line 2098), yet $r_\varphi(a, b) = (a, a)$ is not `IsQuasiLeftNondegenerate` because
$\varphi_a^0 \circ \varphi_b \neq \varphi_b \circ \varphi_a^0$. -/
theorem exists_unamended_gtwist_not_isQuasiLeftNondegenerate :
    ∃ φ : Shelf.Trivial Bool → Shelf.Trivial Bool → Shelf.Trivial Bool,
      IsGTwistPrecond φ ∧ (∀ a x y : Shelf.Trivial Bool, φ a (x ◃ y) = φ a x ◃ φ a y) ∧
      (∀ a b : Shelf.Trivial Bool,
        φ a ∘ φ b = φ (φ a b) ∘ φ (Function.relInv (φ (φ a b)) (φ a b ◃ a))) ∧
      (∀ a b : Shelf.Trivial Bool, gTwistMap φ (a, b) = (a, a)) ∧
      ¬ IsQuasiLeftNondegenerate (gTwistMap φ) := by
  let φ : Shelf.Trivial Bool → Shelf.Trivial Bool → Shelf.Trivial Bool := fun a _ ↦ a
  have hidem_raw : ∀ a : Shelf.Trivial Bool, φ a ∘ φ a = φ a := fun _ ↦ rfl
  have hinv : ∀ a : Shelf.Trivial Bool, Function.relInv (φ a) = φ a :=
    fun a ↦ (Function.IsRelInv.of_idem (hidem_raw a)).eq_relInv.symm
  have hidem : ∀ a : Shelf.Trivial Bool, Function.relIdem (φ a) = φ a := fun a ↦ by
    rw [Function.relIdem_def, hinv a]; rfl
  refine ⟨φ, (isGTwistPrecond_iff φ).mpr ⟨fun a ↦ ⟨φ a, Function.IsRelInv.of_idem (hidem_raw a)⟩,
    fun a _ ↦ ?_, fun a b ↦ ?_, fun a _ ↦ ?_⟩,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun a b ↦ ?_, fun hq ↦ ?_⟩
  · rw [hidem a]; rfl
  · change Function.relIdem (φ a) = Function.relIdem (φ a) ∘ Function.relIdem (φ b)
    rw [hidem a, hidem b]; rfl
  · rw [hidem a, hidem a]; rfl
  · rw [gTwistMap_apply]; change (a, Function.relInv (φ a) a) = (a, a); rw [hinv a]
  · have hcomm := congr_fun (hq.comm_ybeLeft (.ofVal true) (.ofVal false)) (.ofVal false)
    rw [ybeLeft_gTwistMap, ybeLeft_gTwistMap, hidem (.ofVal true)] at hcomm
    change (Shelf.Trivial.ofVal true : Shelf.Trivial Bool) = .ofVal false at hcomm
    exact Bool.noConfusion (congrArg Shelf.Trivial.val hcomm)

/-! ### 3. Characterization of Quasi Left Non-Degenerate Solutions via `g`-Twists -/

section GTwistCharacterization
variable {X : Type*} [Shelf X] {φ : X → X → X}

/-- Under `IsGTwistPrecond φ`, `gTwistMap φ` satisfies `CondA` and `CondB`. -/
private lemma condAB_gTwistMap_of_precond (hpre : IsGTwistPrecond φ) :
    CondA (gTwistMap φ) ∧ CondB (gTwistMap φ) := by
  have hpre' := (isGTwistPrecond_iff φ).mp hpre
  refine ⟨(condA_iff _).mpr hpre'.2.2.1, (condB_iff _).mpr fun a b ↦ ?_⟩
  have hx : φ a (Function.relIdem (φ a) b) = φ a b := congr_fun (hpre'.1 a).comp_relIdem b
  simp only [ybeLeft_gTwistMap, ybeRight_gTwistMap_apply, hx]
  exact (congr_fun (hpre'.1 (φ a b)).relIdem_comp_relInv (φ a b ◃ a)).symm

/-- Whenever `IsGTwistPrecond φ` and `IsQuasiLeftRegularY1 (gTwistMap φ)` hold,
`derivedShelfOp (gTwistMap φ)` coincides with $\triangleright$. -/
private lemma derivedShelfOp_gTwistMap_of_y1
    (hpre : IsGTwistPrecond φ) (hy1 : IsQuasiLeftRegularY1 (gTwistMap φ)) (a b : X) :
    derivedShelfOp (gTwistMap φ) a b = a ◃ b := by
  obtain ⟨hA, hB⟩ := condAB_gTwistMap_of_precond hpre
  have hinv := relInv_relIdem_apply_of_y1 hy1 hA hB b a
  have hidem := relIdem_relIdem_apply_of_y1 hy1 hA hB b a
  simp only [ybeLeft_gTwistMap] at hinv hidem
  calc derivedShelfOp (gTwistMap φ) a b
      = φ a (Function.relInv (φ (Function.relIdem (φ b) a)) (Function.relIdem (φ b) a ◃ b)) := by
        rw [derivedShelfOp_def, ybeLeft_gTwistMap, ybeLeft_gTwistMap, ybeRight_gTwistMap_apply,
          Function.relIdem_apply]
    _ = (Function.relIdem (φ a) ∘ Function.relIdem (φ b)) (Function.relIdem (φ b) a ◃ b) := by
        rw [hinv, Function.relIdem_def]; rfl
    _ = (Function.relIdem (φ b) ∘ Function.relIdem (φ a)) (Function.relIdem (φ b) a ◃ b) := by
        have hc := hy1.comm_relIdem a b; simp only [ybeLeft_gTwistMap] at hc; rw [hc]
    _ = Function.relIdem (φ (Function.relIdem (φ b) a)) (Function.relIdem (φ b) a ◃ b) := by
        rw [← hidem]
    _ = a ◃ b := ((isGTwistPrecond_iff φ).mp hpre).2.2.2 b a

/-- Under `IsGTwistPrecond φ`, the map `gTwistMap φ` is a quasi left non-degenerate set-theoretic
YBE solution satisfying conditions (A), (B), and (C) if and only if $\varphi$ is a generalized
twist (`IsGTwist φ`). -/
theorem isQuasiLeftNondegenerate_condABC_gTwistMap_iff (hpre : IsGTwistPrecond φ) :
    (IsQuasiLeftNondegenerate (gTwistMap φ) ∧
      CondA (gTwistMap φ) ∧ CondB (gTwistMap φ) ∧ CondC (gTwistMap φ)) ↔ IsGTwist φ := by
  rw [isGTwist_iff]
  refine ⟨fun ⟨hr, hA, hB, _⟩ ↦ ?_, fun ⟨_, hcomm_φ, hhom, heq⟩ ↦ ?_⟩
  · have hop := derivedShelfOp_gTwistMap_of_y1 hpre hr.isQuasiLeftRegularY1
    refine ⟨hpre, fun a b ↦ hr.comm_ybeLeft a b, fun a x y ↦ ?_, fun a b ↦ ?_⟩
    · simpa only [ybeLeft_gTwistMap, hop] using ybeLeft_derivedShelfOp_of_condAB hr hA hB a x y
    · simpa only [ybeLeft_gTwistMap, ybeRight_gTwistMap_apply] using
        hr.isQuasiLeftRegularY1.y1_comp a b
  · obtain ⟨hA, hB⟩ := condAB_gTwistMap_of_precond hpre
    obtain ⟨hrel, hcommL, _, _⟩ := (isGTwistPrecond_iff φ).mp hpre
    have hy1 : IsQuasiLeftRegularY1 (gTwistMap φ) :=
      (isQuasiLeftRegularY1_iff _).mpr ⟨fun a b c ↦ congr_fun (heq a b) c, hrel, hcomm_φ⟩
    have hy1_phi : ∀ a b c : X, φ a (φ b c) = φ (φ a b) (φ (ybeRight (gTwistMap φ) b a) c) :=
      fun a b c ↦ congr_fun (heq a b) c
    have hy2_aux : ∀ a b c : X,
        ybeRight (gTwistMap φ) (φ (ybeRight (gTwistMap φ) b a) c) (φ a b) =
          Function.relInv (φ (φ a (φ b c))) (φ a (φ b c ◃ b)) := fun a b c ↦ by
      rw [ybeRight_gTwistMap_apply, ← hy1_phi a b c, hhom a]
    have hy2 : ∀ a b c : X,
        ybeLeft (gTwistMap φ) (ybeRight (gTwistMap φ) (ybeLeft (gTwistMap φ) b c) a)
          (ybeRight (gTwistMap φ) c b) =
        ybeRight (gTwistMap φ) (ybeLeft (gTwistMap φ) (ybeRight (gTwistMap φ) b a) c)
          (ybeLeft (gTwistMap φ) a b) := fun a b c ↦ by
      simp only [ybeLeft_gTwistMap]; rw [hy2_aux a b c]
      have h8 := congr_fun (relInv_ybeLeft_comp_ybeLeft_of_y1 hy1 hA hB a (φ b c)) (φ b c ◃ b)
      simpa only [Function.comp_apply, ybeLeft_gTwistMap, ybeRight_gTwistMap_apply] using h8.symm
    have hy3 : ∀ a b c : X,
        ybeRight (gTwistMap φ) c (ybeRight (gTwistMap φ) b a) =
        ybeRight (gTwistMap φ) (ybeRight (gTwistMap φ) c b)
          (ybeRight (gTwistMap φ) (ybeLeft (gTwistMap φ) b c) a) := fun a b c ↦ by
      let u := ybeRight (gTwistMap φ) (φ b c) a
      let v := ybeRight (gTwistMap φ) c b
      let w := ybeRight (gTwistMap φ) (φ (ybeRight (gTwistMap φ) b a) c) (φ a b)
      have huv_w : φ u v = w := hy2 a b c
      have huv_eq : φ u v = Function.relInv (φ (φ a (φ b c))) (φ a (φ b c ◃ b)) :=
        huv_w.trans (hy2_aux a b c)
      have hu_eq : u = Function.relInv (φ (φ a (φ b c))) (φ a (φ b c) ◃ a) := rfl
      have heq22 : φ (φ a (φ b c)) ∘ φ w =
          φ (φ a b) ∘ φ (φ (ybeRight (gTwistMap φ) b a) c) := by
        have h := hy1.y1_comp (φ a b) (φ (ybeRight (gTwistMap φ) b a) c)
        simp only [ybeLeft_gTwistMap] at h; rw [← hy1_phi a b c] at h; exact h.symm
      have hinv22 : Function.relInv (φ w) ∘ Function.relInv (φ (φ a (φ b c))) =
          Function.relInv (φ (φ (ybeRight (gTwistMap φ) b a) c)) ∘ Function.relInv (φ (φ a b)) := by
        have hl := hy1.relInv_comp (φ a (φ b c)) w
        have hr := hy1.relInv_comp (φ a b) (φ (ybeRight (gTwistMap φ) b a) c)
        simp only [ybeLeft_gTwistMap] at hl hr; rw [← hl, heq22, hr]
      have hrho_fix : Function.relIdem (φ (φ a b)) (ybeRight (gTwistMap φ) b a) =
          ybeRight (gTwistMap φ) b a := by
        rw [ybeRight_gTwistMap_apply]
        exact congr_fun (hrel (φ a b)).relIdem_comp_relInv (φ a b ◃ a)
      have hidem_drop : Function.relIdem (φ (φ a b)) (φ (ybeRight (gTwistMap φ) b a) c) ◃
          ybeRight (gTwistMap φ) b a =
          φ (ybeRight (gTwistMap φ) b a) c ◃ ybeRight (gTwistMap φ) b a := by
        have hc := congr_fun (hcommL (φ a b) (φ (ybeRight (gTwistMap φ) b a) c))
          (ybeRight (gTwistMap φ) b a)
        simp only [Function.comp_apply, Shelf.leftMul_apply] at hc
        calc Function.relIdem (φ (φ a b)) (φ (ybeRight (gTwistMap φ) b a) c) ◃
              ybeRight (gTwistMap φ) b a
            = Function.relIdem (φ (φ a b)) (φ (ybeRight (gTwistMap φ) b a) c) ◃
                Function.relIdem (φ (φ a b)) (ybeRight (gTwistMap φ) b a) := by
              nth_rw 2 [← hrho_fix]
          _ = Function.relIdem (φ (φ a b))
                (φ (ybeRight (gTwistMap φ) b a) c ◃ ybeRight (gTwistMap φ) b a) :=
              (relIdem_map_act hhom hrel hcommL (φ a b) _ _).symm
          _ = φ (ybeRight (gTwistMap φ) b a) c ◃ ybeRight (gTwistMap φ) b a := by
              rw [hc, hrho_fix]
      symm
      calc ybeRight (gTwistMap φ) v u
          = Function.relInv (φ w)
              (Function.relInv (φ (φ a (φ b c))) (φ a (φ b c ◃ b)) ◃
                Function.relInv (φ (φ a (φ b c))) (φ a (φ b c) ◃ a)) := by
            rw [ybeRight_gTwistMap_apply]
            nth_rw 1 [huv_w]; rw [huv_eq, hu_eq]
        _ = (Function.relInv (φ w) ∘ Function.relInv (φ (φ a (φ b c))))
              ((φ a (φ b c) ◃ φ a b) ◃ (φ a (φ b c) ◃ a)) := by
            rw [← relInv_map_act hhom hrel hcommL (φ a (φ b c)), hhom a (φ b c) b]; rfl
        _ = Function.relInv (φ (φ (ybeRight (gTwistMap φ) b a) c))
              (Function.relInv (φ (φ a b)) (φ a (φ b c) ◃ (φ a b ◃ a))) := by
            rw [← Shelf.self_distrib, hinv22]; rfl
        _ = Function.relInv (φ (φ (ybeRight (gTwistMap φ) b a) c))
              (Function.relInv (φ (φ a b))
                (φ (φ a b) (φ (ybeRight (gTwistMap φ) b a) c)) ◃
                ybeRight (gTwistMap φ) b a) := by
            rw [relInv_map_act hhom hrel hcommL (φ a b), hy1_phi a b c, ybeRight_gTwistMap_apply]
        _ = Function.relInv (φ (φ (ybeRight (gTwistMap φ) b a) c))
              (Function.relIdem (φ (φ a b)) (φ (ybeRight (gTwistMap φ) b a) c) ◃
                ybeRight (gTwistMap φ) b a) := by
            rw [← Function.comp_apply (f := Function.relInv (φ (φ a b))),
              ← (hrel (φ a b)).relIdem_eq_relInv_comp]
        _ = ybeRight (gTwistMap φ) c (ybeRight (gTwistMap φ) b a) := by
            rw [hidem_drop, ← ybeRight_gTwistMap_apply]
    have hYBE : IsYBESolution (gTwistMap φ) :=
      (isYBESolution_iff_y1_y2_y3 (gTwistMap φ)).mpr ⟨hy1_phi, hy2, hy3⟩
    have hr : IsQuasiLeftNondegenerate (gTwistMap φ) :=
      (isQuasiLeftNondegenerate_iff _).mpr ⟨hYBE, hrel, hcomm_φ⟩
    have hC : CondC (gTwistMap φ) := (condC_iff _).mpr fun c b ↦ funext fun a ↦ by
      simp only [Function.comp_apply, ybeLeft_gTwistMap, ybeRight_gTwistMap_apply]
      have hcomm_inv := hy1.comm_relInv c (φ a b)
      have hinv_idem := relInv_relIdem_apply_of_y1 hy1 hA hB c (φ a b)
      have hleft_idem := congr_fun (ybeLeft_relIdem_apply_of_y1 hy1 hA hB c a) b
      simp only [Function.comp_apply, ybeLeft_gTwistMap] at hcomm_inv hinv_idem hleft_idem
      have hc_idem : Function.relIdem (φ c) (Function.relIdem (φ c) (φ a b ◃ a)) =
          Function.relIdem (φ c) (φ a b ◃ a) := congr_fun (hrel c).relIdem_idem (φ a b ◃ a)
      calc Function.relIdem (φ c) (Function.relInv (φ (φ a b)) (φ a b ◃ a))
          = (Function.relInv (φ (φ a b)) ∘ Function.relIdem (φ c))
              (Function.relIdem (φ c) (φ a b ◃ a)) := by
            rw [← Function.comp_apply (f := Function.relIdem (φ c)), hcomm_inv,
              Function.comp_apply]
            nth_rw 1 [← hc_idem]; rfl
        _ = Function.relInv (φ (Function.relIdem (φ c) (φ a b)))
              (Function.relIdem (φ c) (φ a b) ◃ Function.relIdem (φ c) a) := by
            rw [← hinv_idem, relIdem_map_act hhom hrel hcommL c]
        _ = Function.relInv (φ (φ (Function.relIdem (φ c) a) b))
              (φ (Function.relIdem (φ c) a) b ◃ Function.relIdem (φ c) a) := by
            rw [← hleft_idem]
    exact ⟨hr, hA, hB, hC⟩

/-- When $\varphi$ is a generalized twist (`IsGTwist φ`) on $(X, \triangleright)$, the derived
shelf operation `derivedShelfOp (gTwistMap φ)` coincides with $\triangleright$. -/
theorem derivedShelfOp_gTwistMap (hgt : IsGTwist φ) (a b : X) :
    derivedShelfOp (gTwistMap φ) a b = a ◃ b := by
  have hpre : IsGTwistPrecond φ := ((isGTwist_iff φ).mp hgt).1
  exact derivedShelfOp_gTwistMap_of_y1 hpre
    (((isQuasiLeftNondegenerate_condABC_gTwistMap_iff hpre).mpr hgt).1.isQuasiLeftRegularY1) a b

end GTwistCharacterization

section Surjectivity
variable {X : Type*} {r : X × X → X × X}

namespace DerivedShelf

/-- The lifted left component family $\varphi_a(b) = \lambda_a(b)$ on `DerivedShelf r`. -/
def leftTwist (r : X × X → X × X) (a b : DerivedShelf r) : DerivedShelf r :=
  ofVal (ybeLeft r a.val b.val)

lemma leftTwist_def (r : X × X → X × X) :
    leftTwist r = fun a b ↦ ofVal (ybeLeft r a.val b.val) := by rfl

@[simp, grind =] lemma leftTwist_apply (r : X × X → X × X) (a b : DerivedShelf r) :
    leftTwist r a b = ofVal (ybeLeft r a.val b.val) := by rfl

/-- Helper identifying `Function.relInv` and `Function.relIdem` of `DerivedShelf.leftTwist r a`. -/
private lemma relInv_and_relIdem_leftTwist
    (hr : IsQuasiLeftNondegenerate r) (a : DerivedShelf r) :
    Function.HasRelInv (leftTwist r a) ∧
    (∀ b : DerivedShelf r,
      Function.relInv (leftTwist r a) b = ofVal (Function.relInv (ybeLeft r a.val) b.val)) ∧
    (∀ b : DerivedShelf r,
      Function.relIdem (leftTwist r a) b = ofVal (Function.relIdem (ybeLeft r a.val) b.val)) := by
  let g : DerivedShelf r → DerivedShelf r :=
    fun b ↦ ofVal (Function.relInv (ybeLeft r a.val) b.val)
  obtain ⟨h1, h2, h3⟩ := (hr.hasRelInv_ybeLeft a.val).isRelInv_relInv
  have his : Function.IsRelInv (leftTwist r a) g :=
    ⟨funext fun b ↦ DerivedShelf.ext (congr_fun h1 b.val),
      funext fun b ↦ DerivedShelf.ext (congr_fun h2 b.val),
      funext fun b ↦ DerivedShelf.ext (congr_fun h3 b.val)⟩
  refine ⟨⟨g, his⟩, fun b ↦ ?_, fun b ↦ ?_⟩
  · rw [← his.eq_relInv]
  · rw [Function.relIdem_apply, ← his.eq_relInv, leftTwist_apply, Function.relIdem_apply]

/-- Helper showing that $\lambda_a^0$ commutes with left multiplications of `derivedShelfOp r`
when $r$ satisfies (A), (B), and (C). -/
private lemma relIdem_comm_derivedShelfOp
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r)
    (a b z : X) :
    Function.relIdem (ybeLeft r a) (derivedShelfOp r b z) =
      derivedShelfOp r b (Function.relIdem (ybeLeft r a) z) := by
  set z' := Function.relIdem (ybeLeft r a) z
  set u := Function.relInv (ybeLeft r z) b
  have hinv_z' : Function.relInv (ybeLeft r z') b = Function.relIdem (ybeLeft r a) u := by
    rw [relInv_relIdem_apply_of_y1 hr.isQuasiLeftRegularY1 hA hB a z, Function.comp_apply,
      ← Function.comp_apply (f := Function.relInv (ybeLeft r z)), ← hr.comm_relInv a z]; rfl
  have hz0u : Function.relIdem (ybeLeft r z) u = u :=
    congr_fun (hr.hasRelInv_ybeLeft z).relIdem_comp_relInv b
  have hidem_z' : Function.relIdem (ybeLeft r z') u = Function.relIdem (ybeLeft r a) u := by
    rw [relIdem_relIdem_apply_of_condAB hr hA hB a z, Function.comp_apply, hz0u]
  calc Function.relIdem (ybeLeft r a) (derivedShelfOp r b z)
      = ybeLeft r b (Function.relIdem (ybeLeft r a) (ybeRight r u z)) := by
        rw [derivedShelfOp_def]; exact congr_fun (hr.comm_ybeLeft a b) (ybeRight r u z)
    _ = ybeLeft r b (ybeRight r u z') :=
        congrArg (ybeLeft r b) (congr_fun ((condC_iff r).mp hC a u) z)
    _ = ybeLeft r b (ybeRight r (Function.relIdem (ybeLeft r a) u) z') := by
        rw [← hidem_z', ← ybeRight_eq_relIdem_of_condB hr hB z' u]
    _ = derivedShelfOp r b z' := by rw [derivedShelfOp_def, hinv_z']

/-- Helper proving $\lambda_{\lambda_a^0(b)}^0(\lambda_a^0(b) \triangleright_r a) =
b \triangleright_r a$ when $r$ satisfies (A) and (B). -/
private lemma relIdem_derivedShelfOp_self_of_condAB
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (a b : X) :
    Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r a) b))
      (derivedShelfOp r (Function.relIdem (ybeLeft r a) b) a) = derivedShelfOp r b a := by
  set u := Function.relInv (ybeLeft r a) b
  set b' := Function.relIdem (ybeLeft r a) b
  have hu_fix : ybeRight r u a = Function.relIdem (ybeLeft r b') (ybeRight r u a) := by
    have hBu := (condB_iff r).mp hB a u
    have hau : ybeLeft r a u = b' := (Function.relIdem_apply (ybeLeft r a) b).symm
    have ha0u : Function.relIdem (ybeLeft r a) u = u :=
      congr_fun (hr.hasRelInv_ybeLeft a).relIdem_comp_relInv b
    rwa [hau, ha0u] at hBu
  have hba_fix : derivedShelfOp r b a = Function.relIdem (ybeLeft r b') (derivedShelfOp r b a) := by
    calc derivedShelfOp r b a
        = ybeLeft r b (Function.relIdem (ybeLeft r b') (ybeRight r u a)) := by
          rw [derivedShelfOp_def, ← hu_fix]
      _ = Function.relIdem (ybeLeft r b') (derivedShelfOp r b a) := by
          rw [derivedShelfOp_def]; exact (congr_fun (hr.comm_ybeLeft b' b) (ybeRight r u a)).symm
  have hb'_eq : derivedShelfOp r b' a = derivedShelfOp r b a := by
    have hinv_b' : Function.relInv (ybeLeft r a) b' = u :=
      congr_fun (hr.hasRelInv_ybeLeft a).relInv_comp_relIdem b
    have hb0 : Function.relIdem (ybeLeft r b) (derivedShelfOp r b a) = derivedShelfOp r b a := by
      rw [derivedShelfOp_def]
      exact congr_fun (hr.hasRelInv_ybeLeft b).relIdem_comp (ybeRight r u a)
    calc derivedShelfOp r b' a
        = Function.relIdem (ybeLeft r a) (derivedShelfOp r b a) := by
          rw [derivedShelfOp_def, derivedShelfOp_def, hinv_b',
            ybeLeft_relIdem_apply_of_condAB hr hA hB a b, Function.comp_apply]
      _ = Function.relIdem (ybeLeft r b') (derivedShelfOp r b a) := by
          nth_rw 1 [← hb0]; rw [relIdem_relIdem_apply_of_condAB hr hA hB a b]; rfl
      _ = derivedShelfOp r b a := hba_fix.symm
  rw [hb'_eq]; exact hba_fix.symm

/-- For any quasi left non-degenerate solution $r$ satisfying (A), (B), and (C), the lifted left
map `DerivedShelf.leftTwist r` is a generalized twist on `DerivedShelf r` equipped with
`DerivedShelf.shelfOfCondABC hr hA hB hC`. -/
theorem isGTwist_leftTwist
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) :
    @IsGTwist (DerivedShelf r) (shelfOfCondABC hr hA hB hC) (leftTwist r) := by
  let _ : Shelf (DerivedShelf r) := shelfOfCondABC hr hA hB hC
  have hrel_all := relInv_and_relIdem_leftTwist hr
  refine (isGTwist_iff (leftTwist r)).mpr
    ⟨(isGTwistPrecond_iff (leftTwist r)).mpr
      ⟨fun a ↦ (hrel_all a).1, fun a b ↦ funext fun z ↦ DerivedShelf.ext ?_,
        fun a b ↦ funext fun z ↦ DerivedShelf.ext ?_, fun a b ↦ DerivedShelf.ext ?_⟩,
      fun a b ↦ funext fun z ↦ DerivedShelf.ext ?_,
      fun a x y ↦ DerivedShelf.ext ?_, fun a b ↦ funext fun z ↦ DerivedShelf.ext ?_⟩
  · simp only [Function.comp_apply, Shelf.leftMul_apply, (hrel_all a).2.2, shelfOfCondABC_act]
    exact relIdem_comm_derivedShelfOp hr hA hB hC a.val b.val z.val
  · simp only [Function.comp_apply, (hrel_all _).2.2, leftTwist_apply]
    exact congr_fun ((condA_iff r).mp hA a.val b.val) z.val
  · simp only [(hrel_all _).2.2, shelfOfCondABC_act]
    exact relIdem_derivedShelfOp_self_of_condAB hr hA hB a.val b.val
  · simp only [Function.comp_apply, (hrel_all a).2.2, leftTwist_apply]
    exact congr_fun (hr.comm_ybeLeft a.val b.val) z.val
  · simp only [leftTwist_apply, shelfOfCondABC_act]
    exact ybeLeft_derivedShelfOp_of_condAB hr hA hB a.val x.val y.val
  · simp only [Function.comp_apply, (hrel_all _).2.1, leftTwist_apply, shelfOfCondABC_act]
    rw [← ybeRight_eq_relInv_derivedShelfOp_of_condB hr hB a.val b.val]
    exact hr.isQuasiLeftRegularY1.y1_eq a.val b.val z.val

/-- For any quasi left non-degenerate solution $r$ satisfying (A), (B), and (C), the map
`gTwistMap` induced by `DerivedShelf.leftTwist r` on `DerivedShelf r` recovers $r$. -/
theorem gTwistMap_leftTwist
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) (a b : X) :
    r (a, b) =
      ((@gTwistMap (DerivedShelf r) (shelfOfCondABC hr hA hB hC)
          (leftTwist r) (ofVal a, ofVal b)).1.val,
        (@gTwistMap (DerivedShelf r) (shelfOfCondABC hr hA hB hC)
          (leftTwist r) (ofVal a, ofVal b)).2.val) := by
  have hinv := (relInv_and_relIdem_leftTwist hr (leftTwist r (ofVal a) (ofVal b))).2.1
  rw [@gTwistMap_apply (DerivedShelf r) (shelfOfCondABC hr hA hB hC), hinv]
  simp only [leftTwist_apply, shelfOfCondABC_act]
  rw [← ybeRight_eq_relInv_derivedShelfOp_of_condB hr hB a b]
  exact ybe_pair_eq r a b

end DerivedShelf

/-- Every quasi left non-degenerate set-theoretic YBE solution $r : X \times X \to X \times X$
satisfying conditions (A), (B), and (C) arises as `gTwistMap φ` for a generalized twist $\varphi$
on `DerivedShelf r` equipped with `DerivedShelf.shelfOfCondABC hr hA hB hC`. -/
theorem exists_gTwist_of_condABC
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) :
    ∃ φ : DerivedShelf r → DerivedShelf r → DerivedShelf r,
      @IsGTwist (DerivedShelf r) (DerivedShelf.shelfOfCondABC hr hA hB hC) φ ∧
      ∀ a b : X, r (a, b) =
        ((@gTwistMap (DerivedShelf r) (DerivedShelf.shelfOfCondABC hr hA hB hC)
            φ (.ofVal a, .ofVal b)).1.val,
          (@gTwistMap (DerivedShelf r) (DerivedShelf.shelfOfCondABC hr hA hB hC)
            φ (.ofVal a, .ofVal b)).2.val) :=
  ⟨DerivedShelf.leftTwist r, DerivedShelf.isGTwist_leftTwist hr hA hB hC,
    DerivedShelf.gTwistMap_leftTwist hr hA hB hC⟩

end Surjectivity

/-- Intended-domain inhabitation witness: there exists a nontrivial shelf $(X, \triangleright)$
with non-trivial, non-bijective left multiplications (hence not a rack) carrying a generalized
twist $\varphi$ whose component maps $\varphi_a$ are themselves not all bijective. -/
theorem exists_nontrivial_non_rack_isGTwist :
    ∃ (X : Type) (_ : Shelf X) (φ : X → X → X),
      Nontrivial X ∧ (∃ x y : X, x ◃ y ≠ y) ∧
      (∃ x : X, ¬ Function.Bijective (Shelf.leftMul x)) ∧
      (∃ a : X, ¬ Function.Bijective (φ a)) ∧ IsGTwist φ := by
  obtain ⟨S, instS, _, ⟨e, f, he, hf, hef⟩, _, hr, hA, hB, hC, hact, hnotrack⟩ :=
    exists_nontrivial_non_skew_derivedShelf
  let X := DerivedShelf (WeakBrace.toBraidSolution S)
  let φ : X → X → X := DerivedShelf.leftTwist (WeakBrace.toBraidSolution S)
  refine ⟨X, inferInstance, φ, inferInstance, hact, hnotrack, ?_,
    DerivedShelf.isGTwist_leftTwist hr hA hB hC⟩
  by_contra hbij_all; push Not at hbij_all
  have hid : ∀ x : S, x ∈ InverseSemigroup.idempotents S → ∀ y : S, x + y = y := fun x hx y ↦ by
    have hx_idem : DualWeakBrace.idem x = x := by
      rw [DualWeakBrace.idem_def, InverseSemigroup.star_eq_self_of_mem_idempotents hx, hx]
    have hlam : ∀ z : S, WeakBrace.lambdaFun x z = x + z := fun z ↦ by
      rw [← hx_idem, DualWeakBrace.lambdaFun_idem]
    have heq : φ (.ofVal x) (.ofVal (x + y)) = φ (.ofVal x) (.ofVal y) := DerivedShelf.ext <| by
      simp only [φ, DerivedShelf.leftTwist_apply, WeakBrace.ybeLeft_toBraidSolution, hlam]
      rw [← add_assoc, WeakBrace.add_self_of_mem_idempotents hx]
    exact congrArg DerivedShelf.val ((hbij_all (.ofVal x)).1 heq)
  exact hef ((hid f hf e).symm.trans ((WeakBrace.idempotent_add_comm hf e).trans (hid e he f)))

/-! ### 4. `g`-Twists on Quasi Racks: Left Multiplications vs. Idempotents -/

namespace QuasiRack
section QuasiRackGTwists
variable {X : Type*} [QuasiRack X]

/-- On any quasi rack $(X, \triangleright)$ satisfying conditions ($\ast$) (`QuasiRack.CondStar`)
and ($\ast\ast$) (`QuasiRack.CondDoubleStar`), the left-multiplication family $\varphi_x = L_x$
(`Shelf.leftMul`) is a generalized twist (`IsGTwist`, Remark 4.4). -/
theorem isGTwist_leftMul (hStar : CondStar X) (hDouble : CondDoubleStar X) :
    IsGTwist (Shelf.leftMul (X := X)) := by
  have hStar' := (condStar_iff X).mp hStar
  have hDouble' := (condDoubleStar_iff X).mp hDouble
  refine (isGTwist_iff _).mpr ⟨(isGTwistPrecond_iff _).mpr
    ⟨hasRelInv_leftMul, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun a b ↦ ?_, fun _ _ _ ↦ Shelf.self_distrib, fun a b ↦ ?_⟩
  · rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_leftMul a b
  · simp only [← leftMulIdem_eq_relIdem, Shelf.leftMul_apply]; exact hStar' a b
  · simp only [← leftMulIdem_eq_relIdem]
    rw [show leftMulIdem (leftMulIdem a b) (leftMulIdem a b ◃ a) = leftMulIdem a b ◃ a from
      congr_fun (idem_comp_leftMul (leftMulIdem a b)) a]; exact (hDouble' a b).symm
  · rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_leftMul a b
  · simp only [Shelf.leftMul_apply, ← leftMulInv_eq_relInv]
    have hinv_act : QuasiRack.leftMulInv (a ◃ b) ((a ◃ b) ◃ a) = leftMulIdem (a ◃ b) a :=
      congr_fun (leftMulIdem_eq_inv_comp (a ◃ b)).symm a
    rw [hinv_act, Shelf.leftMul_comp_leftMul (a ◃ b) (leftMulIdem (a ◃ b) a),
      show (a ◃ b) ◃ leftMulIdem (a ◃ b) a = (a ◃ b) ◃ a from
        congr_fun (leftMul_comp_idem (a ◃ b)) a,
      ← Shelf.leftMul_comp_leftMul (a ◃ b) a, ← Shelf.leftMul_comp_leftMul a b]

/-- Evaluation of `gTwistMap (Shelf.leftMul)` on any quasi rack:
$r_L(x, y) = (x \triangleright y, L_{x \triangleright y}^0(x))$ (Remark 4.4). -/
theorem gTwistMap_leftMul_apply (x y : X) :
    gTwistMap (Shelf.leftMul (X := X)) (x, y) = (x ◃ y, leftMulIdem (x ◃ y) x) := by
  rw [gTwistMap_apply, Shelf.leftMul_apply, ← leftMulInv_eq_relInv]
  congr 1; exact congr_fun (leftMulIdem_eq_inv_comp (x ◃ y)).symm x

/-- Helper computing $(L_{L_a^0(b)})^0 = L_a^0 \circ L_b^0$ in a quasi rack satisfying ($\ast$). -/
private lemma leftMulIdem_apply_idem_of_condStar (hStar : CondStar X) (a b : X) :
    leftMulIdem (leftMulIdem a b) = leftMulIdem a ∘ leftMulIdem b := by
  have hStar' := (condStar_iff X).mp hStar
  have h1 : leftMulIdem a ∘ leftMulIdem (leftMulIdem a b) = leftMulIdem (leftMulIdem a b) := by
    rw [leftMulIdem_apply, hStar' a (QuasiRack.leftMulInv a b), ← Function.comp_assoc,
      leftMulIdem_idem a]
  have h2 : leftMulIdem a ∘ leftMulIdem (leftMulIdem a b) = leftMulIdem a ∘ leftMulIdem b := by
    rw [← hStar' a (leftMulIdem a b),
      show a ◃ leftMulIdem a b = a ◃ b from congr_fun (leftMul_comp_idem a) b, hStar' a b]
  exact h1.symm.trans h2

/-- On any quasi rack $(X, \triangleright)$ satisfying conditions ($\ast$) (`QuasiRack.CondStar`)
and ($\ast\ast$) (`QuasiRack.CondDoubleStar`), the idempotent family $\varphi_x = L_x^0$
(`QuasiRack.leftMulIdem`) is a generalized twist (`IsGTwist`). -/
theorem isGTwist_leftMulIdem (hStar : CondStar X) (hDouble : CondDoubleStar X) :
    IsGTwist (leftMulIdem (X := X)) := by
  have hStar' := (condStar_iff X).mp hStar
  have hDouble' := (condDoubleStar_iff X).mp hDouble
  have hinv : ∀ a : X, Function.relInv (leftMulIdem a) = leftMulIdem a :=
    fun a ↦ (Function.IsRelInv.of_idem (leftMulIdem_idem a)).eq_relInv.symm
  have hidem : ∀ a : X, Function.relIdem (leftMulIdem a) = leftMulIdem a := fun a ↦ by
    rw [Function.relIdem_def, hinv a, leftMulIdem_idem a]
  have hcommL : ∀ a b : X,
      Function.relIdem (Shelf.leftMul a) ∘ Shelf.leftMul b =
        Shelf.leftMul b ∘ Function.relIdem (Shelf.leftMul a) := fun a b ↦ by
    rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_leftMul a b
  refine (isGTwist_iff _).mpr ⟨(isGTwistPrecond_iff _).mpr
    ⟨fun a ↦ ⟨leftMulIdem a, Function.IsRelInv.of_idem (leftMulIdem_idem a)⟩,
      fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩, fun a b ↦ ?_, fun a x y ↦ ?_, fun a b ↦ ?_⟩
  · rw [hidem a]; exact leftMulIdem_comm_leftMul a b
  · rw [hidem, hidem, hidem]; exact leftMulIdem_apply_idem_of_condStar hStar a b
  · rw [hidem, hidem, show leftMulIdem (leftMulIdem a b) (leftMulIdem a b ◃ a) = leftMulIdem a b ◃ a
      from congr_fun (idem_comp_leftMul (leftMulIdem a b)) a]; exact (hDouble' a b).symm
  · rw [hidem a]; exact leftMulIdem_comm_idem a b
  · rw [leftMulIdem_eq_relIdem]
    exact relIdem_map_act (fun _ _ _ ↦ Shelf.self_distrib) hasRelInv_leftMul hcommL a x y
  · rw [hinv (leftMulIdem a b),
      show leftMulIdem (leftMulIdem a b) (leftMulIdem a b ◃ a) = leftMulIdem a b ◃ a from
        congr_fun (idem_comp_leftMul (leftMulIdem a b)) a,
      ← hDouble' a b, leftMulIdem_apply_idem_of_condStar hStar a b, hStar' b a,
      Function.comp_assoc, ← Function.comp_assoc (leftMulIdem b), leftMulIdem_idem b,
      leftMulIdem_comm_idem b a, ← Function.comp_assoc, leftMulIdem_idem a]

/-- On any quasi rack $(X, \triangleright)$ satisfying condition ($\ast\ast$)
(`QuasiRack.CondDoubleStar`), the map `gTwistMap` induced by $\varphi_x = L_x^0$
(`QuasiRack.leftMulIdem`) coincides with `QuasiRack.derivedMap X`. -/
theorem gTwistMap_leftMulIdem_eq_derivedMap (hDouble : CondDoubleStar X) :
    gTwistMap (leftMulIdem (X := X)) = derivedMap X := by
  have hDouble' := (condDoubleStar_iff X).mp hDouble
  funext ⟨x, y⟩
  have hinv : Function.relInv (leftMulIdem (leftMulIdem x y)) = leftMulIdem (leftMulIdem x y) :=
    (Function.IsRelInv.of_idem (leftMulIdem_idem (leftMulIdem x y))).eq_relInv.symm
  rw [gTwistMap_apply, derivedMap_apply, hinv,
    show leftMulIdem (leftMulIdem x y) (leftMulIdem x y ◃ x) = leftMulIdem x y ◃ x from
      congr_fun (idem_comp_leftMul (leftMulIdem x y)) x, ← hDouble' x y]

end QuasiRackGTwists

/-- Counterexample on `Quandle.Dihedral 3`: both `QuasiRack.CondStar` and
`QuasiRack.CondDoubleStar` hold, yet `gTwistMap (Shelf.leftMul)` does not coincide with
`QuasiRack.derivedMap (Quandle.Dihedral 3)`. -/
theorem gTwistMap_leftMul_ne_derivedMap_dihedral3 :
    CondStar (Quandle.Dihedral 3) ∧ CondDoubleStar (Quandle.Dihedral 3) ∧
    gTwistMap (Shelf.leftMul (X := Quandle.Dihedral 3)) ≠ derivedMap (Quandle.Dihedral 3) := by
  refine ⟨(condStar_iff _).mpr fun x y ↦ ?_, (condDoubleStar_iff _).mpr fun x y ↦ ?_, fun h ↦ ?_⟩
  · simp only [leftMulIdem_eq_id_of_rack]; rfl
  · simp only [leftMulIdem_eq_id_of_rack]; rfl
  · have h01 := congr_fun h (.ofZMod 0, .ofZMod 1)
    rw [gTwistMap_leftMul_apply, derivedMap_apply, leftMulIdem_eq_id_of_rack,
      leftMulIdem_eq_id_of_rack, id_eq, id_eq, Quandle.Dihedral.ofZMod_act] at h01
    have hfst := congrArg (fun p ↦ Quandle.Dihedral.toZMod p.1) h01
    simp only [Quandle.Dihedral.toZMod_ofZMod] at hfst
    revert hfst; decide

end QuasiRack

end Papers.arxiv_2512_04215
