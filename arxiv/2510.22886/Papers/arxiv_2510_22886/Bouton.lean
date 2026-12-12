/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Values
public import Papers.arxiv_2510_22886.Factorization
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import Mathlib.Algebra.Group.WithOne.Defs

/-! # The unital Bouton monoid -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
universe u

/-- The underlying-position functor. -/
abbrev positions : Game.{u} ⥤ Type u where
  obj := Game.Position
  map f := ↾f.fn

variable [MonoidalCategory Game.{u}] [positions.{u}.LaxMonoidal]

/-- Position obtained from the binary comparison of the lax functor. -/
abbrev combine (G H : Game.{u}) (x : G.Position) (y : H.Position) :
    (G ⊗ H).Position := μ positions G H (x, y)

/-- Position obtained from the nullary comparison of the lax functor. -/
abbrev unitPosition : (𝟙_ Game.{u}).Position := ε positions PUnit.unit

/-- Lemma 4.9 for an arbitrary terminal object in an arbitrary monoidal category. -/
noncomputable abbrev terminalMonObjUnique {C : Type*} [Category* C] [MonoidalCategory C] {T : C}
    (h : Limits.IsTerminal T) : Unique (MonObj T) := by
  let m : MonObj T :=
    { one := h.from _
      mul := h.from _
      one_mul := h.hom_ext _ _
      mul_one := h.hom_ext _ _
      mul_assoc := h.hom_ext _ _ }
  refine ⟨⟨m⟩, fun n => ?_⟩
  cases n
  congr 1 <;> apply h.hom_ext

/-- Lemma 4.9. Terminality supplies every coherence equation. -/
noncomputable abbrev terminalMonObj : MonObj hfGame.{u} where
  one := collapse _
  mul := collapse _
  one_mul := hfTerminal.hom_ext _ _
  mul_one := hfTerminal.hom_ext _ _
  mul_assoc := hfTerminal.hom_ext _ _

/-- Section 4.2.2 (after Fact 4.10): the lax monoidal image of the terminal monoid object. -/
@[expose] noncomputable def miniature : MonCat.{u} :=
  letI : MonObj hfGame.{u} := terminalMonObj
  letI := positions.monObjObj hfGame.{u}
  @MonCat.of (positions.obj hfGame.{u}) (MonTypeEquivalenceMon.monMonoid _)

/-- Collapse with its codomain bundled as the miniature monoid. -/
@[expose]
noncomputable def toMiniature (G : Game.{u}) (x : G.Position) : miniature.{u} := (collapse G).fn x

theorem collapse_combine {G H : Game.{u}} (x : G.Position) (y : H.Position) :
    toMiniature (G ⊗ H) (combine G H x y) = toMiniature G x * toMiniature H y := by
  let f : G ⟶ hfGame := collapse G
  let g : H ⟶ hfGame := collapse H
  have h := types_congr_hom (μ_natural positions f g) (x, y)
  -- Multiplication in the lax image is the terminal collapse applied to the combined state.
  change _ = (collapse (hfGame ⊗ hfGame)).fn
    (combine hfGame hfGame ((collapse G).fn x) ((collapse H).fn y))
  exact (congrArg (fun k : G ⊗ H ⟶ hfGame => k.fn (combine G H x y))
    (hfTerminal.hom_ext (collapse _) ((f ⊗ₘ g) ≫ collapse _))).trans
    (congrArg (collapse (hfGame ⊗ hfGame)).fn h.symm)

/-- The informative and decomposable data of Definition 4.6. -/
structure Decomposition {A : Type u} (v : GameValue.{u} A) (B : Type u) [Monoid B] where
  /-- The more informative game value. -/
  value : GameValue.{u} B
  /-- Recover the original label from the monoid element. -/
  readout : B → A
  informative : ∀ G x, readout (value.eval G x) = v.eval G x
  decomposable : ∀ G H x y, value.eval (G ⊗ H) (combine G H x y) =
    value.eval G x * value.eval H y

/-- The state selected by the lax unit evaluates to the target monoid's unit. -/
@[expose] def Decomposition.Unital {A B : Type u} {v : GameValue.{u} A} [Monoid B]
    (d : Decomposition v B) : Prop := d.value.eval _ unitPosition = 1

/-- The comparison diagram through a submonoid, including commutation on all of its elements. -/
@[expose] def Dominates {A B D : Type u} {v : GameValue.{u} A} [Monoid B] [Monoid D]
    (d : Decomposition v D) (b : Decomposition v B) : Prop :=
  ∃ (S : Submonoid D) (q : S →* B), Function.Surjective q ∧
    (∀ G x, ∃ z : S, z.val = d.value.eval G x ∧ q z = b.value.eval G x) ∧
    ∀ z, b.readout (q z) = d.readout z.val

/-- The homomorphism from the miniature monoid induced by a unital decomposition. -/
@[expose]
noncomputable def Decomposition.terminalHom {A D : Type u} {v : GameValue.{u} A} [Monoid D]
    (d : Decomposition v D) (hd : d.Unital) : miniature.{u} →* D where
  toFun := d.value.eval hfGame
  map_one' := (d.value.natural (collapse _) unitPosition).trans hd
  map_mul' x y := (d.value.natural (collapse _) (combine hfGame hfGame x y)).trans
    (d.decomposable hfGame hfGame x y)

/-- The quotient of the miniature monoid by contexts indistinguishable to the value. -/
noncomputable abbrev boutonCon {A : Type u} (v : GameValue.{u} A) : Con miniature.{u} :=
  contextCon (M := miniature.{u}) (v.eval hfGame)

/-- The canonical decomposition in the proof of Theorem 4.8. -/
@[expose] noncomputable def canonicalBouton {A : Type u} (v : GameValue.{u} A) :
    Decomposition v (boutonCon v).Quotient where
  value.eval G x := (boutonCon v).mk' (toMiniature G x)
  value.natural {G H} f x := congrArg (boutonCon v).mk'
    (congrArg (fun k : G ⟶ hfGame => k.fn x) (hfTerminal.hom_ext (f ≫ collapse H) (collapse G)))
  readout := quotientValue (M := miniature.{u}) (v.eval hfGame)
  informative G x := (value_eq_terminal v G x).symm
  decomposable _ _ x y := congrArg (boutonCon v).mk' (collapse_combine x y)

/-- Theorem 4.8 with unit preservation in the class of competitors. -/
theorem unitalBoutonExists {A : Type u} (v : GameValue.{u} A) :
    ∃ (B : Type u) (_ : Monoid B) (b : Decomposition v B), b.Unital ∧
      ∀ (D : Type u) [Monoid D] (d : Decomposition v D), d.Unital → Dominates d b := by
  refine ⟨_, _, canonicalBouton v, map_one (boutonCon v).mk', ?_⟩
  intro D inst d hd
  let g := d.terminalHom hd
  obtain ⟨q, hsur, hstate, hread⟩ :=
    minimumFactorization (M := miniature.{u}) (v.eval hfGame) g d.readout
      (fun x => d.informative hfGame x)
  exact ⟨_, q, hsur, fun G x => ⟨g.mrangeRestrict ((collapse G).fn x),
    d.value.natural (collapse G) x, hstate _⟩, hread⟩

/-- Adjoin a fresh identity. Labels reached by game states retain their products
and readouts, while the readout of the new identity is unconstrained. -/
def Decomposition.adjoinIdentity {A B : Type u} {v : GameValue.{u} A} [Monoid B]
    (d : Decomposition v B) (label : A) : Decomposition v (WithOne B) where
  value.eval G x := ↑(d.value.eval G x)
  value.natural f x := congrArg WithOne.coe (d.value.natural f x)
  readout b := Option.elim b label d.readout
  informative := d.informative
  decomposable G H x y := congrArg WithOne.coe (d.decomposable G H x y)

/-- If the readout type has two distinct labels, the unrestricted unital-submonoid
comparison of v3 cannot have a minimum. Both competitors use the very same game value. -/
theorem noMinimumWithoutUnitLaw {A B : Type u} {v : GameValue.{u} A} [Monoid B]
    (b : Decomposition v B) {p n : A} (hne : p ≠ n) :
    ¬ (∀ (D : Type u) [Monoid D] (d : Decomposition v D), Dominates d b) := by
  intro h
  have key (label : A) : b.readout 1 = label := by
    obtain ⟨S, q, _, _, hread⟩ := h _ (b.adjoinIdentity label)
    exact (congrArg b.readout (map_one q).symm).trans (hread 1)
  exact hne ((key p).symm.trans (key n))

end Papers.arxiv_2510_22886
