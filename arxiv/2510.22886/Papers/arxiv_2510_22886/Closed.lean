/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Presentable
public import Papers.arxiv_2510_22886.Classifier
public import Papers.arxiv_2510_22886.Conway
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems

/-! # Completeness and closed monoidal structures on games -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Limits MonoidalCategory Opposite
universe u

attribute [local instance] positionsComonadic locallyFinitelyPresentableGames
  Cardinal.fact_isRegular_aleph0

instance : Balanced Game.{u} where
  isIso_of_mono_of_epi f hm he := (isoOfBijective f
    ⟨(mono_iff_injective f).mp hm, (epi_iff_surjective f).mp he⟩).isIso_hom

/-- The cofree game on two labels separates distinct positions in the image of a map. -/
theorem cofreeCoseparator : IsCoseparator (cofreeGame (ULift.{u} Bool)) := by
  classical
  apply (isCoseparator_def _).mpr
  intro G H f g h
  apply GameHom.ext
  funext x
  let l (y : H.Position) : ULift.{u} Bool := ⟨decide (f.fn x = y)⟩
  have e := congrArg (fun k : G ⟶ cofreeGame (ULift Bool) => (k.fn x).val.label.down)
    (h (cofreeLift H l))
  -- A cofree lift records the chosen label at the root of each decorated tree.
  change (decorate H l (f.fn x)).label.down = (decorate H l (g.fn x)).label.down at e
  simpa [l] using e

noncomputable instance : WellPowered.{u} Game.{u}ᵒᵖ := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize Game.{u}
  exact wellPowered_of_isSeparator _ ((isSeparator_op_iff _).mpr cofreeCoseparator)

/-- Corollary B.10. Small limits exist in the category of games. -/
noncomputable instance : HasLimitsOfSize.{u, u} Game.{u} := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator Game.{u} Cardinal.aleph0
  exact hasLimits_of_hasColimits_of_isSeparating hP.isStrongGenerator.isSeparating

/-- Theorem 3.15. Its three assertions in Mathlib's categorical interfaces. -/
theorem gameCategoryProperties : IsLocallyFinitelyPresentable.{u} Game.{u} ∧
    Nonempty (ComonadicLeftAdjoint positions.{u}) ∧ Nonempty (Subobject.Classifier Game.{u}) :=
  ⟨locallyFinitelyPresentableGames, ⟨positionsComonadic⟩, ⟨gameClassifier⟩⟩

/-- On games, a colimit-preserving left tensor admits a right adjoint. -/
theorem tensorLeft_isLeftAdjoint [MonoidalCategory Game.{u}] (X : Game.{u})
    [PreservesColimitsOfSize.{u, u} (tensorLeft X)] : (tensorLeft X).IsLeftAdjoint := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator
    Game.{u} Cardinal.aleph0
  exact isLeftAdjoint_of_preservesColimits_of_isSeparating hP.isStrongGenerator.isSeparating _

/-- Corollary B.11. A tensor lifting cartesian product on positions is closed. -/
noncomputable abbrev closedOfProductLift [MonoidalCategory Game.{u}]
    (c : ∀ X : Game.{u}, positions ⋙ tensorLeft X.Position ≅ tensorLeft X ⋙ positions) :
    MonoidalClosed Game.{u} where
  closed X := by
    have _ : PreservesColimitsOfSize.{u, u} (tensorLeft X ⋙ positions) :=
      ⟨fun {_} _ => preservesColimitsOfShape_of_natIso (c X)⟩
    have _ : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
      ⟨fun {_} _ => preservesColimitsOfShape_of_reflects_of_preserves _ positions⟩
    have _ : (tensorLeft X).IsLeftAdjoint := tensorLeft_isLeftAdjoint X
    exact ⟨_, Adjunction.ofIsLeftAdjoint (tensorLeft X)⟩

attribute [local instance] conwayMonoidal

/-- Proposition 4.2. Closedness for the concrete disjunctive-sum tensor. -/
noncomputable abbrev conwayClosed : MonoidalClosed Game.{u} :=
  closedOfProductLift (fun _ => Iso.refl _)

end Papers.arxiv_2510_22886
