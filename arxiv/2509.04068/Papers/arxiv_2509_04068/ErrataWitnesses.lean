module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068v3,
   https://arxiv.org/abs/2509.04068v3, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.CheinLoop
public import PaperLib.Algebra.Loop.RingAlternative
public import PaperLib.Combinatorics.AssociationScheme.JordanAut
public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import Papers.arxiv_2509_04068.NonregularThin
public import Papers.arxiv_2509_04068.RegularThinLoop

import Papers.arxiv_2509_04068.AutonomyMain
import Papers.arxiv_2509_04068.Background
import Papers.arxiv_2509_04068.RegularThinRA
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Counterexamples for Missing Hypotheses and Joint Non-Vacuity Witnesses

Formalizes verified counterexamples demonstrating the necessity of the repaired hypotheses for
Proposition 2.1(c) (`mainArXiv.tex:169-176`) and Theorem 3.17 (`mainArXiv.tex:788-790`) of
`arXiv:2509.04068v3`, together with joint non-vacuity witnesses for the main classification and
autonomy theorems:

* `errata_prop_L169_c_counterexample`: Under all standing assumptions (`Nonempty X`,
  `char(F) ≠ 2`), Proposition 2.1(c) (L169(c)) fails on `Fin 5` over `ZMod 3`: the rainbow algebra
  of `finFiveModThreeRainbow` is regular while the underlying rainbow is not regular. See
  `Background.prop_L169_reg_of_char` for the sharp repair (`|X| ≤ char(F) + 1 ∨ char(F) = 0`).
* `errata_thm_L788_counterexample`: Theorem 3.17 (L788) omits the *nonassociative* hypothesis in
  its converse: `Multiplicative (ZMod 2)` is a finite RA-loop (`Loop.Group.isRALoop`) that is not
  isomorphic to any Chein loop `Loop.CheinLoop G hV4 g₀`. See `RegularThinRA.thm_L788_nonassoc`
  for the repaired classification.
* Joint non-vacuity witnesses on `finFiveModThreeRainbow` over `ℚ`,
  `jGroupRelSet (Multiplicative (ZMod 2))`, and
  `Loop.CheinLoop (DihedralGroup 4) Loop.dihedralFour_isKleinFourCentralQuotient 1`.
-/

public section

open AssociationScheme

namespace Papers.arxiv_2509_04068

section ErrataCounterexamples

/-- **Counterexample to unguarded Proposition (L169(c))** (`mainArXiv.tex:169-176`):
Over `ZMod 3` (which satisfies the standing hypothesis `char(F) ≠ 2`), on the nonempty `5`-element
set `Fin 5` (`|X| = char(F) + 2`), the rainbow algebra of `finFiveModThreeRainbow` is regular while
`finFiveModThreeRainbow` is not combinatorially regular. Compare with `prop_L169_reg_of_char`. -/
theorem errata_prop_L169_c_counterexample :
    ∃ (X F : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Field F) (_ : NeZero (2 : F))
      (S : Set (Set (X × X))) (hS : IsRelRainbow S),
      Nonempty X ∧ ringChar F ≠ 2 ∧ (rainbowAlgebra F hS).IsRegular ∧ ¬ IsRegularRelRainbow S :=
  ⟨Fin 5, ZMod 3, inferInstance, inferInstance, inferInstance, ⟨by decide⟩,
    finFiveModThreeRainbow, isRelRainbow_finFiveModThreeRainbow, ⟨0⟩,
    by rw [ZMod.ringChar_zmod_n]; decide,
    isRegular_rainbowAlgebra_finFiveModThree_zmod3,
    not_isRegularRelRainbow_finFiveModThreeRainbow⟩

/-- **Counterexample to unguarded Theorem (L788)** (`mainArXiv.tex:788-790`):
`Multiplicative (ZMod 2)` is a finite RA-loop (since every group is an RA-loop), yet it cannot be
isomorphic to any Chein loop `Loop.CheinLoop G hV4 g₀` because every `CheinLoop` is nonassociative
(and has order at least `16`). Compare with `thm_L788_nonassoc`. -/
theorem errata_thm_L788_counterexample :
    ∃ (L : Type) (_ : Loop L) (_ : Finite L),
      Loop.IsRALoop L ∧
      ¬ ∃ (G : Type) (_ : Group G) (hV4 : Loop.IsKleinFourCentralQuotient G) (g₀ : G),
        g₀ ∈ Subgroup.center G ∧ Nonempty (L ≃* Loop.CheinLoop G hV4 g₀) := by
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
    Loop.Group.isRALoop (Multiplicative (ZMod 2)), ?_⟩
  rintro ⟨G, _, hV4, g₀, _, ⟨e⟩⟩
  apply Loop.CheinLoop.not_mul_assoc (G := G) (hV4 := hV4) (g₀ := g₀)
  intro u v w
  have hass : (e.symm u * e.symm v) * e.symm w = e.symm u * (e.symm v * e.symm w) :=
    mul_assoc (e.symm u) (e.symm v) (e.symm w)
  have he := congrArg e hass
  simpa [map_mul, e.apply_symm_apply] using he

end ErrataCounterexamples

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `prop_L169_reg_of_char`: over `ℚ` (`CharZero`), the rainbow
algebra of `finFiveModThreeRainbow` is nonregular, matching `¬ IsRegularRelRainbow`. -/
theorem nonvacuity_prop_L169_charZero :
    ¬ (rainbowAlgebra ℚ isRelRainbow_finFiveModThreeRainbow).IsRegular ∧
      ¬ IsRegularRelRainbow finFiveModThreeRainbow :=
  ⟨fun hreg ↦ not_isRegularRelRainbow_finFiveModThreeRainbow
      ((prop_L169_reg_charZero isRelRainbow_finFiveModThreeRainbow).mp hreg),
    not_isRegularRelRainbow_finFiveModThreeRainbow⟩

/-- Joint non-vacuity witness for `prop_L300` and `isThinRelJordanScheme_jGroupRelSet`:
`jGroupRelSet (Multiplicative (ZMod 2))` on `4` points is a nonregular thin Jordan scheme of rank
`6` attaining the equality bound `6 / 4 = 3 / 2`. -/
theorem nonvacuity_nonregular_thin_zmod2 :
    IsThinRelJordanScheme (jGroupRelSet (Multiplicative (ZMod 2))) ∧
      ¬ IsRegularRelRainbow (jGroupRelSet (Multiplicative (ZMod 2))) ∧
      (rainbowRank (jGroupRelSet (Multiplicative (ZMod 2))) : ℚ) /
        Nat.card (Multiplicative (ZMod 2) ⊕ Multiplicative (ZMod 2)) = 3 / 2 := by
  let G := Multiplicative (ZMod 2)
  have hJ : IsThinRelJordanScheme (jGroupRelSet G) := isThinRelJordanScheme_jGroupRelSet
  have hnreg : ¬ IsRegularRelRainbow (jGroupRelSet G) := not_isRegularRelRainbow_jGroupRelSet
  have hbound := (prop_L300 hJ.1 hnreg).2.2.mpr hJ.2
  exact ⟨hJ, hnreg, hbound⟩

/-- Joint non-vacuity witness for `thm_L697`, `thm_L788_const`, `prop_L792`, and `thm_L1033`:
the `16`-element Chein loop over `DihedralGroup 4` is a finite nonassociative RA-loop whose
left-multiplication relations form an autonomous regular thin Jordan scheme. -/
theorem nonvacuity_regular_thin_dihedral4 :
    Loop.IsRALoop
        (Loop.CheinLoop (DihedralGroup 4) Loop.dihedralFour_isKleinFourCentralQuotient 1) ∧
      (¬ ∀ u v w : Loop.CheinLoop (DihedralGroup 4)
          Loop.dihedralFour_isKleinFourCentralQuotient 1, (u * v) * w = u * (v * w)) ∧
      IsThinRelJordanScheme
        (hatRelSet
          (Loop.CheinLoop (DihedralGroup 4) Loop.dihedralFour_isKleinFourCentralQuotient 1)) ∧
      IsRegularRelRainbow
        (hatRelSet
          (Loop.CheinLoop (DihedralGroup 4) Loop.dihedralFour_isKleinFourCentralQuotient 1)) ∧
      IsAutonomous
        (hatRelSet
          (Loop.CheinLoop (DihedralGroup 4) Loop.dihedralFour_isKleinFourCentralQuotient 1)) := by
  let S := Loop.CheinLoop (DihedralGroup 4) Loop.dihedralFour_isKleinFourCentralQuotient 1
  have hg1 : (1 : DihedralGroup 4) ∈ Subgroup.center (DihedralGroup 4) := Subgroup.one_mem _
  have hRA : Loop.IsRALoop S := Loop.CheinLoop.isRALoop hg1
  have hna : ¬ ∀ u v w : S, (u * v) * w = u * (v * w) := Loop.CheinLoop.not_mul_assoc
  exact ⟨hRA, hna, thm_L697.mpr hRA, isRegular_isThin_hatRelSet.1, thm_L1033 hRA hna⟩

end NonVacuityWitnesses

end Papers.arxiv_2509_04068
