module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Kondo, Sachiko Nakajima, Makiko
   Sasada, "Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence
   Preserving Property", arXiv:2504.21359 (v3), https://arxiv.org/abs/2504.21359v3, DOI:
   https://doi.org/10.3842/SIGMA.2025.084. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21359.QuadrirationalMaps
public import Papers.arxiv_2504_21359.RationalUltraDiscretization

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ultra-Discretized Quadrirational Yang--Baxter Families and Box-Ball Dynamics

This module formalizes the zero-temperature properties of the six ultra-discretized quadrirational
families `H_{I,⋆}^+`, `G_{I,⋆}`, `H_{II,⋆}^+`, `G_{II,⋆}`, `H_{III,⋆}^A`, and `H_{III,⋆}^B` (along
with `F_Exp`) for Kondo, Nakajima, and Sasada (`arXiv:2504.21359v3`), under standard Lean axioms:

1. The reversible Yang--Baxter property on `ℝ × ℝ` for all six ultra-discretized quadrirational
   families via zero-temperature limit transfer from their subtraction-free rational counterparts.
2. Continuity, Borel measurability, and bijectivity on `ℝ × ℝ` for all six ultra-discretized
   families and for `F_Exp`.
3. Tropical change-of-variables maps `tropInvTheta` and `tropTheta` and the exact conjugation
   identities relating `G_{I,⋆}` to `H_{I,⋆}^+`, `H_{III,⋆}^B` to `H_{III,⋆}^A`, and `G_{II,⋆}` to
   `H_{II,⋆}^+`.
4. Stabilization and limits as `α → +∞` or `β → +∞` for `H_{III,⋆}^B`, `G_{II,⋆}`, and `G_{I,⋆}`.
5. The sign-conjugated generalized box-ball local map `bbsLocalMap` associated with `H_{III,⋆}^B`,
   its reversible Yang--Baxter property on `ℤ × ℤ`, and its bijective invariance on the finite
   capacity grid `{0, …, a} × {0, …, b}` for all `a, b ∈ ℕ`.

## Main declarations

* `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIPlusTrop`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_gITrop`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIIPlusTrop`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_gIITrop`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIIIATrop`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIIIBTrop`,
  `Papers.arxiv_2504_21359.ultraDiscretized_quadrirational_reversibleYangBaxter`
* `Papers.arxiv_2504_21359.fExpHomeomorph`, `Papers.arxiv_2504_21359.bijective_fExpMap`
* `Papers.arxiv_2504_21359.tropInvTheta`, `Papers.arxiv_2504_21359.tropInvThetaHomeomorph`,
  `Papers.arxiv_2504_21359.tropInvThetaMeasurableEquiv`, `Papers.arxiv_2504_21359.tropTheta`,
  `Papers.arxiv_2504_21359.tropThetaHomeomorph`,
  `Papers.arxiv_2504_21359.tropThetaMeasurableEquiv`
* `Papers.arxiv_2504_21359.gITrop_eq_conj_hIPlusTrop`,
  `Papers.arxiv_2504_21359.hIIIBTrop_eq_conj_hIIIATrop`,
  `Papers.arxiv_2504_21359.gIITrop_eq_conj_hIIPlusTrop`
* `Papers.arxiv_2504_21359.tendsto_hIIIBTrop_left_atTop`,
  `Papers.arxiv_2504_21359.tendsto_hIIIBTrop_right_atTop`,
  `Papers.arxiv_2504_21359.tendsto_gIITrop_left_atTop`,
  `Papers.arxiv_2504_21359.tendsto_gIITrop_right_atTop`,
  `Papers.arxiv_2504_21359.tendsto_gITrop_left_atTop`,
  `Papers.arxiv_2504_21359.tendsto_gITrop_right_atTop`
* `Papers.arxiv_2504_21359.bbsLocalMap`,
  `Papers.arxiv_2504_21359.neg_hIIIBTrop_neg_intCast`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_bbsLocalMap`,
  `Papers.arxiv_2504_21359.bbsLocalMap_mem_Icc`,
  `Papers.arxiv_2504_21359.bijOn_bbsLocalMap_Icc`

## Source correspondence

* `sigma25-084.tex`:
  Section 2.2 (Theorem 2.12 `\label{thm:ZT quad maps}` lines 376--389; Remark 2.13 lines 418--420;
  Remark 2.15 `\label{rem:bbs}` lines 431--434; tropical counterparts of lines 297 and 310--324),
  Section 3.3 (Remark 3.12 change-of-variables note, lines 720--722).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Filter MeasureTheory Set Topology

/-! ### 1. Reversible Yang--Baxter property for ultra-discretized quadrirational families -/

/-- `H_{I,⋆}^+` is a reversible Yang--Baxter family on `ℝ × ℝ`. -/
theorem isReversibleYangBaxter_hIPlusTrop : IsReversibleYangBaxter hIPlusTrop := by
  rw [hIPlusTrop_def]
  apply isReversibleYangBaxter_tropParamPair
  rw [← hIPlusMap_def]
  exact isReversibleYangBaxter_hIPlusMap

/-- `G_{I,⋆}` is a reversible Yang--Baxter family on `ℝ × ℝ`. -/
theorem isReversibleYangBaxter_gITrop : IsReversibleYangBaxter gITrop := by
  rw [gITrop_def]
  apply isReversibleYangBaxter_tropParamPair
  rw [← gIMap_eq_evalParamPair]
  exact isReversibleYangBaxter_gIMap

/-- `H_{II,⋆}^+` is a reversible Yang--Baxter family on `ℝ × ℝ`. -/
theorem isReversibleYangBaxter_hIIPlusTrop : IsReversibleYangBaxter hIIPlusTrop := by
  rw [hIIPlusTrop_def]
  apply isReversibleYangBaxter_tropParamPair
  rw [← hIIPlusMap_def]
  exact isReversibleYangBaxter_hIIPlusMap

/-- `G_{II,⋆}` is a reversible Yang--Baxter family on `ℝ × ℝ`. -/
theorem isReversibleYangBaxter_gIITrop : IsReversibleYangBaxter gIITrop := by
  rw [gIITrop_def]
  apply isReversibleYangBaxter_tropParamPair
  rw [← gIIMap_eq_evalParamPair]
  exact isReversibleYangBaxter_gIIMap

/-- `H_{III,⋆}^A` is a reversible Yang--Baxter family on `ℝ × ℝ`. -/
theorem isReversibleYangBaxter_hIIIATrop : IsReversibleYangBaxter hIIIATrop := by
  rw [hIIIATrop_def]
  apply isReversibleYangBaxter_tropParamPair
  rw [← hIIIAMap_def]
  exact isReversibleYangBaxter_hIIIAMap

/-- `H_{III,⋆}^B` is a reversible Yang--Baxter family on `ℝ × ℝ`. -/
theorem isReversibleYangBaxter_hIIIBTrop : IsReversibleYangBaxter hIIIBTrop := by
  rw [hIIIBTrop_def]
  apply isReversibleYangBaxter_tropParamPair
  rw [← hIIIBMap_def]
  exact isReversibleYangBaxter_hIIIBMap

/-- All six ultra-discretized quadrirational families `H_{I,⋆}^+`, `G_{I,⋆}`, `H_{II,⋆}^+`,
`G_{II,⋆}`, `H_{III,⋆}^A`, and `H_{III,⋆}^B` satisfy the parametrized Yang--Baxter property on
`ℝ × ℝ` and are reversible. -/
theorem ultraDiscretized_quadrirational_reversibleYangBaxter :
    IsReversibleYangBaxter hIPlusTrop ∧
      IsReversibleYangBaxter gITrop ∧
      IsReversibleYangBaxter hIIPlusTrop ∧
      IsReversibleYangBaxter gIITrop ∧
      IsReversibleYangBaxter hIIIATrop ∧
      IsReversibleYangBaxter hIIIBTrop :=
  ⟨isReversibleYangBaxter_hIPlusTrop,
    isReversibleYangBaxter_gITrop,
    isReversibleYangBaxter_hIIPlusTrop,
    isReversibleYangBaxter_gIITrop,
    isReversibleYangBaxter_hIIIATrop,
    isReversibleYangBaxter_hIIIBTrop⟩

/-! ### 2. Continuity, measurability, and bijectivity on `ℝ × ℝ` -/

/-- Continuity of `H_{I,⋆}^{+,α,β}` on `ℝ × ℝ`. -/
theorem continuous_hIPlusTrop (α β : ℝ) : Continuous (hIPlusTrop α β) := by
  rw [hIPlusTrop_def]
  exact continuous_tropParamPair hIPlusRat α β

/-- Continuity of `G_{I,⋆}^{α,β}` on `ℝ × ℝ`. -/
theorem continuous_gITrop (α β : ℝ) : Continuous (gITrop α β) := by
  rw [gITrop_def]
  exact continuous_tropParamPair gIRat α β

/-- Continuity of `H_{II,⋆}^{+,α,β}` on `ℝ × ℝ`. -/
theorem continuous_hIIPlusTrop (α β : ℝ) : Continuous (hIIPlusTrop α β) := by
  rw [hIIPlusTrop_def]
  exact continuous_tropParamPair hIIPlusRat α β

/-- Continuity of `G_{II,⋆}^{α,β}` on `ℝ × ℝ`. -/
theorem continuous_gIITrop (α β : ℝ) : Continuous (gIITrop α β) := by
  rw [gIITrop_def]
  exact continuous_tropParamPair gIIRat α β

/-- Continuity of `H_{III,⋆}^{A,α,β}` on `ℝ × ℝ`. -/
theorem continuous_hIIIATrop (α β : ℝ) : Continuous (hIIIATrop α β) := by
  rw [hIIIATrop_def]
  exact continuous_tropParamPair hIIIARat α β

/-- Continuity of `H_{III,⋆}^{B,α,β}` on `ℝ × ℝ`. -/
theorem continuous_hIIIBTrop (α β : ℝ) : Continuous (hIIIBTrop α β) := by
  rw [hIIIBTrop_def]
  exact continuous_tropParamPair hIIIBRat α β

/-- Borel measurability of `H_{I,⋆}^{+,α,β}` on `ℝ × ℝ`. -/
theorem measurable_hIPlusTrop (α β : ℝ) : Measurable (hIPlusTrop α β) :=
  (continuous_hIPlusTrop α β).measurable

/-- Borel measurability of `G_{I,⋆}^{α,β}` on `ℝ × ℝ`. -/
theorem measurable_gITrop (α β : ℝ) : Measurable (gITrop α β) :=
  (continuous_gITrop α β).measurable

/-- Borel measurability of `H_{II,⋆}^{+,α,β}` on `ℝ × ℝ`. -/
theorem measurable_hIIPlusTrop (α β : ℝ) : Measurable (hIIPlusTrop α β) :=
  (continuous_hIIPlusTrop α β).measurable

/-- Borel measurability of `G_{II,⋆}^{α,β}` on `ℝ × ℝ`. -/
theorem measurable_gIITrop (α β : ℝ) : Measurable (gIITrop α β) :=
  (continuous_gIITrop α β).measurable

/-- Borel measurability of `H_{III,⋆}^{A,α,β}` on `ℝ × ℝ`. -/
theorem measurable_hIIIATrop (α β : ℝ) : Measurable (hIIIATrop α β) :=
  (continuous_hIIIATrop α β).measurable

/-- Borel measurability of `H_{III,⋆}^{B,α,β}` on `ℝ × ℝ`. -/
theorem measurable_hIIIBTrop (α β : ℝ) : Measurable (hIIIBTrop α β) :=
  (continuous_hIIIBTrop α β).measurable

/-- Bijectivity of `H_{I,⋆}^{+,α,β}` on `ℝ × ℝ`. -/
theorem bijective_hIPlusTrop (α β : ℝ) : Function.Bijective (hIPlusTrop α β) :=
  ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIPlusTrop).2.bijective α β

/-- Bijectivity of `G_{I,⋆}^{α,β}` on `ℝ × ℝ`. -/
theorem bijective_gITrop (α β : ℝ) : Function.Bijective (gITrop α β) :=
  ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_gITrop).2.bijective α β

/-- Bijectivity of `H_{II,⋆}^{+,α,β}` on `ℝ × ℝ`. -/
theorem bijective_hIIPlusTrop (α β : ℝ) : Function.Bijective (hIIPlusTrop α β) :=
  ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIPlusTrop).2.bijective α β

/-- Bijectivity of `G_{II,⋆}^{α,β}` on `ℝ × ℝ`. -/
theorem bijective_gIITrop (α β : ℝ) : Function.Bijective (gIITrop α β) :=
  ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_gIITrop).2.bijective α β

/-- Bijectivity of `H_{III,⋆}^{A,α,β}` on `ℝ × ℝ`. -/
theorem bijective_hIIIATrop (α β : ℝ) : Function.Bijective (hIIIATrop α β) :=
  ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIIATrop).2.bijective α β

/-- Bijectivity of `H_{III,⋆}^{B,α,β}` on `ℝ × ℝ`. -/
theorem bijective_hIIIBTrop (α β : ℝ) : Function.Bijective (hIIIBTrop α β) :=
  ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIIBTrop).2.bijective α β

/-- Continuity of the ultra-discretized Gamma / exponential map `F_Exp(x, y) = (min x y, x - y)`. -/
theorem continuous_fExpMap : Continuous fExpMap := by
  rw [← tropPair2_fGaRat]
  exact continuous_tropPair2 fGaRat

/-- Borel measurability of `F_Exp` on `ℝ × ℝ`. -/
theorem measurable_fExpMap : Measurable fExpMap :=
  continuous_fExpMap.measurable

/-- Homeomorphism `(ℝ × ℝ) ≃ₜ (ℝ × ℝ)` induced by `F_Exp(x, y) = (min x y, x - y)` with explicit
inverse `(u, v) ↦ (u + max v 0, u + max (-v) 0)`. -/
def fExpHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := fExpMap
  invFun p := (p.1 + max p.2 0, p.1 + max (-p.2) 0)
  left_inv := fun ⟨x, y⟩ ↦ by
    simp only [fExpMap_apply]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith)]
      exact Prod.ext (by ring) (by ring)
    · rw [min_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]
      exact Prod.ext (by ring) (by ring)
  right_inv := fun ⟨u, v⟩ ↦ by
    simp only [fExpMap_apply]
    rcases le_total v 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), add_zero, min_eq_left (by linarith)]
      exact Prod.ext (by ring) (by ring)
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, min_eq_right (by linarith)]
      exact Prod.ext (by ring) (by ring)
  continuous_toFun := continuous_fExpMap
  continuous_invFun :=
    (continuous_fst.add (continuous_snd.max continuous_const)).prodMk
      (continuous_fst.add (continuous_snd.neg.max continuous_const))

@[simp] theorem fExpHomeomorph_apply (p : ℝ × ℝ) : fExpHomeomorph p = fExpMap p := by rfl

@[simp] theorem fExpHomeomorph_symm_apply (p : ℝ × ℝ) :
    fExpHomeomorph.symm p = (p.1 + max p.2 0, p.1 + max (-p.2) 0) := by rfl

/-- Bijectivity of `F_Exp` on `ℝ × ℝ`. -/
theorem bijective_fExpMap : Function.Bijective fExpMap :=
  fExpHomeomorph.bijective

/-! ### 3. Tropical change-of-variables maps and conjugation identities -/

/-- Tropical involution `x ↦ -α - x` on `ℝ`, the min-plus ultra-discretization of
`I ∘ θ_α : x ↦ (α x)⁻¹`. -/
def tropInvTheta (α x : ℝ) : ℝ := -α - x

theorem tropInvTheta_def (α : ℝ) : tropInvTheta α = fun x ↦ -α - x := by rfl

@[simp] theorem tropInvTheta_apply (α x : ℝ) : tropInvTheta α x = -α - x := by rfl

/-- Applying `tropInvTheta α` twice returns the input point `x`. -/
theorem tropInvTheta_tropInvTheta (α x : ℝ) :
    tropInvTheta α (tropInvTheta α x) = x := by
  simp [tropInvTheta_apply]

/-- `tropInvTheta α` is an involution on `ℝ`. -/
theorem involutive_tropInvTheta (α : ℝ) : Function.Involutive (tropInvTheta α) :=
  tropInvTheta_tropInvTheta α

/-- Continuity of `tropInvTheta α`. -/
theorem continuous_tropInvTheta (α : ℝ) : Continuous (tropInvTheta α) := by
  rw [tropInvTheta_def]
  exact continuous_const.sub continuous_id

/-- Borel measurability of `tropInvTheta α`. -/
theorem measurable_tropInvTheta (α : ℝ) : Measurable (tropInvTheta α) :=
  (continuous_tropInvTheta α).measurable

/-- Bijectivity of `tropInvTheta α`. -/
theorem bijective_tropInvTheta (α : ℝ) : Function.Bijective (tropInvTheta α) :=
  (involutive_tropInvTheta α).bijective

/-- Bundled homeomorphism `x ↦ -α - x` on `ℝ`. -/
def tropInvThetaHomeomorph (α : ℝ) : ℝ ≃ₜ ℝ where
  toFun := tropInvTheta α
  invFun := tropInvTheta α
  left_inv := involutive_tropInvTheta α
  right_inv := involutive_tropInvTheta α
  continuous_toFun := continuous_tropInvTheta α
  continuous_invFun := continuous_tropInvTheta α

@[simp] theorem tropInvThetaHomeomorph_apply (α x : ℝ) :
    tropInvThetaHomeomorph α x = tropInvTheta α x := by rfl

@[simp] theorem tropInvThetaHomeomorph_symm_apply (α x : ℝ) :
    (tropInvThetaHomeomorph α).symm x = tropInvTheta α x := by rfl

/-- Bundled measurable equivalence `x ↦ -α - x` on `ℝ`. -/
def tropInvThetaMeasurableEquiv (α : ℝ) : ℝ ≃ᵐ ℝ :=
  (tropInvThetaHomeomorph α).toMeasurableEquiv

@[simp] theorem tropInvThetaMeasurableEquiv_apply (α x : ℝ) :
    tropInvThetaMeasurableEquiv α x = tropInvTheta α x := by rfl

@[simp] theorem tropInvThetaMeasurableEquiv_symm_apply (α x : ℝ) :
    (tropInvThetaMeasurableEquiv α).symm x = tropInvTheta α x := by rfl

/-- Tropical translation `x ↦ α + x` on `ℝ`, the min-plus ultra-discretization of
`θ_α : x ↦ α x`. -/
def tropTheta (α x : ℝ) : ℝ := α + x

theorem tropTheta_def (α : ℝ) : tropTheta α = fun x ↦ α + x := by rfl

@[simp] theorem tropTheta_apply (α x : ℝ) : tropTheta α x = α + x := by rfl

/-- Left-inverse identity `tropTheta (-α) (tropTheta α x) = x`. -/
theorem tropTheta_neg_apply (α x : ℝ) : tropTheta (-α) (tropTheta α x) = x := by
  simp [tropTheta_apply]

/-- Right-inverse identity `tropTheta α (tropTheta (-α) x) = x`. -/
theorem tropTheta_apply_neg (α x : ℝ) : tropTheta α (tropTheta (-α) x) = x := by
  simp [tropTheta_apply]

/-- Continuity of `tropTheta α`. -/
theorem continuous_tropTheta (α : ℝ) : Continuous (tropTheta α) := by
  rw [tropTheta_def]
  exact continuous_const.add continuous_id

/-- Borel measurability of `tropTheta α`. -/
theorem measurable_tropTheta (α : ℝ) : Measurable (tropTheta α) :=
  (continuous_tropTheta α).measurable

/-- Bundled homeomorphism `x ↦ α + x` on `ℝ` with inverse `tropTheta (-α)`. -/
def tropThetaHomeomorph (α : ℝ) : ℝ ≃ₜ ℝ where
  toFun := tropTheta α
  invFun := tropTheta (-α)
  left_inv := tropTheta_neg_apply α
  right_inv := tropTheta_apply_neg α
  continuous_toFun := continuous_tropTheta α
  continuous_invFun := continuous_tropTheta (-α)

@[simp] theorem tropThetaHomeomorph_apply (α x : ℝ) :
    tropThetaHomeomorph α x = tropTheta α x := by rfl

@[simp] theorem tropThetaHomeomorph_symm_apply (α x : ℝ) :
    (tropThetaHomeomorph α).symm x = tropTheta (-α) x := by rfl

/-- Bijectivity of `tropTheta α`. -/
theorem bijective_tropTheta (α : ℝ) : Function.Bijective (tropTheta α) :=
  (tropThetaHomeomorph α).bijective

/-- Bundled measurable equivalence `x ↦ α + x` on `ℝ` with inverse `tropTheta (-α)`. -/
def tropThetaMeasurableEquiv (α : ℝ) : ℝ ≃ᵐ ℝ :=
  (tropThetaHomeomorph α).toMeasurableEquiv

@[simp] theorem tropThetaMeasurableEquiv_apply (α x : ℝ) :
    tropThetaMeasurableEquiv α x = tropTheta α x := by rfl

@[simp] theorem tropThetaMeasurableEquiv_symm_apply (α x : ℝ) :
    (tropThetaMeasurableEquiv α).symm x = tropTheta (-α) x := by rfl

private theorem add_min_eq (c a b : ℝ) : c + min a b = min (c + a) (c + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]

/-- Tropical change-of-variables conjugation expressing `G_{I,⋆}^{α,β}` in terms of
`H_{I,⋆}^{+,α,β}` via `tropInvTheta α` and `tropInvTheta β`. -/
theorem gITrop_eq_conj_hIPlusTrop (α β : ℝ) :
    gITrop α β =
      Prod.map (tropInvTheta α) id ∘ hIPlusTrop α β ∘ Prod.map id (tropInvTheta β) := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq, tropInvTheta_apply, hIPlusTrop_apply,
    gITrop_apply]
  have hm1 : y + min (min (min β (α + x)) (β + (-β - y))) (α + β + x + (-β - y)) =
      min (min (min 0 (α + x)) (β + y)) (α + x + y) := by
    rw [add_min_eq, add_min_eq, add_min_eq]
    have h1 : y + (β + (-β - y)) = 0 := by ring
    have h2 : y + (α + β + x + (-β - y)) = α + x := by ring
    have h3 : y + β = β + y := by ring
    have h4 : y + (α + x) = α + x + y := by ring
    rw [h1, h2, h3, h4]
    ac_rfl
  have hm2 : (β + y) + min (min (min 0 x) (-β - y)) (β + x + (-β - y)) =
      min (min (min 0 (β + x)) (β + y)) (β + x + y) := by
    rw [add_min_eq, add_min_eq, add_min_eq]
    have h1 : β + y + 0 = β + y := by ring
    have h2 : β + y + x = β + x + y := by ring
    have h3 : β + y + (-β - y) = 0 := by ring
    have h4 : β + y + (β + x + (-β - y)) = β + x := by ring
    rw [h1, h2, h3, h4]
    ac_rfl
  have hm3 : y + min (min (min α (α + x)) (β + (-β - y))) (α + β + x + (-β - y)) =
      min (min (min 0 (α + x)) (α + y)) (α + x + y) := by
    rw [add_min_eq, add_min_eq, add_min_eq]
    have h1 : y + (β + (-β - y)) = 0 := by ring
    have h2 : y + (α + β + x + (-β - y)) = α + x := by ring
    have h3 : y + α = α + y := by ring
    have h4 : y + (α + x) = α + x + y := by ring
    rw [h1, h2, h3, h4]
    ac_rfl
  have hm4 : (β + y) + min (min (min 0 x) (-β - y)) (α + x + (-β - y)) =
      min (min (min 0 (α + x)) (β + y)) (β + x + y) := by
    rw [add_min_eq, add_min_eq, add_min_eq]
    have h1 : β + y + 0 = β + y := by ring
    have h2 : β + y + x = β + x + y := by ring
    have h3 : β + y + (-β - y) = 0 := by ring
    have h4 : β + y + (α + x + (-β - y)) = α + x := by ring
    rw [h1, h2, h3, h4]
    ac_rfl
  exact Prod.ext (by linarith) (by linarith)

/-- Tropical change-of-variables conjugation expressing `H_{III,⋆}^{B,α,β}` in terms of
`H_{III,⋆}^{A,α,β}` via `tropInvTheta α` and `tropInvTheta β`. -/
theorem hIIIBTrop_eq_conj_hIIIATrop (α β : ℝ) :
    hIIIBTrop α β =
      Prod.map (tropInvTheta α) id ∘ hIIIATrop α β ∘ Prod.map id (tropInvTheta β) := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq, tropInvTheta_apply, hIIIATrop_apply,
    hIIIBTrop_apply]
  have hm1 : y + min (α + x) (β + (-β - y)) = min 0 (α + x + y) := by
    rw [add_min_eq]
    have h1 : y + (α + x) = α + x + y := by ring
    have h2 : y + (β + (-β - y)) = 0 := by ring
    rw [h1, h2, min_comm]
  have hm2 : (β + y) + min x (-β - y) = min 0 (β + x + y) := by
    rw [add_min_eq]
    have h1 : β + y + x = β + x + y := by ring
    have h2 : β + y + (-β - y) = 0 := by ring
    rw [h1, h2, min_comm]
  exact Prod.ext (by linarith) (by linarith)

/-- Tropical change-of-variables conjugation expressing `G_{II,⋆}^{α,β}` in terms of
`H_{II,⋆}^{+,-α,-β}` via `tropTheta α` and `tropTheta β`. -/
theorem gIITrop_eq_conj_hIIPlusTrop (α β : ℝ) :
    gIITrop α β =
      Prod.map (tropTheta (-α)) (tropTheta (-β)) ∘
        hIIPlusTrop (-α) (-β) ∘
        Prod.map (tropTheta α) (tropTheta β) := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.map_apply, tropTheta_apply, hIIPlusTrop_apply,
    gIITrop_apply]
  have hm1 : β + min (min (-β) (-α + (α + x))) (-β + (β + y)) =
      min (min 0 (β + x)) (β + y) := by
    rw [add_min_eq, add_min_eq]
    ring_nf
  have hm2 : α + min (min (-α) (-α + (α + x))) (-β + (β + y)) =
      min (min 0 (α + x)) (α + y) := by
    rw [add_min_eq, add_min_eq]
    ring_nf
  exact Prod.ext (by linarith) (by linarith)

/-! ### 4. Infinite-parameter stabilization and limits (`α → +∞` and `β → +∞`) -/

/-- For `α ≥ -(x + y)`, `hIIIBTrop α β (x, y)` stabilizes to
`(y + min 0 (β + x + y), x - min 0 (β + x + y))`. -/
theorem hIIIBTrop_eq_of_neg_add_le_left {α β x y : ℝ} (hα : -(x + y) ≤ α) :
    hIIIBTrop α β (x, y) = (y + min 0 (β + x + y), x - min 0 (β + x + y)) := by
  rw [hIIIBTrop_apply, min_eq_left (by linarith : (0 : ℝ) ≤ α + x + y)]
  exact Prod.ext (by ring) (by ring)

/-- Limit of `hIIIBTrop α β (x, y)` as `α → +∞`. -/
theorem tendsto_hIIIBTrop_left_atTop (β x y : ℝ) :
    Tendsto (fun α ↦ hIIIBTrop α β (x, y)) atTop
      (𝓝 (y + min 0 (β + x + y), x - min 0 (β + x + y))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (-(x + y))] with α hα
  exact (hIIIBTrop_eq_of_neg_add_le_left hα).symm

/-- Limit of `hIIIBTrop α β (x, y)` as `β → +∞`. -/
theorem tendsto_hIIIBTrop_right_atTop (α x y : ℝ) :
    Tendsto (fun β ↦ hIIIBTrop α β (x, y)) atTop
      (𝓝 (y - min 0 (α + x + y), x + min 0 (α + x + y))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (-(x + y))] with β (hβ : -(x + y) ≤ β)
  rw [hIIIBTrop_apply, min_eq_left (by linarith : (0 : ℝ) ≤ β + x + y)]
  exact Prod.ext (by ring) (by ring)

/-- For `α ≥ max (-x) (-y)`, `gIITrop α β (x, y)` stabilizes to
`(y + min 0 (min (β + x) (β + y)) - min 0 (β + y), x - min 0 (β + y))`. -/
theorem gIITrop_eq_of_max_neg_le_left {α β x y : ℝ} (hα : max (-x) (-y) ≤ α) :
    gIITrop α β (x, y) =
      (y + min 0 (min (β + x) (β + y)) - min 0 (β + y), x - min 0 (β + y)) := by
  have hx : (0 : ℝ) ≤ α + x := by linarith [le_max_left (-x) (-y)]
  have hy : (0 : ℝ) ≤ α + y := by linarith [le_max_right (-x) (-y)]
  rw [gIITrop_apply, min_eq_left hx, min_eq_left hy, min_assoc]
  exact Prod.ext (by ring) (by ring)

/-- Limit of `gIITrop α β (x, y)` as `α → +∞`. -/
theorem tendsto_gIITrop_left_atTop (β x y : ℝ) :
    Tendsto (fun α ↦ gIITrop α β (x, y)) atTop
      (𝓝 (y + min 0 (min (β + x) (β + y)) - min 0 (β + y), x - min 0 (β + y))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (max (-x) (-y))] with α hα
  exact (gIITrop_eq_of_max_neg_le_left hα).symm

/-- Limit of `gIITrop α β (x, y)` as `β → +∞`. -/
theorem tendsto_gIITrop_right_atTop (α x y : ℝ) :
    Tendsto (fun β ↦ gIITrop α β (x, y)) atTop
      (𝓝 (y - min 0 (α + x), x + min 0 (min (α + x) (α + y)) - min 0 (α + x))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (max (-x) (-y))] with β (hβ : max (-x) (-y) ≤ β)
  have hx : (0 : ℝ) ≤ β + x := by linarith [le_max_left (-x) (-y)]
  have hy : (0 : ℝ) ≤ β + y := by linarith [le_max_right (-x) (-y)]
  have hmin : min (min 0 (α + x)) (β + y) = min 0 (α + x) :=
    min_eq_left ((min_le_left 0 (α + x)).trans hy)
  rw [gIITrop_apply, min_eq_left hx, min_eq_left hy, hmin, min_assoc]
  exact Prod.ext (by ring) (by ring)

/-- For `α ≥ max (-x) (max (-y) (-(x + y)))`, `gITrop α β (x, y)` stabilizes to
`(y + min 0 (min (β + x) (min (β + y) (β + x + y))) - min 0 (β + y),`
` x - min 0 (min (β + y) (β + x + y)))`. -/
theorem gITrop_eq_of_max_neg_le_left {α β x y : ℝ}
    (hα : max (-x) (max (-y) (-(x + y))) ≤ α) :
    gITrop α β (x, y) =
      (y + min 0 (min (β + x) (min (β + y) (β + x + y))) - min 0 (β + y),
       x - min 0 (min (β + y) (β + x + y))) := by
  have hx : (0 : ℝ) ≤ α + x := by linarith [le_max_left (-x) (max (-y) (-(x + y)))]
  have hrest : max (-y) (-(x + y)) ≤ α := (le_max_right _ _).trans hα
  have hy : (0 : ℝ) ≤ α + y := by linarith [le_max_left (-y) (-(x + y))]
  have hxy : (0 : ℝ) ≤ α + x + y := by linarith [le_max_right (-y) (-(x + y))]
  have hm1 : min (min 0 (β + y)) (α + x + y) = min 0 (β + y) :=
    min_eq_left ((min_le_left 0 (β + y)).trans hxy)
  rw [gITrop_apply, min_eq_left hx, min_eq_left hy, min_eq_left hxy, hm1]
  have ha1 : min (min (min 0 (β + x)) (β + y)) (β + x + y) =
      min 0 (min (β + x) (min (β + y) (β + x + y))) := by simp [min_assoc]
  have ha2 : min (min 0 (β + y)) (β + x + y) = min 0 (min (β + y) (β + x + y)) := min_assoc _ _ _
  rw [ha1, ha2]
  exact Prod.ext (by ring) (by ring)

/-- Limit of `gITrop α β (x, y)` as `α → +∞`. -/
theorem tendsto_gITrop_left_atTop (β x y : ℝ) :
    Tendsto (fun α ↦ gITrop α β (x, y)) atTop
      (𝓝 (y + min 0 (min (β + x) (min (β + y) (β + x + y))) - min 0 (β + y),
        x - min 0 (min (β + y) (β + x + y)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (max (-x) (max (-y) (-(x + y))))] with α hα
  exact (gITrop_eq_of_max_neg_le_left hα).symm

/-- Limit of `gITrop α β (x, y)` as `β → +∞`. -/
theorem tendsto_gITrop_right_atTop (α x y : ℝ) :
    Tendsto (fun β ↦ gITrop α β (x, y)) atTop
      (𝓝 (y - min 0 (min (α + x) (α + x + y)),
        x + min 0 (min (α + x) (min (α + y) (α + x + y))) - min 0 (α + x))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (max (-x) (max (-y) (-(x + y))))] with β
    (hβ : max (-x) (max (-y) (-(x + y))) ≤ β)
  have hx : (0 : ℝ) ≤ β + x := by linarith [le_max_left (-x) (max (-y) (-(x + y)))]
  have hrest : max (-y) (-(x + y)) ≤ β := (le_max_right _ _).trans hβ
  have hy : (0 : ℝ) ≤ β + y := by linarith [le_max_left (-y) (-(x + y))]
  have hxy : (0 : ℝ) ≤ β + x + y := by linarith [le_max_right (-y) (-(x + y))]
  have hm1 : min (min 0 (α + x)) (β + y) = min 0 (α + x) :=
    min_eq_left ((min_le_left 0 (α + x)).trans hy)
  have hm2 : min (min 0 (α + x)) (β + x + y) = min 0 (α + x) :=
    min_eq_left ((min_le_left 0 (α + x)).trans hxy)
  rw [gITrop_apply, min_eq_left hx, min_eq_left hy, min_eq_left hxy, hm1, hm2]
  have ha1 : min (min 0 (α + x)) (α + x + y) = min 0 (min (α + x) (α + x + y)) := min_assoc _ _ _
  have ha2 : min (min (min 0 (α + x)) (α + y)) (α + x + y) =
      min 0 (min (α + x) (min (α + y) (α + x + y))) := by simp [min_assoc]
  rw [ha1, ha2]
  exact Prod.ext (by ring) (by ring)

/-! ### 5. Generalized box-ball local map `BBS(a, b)` on `{0, …, a} × {0, …, b}` -/

/-- Sign-conjugated integer ultra-discrete KdV / generalized box-ball local map `BBS(a, b)` with
box capacity `a` and carrier capacity `b`. -/
def bbsLocalMap (a b : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2 + min (a : ℤ) (p.1 + p.2) - min (b : ℤ) (p.1 + p.2),
   p.1 + min (b : ℤ) (p.1 + p.2) - min (a : ℤ) (p.1 + p.2))

theorem bbsLocalMap_def (a b : ℕ) :
    bbsLocalMap a b = fun p : ℤ × ℤ ↦
      (p.2 + min (a : ℤ) (p.1 + p.2) - min (b : ℤ) (p.1 + p.2),
       p.1 + min (b : ℤ) (p.1 + p.2) - min (a : ℤ) (p.1 + p.2)) := by rfl

@[simp] theorem bbsLocalMap_apply (a b : ℕ) (x y : ℤ) :
    bbsLocalMap a b (x, y) =
      (y + min (a : ℤ) (x + y) - min (b : ℤ) (x + y),
       x + min (b : ℤ) (x + y) - min (a : ℤ) (x + y)) := by rfl

/-- Exact sign-change relation between `hIIIBTrop (a : ℝ) (b : ℝ)` and `bbsLocalMap a b`:
`-(hIIIBTrop a b (-x, -y)) = bbsLocalMap a b (x, y)`. -/
theorem neg_hIIIBTrop_neg_intCast (a b : ℕ) (x y : ℤ) :
    -(hIIIBTrop (a : ℝ) (b : ℝ) (-(x : ℝ), -(y : ℝ))) =
      (((bbsLocalMap a b (x, y)).1 : ℝ), ((bbsLocalMap a b (x, y)).2 : ℝ)) := by
  rw [hIIIBTrop_apply, bbsLocalMap_apply, Prod.neg_mk]
  push_cast
  have hb : (x + y : ℝ) + min 0 ((b : ℝ) + -(x : ℝ) + -(y : ℝ)) =
      min (b : ℝ) (x + y) := by
    rw [add_min_eq]
    have h1 : (x + y : ℝ) + 0 = x + y := by ring
    have h2 : (x + y : ℝ) + ((b : ℝ) + -(x : ℝ) + -(y : ℝ)) = b := by ring
    rw [h1, h2, min_comm]
  have ha : (x + y : ℝ) + min 0 ((a : ℝ) + -(x : ℝ) + -(y : ℝ)) =
      min (a : ℝ) (x + y) := by
    rw [add_min_eq]
    have h1 : (x + y : ℝ) + 0 = x + y := by ring
    have h2 : (x + y : ℝ) + ((a : ℝ) + -(x : ℝ) + -(y : ℝ)) = a := by ring
    rw [h1, h2, min_comm]
  exact Prod.ext (by linarith) (by linarith)

private theorem hIIIBTrop_neg_intCast (a b : ℕ) (x y : ℤ) :
    hIIIBTrop (a : ℝ) (b : ℝ) (-(x : ℝ), -(y : ℝ)) =
      (-(((bbsLocalMap a b (x, y)).1 : ℝ)), -(((bbsLocalMap a b (x, y)).2 : ℝ))) := by
  have h := congrArg Neg.neg (neg_hIIIBTrop_neg_intCast a b x y)
  simpa only [neg_neg, Prod.neg_mk] using h

/-- `bbsLocalMap` is a reversible Yang--Baxter family on `ℤ × ℤ` parametrized by `ℕ`. -/
theorem isReversibleYangBaxter_bbsLocalMap : IsReversibleYangBaxter bbsLocalMap := by
  let ι : ℤ → ℝ := fun z ↦ -(z : ℝ)
  have hι_inj : Function.Injective ι := fun u v h ↦ Int.cast_injective (neg_inj.mp h)
  have hcomm : ∀ a b (p : ℤ × ℤ),
      Prod.map ι ι (bbsLocalMap a b p) = hIIIBTrop (a : ℝ) (b : ℝ) (Prod.map ι ι p) :=
    fun a b ⟨x, y⟩ ↦ (hIIIBTrop_neg_intCast a b x y).symm
  rcases (isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIIBTrop with ⟨hYB, hRev⟩
  rw [isReversibleYangBaxter_iff]
  refine ⟨(isParamYangBaxter_iff _).mpr fun a b c ↦ ?_,
    (isReversibleParam_iff _).mpr fun a b ↦ ?_⟩
  · funext ⟨x, y, z⟩
    apply hι_inj.prodMap (hι_inj.prodMap hι_inj)
    have hm12 : ∀ t : ℤ × ℤ × ℤ,
        Prod.map ι (Prod.map ι ι) (YangBaxter.map12 (bbsLocalMap a b) t) =
          YangBaxter.map12 (hIIIBTrop (a : ℝ) (b : ℝ)) (Prod.map ι (Prod.map ι ι) t) := by
      rintro ⟨u, v, w⟩
      have hc := (hIIIBTrop_neg_intCast a b u v).symm
      simp only [YangBaxter.map12_apply, Prod.map_apply]
      exact Prod.ext (congrArg (fun p : ℝ × ℝ ↦ p.1) hc)
        (Prod.ext (congrArg (fun p : ℝ × ℝ ↦ p.2) hc) rfl)
    have hm13 : ∀ t : ℤ × ℤ × ℤ,
        Prod.map ι (Prod.map ι ι) (YangBaxter.map13 (bbsLocalMap a c) t) =
          YangBaxter.map13 (hIIIBTrop (a : ℝ) (c : ℝ)) (Prod.map ι (Prod.map ι ι) t) := by
      rintro ⟨u, v, w⟩
      have hc := (hIIIBTrop_neg_intCast a c u w).symm
      have hc1 : ι (bbsLocalMap a c (u, w)).1 = (hIIIBTrop (a : ℝ) (c : ℝ) (ι u, ι w)).1 :=
        congrArg Prod.fst hc
      have hc2 : ι (bbsLocalMap a c (u, w)).2 = (hIIIBTrop (a : ℝ) (c : ℝ) (ι u, ι w)).2 :=
        congrArg Prod.snd hc
      simp only [YangBaxter.map13_apply, Prod.map_apply]
      exact Prod.ext hc1 (Prod.ext rfl hc2)
    have hm23 : ∀ t : ℤ × ℤ × ℤ,
        Prod.map ι (Prod.map ι ι) (YangBaxter.map23 (bbsLocalMap b c) t) =
          YangBaxter.map23 (hIIIBTrop (b : ℝ) (c : ℝ)) (Prod.map ι (Prod.map ι ι) t) := by
      rintro ⟨u, v, w⟩
      have hc := hcomm b c (v, w)
      simp only [YangBaxter.map23_apply, Prod.map_apply] at hc ⊢
      exact Prod.ext rfl hc
    have hEq :=
      congr_fun ((isParamYangBaxter_iff _).mp hYB (a : ℝ) (b : ℝ) (c : ℝ)) (ι x, ι y, ι z)
    simp only [Function.comp_apply] at hEq
    simp only [Function.comp_apply, hm12, hm13, hm23]
    exact hEq
  · funext ⟨x, y⟩
    apply hι_inj.prodMap hι_inj
    have hEq := congr_fun ((isReversibleParam_iff _).mp hRev (a : ℝ) (b : ℝ)) (ι x, ι y)
    simp only [Function.comp_apply, id_eq] at hEq ⊢
    have hswap : ∀ p : ℤ × ℤ, Prod.map ι ι (Prod.swap p) = Prod.swap (Prod.map ι ι p) :=
      fun ⟨u, v⟩ ↦ rfl
    rw [hswap, hcomm b a, hswap, hcomm a b]
    exact hEq

/-- Capacity invariance of `BBS(a, b)`: if `x ∈ {0, …, a}` and `y ∈ {0, …, b}`, then
`bbsLocalMap a b (x, y) ∈ {0, …, a} × {0, …, b}`. -/
theorem bbsLocalMap_mem_Icc {a b : ℕ} {x y : ℤ}
    (hx : x ∈ Set.Icc (0 : ℤ) a) (hy : y ∈ Set.Icc (0 : ℤ) b) :
    bbsLocalMap a b (x, y) ∈ Set.Icc (0 : ℤ) a ×ˢ Set.Icc (0 : ℤ) b := by
  rcases hx with ⟨hx0, hxa⟩
  rcases hy with ⟨hy0, hyb⟩
  rw [bbsLocalMap_apply, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  rcases le_total (a : ℤ) (x + y) with ha | ha <;>
    rcases le_total (b : ℤ) (x + y) with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    omega

/-- For all capacities `a, b ∈ ℕ`, `bbsLocalMap a b` restricts to a bijection on the finite
capacity grid `{0, …, a} × {0, …, b}`. -/
theorem bijOn_bbsLocalMap_Icc (a b : ℕ) :
    Set.BijOn (bbsLocalMap a b)
      (Set.Icc (0 : ℤ) a ×ˢ Set.Icc (0 : ℤ) b)
      (Set.Icc (0 : ℤ) a ×ˢ Set.Icc (0 : ℤ) b) := by
  have hrev := (isReversibleParam_iff _).mp
    ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_bbsLocalMap).2
  refine ⟨fun ⟨x, y⟩ hxy ↦ bbsLocalMap_mem_Icc hxy.1 hxy.2, ?_, ?_⟩
  · exact ((((isReversibleYangBaxter_iff _).mp
      isReversibleYangBaxter_bbsLocalMap).2.bijective a b).injective).injOn
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    refine ⟨Prod.swap (bbsLocalMap b a (v, u)), ?_, ?_⟩
    · have hmem := bbsLocalMap_mem_Icc hv hu
      exact ⟨hmem.2, hmem.1⟩
    · have h := congr_fun (hrev b a) (v, u)
      simpa only [Function.comp_apply, Prod.swap_swap, Prod.swap_prod_mk, id_eq] using
        congrArg Prod.swap h

end Papers.arxiv_2504_21359
