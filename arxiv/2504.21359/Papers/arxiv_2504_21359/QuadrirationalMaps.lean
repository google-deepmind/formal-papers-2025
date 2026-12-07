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

public import Papers.arxiv_2504_21359.ModelDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadrirational Yang--Baxter Maps and Piecewise-Linear Ultra-Discretizations

This module formalizes Section 2.2 of Kondo, Nakajima, and Sasada (`arXiv:2504.21359v3`),
establishing positive-orthant coordinate formulas for `F_Ga`, `H_I^+`, `H_II^+`, `H_III^A`,
`H_III^B`, `G_I`, and `G_II`; invariance of the reversible Yang--Baxter property under
Yang--Baxter equivalence, parameter reparametrization, and compatible coordinate involutions;
the reversible Yang--Baxter property for `H_I^+`, `H_II^+`, `H_III^A`, `H_III^B`, `G_I`, and
`G_II`; the failure of the `I ∘ θ` involution twist for `H_II^+`; explicit piecewise-linear
formulas for the ultra-discretized families; and the max-plus duality between `H_I^+` and `G_I`,
all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_21359.fGaMap_coe_fst`, `Papers.arxiv_2504_21359.fGaMap_coe_snd`,
  `Papers.arxiv_2504_21359.hIPlusMap_coe_fst`, `Papers.arxiv_2504_21359.hIPlusMap_coe_snd`,
  `Papers.arxiv_2504_21359.hIIPlusMap_coe_fst`, `Papers.arxiv_2504_21359.hIIPlusMap_coe_snd`,
  `Papers.arxiv_2504_21359.hIIIAMap_coe_fst`, `Papers.arxiv_2504_21359.hIIIAMap_coe_snd`,
  `Papers.arxiv_2504_21359.hIIIBMap_coe_fst`, `Papers.arxiv_2504_21359.hIIIBMap_coe_snd`,
  `Papers.arxiv_2504_21359.gIMap_coe_fst`, `Papers.arxiv_2504_21359.gIMap_coe_snd`,
  `Papers.arxiv_2504_21359.gIIMap_coe_fst`, `Papers.arxiv_2504_21359.gIIMap_coe_snd`
* `Papers.arxiv_2504_21359.hIIIBMap_eq_conj_hIIIAMap`,
  `Papers.arxiv_2504_21359.gIMap_eq_evalParamPair`,
  `Papers.arxiv_2504_21359.gIIMap_eq_evalParamPair`
* `Papers.arxiv_2504_21359.IsYBEquiv.isParamYangBaxter`,
  `Papers.arxiv_2504_21359.IsYBEquiv.isReversibleParam`,
  `Papers.arxiv_2504_21359.IsYBEquiv.isReversibleYangBaxter`,
  `Papers.arxiv_2504_21359.IsReversibleYangBaxter.comp_param`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_twist_of_involution`
* `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIPlusMap`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIIPlusMap`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIIIAMap`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_hIIIBMap`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_gIMap`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_gIIMap`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_gIMap_and_gIIMap`
* `Papers.arxiv_2504_21359.hIIPlusMap_conj_invPos_thetaPos_ne`,
  `Papers.arxiv_2504_21359.not_isParamYangBaxter_twisted_hIIPlusMap`
* `Papers.arxiv_2504_21359.hIPlusTrop_apply`, `Papers.arxiv_2504_21359.gITrop_apply`,
  `Papers.arxiv_2504_21359.hIIPlusTrop_apply`, `Papers.arxiv_2504_21359.gIITrop_apply`,
  `Papers.arxiv_2504_21359.hIIIATrop_apply`, `Papers.arxiv_2504_21359.hIIIBTrop_apply`,
  `Papers.arxiv_2504_21359.tropMaxParamPair_hIPlusRat`,
  `Papers.arxiv_2504_21359.tropMaxParamPair_gIRat`

## Source correspondence

* `sigma25-084.tex`:
  Section 2.2 (YB equivalence, subtraction-free representatives `H_I^+`, `H_II^+`, `H_III^A`,
  `H_III^B`, Möbius conjugations `G_I` and `G_II`, Proposition 2.9, Remark 2.10, piecewise-linear
  ultra-discretized formulas, and Remark 2.14, lines 267--429).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

/-! ### 1. Pointwise evaluation formulas and subtraction-free representations on `PosReal` -/

private theorem vec2_coe_pos (x y : PosReal) :
    ∀ i : Fin 2, 0 < (PosRatFunc.vec2 x y i).1 :=
  fun i ↦ (PosRatFunc.vec2 x y i).2

private theorem vec4_coe_pos (x y α β : PosReal) :
    ∀ i : Fin 4, 0 < (PosRatFunc.vec4 x y α β i).1 :=
  fun i ↦ (PosRatFunc.vec4 x y α β i).2

@[simp] theorem fGaMap_coe_fst (p : PosReal × PosReal) :
    ((fGaMap p).1 : ℝ) = p.1.1 + p.2.1 := by
  have hv := vec2_coe_pos p.1 p.2
  simp only [fGaMap_def, fGaRat_def, evalPair2_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv),
    PosRatFunc.vec2_zero, PosRatFunc.vec2_one]

@[simp] theorem fGaMap_coe_snd (p : PosReal × PosReal) :
    ((fGaMap p).2 : ℝ) = p.1.1 / p.2.1 := by
  have hv := vec2_coe_pos p.1 p.2
  simp only [fGaMap_def, fGaRat_def, evalPair2_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_div (hx := hv), PosRatFunc.eval_X (hx := hv),
    PosRatFunc.vec2_zero, PosRatFunc.vec2_one]

@[simp] theorem hIPlusMap_coe_fst (α β : PosReal) (p : PosReal × PosReal) :
    ((hIPlusMap α β p).1 : ℝ) =
      (p.2.1 / α.1) *
        ((β.1 + α.1 * p.1.1 + β.1 * p.2.1 + α.1 * β.1 * p.1.1 * p.2.1) /
          (1 + p.1.1 + p.2.1 + β.1 * p.1.1 * p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIPlusMap_def, hIPlusRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem hIPlusMap_coe_snd (α β : PosReal) (p : PosReal × PosReal) :
    ((hIPlusMap α β p).2 : ℝ) =
      (p.1.1 / β.1) *
        ((α.1 + α.1 * p.1.1 + β.1 * p.2.1 + α.1 * β.1 * p.1.1 * p.2.1) /
          (1 + p.1.1 + p.2.1 + α.1 * p.1.1 * p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIPlusMap_def, hIPlusRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem hIIPlusMap_coe_fst (α β : PosReal) (p : PosReal × PosReal) :
    ((hIIPlusMap α β p).1 : ℝ) =
      (p.2.1 / α.1) * ((β.1 + α.1 * p.1.1 + β.1 * p.2.1) / (1 + p.1.1 + p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIIPlusMap_def, hIIPlusRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem hIIPlusMap_coe_snd (α β : PosReal) (p : PosReal × PosReal) :
    ((hIIPlusMap α β p).2 : ℝ) =
      (p.1.1 / β.1) * ((α.1 + α.1 * p.1.1 + β.1 * p.2.1) / (1 + p.1.1 + p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIIPlusMap_def, hIIPlusRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem hIIIAMap_coe_fst (α β : PosReal) (p : PosReal × PosReal) :
    ((hIIIAMap α β p).1 : ℝ) =
      (p.2.1 / α.1) * ((α.1 * p.1.1 + β.1 * p.2.1) / (p.1.1 + p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIIIAMap_def, hIIIARat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv),
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem hIIIAMap_coe_snd (α β : PosReal) (p : PosReal × PosReal) :
    ((hIIIAMap α β p).2 : ℝ) =
      (p.1.1 / β.1) * ((α.1 * p.1.1 + β.1 * p.2.1) / (p.1.1 + p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIIIAMap_def, hIIIARat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv),
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem hIIIBMap_coe_fst (α β : PosReal) (p : PosReal × PosReal) :
    ((hIIIBMap α β p).1 : ℝ) =
      p.2.1 * ((1 + β.1 * p.1.1 * p.2.1) / (1 + α.1 * p.1.1 * p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIIIBMap_def, hIIIBRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem hIIIBMap_coe_snd (α β : PosReal) (p : PosReal × PosReal) :
    ((hIIIBMap α β p).2 : ℝ) =
      p.1.1 * ((1 + α.1 * p.1.1 * p.2.1) / (1 + β.1 * p.1.1 * p.2.1)) := by
  have hv := vec4_coe_pos p.1 p.2 α β
  simp only [hIIIBMap_def, hIIIBRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
    PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
    PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

private theorem prod_map_fst {α β γ δ : Type*} (f : α → γ) (g : β → δ) (p : α × β) :
    (Prod.map f g p).1 = f p.1 := rfl

private theorem prod_map_snd {α β γ δ : Type*} (f : α → γ) (g : β → δ) (p : α × β) :
    (Prod.map f g p).2 = g p.2 := rfl

private theorem invPos_thetaPos_involutive (α x : PosReal) :
    invPos (thetaPos α (invPos (thetaPos α x))) = x := by
  apply Subtype.ext
  have ha : α.1 ≠ 0 := α.2.ne'
  have hx : x.1 ≠ 0 := x.2.ne'
  simp only [invPos_coe, thetaPos_coe]
  field_simp

/-- Möbius conjugation expressing `H_III^{B,α,β}` in terms of `H_III^{A,α,β}` via `I ∘ θ_α` and
`I ∘ θ_β` on `PosReal × PosReal`. -/
theorem hIIIBMap_eq_conj_hIIIAMap (α β : PosReal) :
    hIIIBMap α β =
      Prod.map (invPos ∘ thetaPos α) id ∘ hIIIAMap α β ∘ Prod.map id (invPos ∘ thetaPos β) := by
  funext ⟨x, y⟩
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [Function.comp_apply, Prod.map_apply, prod_map_fst, id_eq, hIIIBMap_coe_fst,
      invPos_coe, thetaPos_coe, hIIIAMap_coe_fst]
    field_simp
    ring
  · simp only [Function.comp_apply, Prod.map_apply, prod_map_snd, id_eq, hIIIBMap_coe_snd,
      invPos_coe, thetaPos_coe, hIIIAMap_coe_snd]
    field_simp
    ring

@[simp] theorem gIMap_coe_fst (α β : PosReal) (p : PosReal × PosReal) :
    ((gIMap α β p).1 : ℝ) =
      p.2.1 * ((1 + β.1 * p.1.1 + β.1 * p.2.1 + β.1 * p.1.1 * p.2.1) /
        (1 + α.1 * p.1.1 + β.1 * p.2.1 + α.1 * p.1.1 * p.2.1)) := by
  rcases p with ⟨x, y⟩
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  rw [gIMap_def]
  simp only [Function.comp_apply, Prod.map_apply, prod_map_fst, id_eq, invPos_coe, thetaPos_coe,
    hIPlusMap_coe_fst]
  field_simp
  ring

@[simp] theorem gIMap_coe_snd (α β : PosReal) (p : PosReal × PosReal) :
    ((gIMap α β p).2 : ℝ) =
      p.1.1 * ((1 + α.1 * p.1.1 + α.1 * p.2.1 + α.1 * p.1.1 * p.2.1) /
        (1 + α.1 * p.1.1 + β.1 * p.2.1 + β.1 * p.1.1 * p.2.1)) := by
  rcases p with ⟨x, y⟩
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  rw [gIMap_def]
  simp only [Function.comp_apply, Prod.map_apply, prod_map_snd, id_eq, invPos_coe, thetaPos_coe,
    hIPlusMap_coe_snd]
  field_simp
  ring

/-- Explicit subtraction-free rational representation of `G_I`: the Möbius-twisted family `gIMap`
coincides with `evalParamPair gIRat`. -/
theorem gIMap_eq_evalParamPair : gIMap = evalParamPair gIRat := by
  funext α β p
  have hv := vec4_coe_pos p.1 p.2 α β
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [gIMap_coe_fst, gIRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
      PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
      PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
      PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]
  · simp only [gIMap_coe_snd, gIRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
      PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
      PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
      PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

@[simp] theorem gIIMap_coe_fst (α β : PosReal) (p : PosReal × PosReal) :
    ((gIIMap α β p).1 : ℝ) =
      p.2.1 * ((1 + β.1 * p.1.1 + β.1 * p.2.1) / (1 + α.1 * p.1.1 + β.1 * p.2.1)) := by
  rcases p with ⟨x, y⟩
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  rw [gIIMap_def]
  simp only [Function.comp_apply, Prod.map_apply, prod_map_fst, thetaPos_coe, invPos_coe,
    hIIPlusMap_coe_fst]
  field_simp

@[simp] theorem gIIMap_coe_snd (α β : PosReal) (p : PosReal × PosReal) :
    ((gIIMap α β p).2 : ℝ) =
      p.1.1 * ((1 + α.1 * p.1.1 + α.1 * p.2.1) / (1 + α.1 * p.1.1 + β.1 * p.2.1)) := by
  rcases p with ⟨x, y⟩
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  rw [gIIMap_def]
  simp only [Function.comp_apply, Prod.map_apply, prod_map_snd, thetaPos_coe, invPos_coe,
    hIIPlusMap_coe_snd]
  field_simp

/-- Explicit subtraction-free rational representation of `G_II`: the reparametrized scaling
conjugate `gIIMap` coincides with `evalParamPair gIIRat`. -/
theorem gIIMap_eq_evalParamPair : gIIMap = evalParamPair gIIRat := by
  funext α β p
  have hv := vec4_coe_pos p.1 p.2 α β
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [gIIMap_coe_fst, gIIRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
      PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
      PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
      PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]
  · simp only [gIIMap_coe_snd, gIIRat_def, evalParamPair_apply, PosRatFunc.evalPos_coe,
      PosRatFunc.eval_mul (hx := hv), PosRatFunc.eval_div (hx := hv),
      PosRatFunc.eval_add (hx := hv), PosRatFunc.eval_X (hx := hv), PosRatFunc.eval_one hv,
      PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]

/-! ### 2. Yang--Baxter equivalence, reparametrization, and involution twists -/

/-- Yang--Baxter equivalence preserves the parametrized Yang--Baxter property. -/
theorem IsYBEquiv.isParamYangBaxter {P X : Type*} {F G : P → P → X × X → X × X}
    (heq : IsYBEquiv F G) (hF : IsParamYangBaxter F) : IsParamYangBaxter G := by
  rcases (isYBEquiv_iff F G).mp heq with ⟨φ, hφ⟩
  rw [isParamYangBaxter_iff] at hF ⊢
  intro α β γ
  funext ⟨x, y, z⟩
  have hm12 : ∀ t : X × X × X, YangBaxter.map12 (G α β) t =
      Prod.map (φ α).symm (Prod.map (φ β).symm (φ γ).symm)
        (YangBaxter.map12 (F α β) (Prod.map (φ α) (Prod.map (φ β) (φ γ)) t)) := by
    rintro ⟨u, v, w⟩
    simp [hφ α β]
  have hm13 : ∀ t : X × X × X, YangBaxter.map13 (G α γ) t =
      Prod.map (φ α).symm (Prod.map (φ β).symm (φ γ).symm)
        (YangBaxter.map13 (F α γ) (Prod.map (φ α) (Prod.map (φ β) (φ γ)) t)) := by
    rintro ⟨u, v, w⟩
    simp [hφ α γ]
  have hm23 : ∀ t : X × X × X, YangBaxter.map23 (G β γ) t =
      Prod.map (φ α).symm (Prod.map (φ β).symm (φ γ).symm)
        (YangBaxter.map23 (F β γ) (Prod.map (φ α) (Prod.map (φ β) (φ γ)) t)) := by
    rintro ⟨u, v, w⟩
    simp only [YangBaxter.map23_apply, hφ β γ, Function.comp_apply, Prod.map_apply,
      Equiv.symm_apply_apply]
    rfl
  have hcancel : ∀ t : X × X × X,
      Prod.map (φ α) (Prod.map (φ β) (φ γ))
        (Prod.map (φ α).symm (Prod.map (φ β).symm (φ γ).symm) t) = t := by
    rintro ⟨u, v, w⟩
    simp
  simp only [Function.comp_apply, hm12, hm13, hm23, hcancel]
  exact congrArg (Prod.map (φ α).symm (Prod.map (φ β).symm (φ γ).symm))
    (congr_fun (hF α β γ) (φ α x, φ β y, φ γ z))

/-- Yang--Baxter equivalence preserves reversibility of parametrized families. -/
theorem IsYBEquiv.isReversibleParam {P X : Type*} {F G : P → P → X × X → X × X}
    (heq : IsYBEquiv F G) (hF : IsReversibleParam F) : IsReversibleParam G := by
  rcases (isYBEquiv_iff F G).mp heq with ⟨φ, hφ⟩
  rw [isReversibleParam_iff] at hF ⊢
  intro α β
  funext ⟨x, y⟩
  have h := congr_fun (hF α β) (φ α x, φ β y)
  simp only [Function.comp_apply, id_eq] at h
  simp only [Function.comp_apply, id_eq, hφ α β, hφ β α]
  rcases h1 : F α β (φ α x, φ β y) with ⟨u, v⟩
  rcases h2 : F β α (v, u) with ⟨u', v'⟩
  simp only [h1, Prod.swap_prod_mk, h2] at h
  rcases Prod.mk.inj h with ⟨hv', hu'⟩
  simp [Prod.map_apply, h1, Prod.swap_prod_mk, h2, hv', hu']

/-- Yang--Baxter equivalence preserves the reversible Yang--Baxter property. -/
theorem IsYBEquiv.isReversibleYangBaxter {P X : Type*} {F G : P → P → X × X → X × X}
    (heq : IsYBEquiv F G) (hF : IsReversibleYangBaxter F) : IsReversibleYangBaxter G := by
  rw [isReversibleYangBaxter_iff] at hF ⊢
  exact ⟨heq.isParamYangBaxter hF.1, heq.isReversibleParam hF.2⟩

/-- Reparametrizing `(α, β) ↦ (ψ α, ψ β)` preserves the parametrized Yang--Baxter property. -/
theorem IsParamYangBaxter.comp_param {P Q X : Type*} {F : P → P → X × X → X × X}
    (hF : IsParamYangBaxter F) (ψ : Q → P) :
    IsParamYangBaxter (fun α β ↦ F (ψ α) (ψ β)) :=
  (isParamYangBaxter_iff _).mpr fun α β γ ↦ (isParamYangBaxter_iff F).mp hF (ψ α) (ψ β) (ψ γ)

/-- Reparametrizing `(α, β) ↦ (ψ α, ψ β)` preserves reversibility of parametrized families. -/
theorem IsReversibleParam.comp_param {P Q X : Type*} {F : P → P → X × X → X × X}
    (hF : IsReversibleParam F) (ψ : Q → P) :
    IsReversibleParam (fun α β ↦ F (ψ α) (ψ β)) :=
  (isReversibleParam_iff _).mpr fun α β ↦ (isReversibleParam_iff F).mp hF (ψ α) (ψ β)

/-- Reparametrizing `(α, β) ↦ (ψ α, ψ β)` preserves the reversible Yang--Baxter property. -/
theorem IsReversibleYangBaxter.comp_param {P Q X : Type*} {F : P → P → X × X → X × X}
    (hF : IsReversibleYangBaxter F) (ψ : Q → P) :
    IsReversibleYangBaxter (fun α β ↦ F (ψ α) (ψ β)) := by
  rw [isReversibleYangBaxter_iff] at hF ⊢
  exact ⟨hF.1.comp_param ψ, hF.2.comp_param ψ⟩

/-- Invariance of `IsReversibleYangBaxter` under a bijection `ψ : Q ≃ P` of the parameter space. -/
theorem isReversibleYangBaxter_reparam_equiv_iff {P Q X : Type*}
    (F : P → P → X × X → X × X) (ψ : Q ≃ P) :
    IsReversibleYangBaxter (fun α β ↦ F (ψ α) (ψ β)) ↔ IsReversibleYangBaxter F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_param ψ⟩
  have heq : F = fun α β ↦ F (ψ (ψ.symm α)) (ψ (ψ.symm β)) := by
    funext α β p
    simp
  rw [heq]
  exact h.comp_param ψ.symm

/-- Twisting a reversible Yang--Baxter family `F` by a family of involutions `τ α : X → X` that
commute diagonally with `F α β` (`(τ α × τ β) ∘ F α β ∘ (τ α × τ β) = F α β`) yields a reversible
Yang--Baxter family `G α β = (τ α × id) ∘ F α β ∘ (id × τ β)`. -/
theorem isReversibleYangBaxter_twist_of_involution {P X : Type*}
    {F : P → P → X × X → X × X} (hF : IsReversibleYangBaxter F)
    {τ : P → X → X} (hτ_inv : ∀ α x, τ α (τ α x) = x)
    (hτ_symm : ∀ α β, Prod.map (τ α) (τ β) ∘ F α β ∘ Prod.map (τ α) (τ β) = F α β) :
    IsReversibleYangBaxter
      (fun α β ↦ Prod.map (τ α) id ∘ F α β ∘ Prod.map id (τ β)) := by
  rw [isReversibleYangBaxter_iff] at hF ⊢
  set G : P → P → X × X → X × X := fun α β ↦ Prod.map (τ α) id ∘ F α β ∘ Prod.map id (τ β)
  have hG_alt : ∀ α β (p : X × X),
      G α β p = Prod.map id (τ β) (F α β (Prod.map (τ α) id p)) := by
    intro α β ⟨x, y⟩
    have hs := congr_fun (hτ_symm α β) (τ α x, y)
    simp only [Function.comp_apply, Prod.map_apply, hτ_inv] at hs
    have hs2 := congrArg (Prod.map id (τ β)) hs
    rcases hFxy : F α β (x, τ β y) with ⟨u, v⟩
    rw [hFxy] at hs2
    simp only [Prod.map_apply, id_eq, hτ_inv] at hs2
    simpa only [G, Function.comp_apply, Prod.map_apply, id_eq, hFxy] using hs2
  refine ⟨?_, ?_⟩
  · rw [isParamYangBaxter_iff]
    intro α β γ
    funext ⟨x, y, z⟩
    have hL : (YangBaxter.map12 (G α β) ∘ YangBaxter.map13 (G α γ) ∘ YangBaxter.map23 (G β γ))
        (x, y, z) =
        Prod.map (τ α) (Prod.map id (τ γ))
          ((YangBaxter.map12 (F α β) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map23 (F β γ))
            (τ α x, y, τ γ z)) := by
      simp only [Function.comp_apply, YangBaxter.map23_apply, YangBaxter.map13_apply]
      rw [hG_alt α γ]
      simp only [YangBaxter.map12_apply, G, Function.comp_apply, Prod.map_apply, prod_map_fst,
        prod_map_snd, id_eq, hτ_inv]
    have hR : (YangBaxter.map23 (G β γ) ∘ YangBaxter.map13 (G α γ) ∘ YangBaxter.map12 (G α β))
        (x, y, z) =
        Prod.map (τ α) (Prod.map id (τ γ))
          ((YangBaxter.map23 (F β γ) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map12 (F α β))
            (τ α x, y, τ γ z)) := by
      simp only [Function.comp_apply, YangBaxter.map12_apply]
      rw [hG_alt α β]
      simp only [YangBaxter.map13_apply, YangBaxter.map23_apply]
      rw [hG_alt β γ]
      simp only [G, Function.comp_apply, Prod.map_apply, prod_map_fst, prod_map_snd, id_eq, hτ_inv]
    rw [hL, hR, congr_fun ((isParamYangBaxter_iff F).mp hF.1 α β γ) (τ α x, y, τ γ z)]
  · rw [isReversibleParam_iff]
    intro α β
    funext ⟨x, y⟩
    have hr := congr_fun ((isReversibleParam_iff F).mp hF.2 α β) (x, τ β y)
    simp only [Function.comp_apply, id_eq] at hr
    rcases h1 : F α β (x, τ β y) with ⟨u, v⟩
    rcases h2 : F β α (v, u) with ⟨u', v'⟩
    simp only [h1, Prod.swap_prod_mk, h2] at hr
    rcases Prod.mk.inj hr with ⟨hv', hu'⟩
    simp [G, Function.comp_apply, Prod.map_apply, h1, Prod.swap_prod_mk, hτ_inv, h2, hv', hu']

/-! ### 3. Reversible Yang--Baxter property for `H_III^A`, `H_III^B`, `H_II^+`, `H_I^+`, `G_II`,
and `G_I` -/

private theorem map_triple_rev_of_swap {P X : Type*} (F : P → P → X × X → X × X)
    (hswap : ∀ α β x y, Prod.swap (F β α (y, x)) = F α β (x, y))
    (α β γ : P) (x y z : X) :
    let L := YangBaxter.map12 (F γ β)
      (YangBaxter.map13 (F γ α) (YangBaxter.map23 (F β α) (z, y, x)))
    let R := YangBaxter.map23 (F β γ)
      (YangBaxter.map13 (F α γ) (YangBaxter.map12 (F α β) (x, y, z)))
    (L.2.2, L.2.1, L.1) = R := by
  have hs : ∀ a b u v, (F b a (v, u)).1 = (F a b (u, v)).2 ∧
      (F b a (v, u)).2 = (F a b (u, v)).1 := fun a b u v ↦ by
    have h := hswap a b u v
    exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply]
  rw [(hs α β x y).1, (hs α β x y).2, (hs α γ _ z).1, (hs α γ _ z).2,
    (hs β γ _ _).1, (hs β γ _ _).2]

private theorem isReversibleYangBaxter_of_symm_add_invariant {P X : Type*}
    {F : P → P → X × X → X × X} {Φ : P → X → ℝ}
    (hΦ_inj : ∀ α, Function.Injective (Φ α))
    (hswap_snd : ∀ α β x y, (F β α (y, x)).2 = (F α β (x, y)).1)
    (hinv_fst : ∀ α β x y, (F α β (F α β (x, y))).1 = x)
    (hadd : ∀ α β x y, Φ α (F α β (x, y)).1 + Φ β (F α β (x, y)).2 = Φ α x + Φ β y)
    (hqybe_fst : ∀ α β γ x y z,
      (YangBaxter.map12 (F α β)
        (YangBaxter.map13 (F α γ) (YangBaxter.map23 (F β γ) (x, y, z)))).1 =
      (YangBaxter.map23 (F β γ)
        (YangBaxter.map13 (F α γ) (YangBaxter.map12 (F α β) (x, y, z)))).1) :
    IsReversibleYangBaxter F := by
  have hswap : ∀ α β x y, Prod.swap (F β α (y, x)) = F α β (x, y) := fun α β x y ↦
    Prod.ext (hswap_snd α β x y) (hswap_snd β α y x).symm
  rw [isReversibleYangBaxter_iff]
  refine ⟨?_, ?_⟩
  · rw [isParamYangBaxter_iff]
    intro α β γ
    funext ⟨x, y, z⟩
    set L := YangBaxter.map12 (F α β)
      (YangBaxter.map13 (F α γ) (YangBaxter.map23 (F β γ) (x, y, z)))
    set R := YangBaxter.map23 (F β γ)
      (YangBaxter.map13 (F α γ) (YangBaxter.map12 (F α β) (x, y, z)))
    have h1 : L.1 = R.1 := hqybe_fst α β γ x y z
    have h3 : L.2.2 = R.2.2 := by
      have hr1 := congrArg Prod.fst (map_triple_rev_of_swap F hswap γ β α z y x)
      have hr2 := congrArg (fun t ↦ t.2.2) (map_triple_rev_of_swap F hswap α β γ x y z)
      dsimp only at hr1 hr2
      exact hr1.trans ((hqybe_fst γ β α z y x).symm.trans hr2)
    have hsumL : Φ α L.1 + Φ β L.2.1 + Φ γ L.2.2 = Φ α x + Φ β y + Φ γ z := by
      simp only [L, YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply]
      have s1 := hadd β γ y z
      have s2 := hadd α γ x (F β γ (y, z)).2
      have s3 := hadd α β (F α γ (x, (F β γ (y, z)).2)).1 (F β γ (y, z)).1
      linarith
    have hsumR : Φ α R.1 + Φ β R.2.1 + Φ γ R.2.2 = Φ α x + Φ β y + Φ γ z := by
      simp only [R, YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply]
      have s1 := hadd α β x y
      have s2 := hadd α γ (F α β (x, y)).1 z
      have s3 := hadd β γ (F α β (x, y)).2 (F α γ ((F α β (x, y)).1, z)).2
      linarith
    have h2 : L.2.1 = R.2.1 := by
      apply hΦ_inj β
      rw [h1, h3] at hsumL
      linarith
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rw [isReversibleParam_iff]
    intro α β
    funext ⟨x, y⟩
    simp only [Function.comp_apply, id_eq]
    have hsw : Prod.swap (F β α (Prod.swap (F α β (x, y)))) = F α β (F α β (x, y)) :=
      hswap α β (F α β (x, y)).1 (F α β (x, y)).2
    rw [hsw]
    have h1 : (F α β (F α β (x, y))).1 = x := hinv_fst α β x y
    have h2 : (F α β (F α β (x, y))).2 = y := by
      apply hΦ_inj β
      have s1 := hadd α β x y
      have s2 := hadd α β (F α β (x, y)).1 (F α β (x, y)).2
      have hp : (F α β (x, y)) = ((F α β (x, y)).1, (F α β (x, y)).2) := rfl
      rw [← hp, h1] at s2
      linarith
    exact Prod.ext h1 h2

/-- `H_III^A` is a reversible Yang--Baxter family on `PosReal × PosReal`. -/
theorem isReversibleYangBaxter_hIIIAMap : IsReversibleYangBaxter hIIIAMap := by
  refine isReversibleYangBaxter_of_symm_add_invariant (Φ := fun α x ↦ α.1 * x.1)
    (fun α u v huv ↦ Subtype.ext (mul_left_cancel₀ α.2.ne' huv)) ?_ ?_ ?_ ?_
  · intro α β x y
    apply Subtype.ext
    simp only [hIIIAMap_coe_snd, hIIIAMap_coe_fst]
    ring
  · intro α β x y
    apply Subtype.ext
    have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
    simp only [hIIIAMap_coe_fst, hIIIAMap_coe_snd]
    field_simp
    ring
  · intro α β x y
    have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
    simp only [hIIIAMap_coe_fst, hIIIAMap_coe_snd]
    field_simp
    ring
  · intro α β γ x y z
    apply Subtype.ext
    rcases α with ⟨a, ha⟩; rcases β with ⟨b, hb⟩; rcases γ with ⟨c, hc⟩
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
    simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply]
    let d1 := y + z
    let ny1 := z * (b * y + c * z)
    let nz1 := y * (b * y + c * z)
    let p2 := a * x * d1 + nz1
    let q2 := c * x * d1 + nz1
    have hd1 : 0 < d1 := by positivity
    have hny1 : 0 < ny1 := by positivity
    have hnz1 : 0 < nz1 := by positivity
    have hp2 : 0 < p2 := by positivity
    have hq2 : 0 < q2 := by positivity
    have hy1 : ((hIIIAMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).1 : ℝ) = ny1 / (b * d1) := by
      simp [d1, ny1, div_mul_div_comm]
    have hz1 : ((hIIIAMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2 : ℝ) = nz1 / (c * d1) := by
      simp [d1, nz1, div_mul_div_comm]
    have hx2 : ((hIIIAMap ⟨a, ha⟩ ⟨c, hc⟩
        (⟨x, hx⟩, (hIIIAMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2)).1 : ℝ) =
        (nz1 * p2) / (a * d1 * q2) := by
      rw [hIIIAMap_coe_fst, hz1]
      dsimp only [p2, q2]
      field_simp
    let nx2 := nz1 * p2
    let dx2 := a * d1 * q2
    let dy1 := b * d1
    have hdx2 : 0 < dx2 := by positivity
    have hdy1 : 0 < dy1 := by positivity
    let nxL := ny1 * (a * nx2 * dy1 + b * dx2 * ny1)
    let dxL := a * dy1 * (nx2 * dy1 + dx2 * ny1)
    have hdxL : 0 < dxL := by positivity
    have hxL : ((hIIIAMap ⟨a, ha⟩ ⟨b, hb⟩
        ((hIIIAMap ⟨a, ha⟩ ⟨c, hc⟩ (⟨x, hx⟩,
          (hIIIAMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2)).1,
          (hIIIAMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).1)).1 : ℝ) = nxL / dxL := by
      rw [hIIIAMap_coe_fst, hx2, hy1]
      change ((ny1 / dy1) / a) * ((a * (nx2 / dx2) + b * (ny1 / dy1)) /
        (nx2 / dx2 + ny1 / dy1)) = nxL / dxL
      dsimp only [nxL, dxL]
      field_simp
    let dR := x + y
    let nx1 := y * (a * x + b * y)
    let nxR := z * (c * z * dR + nx1)
    let dxR := a * z * dR + nx1
    have hdR : 0 < dR := by positivity
    have hnx1 : 0 < nx1 := by positivity
    have hdxR : 0 < dxR := by positivity
    have hxR : ((hIIIAMap ⟨a, ha⟩ ⟨c, hc⟩
        ((hIIIAMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).1, ⟨z, hz⟩)).1 : ℝ) = nxR / dxR := by
      have hx1 : ((hIIIAMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).1 : ℝ) = nx1 / (a * dR) := by
        simp [dR, nx1, div_mul_div_comm]
      rw [hIIIAMap_coe_fst, hx1]
      dsimp only [nxR, dxR]
      field_simp
      ring
    rw [hxL, hxR, div_eq_div_iff hdxL.ne' hdxR.ne']
    dsimp only [nxL, dxL, nx2, dx2, dy1, p2, q2, d1, ny1, nz1, nxR, dxR, dR, nx1]
    ring

private theorem hIIIAMap_conj_invPos_thetaPos (α β : PosReal) :
    Prod.map (invPos ∘ thetaPos α) (invPos ∘ thetaPos β) ∘ hIIIAMap α β ∘
      Prod.map (invPos ∘ thetaPos α) (invPos ∘ thetaPos β) = hIIIAMap α β := by
  funext ⟨x, y⟩
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [Function.comp_apply, Prod.map_apply, prod_map_fst, invPos_coe, thetaPos_coe,
      hIIIAMap_coe_fst]
    field_simp
    ring
  · simp only [Function.comp_apply, Prod.map_apply, prod_map_snd, invPos_coe, thetaPos_coe,
      hIIIAMap_coe_snd]
    field_simp
    ring

/-- `H_III^B` is a reversible Yang--Baxter family on `PosReal × PosReal`. -/
theorem isReversibleYangBaxter_hIIIBMap : IsReversibleYangBaxter hIIIBMap := by
  have heq : hIIIBMap = fun α β ↦
      Prod.map (invPos ∘ thetaPos α) id ∘ hIIIAMap α β ∘ Prod.map id (invPos ∘ thetaPos β) :=
    funext₂ hIIIBMap_eq_conj_hIIIAMap
  rw [heq]
  exact isReversibleYangBaxter_twist_of_involution isReversibleYangBaxter_hIIIAMap
    invPos_thetaPos_involutive hIIIAMap_conj_invPos_thetaPos

private theorem hIIPlus_qybe_num_den (a b c x y z : ℝ) :
    let d1 := 1 + y + z
    let w1 := c + b * y + c * z
    let w2 := b + b * y + c * z
    let ny1 := z * w1
    let nz1 := y * w2
    let p2 := (c + a * x) * d1 + nz1
    let q2 := c * (1 + x) * d1 + nz1
    let dR := 1 + x + y
    let nx1 := y * (b + a * x + b * y)
    let mR := c * (1 + z) * dR + nx1
    let dxR := a * (1 + z) * dR + nx1
    b * d1 * q2 + nz1 * p2 + ny1 * q2 = d1 * w2 * mR ∧
      a * b * d1 * q2 + b * nz1 * p2 + a * ny1 * q2 = w1 * w2 * dxR :=
  by dsimp only; exact ⟨by ring, by ring⟩

private theorem hIIPlusMap_qybe_fst (α β γ x y z : PosReal) :
    (YangBaxter.map12 (hIIPlusMap α β)
      (YangBaxter.map13 (hIIPlusMap α γ) (YangBaxter.map23 (hIIPlusMap β γ) (x, y, z)))).1 =
    (YangBaxter.map23 (hIIPlusMap β γ)
      (YangBaxter.map13 (hIIPlusMap α γ) (YangBaxter.map12 (hIIPlusMap α β) (x, y, z)))).1 := by
  apply Subtype.ext
  rcases α with ⟨a, ha⟩; rcases β with ⟨b, hb⟩; rcases γ with ⟨c, hc⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply]
  let d1 := 1 + y + z
  let w1 := c + b * y + c * z
  let w2 := b + b * y + c * z
  let ny1 := z * w1
  let nz1 := y * w2
  let p2 := (c + a * x) * d1 + nz1
  let q2 := c * (1 + x) * d1 + nz1
  have hd1 : 0 < d1 := by positivity
  have hw1 : 0 < w1 := by positivity
  have hw2 : 0 < w2 := by positivity
  have hq2 : 0 < q2 := by positivity
  have hy1 : ((hIIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).1 : ℝ) = ny1 / (b * d1) := by
    simp [d1, ny1, w1, div_mul_div_comm]
  have hz1 : ((hIIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2 : ℝ) = nz1 / (c * d1) := by
    simp [d1, nz1, w2, div_mul_div_comm]
  have hx2 : ((hIIPlusMap ⟨a, ha⟩ ⟨c, hc⟩
      (⟨x, hx⟩, (hIIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2)).1 : ℝ) =
      (nz1 * p2) / (a * d1 * q2) := by
    rw [hIIPlusMap_coe_fst, hz1]
    dsimp only [p2, q2]
    field_simp
  let nx2 := nz1 * p2
  let dx2 := a * d1 * q2
  let dy1 := b * d1
  have hdx2 : 0 < dx2 := by positivity
  have hdy1 : 0 < dy1 := by positivity
  let nxL := ny1 * (b * dx2 * dy1 + a * nx2 * dy1 + b * dx2 * ny1)
  let dxL := a * dy1 * (dx2 * dy1 + nx2 * dy1 + dx2 * ny1)
  have hxL : ((hIIPlusMap ⟨a, ha⟩ ⟨b, hb⟩
      ((hIIPlusMap ⟨a, ha⟩ ⟨c, hc⟩ (⟨x, hx⟩,
        (hIIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2)).1,
        (hIIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).1)).1 : ℝ) = nxL / dxL := by
    rw [hIIPlusMap_coe_fst, hx2, hy1]
    change ((ny1 / dy1) / a) * ((b + a * (nx2 / dx2) + b * (ny1 / dy1)) /
      (1 + nx2 / dx2 + ny1 / dy1)) = nxL / dxL
    dsimp only [nxL, dxL]
    field_simp
  let dR := 1 + x + y
  let nx1 := y * (b + a * x + b * y)
  let mR := c * (1 + z) * dR + nx1
  let nxR := z * mR
  let dxR := a * (1 + z) * dR + nx1
  have hdR : 0 < dR := by positivity
  have hxR : ((hIIPlusMap ⟨a, ha⟩ ⟨c, hc⟩
      ((hIIPlusMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).1, ⟨z, hz⟩)).1 : ℝ) = nxR / dxR := by
    have hx1 : ((hIIPlusMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).1 : ℝ) = nx1 / (a * dR) := by
      simp [dR, nx1, div_mul_div_comm]
    rw [hIIPlusMap_coe_fst, hx1]
    dsimp only [nxR, mR, dxR]
    field_simp
    ring
  let k := a * b * d1 ^ 2 * w1 * w2
  have hk : 0 < k := by positivity
  rcases hIIPlus_qybe_num_den a b c x y z with ⟨hnum, hden⟩
  have hnxL : nxL = k * nxR := by
    calc nxL = a * b * d1 * z * w1 * (b * d1 * q2 + nz1 * p2 + ny1 * q2) := by
          dsimp only [nxL, ny1, nx2, dx2, dy1]; ring
      _ = k * nxR := by rw [hnum]; dsimp only [k, nxR]; ring
  have hdxL : dxL = k * dxR := by
    calc dxL = a * b * d1 ^ 2 * (a * b * d1 * q2 + b * nz1 * p2 + a * ny1 * q2) := by
          dsimp only [dxL, nx2, dx2, dy1]; ring
      _ = k * dxR := by rw [hden]; dsimp only [k]; ring
  rw [hxL, hxR, hnxL, hdxL, mul_div_mul_left nxR dxR hk.ne']

/-- `H_II^+` is a reversible Yang--Baxter family on `PosReal × PosReal`. -/
theorem isReversibleYangBaxter_hIIPlusMap : IsReversibleYangBaxter hIIPlusMap := by
  refine isReversibleYangBaxter_of_symm_add_invariant (Φ := fun α x ↦ α.1 * x.1)
    (fun α u v huv ↦ Subtype.ext (mul_left_cancel₀ α.2.ne' huv)) ?_ ?_ ?_ hIIPlusMap_qybe_fst
  · intro α β x y
    apply Subtype.ext
    simp only [hIIPlusMap_coe_snd, hIIPlusMap_coe_fst]
    ring
  · intro α β x y
    apply Subtype.ext
    have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
    simp only [hIIPlusMap_coe_fst, hIIPlusMap_coe_snd]
    field_simp
    ring
  · intro α β x y
    have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
    simp only [hIIPlusMap_coe_fst, hIIPlusMap_coe_snd]
    field_simp
    ring

private theorem hIPlusMap_inv_fst (α β x y : PosReal) :
    (hIPlusMap α β (hIPlusMap α β (x, y))).1 = x := by
  apply Subtype.ext
  rcases α with ⟨a, ha⟩; rcases β with ⟨b, hb⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  let q1 := 1 + x + y + b * x * y
  let q2 := 1 + x + y + a * x * y
  let nu := y * (b + a * x + b * y + a * b * x * y)
  let nv := x * (a + a * x + b * y + a * b * x * y)
  have hq1 : 0 < q1 := by positivity
  have hq2 : 0 < q2 := by positivity
  have hnu : 0 < nu := by positivity
  have hnv : 0 < nv := by positivity
  have hu : ((hIPlusMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).1 : ℝ) = nu / (a * q1) := by
    simp [q1, nu, div_mul_div_comm]
  have hv : ((hIPlusMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).2 : ℝ) = nv / (b * q2) := by
    simp [q2, nv, div_mul_div_comm]
  rw [hIPlusMap_coe_fst, hu, hv]
  field_simp
  dsimp only [q1, q2, nu, nv]
  ring

private theorem hIPlusMap_log_invariant (α β x y : PosReal) :
    Real.log (1 + α.1 * (hIPlusMap α β (x, y)).1.1) +
      Real.log (1 + β.1 * (hIPlusMap α β (x, y)).2.1) =
    Real.log (1 + α.1 * x.1) + Real.log (1 + β.1 * y.1) := by
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  have hu_pos := (hIPlusMap α β (x, y)).1.2
  have hv_pos := (hIPlusMap α β (x, y)).2.2
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  simp only [hIPlusMap_coe_fst, hIPlusMap_coe_snd]
  field_simp
  ring

private theorem hIPlus_qybe_num_den (a b c x y z : ℝ) :
    let d1 := 1 + y + z + b * y * z
    let e1 := 1 + y + z + c * y * z
    let w1 := c + b * y + c * z + b * c * y * z
    let w2 := b + b * y + c * z + b * c * y * z
    let ny1 := z * w1
    let nz1 := y * w2
    let p2 := (c + a * x) * d1 + (1 + a * x) * nz1
    let q2 := c * (1 + x) * d1 + (1 + c * x) * nz1
    let dR := 1 + x + y + b * x * y
    let nx1 := y * (b + a * x + b * y + a * b * x * y)
    let mR := c * (1 + z) * dR + (1 + c * z) * nx1
    let dxR := a * (1 + z) * dR + (1 + c * z) * nx1
    b * d1 * q2 * e1 + nz1 * p2 * e1 + ny1 * d1 * q2 + ny1 * nz1 * p2 = d1 * e1 * w2 * mR ∧
      a * b * d1 * q2 * e1 + b * nz1 * p2 * e1 + a * ny1 * d1 * q2 + b * ny1 * nz1 * p2 =
        d1 * w1 * w2 * dxR :=
  by dsimp only; exact ⟨by ring, by ring⟩

private theorem hIPlus_step_right {a c x ny d1 : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hny : 0 < ny) (hd1 : 0 < d1) :
    ((ny / (c * d1)) / a) *
      ((c + a * x + c * (ny / (c * d1)) + a * c * x * (ny / (c * d1))) /
        (1 + x + ny / (c * d1) + c * x * (ny / (c * d1)))) =
    (ny * ((c + a * x) * d1 + (1 + a * x) * ny)) /
      (a * d1 * (c * (1 + x) * d1 + (1 + c * x) * ny)) := by
  field_simp
  ring

private theorem hIPlus_step_both {a b nx dx ny dy : ℝ}
    (ha : 0 < a) (hnx : 0 < nx) (hdx : 0 < dx) (hny : 0 < ny) (hdy : 0 < dy)
    (hb : 0 < b) :
    ((ny / dy) / a) *
      ((b + a * (nx / dx) + b * (ny / dy) + a * b * (nx / dx) * (ny / dy)) /
        (1 + nx / dx + ny / dy + b * (nx / dx) * (ny / dy))) =
    (ny * (b * dx * dy + a * nx * dy + b * dx * ny + a * b * nx * ny)) /
      (a * dy * (dx * dy + nx * dy + dx * ny + b * nx * ny)) := by
  field_simp

private theorem hIPlus_step_left {a c z nx dR : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hnx : 0 < nx) (hdR : 0 < dR) (hc : 0 < c) :
    (z / a) *
      ((c + a * (nx / (a * dR)) + c * z + a * c * (nx / (a * dR)) * z) /
        (1 + nx / (a * dR) + z + c * (nx / (a * dR)) * z)) =
    (z * (c * (1 + z) * dR + (1 + c * z) * nx)) /
      (a * (1 + z) * dR + (1 + c * z) * nx) := by
  field_simp
  ring

private theorem hIPlus_factor_nxL (a b z d1 e1 w1 w2 nz1 p2 q2 mR : ℝ)
    (hnum : b * d1 * q2 * e1 + nz1 * p2 * e1 + (z * w1) * d1 * q2 + (z * w1) * nz1 * p2 =
      d1 * e1 * w2 * mR) :
    (z * w1) * (b * (a * d1 * q2) * (b * e1) + a * (nz1 * p2) * (b * e1) +
        b * (a * d1 * q2) * (z * w1) + a * b * (nz1 * p2) * (z * w1)) =
      (a * b * d1 * e1 * w1 * w2) * (z * mR) := by
  calc (z * w1) * (b * (a * d1 * q2) * (b * e1) + a * (nz1 * p2) * (b * e1) +
          b * (a * d1 * q2) * (z * w1) + a * b * (nz1 * p2) * (z * w1))
      = a * b * z * w1 *
          (b * d1 * q2 * e1 + nz1 * p2 * e1 + (z * w1) * d1 * q2 + (z * w1) * nz1 * p2) := by
        ring
    _ = (a * b * d1 * e1 * w1 * w2) * (z * mR) := by rw [hnum]; ring

private theorem hIPlus_factor_dxL (a b z d1 e1 w1 w2 nz1 p2 q2 dxR : ℝ)
    (hden : a * b * d1 * q2 * e1 + b * nz1 * p2 * e1 + a * (z * w1) * d1 * q2 +
      b * (z * w1) * nz1 * p2 = d1 * w1 * w2 * dxR) :
    a * (b * e1) * ((a * d1 * q2) * (b * e1) + (nz1 * p2) * (b * e1) +
        (a * d1 * q2) * (z * w1) + b * (nz1 * p2) * (z * w1)) =
      (a * b * d1 * e1 * w1 * w2) * dxR := by
  calc a * (b * e1) * ((a * d1 * q2) * (b * e1) + (nz1 * p2) * (b * e1) +
          (a * d1 * q2) * (z * w1) + b * (nz1 * p2) * (z * w1))
      = a * b * e1 *
          (a * b * d1 * q2 * e1 + b * nz1 * p2 * e1 + a * (z * w1) * d1 * q2 +
            b * (z * w1) * nz1 * p2) := by
        ring
    _ = (a * b * d1 * e1 * w1 * w2) * dxR := by rw [hden]; ring

private theorem hIPlusMap_qybe_fst (α β γ x y z : PosReal) :
    (YangBaxter.map12 (hIPlusMap α β)
      (YangBaxter.map13 (hIPlusMap α γ) (YangBaxter.map23 (hIPlusMap β γ) (x, y, z)))).1 =
    (YangBaxter.map23 (hIPlusMap β γ)
      (YangBaxter.map13 (hIPlusMap α γ) (YangBaxter.map12 (hIPlusMap α β) (x, y, z)))).1 := by
  apply Subtype.ext
  rcases α with ⟨a, ha⟩; rcases β with ⟨b, hb⟩; rcases γ with ⟨c, hc⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply]
  let d1 := 1 + y + z + b * y * z
  let e1 := 1 + y + z + c * y * z
  let w1 := c + b * y + c * z + b * c * y * z
  let w2 := b + b * y + c * z + b * c * y * z
  let ny1 := z * w1
  let nz1 := y * w2
  let p2 := (c + a * x) * d1 + (1 + a * x) * nz1
  let q2 := c * (1 + x) * d1 + (1 + c * x) * nz1
  have hd1 : 0 < d1 := by positivity
  have he1 : 0 < e1 := by positivity
  have hw1 : 0 < w1 := by positivity
  have hw2 : 0 < w2 := by positivity
  have hny1 : 0 < ny1 := mul_pos hz hw1
  have hnz1 : 0 < nz1 := mul_pos hy hw2
  have hp2 : 0 < p2 := add_pos (mul_pos (add_pos hc (mul_pos ha hx)) hd1)
    (mul_pos (add_pos zero_lt_one (mul_pos ha hx)) hnz1)
  have hq2 : 0 < q2 := add_pos (mul_pos (mul_pos hc (add_pos zero_lt_one hx)) hd1)
    (mul_pos (add_pos zero_lt_one (mul_pos hc hx)) hnz1)
  have hy1 : ((hIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).1 : ℝ) = ny1 / (b * e1) := by
    simp [e1, ny1, w1, div_mul_div_comm]
  have hz1 : ((hIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2 : ℝ) = nz1 / (c * d1) := by
    simp [d1, nz1, w2, div_mul_div_comm]
  have hx2 : ((hIPlusMap ⟨a, ha⟩ ⟨c, hc⟩
      (⟨x, hx⟩, (hIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2)).1 : ℝ) =
      (nz1 * p2) / (a * d1 * q2) := by
    rw [hIPlusMap_coe_fst, hz1]
    exact hIPlus_step_right ha hc hx hnz1 hd1
  let nx2 := nz1 * p2
  let dx2 := a * d1 * q2
  let dy1 := b * e1
  let nxL := ny1 * (b * dx2 * dy1 + a * nx2 * dy1 + b * dx2 * ny1 + a * b * nx2 * ny1)
  let dxL := a * dy1 * (dx2 * dy1 + nx2 * dy1 + dx2 * ny1 + b * nx2 * ny1)
  have hxL : ((hIPlusMap ⟨a, ha⟩ ⟨b, hb⟩
      ((hIPlusMap ⟨a, ha⟩ ⟨c, hc⟩ (⟨x, hx⟩,
        (hIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).2)).1,
        (hIPlusMap ⟨b, hb⟩ ⟨c, hc⟩ (⟨y, hy⟩, ⟨z, hz⟩)).1)).1 : ℝ) = nxL / dxL := by
    rw [hIPlusMap_coe_fst, hx2, hy1]
    exact hIPlus_step_both ha (mul_pos hnz1 hp2) (mul_pos (mul_pos ha hd1) hq2) hny1
      (mul_pos hb he1) hb
  let dR := 1 + x + y + b * x * y
  let nx1 := y * (b + a * x + b * y + a * b * x * y)
  let mR := c * (1 + z) * dR + (1 + c * z) * nx1
  let nxR := z * mR
  let dxR := a * (1 + z) * dR + (1 + c * z) * nx1
  have hdR : 0 < dR := by positivity
  have hnx1 : 0 < nx1 := by positivity
  have hxR : ((hIPlusMap ⟨a, ha⟩ ⟨c, hc⟩
      ((hIPlusMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).1, ⟨z, hz⟩)).1 : ℝ) = nxR / dxR := by
    have hx1 : ((hIPlusMap ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, hx⟩, ⟨y, hy⟩)).1 : ℝ) = nx1 / (a * dR) := by
      simp [dR, nx1, div_mul_div_comm]
    rw [hIPlusMap_coe_fst, hx1]
    exact hIPlus_step_left ha hz hnx1 hdR hc
  let k := a * b * d1 * e1 * w1 * w2
  have hk : 0 < k := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ha hb) hd1) he1) hw1) hw2
  rcases hIPlus_qybe_num_den a b c x y z with ⟨hnum, hden⟩
  have hnxL : nxL = k * nxR := hIPlus_factor_nxL a b z d1 e1 w1 w2 nz1 p2 q2 mR hnum
  have hdxL : dxL = k * dxR := hIPlus_factor_dxL a b z d1 e1 w1 w2 nz1 p2 q2 dxR hden
  rw [hxL, hxR, hnxL, hdxL, mul_div_mul_left nxR dxR hk.ne']

/-- `H_I^+` is a reversible Yang--Baxter family on `PosReal × PosReal`. -/
theorem isReversibleYangBaxter_hIPlusMap : IsReversibleYangBaxter hIPlusMap := by
  refine isReversibleYangBaxter_of_symm_add_invariant
    (Φ := fun α x ↦ Real.log (1 + α.1 * x.1))
    (fun α u v huv ↦ by
      dsimp only at huv
      apply Subtype.ext
      have hu : 0 < 1 + α.1 * u.1 := by have := α.2; have := u.2; positivity
      have hv : 0 < 1 + α.1 * v.1 := by have := α.2; have := v.2; positivity
      have hexp : 1 + α.1 * u.1 = 1 + α.1 * v.1 := by
        rw [← Real.exp_log hu, huv, Real.exp_log hv]
      exact mul_left_cancel₀ α.2.ne' (by linarith))
    ?_ hIPlusMap_inv_fst hIPlusMap_log_invariant hIPlusMap_qybe_fst
  intro α β x y
  apply Subtype.ext
  simp only [hIPlusMap_coe_snd, hIPlusMap_coe_fst]
  ring

/-- `G_II` is a reversible Yang--Baxter family on `PosReal × PosReal`, obtained by reparametrizing
a `thetaPos`-Yang--Baxter-equivalent family of `H_II^+` via `invPos`. -/
theorem isReversibleYangBaxter_gIIMap : IsReversibleYangBaxter gIIMap := by
  let φ : PosReal → (PosReal ≃ PosReal) := fun γ ↦ thetaPos (invPos γ)
  let H' : PosReal → PosReal → PosReal × PosReal → PosReal × PosReal := fun α β ↦
    Prod.map (φ α).symm (φ β).symm ∘ hIIPlusMap α β ∘ Prod.map (φ α) (φ β)
  have hEquiv : IsYBEquiv hIIPlusMap H' := (isYBEquiv_iff _ _).mpr ⟨φ, fun _ _ ↦ rfl⟩
  have hH' : IsReversibleYangBaxter H' :=
    hEquiv.isReversibleYangBaxter isReversibleYangBaxter_hIIPlusMap
  have hgII : gIIMap = fun α β ↦ H' (invPos α) (invPos β) := by
    funext α β ⟨x, y⟩
    have hinv_inv : ∀ γ : PosReal, invPos (invPos γ) = γ := fun γ ↦ Subtype.ext (by simp)
    have hsymm : ∀ γ : PosReal, (thetaPos γ).symm = thetaPos (invPos γ) :=
      fun γ ↦ Equiv.ext fun z ↦ Subtype.ext (by simp)
    rw [gIIMap_def]
    simp only [H', φ, Function.comp_apply, Prod.map_apply, hinv_inv, hsymm]
  rw [hgII]
  exact hH'.comp_param invPos

/-- Diagonal involution symmetry of `H_I^{+,α,β}` under `(I ∘ θ_α) × (I ∘ θ_β)`. -/
theorem hIPlusMap_conj_invPos_thetaPos (α β : PosReal) :
    Prod.map (invPos ∘ thetaPos α) (invPos ∘ thetaPos β) ∘ hIPlusMap α β ∘
      Prod.map (invPos ∘ thetaPos α) (invPos ∘ thetaPos β) = hIPlusMap α β := by
  funext ⟨x, y⟩
  have hx := x.2; have hy := y.2; have ha := α.2; have hb := β.2
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [Function.comp_apply, Prod.map_apply, prod_map_fst, invPos_coe, thetaPos_coe,
      hIPlusMap_coe_fst]
    field_simp
    ring
  · simp only [Function.comp_apply, Prod.map_apply, prod_map_snd, invPos_coe, thetaPos_coe,
      hIPlusMap_coe_snd]
    field_simp
    ring

/-- `G_I` is a reversible Yang--Baxter family on `PosReal × PosReal`. -/
theorem isReversibleYangBaxter_gIMap : IsReversibleYangBaxter gIMap := by
  have heq : gIMap = fun α β ↦
      Prod.map (invPos ∘ thetaPos α) id ∘ hIPlusMap α β ∘ Prod.map id (invPos ∘ thetaPos β) :=
    funext₂ gIMap_def
  rw [heq]
  exact isReversibleYangBaxter_twist_of_involution isReversibleYangBaxter_hIPlusMap
    invPos_thetaPos_involutive hIPlusMap_conj_invPos_thetaPos

/-- Both subtraction-free families `G_I` and `G_II` are reversible Yang--Baxter families on
`PosReal × PosReal`. -/
theorem isReversibleYangBaxter_gIMap_and_gIIMap :
    IsReversibleYangBaxter gIMap ∧ IsReversibleYangBaxter gIIMap :=
  ⟨isReversibleYangBaxter_gIMap, isReversibleYangBaxter_gIIMap⟩

/-! ### 4. Failure of the `I ∘ θ` involution twist for `H_II^+` -/

/-- `H_II^+` is not diagonally invariant under `(I ∘ θ_α) × (I ∘ θ_β)` for general parameters
`α, β ∈ ℝ₊`. -/
theorem hIIPlusMap_conj_invPos_thetaPos_ne :
    ∃ α β : PosReal,
      Prod.map (invPos ∘ thetaPos α) (invPos ∘ thetaPos β) ∘ hIIPlusMap α β ∘
        Prod.map (invPos ∘ thetaPos α) (invPos ∘ thetaPos β) ≠ hIIPlusMap α β := by
  refine ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩, fun h ↦ ?_⟩
  have hpt := congrArg (fun p ↦ (p.1 : ℝ))
    (congr_fun h (⟨1, by norm_num⟩, ⟨1, by norm_num⟩))
  simp only [Function.comp_apply, Prod.map_apply, prod_map_fst, invPos_coe, thetaPos_coe,
    hIIPlusMap_coe_fst] at hpt
  norm_num at hpt

/-- Twisting `H_II^+` by `((I ∘ θ_α) × id) ∘ H_II^{+,α,β} ∘ (id × (I ∘ θ_β))` fails to satisfy
the parametrized Yang--Baxter equation. -/
theorem not_isParamYangBaxter_twisted_hIIPlusMap :
    ¬ IsParamYangBaxter
      (fun α β ↦ Prod.map (invPos ∘ thetaPos α) id ∘ hIIPlusMap α β ∘
        Prod.map id (invPos ∘ thetaPos β)) := by
  rw [isParamYangBaxter_iff]
  intro h
  have hpt := congrArg (fun t ↦ (t.1 : ℝ))
    (congr_fun (h ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ ⟨3, by norm_num⟩)
      (⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩))
  simp only [Function.comp_apply, YangBaxter.map12_apply, YangBaxter.map13_apply,
    YangBaxter.map23_apply, Prod.map_apply, prod_map_fst, prod_map_snd, id_eq, invPos_coe,
    thetaPos_coe, hIIPlusMap_coe_fst, hIIPlusMap_coe_snd] at hpt
  norm_num at hpt

/-! ### 5. Piecewise-linear ultra-discretized formulas and max-plus duality -/

/-- Explicit piecewise-linear formula for `H_{I,⋆}^{+,α,β}(x, y)` on `ℝ²`. -/
@[simp] theorem hIPlusTrop_apply (α β x y : ℝ) :
    hIPlusTrop α β (x, y) =
      (y - α + min (min (min β (α + x)) (β + y)) (α + β + x + y) -
          min (min (min 0 x) y) (β + x + y),
       x - β + min (min (min α (α + x)) (β + y)) (α + β + x + y) -
          min (min (min 0 x) y) (α + x + y)) := by
  rw [hIPlusTrop_def, hIPlusRat_def, tropParamPair_apply]
  simp only [PosRatFunc.trop_mul, PosRatFunc.trop_div, PosRatFunc.trop_add, PosRatFunc.trop_X,
    PosRatFunc.trop_one, PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two,
    PosRatFunc.vec4_three]
  exact Prod.ext (by ring) (by ring)

/-- Explicit piecewise-linear formula for `G_{I,⋆}^{α,β}(x, y)` on `ℝ²`. -/
@[simp] theorem gITrop_apply (α β x y : ℝ) :
    gITrop α β (x, y) =
      (y + min (min (min 0 (β + x)) (β + y)) (β + x + y) -
          min (min (min 0 (α + x)) (β + y)) (α + x + y),
       x + min (min (min 0 (α + x)) (α + y)) (α + x + y) -
          min (min (min 0 (α + x)) (β + y)) (β + x + y)) := by
  rw [gITrop_def, gIRat_def, tropParamPair_apply]
  simp only [PosRatFunc.trop_mul, PosRatFunc.trop_div, PosRatFunc.trop_add, PosRatFunc.trop_X,
    PosRatFunc.trop_one, PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two,
    PosRatFunc.vec4_three]
  exact Prod.ext (by ring) (by ring)

/-- Explicit piecewise-linear formula for `H_{II,⋆}^{+,α,β}(x, y)` on `ℝ²`. -/
@[simp] theorem hIIPlusTrop_apply (α β x y : ℝ) :
    hIIPlusTrop α β (x, y) =
      (y - α + min (min β (α + x)) (β + y) - min (min 0 x) y,
       x - β + min (min α (α + x)) (β + y) - min (min 0 x) y) := by
  rw [hIIPlusTrop_def, hIIPlusRat_def, tropParamPair_apply]
  simp only [PosRatFunc.trop_mul, PosRatFunc.trop_div, PosRatFunc.trop_add, PosRatFunc.trop_X,
    PosRatFunc.trop_one, PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two,
    PosRatFunc.vec4_three]
  exact Prod.ext (by ring) (by ring)

/-- Explicit piecewise-linear formula for `G_{II,⋆}^{α,β}(x, y)` on `ℝ²`. -/
@[simp] theorem gIITrop_apply (α β x y : ℝ) :
    gIITrop α β (x, y) =
      (y + min (min 0 (β + x)) (β + y) - min (min 0 (α + x)) (β + y),
       x + min (min 0 (α + x)) (α + y) - min (min 0 (α + x)) (β + y)) := by
  rw [gIITrop_def, gIIRat_def, tropParamPair_apply]
  simp only [PosRatFunc.trop_mul, PosRatFunc.trop_div, PosRatFunc.trop_add, PosRatFunc.trop_X,
    PosRatFunc.trop_one, PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two,
    PosRatFunc.vec4_three]
  exact Prod.ext (by ring) (by ring)

/-- Explicit piecewise-linear formula for `H_{III,⋆}^{A,α,β}(x, y)` on `ℝ²`. -/
@[simp] theorem hIIIATrop_apply (α β x y : ℝ) :
    hIIIATrop α β (x, y) =
      (y - α + min (α + x) (β + y) - min x y,
       x - β + min (α + x) (β + y) - min x y) := by
  rw [hIIIATrop_def, hIIIARat_def, tropParamPair_apply]
  simp only [PosRatFunc.trop_mul, PosRatFunc.trop_div, PosRatFunc.trop_add, PosRatFunc.trop_X,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three]
  exact Prod.ext (by ring) (by ring)

/-- Explicit piecewise-linear formula for `H_{III,⋆}^{B,α,β}(x, y)` on `ℝ²`. -/
@[simp] theorem hIIIBTrop_apply (α β x y : ℝ) :
    hIIIBTrop α β (x, y) =
      (y + min 0 (β + x + y) - min 0 (α + x + y),
       x + min 0 (α + x + y) - min 0 (β + x + y)) := by
  rw [hIIIBTrop_def, hIIIBRat_def, tropParamPair_apply]
  simp only [PosRatFunc.trop_mul, PosRatFunc.trop_div, PosRatFunc.trop_add, PosRatFunc.trop_X,
    PosRatFunc.trop_one, PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two,
    PosRatFunc.vec4_three]
  exact Prod.ext (by ring) (by ring)

private theorem sub_min_eq_max_sub (s u v : ℝ) :
    s - min u v = max (s - u) (s - v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

private theorem max4_eq_sub_min4_rev (s a b c d : ℝ) :
    max (max (max a b) c) d =
      s - min (min (min (s - d) (s - c)) (s - b)) (s - a) := by
  rw [sub_min_eq_max_sub, sub_min_eq_max_sub, sub_min_eq_max_sub]
  have hs : ∀ t : ℝ, s - (s - t) = t := fun t ↦ by ring
  simp only [hs]
  ac_rfl

/-- Max-plus ultra-discretization of `H_I^+` (via `S_{-ε}`) coincides with the min-plus
ultra-discretization `G_{I,⋆}` of `G_I`. -/
theorem tropMaxParamPair_hIPlusRat : tropMaxParamPair hIPlusRat = gITrop := by
  funext α β ⟨x, y⟩
  rw [tropMaxParamPair_apply, hIPlusRat_def, gITrop_apply]
  simp only [PosRatFunc.tropMax_mul, PosRatFunc.tropMax_div, PosRatFunc.tropMax_add,
    PosRatFunc.tropMax_X, PosRatFunc.tropMax_one, PosRatFunc.vec4_zero, PosRatFunc.vec4_one,
    PosRatFunc.vec4_two, PosRatFunc.vec4_three]
  rw [max4_eq_sub_min4_rev (α + β + x + y) β (α + x) (β + y) (α + β + x + y),
    max4_eq_sub_min4_rev (β + x + y) 0 x y (β + x + y),
    max4_eq_sub_min4_rev (α + β + x + y) α (α + x) (β + y) (α + β + x + y),
    max4_eq_sub_min4_rev (α + x + y) 0 x y (α + x + y)]
  have h1 : min (min (min (α + β + x + y - (α + β + x + y)) (α + β + x + y - (β + y)))
      (α + β + x + y - (α + x))) (α + β + x + y - β) =
      min (min (min 0 (α + x)) (β + y)) (α + x + y) := by ring_nf
  have h2 : min (min (min (β + x + y - (β + x + y)) (β + x + y - y)) (β + x + y - x))
      (β + x + y - 0) =
      min (min (min 0 (β + x)) (β + y)) (β + x + y) := by ring_nf
  have h3 : min (min (min (α + β + x + y - (α + β + x + y)) (α + β + x + y - (β + y)))
      (α + β + x + y - (α + x))) (α + β + x + y - α) =
      min (min (min 0 (α + x)) (β + y)) (β + x + y) := by ring_nf
  have h4 : min (min (min (α + x + y - (α + x + y)) (α + x + y - y)) (α + x + y - x))
      (α + x + y - 0) =
      min (min (min 0 (α + x)) (α + y)) (α + x + y) := by ring_nf
  rw [h1, h2, h3, h4]
  exact Prod.ext (by ring) (by ring)

/-- Max-plus ultra-discretization of `G_I` (via `S_{-ε}`) coincides with the min-plus
ultra-discretization `H_{I,⋆}^+` of `H_I^+`. -/
theorem tropMaxParamPair_gIRat : tropMaxParamPair gIRat = hIPlusTrop := by
  funext α β ⟨x, y⟩
  have hvec : (fun i : Fin 4 ↦ -PosRatFunc.vec4 x y α β i) =
      PosRatFunc.vec4 (-x) (-y) (-α) (-β) := by
    ext i
    fin_cases i <;> simp
  have hdual := congr_fun (congr_fun (congr_fun tropMaxParamPair_hIPlusRat (-α)) (-β)) (-x, -y)
  rw [tropMaxParamPair_apply, gITrop_def, tropParamPair_apply] at hdual
  simp only [PosRatFunc.tropMax_def] at hdual
  have hvec' : (fun i : Fin 4 ↦ -PosRatFunc.vec4 (-x) (-y) (-α) (-β) i) =
      PosRatFunc.vec4 x y α β := by
    ext i
    fin_cases i <;> simp
  rw [hvec'] at hdual
  rw [tropMaxParamPair_apply, hIPlusTrop_def, tropParamPair_apply]
  simp only [PosRatFunc.tropMax_def, hvec]
  exact Prod.ext
    (by have h1 := congrArg Prod.fst hdual; dsimp only at h1; linarith)
    (by have h2 := congrArg Prod.snd hdual; dsimp only at h2; linarith)

end Papers.arxiv_2504_21359
