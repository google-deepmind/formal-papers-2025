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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2504_21359.Defs

/-!
# Quadrirational Yang--Baxter Families and Parametric Probability Distributions

This module defines the concrete subtraction-free rational Yang--Baxter families
(`H_I^+`, `H_II^+`, `H_III^A`, `H_III^B`, `G_I`, `G_II`, and `F_Ga`), their canonical
ultra-discretizations (`H_{I,⋆}^+`, `G_{I,⋆}`, `H_{II,⋆}^+`, `G_{II,⋆}`, `H_{III,⋆}^A`,
`H_{III,⋆}^B`, and `F_{Ga,⋆}`), and the parametric probability distributions (`sExp`, `gBe'`,
`K`, `GIG`, `mExpB`, `mExpK`, `mExpGIG`) studied by Kondo, Nakajima, and Sasada
(`arXiv:2504.21359v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_21359.evalPair2`, `Papers.arxiv_2504_21359.tropPair2`,
  `Papers.arxiv_2504_21359.evalParamPair`, `Papers.arxiv_2504_21359.tropParamPair`,
  `Papers.arxiv_2504_21359.tropMaxParamPair`
* `Papers.arxiv_2504_21359.hIPlusRat`, `Papers.arxiv_2504_21359.hIIPlusRat`,
  `Papers.arxiv_2504_21359.hIIIARat`, `Papers.arxiv_2504_21359.hIIIBRat`,
  `Papers.arxiv_2504_21359.gIRat`, `Papers.arxiv_2504_21359.gIIRat`
* `Papers.arxiv_2504_21359.hIPlusMap`, `Papers.arxiv_2504_21359.hIIPlusMap`,
  `Papers.arxiv_2504_21359.hIIIAMap`, `Papers.arxiv_2504_21359.hIIIBMap`,
  `Papers.arxiv_2504_21359.gIMap`, `Papers.arxiv_2504_21359.gIIMap`
* `Papers.arxiv_2504_21359.hIPlusTrop`, `Papers.arxiv_2504_21359.hIIPlusTrop`,
  `Papers.arxiv_2504_21359.hIIIATrop`, `Papers.arxiv_2504_21359.hIIIBTrop`,
  `Papers.arxiv_2504_21359.gITrop`, `Papers.arxiv_2504_21359.gIITrop`
* `Papers.arxiv_2504_21359.sExpMeasure`, `Papers.arxiv_2504_21359.gBePrimeMeasure`,
  `Papers.arxiv_2504_21359.kummerMeasure`, `Papers.arxiv_2504_21359.gigParamMeasure`,
  `Papers.arxiv_2504_21359.mExpBMeasure`, `Papers.arxiv_2504_21359.mExpKMeasure`,
  `Papers.arxiv_2504_21359.mExpGIGMeasure`

## Source correspondence

* `sigma25-084.tex`:
  Section 2.2 (quadrirational maps `H_I^+`, `H_II^+`, `H_III^A`, `H_III^B`, `I`, `θ_α`,
  `G_I`, `G_II`, and their ultra-discretizations, lines 278--414),
  Section 3.2 (probability distributions `Ga`, `sExp`, `gBe'`, `K`, `GIG`, `mExpB`, `mExpK`,
  `mExpGIG`, lines 510--566 and 637),
  Section 3.3 (`F_Ga` and `F_Exp`, line 643).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### 1. Evaluation and tropicalization of rational map pairs -/

/-- Positive-orthant map `PosReal × PosReal → PosReal × PosReal` induced by `(f₁, f₂)` in
`ℝ₊(x, y)`. -/
def evalPair2 (f : PosRatFunc 2 × PosRatFunc 2) (p : PosReal × PosReal) :
    PosReal × PosReal :=
  (f.1.evalPos (PosRatFunc.vec2 p.1 p.2), f.2.evalPos (PosRatFunc.vec2 p.1 p.2))

@[simp] theorem evalPair2_apply (f : PosRatFunc 2 × PosRatFunc 2) (p : PosReal × PosReal) :
    evalPair2 f p =
      (f.1.evalPos (PosRatFunc.vec2 p.1 p.2), f.2.evalPos (PosRatFunc.vec2 p.1 p.2)) := by rfl

/-- Ultra-discretized map `ℝ × ℝ → ℝ × ℝ` induced by `(f₁, f₂)` in `ℝ₊(x, y)`. -/
def tropPair2 (f : PosRatFunc 2 × PosRatFunc 2) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f.1.trop (PosRatFunc.vec2 p.1 p.2), f.2.trop (PosRatFunc.vec2 p.1 p.2))

@[simp] theorem tropPair2_apply (f : PosRatFunc 2 × PosRatFunc 2) (p : ℝ × ℝ) :
    tropPair2 f p =
      (f.1.trop (PosRatFunc.vec2 p.1 p.2), f.2.trop (PosRatFunc.vec2 p.1 p.2)) := by rfl

/-- Parametrized positive-orthant family `PosReal → PosReal → PosReal × PosReal → PosReal × PosReal`
induced by `(f₁, f₂)` in `ℝ₊(x, y, α, β)`. -/
def evalParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : PosReal)
    (p : PosReal × PosReal) : PosReal × PosReal :=
  (f.1.evalPos (PosRatFunc.vec4 p.1 p.2 α β), f.2.evalPos (PosRatFunc.vec4 p.1 p.2 α β))

@[simp] theorem evalParamPair_apply (f : PosRatFunc 4 × PosRatFunc 4) (α β : PosReal)
    (p : PosReal × PosReal) :
    evalParamPair f α β p =
      (f.1.evalPos (PosRatFunc.vec4 p.1 p.2 α β), f.2.evalPos (PosRatFunc.vec4 p.1 p.2 α β)) := by
  rfl

/-- Parametrized min-plus ultra-discretized family `ℝ → ℝ → ℝ × ℝ → ℝ × ℝ` induced by
`(f₁, f₂)` in `ℝ₊(x, y, α, β)`. -/
def tropParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f.1.trop (PosRatFunc.vec4 p.1 p.2 α β), f.2.trop (PosRatFunc.vec4 p.1 p.2 α β))

@[simp] theorem tropParamPair_apply (f : PosRatFunc 4 × PosRatFunc 4) (α β : ℝ) (p : ℝ × ℝ) :
    tropParamPair f α β p =
      (f.1.trop (PosRatFunc.vec4 p.1 p.2 α β), f.2.trop (PosRatFunc.vec4 p.1 p.2 α β)) := by rfl

/-- Parametrized max-plus ultra-discretized family `ℝ → ℝ → ℝ × ℝ → ℝ × ℝ` induced by
`(f₁, f₂)` in `ℝ₊(x, y, α, β)` (corresponding to `S_{-ε}`). -/
def tropMaxParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f.1.tropMax (PosRatFunc.vec4 p.1 p.2 α β), f.2.tropMax (PosRatFunc.vec4 p.1 p.2 α β))

@[simp] theorem tropMaxParamPair_apply (f : PosRatFunc 4 × PosRatFunc 4) (α β : ℝ) (p : ℝ × ℝ) :
    tropMaxParamPair f α β p =
      (f.1.tropMax (PosRatFunc.vec4 p.1 p.2 α β), f.2.tropMax (PosRatFunc.vec4 p.1 p.2 α β)) := by
  rfl

/-! ### 2. Subtraction-free quadrirational Yang--Baxter families and `F_Ga` -/

section QuadrirationalDefs

private abbrev x4 : PosRatFunc 4 := PosRatFunc.X 0
private abbrev y4 : PosRatFunc 4 := PosRatFunc.X 1
private abbrev a4 : PosRatFunc 4 := PosRatFunc.X 2
private abbrev b4 : PosRatFunc 4 := PosRatFunc.X 3

/-- Classical Gamma subtraction-free rational pair `F_Ga(x, y) = (x + y, x / y)` in `ℝ₊(x, y)²`. -/
def fGaRat : PosRatFunc 2 × PosRatFunc 2 :=
  (PosRatFunc.X 0 + PosRatFunc.X 1, PosRatFunc.X 0 / PosRatFunc.X 1)

theorem fGaRat_def :
    fGaRat = (PosRatFunc.X 0 + PosRatFunc.X 1, PosRatFunc.X 0 / PosRatFunc.X 1) := by rfl

/-- Positive-orthant Gamma map `F_Ga : PosReal × PosReal → PosReal × PosReal`. -/
def fGaMap : PosReal × PosReal → PosReal × PosReal := evalPair2 fGaRat

theorem fGaMap_def : fGaMap = evalPair2 fGaRat := by rfl

/-- Ultra-discretized Gamma / exponential map `F_Exp(x, y) = (min x y, x - y)`. -/
def fExpMap (p : ℝ × ℝ) : ℝ × ℝ := (min p.1 p.2, p.1 - p.2)

@[simp] theorem fExpMap_apply (p : ℝ × ℝ) : fExpMap p = (min p.1 p.2, p.1 - p.2) := by rfl

/-- Subtraction-free rational pair `H_I^{+,α,β}` in `ℝ₊(x, y, α, β)²`. -/
def hIPlusRat : PosRatFunc 4 × PosRatFunc 4 :=
  ((y4 / a4) * ((b4 + a4 * x4 + b4 * y4 + a4 * b4 * x4 * y4) /
      (1 + x4 + y4 + b4 * x4 * y4)),
   (x4 / b4) * ((a4 + a4 * x4 + b4 * y4 + a4 * b4 * x4 * y4) /
      (1 + x4 + y4 + a4 * x4 * y4)))

theorem hIPlusRat_def : hIPlusRat =
  ((PosRatFunc.X 1 / PosRatFunc.X 2) *
      ((PosRatFunc.X 3 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1 +
          PosRatFunc.X 2 * PosRatFunc.X 3 * PosRatFunc.X 0 * PosRatFunc.X 1) /
        (1 + PosRatFunc.X 0 + PosRatFunc.X 1 +
          PosRatFunc.X 3 * PosRatFunc.X 0 * PosRatFunc.X 1)),
   (PosRatFunc.X 0 / PosRatFunc.X 3) *
      ((PosRatFunc.X 2 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1 +
          PosRatFunc.X 2 * PosRatFunc.X 3 * PosRatFunc.X 0 * PosRatFunc.X 1) /
        (1 + PosRatFunc.X 0 + PosRatFunc.X 1 +
          PosRatFunc.X 2 * PosRatFunc.X 0 * PosRatFunc.X 1))) := by rfl

/-- Subtraction-free rational pair `H_II^{+,α,β}` in `ℝ₊(x, y, α, β)²`. -/
def hIIPlusRat : PosRatFunc 4 × PosRatFunc 4 :=
  ((y4 / a4) * ((b4 + a4 * x4 + b4 * y4) / (1 + x4 + y4)),
   (x4 / b4) * ((a4 + a4 * x4 + b4 * y4) / (1 + x4 + y4)))

theorem hIIPlusRat_def : hIIPlusRat =
  ((PosRatFunc.X 1 / PosRatFunc.X 2) *
      ((PosRatFunc.X 3 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1) /
        (1 + PosRatFunc.X 0 + PosRatFunc.X 1)),
   (PosRatFunc.X 0 / PosRatFunc.X 3) *
      ((PosRatFunc.X 2 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1) /
        (1 + PosRatFunc.X 0 + PosRatFunc.X 1))) := by rfl

/-- Subtraction-free rational pair `H_III^{A,α,β}` in `ℝ₊(x, y, α, β)²`. -/
def hIIIARat : PosRatFunc 4 × PosRatFunc 4 :=
  ((y4 / a4) * ((a4 * x4 + b4 * y4) / (x4 + y4)),
   (x4 / b4) * ((a4 * x4 + b4 * y4) / (x4 + y4)))

theorem hIIIARat_def : hIIIARat =
  ((PosRatFunc.X 1 / PosRatFunc.X 2) *
      ((PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1) /
        (PosRatFunc.X 0 + PosRatFunc.X 1)),
   (PosRatFunc.X 0 / PosRatFunc.X 3) *
      ((PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1) /
        (PosRatFunc.X 0 + PosRatFunc.X 1))) := by rfl

/-- Subtraction-free rational pair `H_III^{B,α,β}` in `ℝ₊(x, y, α, β)²`. -/
def hIIIBRat : PosRatFunc 4 × PosRatFunc 4 :=
  (y4 * ((1 + b4 * x4 * y4) / (1 + a4 * x4 * y4)),
   x4 * ((1 + a4 * x4 * y4) / (1 + b4 * x4 * y4)))

theorem hIIIBRat_def : hIIIBRat =
  (PosRatFunc.X 1 * ((1 + PosRatFunc.X 3 * PosRatFunc.X 0 * PosRatFunc.X 1) /
      (1 + PosRatFunc.X 2 * PosRatFunc.X 0 * PosRatFunc.X 1)),
   PosRatFunc.X 0 * ((1 + PosRatFunc.X 2 * PosRatFunc.X 0 * PosRatFunc.X 1) /
      (1 + PosRatFunc.X 3 * PosRatFunc.X 0 * PosRatFunc.X 1))) := by rfl

/-- Subtraction-free rational pair `G_I^{α,β}` in `ℝ₊(x, y, α, β)²`. -/
def gIRat : PosRatFunc 4 × PosRatFunc 4 :=
  (y4 * ((1 + b4 * x4 + b4 * y4 + b4 * x4 * y4) /
      (1 + a4 * x4 + b4 * y4 + a4 * x4 * y4)),
   x4 * ((1 + a4 * x4 + a4 * y4 + a4 * x4 * y4) /
      (1 + a4 * x4 + b4 * y4 + b4 * x4 * y4)))

theorem gIRat_def : gIRat =
  (PosRatFunc.X 1 *
      ((1 + PosRatFunc.X 3 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1 +
          PosRatFunc.X 3 * PosRatFunc.X 0 * PosRatFunc.X 1) /
        (1 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1 +
          PosRatFunc.X 2 * PosRatFunc.X 0 * PosRatFunc.X 1)),
   PosRatFunc.X 0 *
      ((1 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 2 * PosRatFunc.X 1 +
          PosRatFunc.X 2 * PosRatFunc.X 0 * PosRatFunc.X 1) /
        (1 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1 +
          PosRatFunc.X 3 * PosRatFunc.X 0 * PosRatFunc.X 1))) := by rfl

/-- Subtraction-free rational pair `G_II^{α,β}` in `ℝ₊(x, y, α, β)²`. -/
def gIIRat : PosRatFunc 4 × PosRatFunc 4 :=
  (y4 * ((1 + b4 * x4 + b4 * y4) / (1 + a4 * x4 + b4 * y4)),
   x4 * ((1 + a4 * x4 + a4 * y4) / (1 + a4 * x4 + b4 * y4)))

theorem gIIRat_def : gIIRat =
  (PosRatFunc.X 1 * ((1 + PosRatFunc.X 3 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1) /
      (1 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1)),
   PosRatFunc.X 0 * ((1 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 2 * PosRatFunc.X 1) /
      (1 + PosRatFunc.X 2 * PosRatFunc.X 0 + PosRatFunc.X 3 * PosRatFunc.X 1))) := by rfl

/-- Positive-orthant inversion bijection `I(x) = 1 / x` on `PosReal`. -/
def invPos : PosReal ≃ PosReal where
  toFun x := ⟨x.1⁻¹, inv_pos.mpr x.2⟩
  invFun x := ⟨x.1⁻¹, inv_pos.mpr x.2⟩
  left_inv x := Subtype.ext (inv_inv x.1)
  right_inv x := Subtype.ext (inv_inv x.1)

@[simp] theorem invPos_coe (x : PosReal) : ((invPos x : PosReal) : ℝ) = x.1⁻¹ := by rfl

/-- Positive-orthant scaling bijection `θ_α(x) = α * x` on `PosReal`. -/
def thetaPos (α : PosReal) : PosReal ≃ PosReal where
  toFun x := ⟨α.1 * x.1, mul_pos α.2 x.2⟩
  invFun x := ⟨α.1⁻¹ * x.1, mul_pos (inv_pos.mpr α.2) x.2⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ α.2.ne' x.1)
  right_inv x := Subtype.ext (mul_inv_cancel_left₀ α.2.ne' x.1)

@[simp] theorem thetaPos_coe (α x : PosReal) : ((thetaPos α x : PosReal) : ℝ) = α.1 * x.1 := by
  rfl

@[simp] theorem thetaPos_symm_coe (α x : PosReal) :
    (((thetaPos α).symm x : PosReal) : ℝ) = α.1⁻¹ * x.1 := by rfl

/-- Positive-orthant quadrirational Yang--Baxter family `H_I^+`. -/
def hIPlusMap : PosReal → PosReal → PosReal × PosReal → PosReal × PosReal :=
  evalParamPair hIPlusRat

theorem hIPlusMap_def : hIPlusMap = evalParamPair hIPlusRat := by rfl

/-- Positive-orthant quadrirational Yang--Baxter family `H_II^+`. -/
def hIIPlusMap : PosReal → PosReal → PosReal × PosReal → PosReal × PosReal :=
  evalParamPair hIIPlusRat

theorem hIIPlusMap_def : hIIPlusMap = evalParamPair hIIPlusRat := by rfl

/-- Positive-orthant quadrirational Yang--Baxter family `H_III^A`. -/
def hIIIAMap : PosReal → PosReal → PosReal × PosReal → PosReal × PosReal :=
  evalParamPair hIIIARat

theorem hIIIAMap_def : hIIIAMap = evalParamPair hIIIARat := by rfl

/-- Positive-orthant quadrirational Yang--Baxter family `H_III^B`. -/
def hIIIBMap : PosReal → PosReal → PosReal × PosReal → PosReal × PosReal :=
  evalParamPair hIIIBRat

theorem hIIIBMap_def : hIIIBMap = evalParamPair hIIIBRat := by rfl

/-- Positive-orthant family `G_I^{α,β} = ((I ∘ θ_α) × id) ∘ H_I^{+,α,β} ∘ (id × (I ∘ θ_β))`. -/
def gIMap (α β : PosReal) : PosReal × PosReal → PosReal × PosReal :=
  Prod.map (invPos ∘ thetaPos α) id ∘ hIPlusMap α β ∘ Prod.map id (invPos ∘ thetaPos β)

theorem gIMap_def (α β : PosReal) :
    gIMap α β =
      Prod.map (invPos ∘ thetaPos α) id ∘ hIPlusMap α β ∘ Prod.map id (invPos ∘ thetaPos β) := by
  rfl

/-- Positive-orthant family
`G_II^{α,β} = (θ_{α⁻¹} × θ_{β⁻¹}) ∘ H_II^{+,α⁻¹,β⁻¹} ∘ (θ_α × θ_β)`. -/
def gIIMap (α β : PosReal) : PosReal × PosReal → PosReal × PosReal :=
  Prod.map (thetaPos (invPos α)) (thetaPos (invPos β)) ∘
    hIIPlusMap (invPos α) (invPos β) ∘
    Prod.map (thetaPos α) (thetaPos β)

theorem gIIMap_def (α β : PosReal) :
    gIIMap α β =
      Prod.map (thetaPos (invPos α)) (thetaPos (invPos β)) ∘
        hIIPlusMap (invPos α) (invPos β) ∘
        Prod.map (thetaPos α) (thetaPos β) := by rfl

/-- Ultra-discretized quadrirational family `H_{I,⋆}^+` on `ℝ²`. -/
def hIPlusTrop : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := tropParamPair hIPlusRat

theorem hIPlusTrop_def : hIPlusTrop = tropParamPair hIPlusRat := by rfl

/-- Ultra-discretized quadrirational family `G_{I,⋆}` on `ℝ²`. -/
def gITrop : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := tropParamPair gIRat

theorem gITrop_def : gITrop = tropParamPair gIRat := by rfl

/-- Ultra-discretized quadrirational family `H_{II,⋆}^+` on `ℝ²`. -/
def hIIPlusTrop : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := tropParamPair hIIPlusRat

theorem hIIPlusTrop_def : hIIPlusTrop = tropParamPair hIIPlusRat := by rfl

/-- Ultra-discretized quadrirational family `G_{II,⋆}` on `ℝ²`. -/
def gIITrop : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := tropParamPair gIIRat

theorem gIITrop_def : gIITrop = tropParamPair gIIRat := by rfl

/-- Ultra-discretized quadrirational family `H_{III,⋆}^A` on `ℝ²`. -/
def hIIIATrop : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := tropParamPair hIIIARat

theorem hIIIATrop_def : hIIIATrop = tropParamPair hIIIARat := by rfl

/-- Ultra-discretized quadrirational family `H_{III,⋆}^B` on `ℝ²`. -/
def hIIIBTrop : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := tropParamPair hIIIBRat

theorem hIIIBTrop_def : hIIIBTrop = tropParamPair hIIIBRat := by rfl

end QuadrirationalDefs

/-! ### 3. Parametric probability distributions (`Ga`, `sExp`, `gBe'`, `K`, `GIG`, `mExp*`) -/

/-- The Gamma distribution `Ga(λ, a)` with shape `λ > 0` and rate `a > 0`, canonically reusing
`ProbabilityTheory.gammaMeasure`. -/
abbrev gaMeasure (lam a : ℝ) : Measure ℝ := ProbabilityTheory.gammaMeasure lam a

/-- Unnormalized density kernel `e^{-λ x} 1_{x > a}` of the shifted exponential distribution
`sExp(λ, a)`. -/
def sExpKernel (lam a x : ℝ) : ℝ := if a < x then Real.exp (-lam * x) else 0

theorem sExpKernel_def (lam a x : ℝ) :
    sExpKernel lam a x = if a < x then Real.exp (-lam * x) else 0 := by rfl

/-- Normalizing constant `Z = ∫ e^{-λ x} 1_{x > a} dx` of `sExp(λ, a)`. -/
def sExpNormConst (lam a : ℝ) : ℝ := ∫ x, sExpKernel lam a x

theorem sExpNormConst_def (lam a : ℝ) : sExpNormConst lam a = ∫ x, sExpKernel lam a x := by rfl

/-- Normalized real density of the shifted exponential distribution `sExp(λ, a)` (`λ > 0`). -/
def sExpPDFReal (lam a x : ℝ) : ℝ :=
  if 0 < lam then sExpKernel lam a x / sExpNormConst lam a else 0

theorem sExpPDFReal_def (lam a x : ℝ) :
    sExpPDFReal lam a x = if 0 < lam then sExpKernel lam a x / sExpNormConst lam a else 0 := by
  rfl

/-- Shifted exponential probability distribution `sExp(λ, a)` on `ℝ`. -/
def sExpMeasure (lam a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (sExpPDFReal lam a x)

theorem sExpMeasure_def (lam a : ℝ) :
    sExpMeasure lam a = volume.withDensity fun x ↦ ENNReal.ofReal (sExpPDFReal lam a x) := by rfl

/-- Unnormalized density kernel `x^{λ-1} (1 + p x)^{-a - λ/2} (1 + q x⁻¹)^{-b + λ/2} 1_{x > 0}`
of the generalized beta prime distribution `gBe'(λ, a, b; p, q)`. -/
def gBePrimeKernel (lam a b p q x : ℝ) : ℝ :=
  if 0 < x then
    x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) * (1 + q * x⁻¹) ^ (-b + lam / 2)
  else 0

theorem gBePrimeKernel_def (lam a b p q x : ℝ) :
    gBePrimeKernel lam a b p q x =
      if 0 < x then
        x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) * (1 + q * x⁻¹) ^ (-b + lam / 2)
      else 0 := by rfl

/-- Normalizing constant `Z` of `gBe'(λ, a, b; p, q)`. -/
def gBePrimeNormConst (lam a b p q : ℝ) : ℝ := ∫ x, gBePrimeKernel lam a b p q x

theorem gBePrimeNormConst_def (lam a b p q : ℝ) :
    gBePrimeNormConst lam a b p q = ∫ x, gBePrimeKernel lam a b p q x := by rfl

/-- Normalized real density of `gBe'(λ, a, b; p, q)` (`p, q > 0`, `-b < λ/2 < a`). -/
def gBePrimePDFReal (lam a b p q x : ℝ) : ℝ :=
  if 0 < p ∧ 0 < q ∧ -b < lam / 2 ∧ lam / 2 < a then
    gBePrimeKernel lam a b p q x / gBePrimeNormConst lam a b p q
  else 0

theorem gBePrimePDFReal_def (lam a b p q x : ℝ) :
    gBePrimePDFReal lam a b p q x =
      if 0 < p ∧ 0 < q ∧ -b < lam / 2 ∧ lam / 2 < a then
        gBePrimeKernel lam a b p q x / gBePrimeNormConst lam a b p q
      else 0 := by rfl

/-- Generalized beta prime probability distribution `gBe'(λ, a, b; p, q)`. -/
def gBePrimeMeasure (lam a b p q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gBePrimePDFReal lam a b p q x)

theorem gBePrimeMeasure_def (lam a b p q : ℝ) :
    gBePrimeMeasure lam a b p q =
      volume.withDensity fun x ↦ ENNReal.ofReal (gBePrimePDFReal lam a b p q x) := by rfl

/-- Unnormalized density kernel `x^{λ-1} e^{-a p x} (1 + q x⁻¹)^{-b + λ/2} 1_{x > 0}` of the
Kummer distribution of Type 2 `K(λ, a, b; p, q)`. -/
def kummerKernel (lam a b p q x : ℝ) : ℝ :=
  if 0 < x then
    x ^ (lam - 1) * Real.exp (-a * p * x) * (1 + q * x⁻¹) ^ (-b + lam / 2)
  else 0

theorem kummerKernel_def (lam a b p q x : ℝ) :
    kummerKernel lam a b p q x =
      if 0 < x then
        x ^ (lam - 1) * Real.exp (-a * p * x) * (1 + q * x⁻¹) ^ (-b + lam / 2)
      else 0 := by rfl

/-- Normalizing constant `Z` of `K(λ, a, b; p, q)`. -/
def kummerNormConst (lam a b p q : ℝ) : ℝ := ∫ x, kummerKernel lam a b p q x

theorem kummerNormConst_def (lam a b p q : ℝ) :
    kummerNormConst lam a b p q = ∫ x, kummerKernel lam a b p q x := by rfl

/-- Normalized real density of `K(λ, a, b; p, q)` (`p, q > 0`, `a > 0`, `-b < λ/2`). -/
def kummerPDFReal (lam a b p q x : ℝ) : ℝ :=
  if 0 < p ∧ 0 < q ∧ 0 < a ∧ -b < lam / 2 then
    kummerKernel lam a b p q x / kummerNormConst lam a b p q
  else 0

theorem kummerPDFReal_def (lam a b p q x : ℝ) :
    kummerPDFReal lam a b p q x =
      if 0 < p ∧ 0 < q ∧ 0 < a ∧ -b < lam / 2 then
        kummerKernel lam a b p q x / kummerNormConst lam a b p q
      else 0 := by rfl

/-- Kummer Type 2 probability distribution `K(λ, a, b; p, q)`. -/
def kummerMeasure (lam a b p q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (kummerPDFReal lam a b p q x)

theorem kummerMeasure_def (lam a b p q : ℝ) :
    kummerMeasure lam a b p q =
      volume.withDensity fun x ↦ ENNReal.ofReal (kummerPDFReal lam a b p q x) := by rfl

/-- Unnormalized density kernel `x^{λ-1} e^{-a p x - b q x⁻¹} 1_{x > 0}` of the 5-parameter
generalized inverse Gaussian distribution `GIG(λ, a, b; p, q)`. -/
def gigParamKernel (lam a b p q x : ℝ) : ℝ :=
  if 0 < x then x ^ (lam - 1) * Real.exp (-a * p * x - b * q * x⁻¹) else 0

theorem gigParamKernel_def (lam a b p q x : ℝ) :
    gigParamKernel lam a b p q x =
      if 0 < x then x ^ (lam - 1) * Real.exp (-a * p * x - b * q * x⁻¹) else 0 := by rfl

/-- Normalizing constant `Z` of `GIG(λ, a, b; p, q)`. -/
def gigParamNormConst (lam a b p q : ℝ) : ℝ := ∫ x, gigParamKernel lam a b p q x

theorem gigParamNormConst_def (lam a b p q : ℝ) :
    gigParamNormConst lam a b p q = ∫ x, gigParamKernel lam a b p q x := by rfl

/-- Normalized real density of `GIG(λ, a, b; p, q)` (`p, q > 0`, `a, b > 0`). -/
def gigParamPDFReal (lam a b p q x : ℝ) : ℝ :=
  if 0 < p ∧ 0 < q ∧ 0 < a ∧ 0 < b then
    gigParamKernel lam a b p q x / gigParamNormConst lam a b p q
  else 0

theorem gigParamPDFReal_def (lam a b p q x : ℝ) :
    gigParamPDFReal lam a b p q x =
      if 0 < p ∧ 0 < q ∧ 0 < a ∧ 0 < b then
        gigParamKernel lam a b p q x / gigParamNormConst lam a b p q
      else 0 := by rfl

/-- Generalized inverse Gaussian probability distribution `GIG(λ, a, b; p, q)`. -/
def gigParamMeasure (lam a b p q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gigParamPDFReal lam a b p q x)

theorem gigParamMeasure_def (lam a b p q : ℝ) :
    gigParamMeasure lam a b p q =
      volume.withDensity fun x ↦ ENNReal.ofReal (gigParamPDFReal lam a b p q x) := by rfl

/-- Unnormalized density kernel of the mixed exponential distribution of beta type
`mExpB(λ, a, b; p, q)`:
`e^{-λ x} (e^{(a + λ/2)(x + p)} 1_{x < -p} + 1_{x > -p})`
`  * (1_{x < q} + e^{-(b - λ/2)(x - q)} 1_{x > q})`. -/
def mExpBKernel (lam a b p q x : ℝ) : ℝ :=
  Real.exp (-lam * x) *
    ((if x < -p then Real.exp ((a + lam / 2) * (x + p)) else 0) + (if -p < x then 1 else 0)) *
    ((if x < q then 1 else 0) + (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0))

theorem mExpBKernel_def (lam a b p q x : ℝ) :
    mExpBKernel lam a b p q x =
      Real.exp (-lam * x) *
        ((if x < -p then Real.exp ((a + lam / 2) * (x + p)) else 0) +
          (if -p < x then 1 else 0)) *
        ((if x < q then 1 else 0) +
          (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0)) := by
  rfl

/-- Normalizing constant `Z` of `mExpB(λ, a, b; p, q)`. -/
def mExpBNormConst (lam a b p q : ℝ) : ℝ := ∫ x, mExpBKernel lam a b p q x

theorem mExpBNormConst_def (lam a b p q : ℝ) :
    mExpBNormConst lam a b p q = ∫ x, mExpBKernel lam a b p q x := by rfl

/-- Normalized real density of `mExpB(λ, a, b; p, q)` (`-b < λ/2 < a`). -/
def mExpBPDFReal (lam a b p q x : ℝ) : ℝ :=
  if -b < lam / 2 ∧ lam / 2 < a then
    mExpBKernel lam a b p q x / mExpBNormConst lam a b p q
  else 0

theorem mExpBPDFReal_def (lam a b p q x : ℝ) :
    mExpBPDFReal lam a b p q x =
      if -b < lam / 2 ∧ lam / 2 < a then
        mExpBKernel lam a b p q x / mExpBNormConst lam a b p q
      else 0 := by rfl

/-- Mixed exponential probability distribution of beta type `mExpB(λ, a, b; p, q)` (`= gBe'_⋆`). -/
def mExpBMeasure (lam a b p q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (mExpBPDFReal lam a b p q x)

theorem mExpBMeasure_def (lam a b p q : ℝ) :
    mExpBMeasure lam a b p q =
      volume.withDensity fun x ↦ ENNReal.ofReal (mExpBPDFReal lam a b p q x) := by rfl

/-- Unnormalized density kernel of the mixed exponential distribution of Kummer type
`mExpK(λ, a, b; p, q)`:
`e^{-λ x} 1_{x > -p - a} (1_{x < q} + e^{-(b - λ/2)(x - q)} 1_{x > q})`. -/
def mExpKKernel (lam a b p q x : ℝ) : ℝ :=
  Real.exp (-lam * x) * (if -p - a < x then 1 else 0) *
    ((if x < q then 1 else 0) + (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0))

theorem mExpKKernel_def (lam a b p q x : ℝ) :
    mExpKKernel lam a b p q x =
      Real.exp (-lam * x) * (if -p - a < x then 1 else 0) *
        ((if x < q then 1 else 0) +
          (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0)) := by rfl

/-- Normalizing constant `Z` of `mExpK(λ, a, b; p, q)`. -/
def mExpKNormConst (lam a b p q : ℝ) : ℝ := ∫ x, mExpKKernel lam a b p q x

theorem mExpKNormConst_def (lam a b p q : ℝ) :
    mExpKNormConst lam a b p q = ∫ x, mExpKKernel lam a b p q x := by rfl

/-- Normalized real density of `mExpK(λ, a, b; p, q)` (`-b < λ/2`). -/
def mExpKPDFReal (lam a b p q x : ℝ) : ℝ :=
  if -b < lam / 2 then mExpKKernel lam a b p q x / mExpKNormConst lam a b p q else 0

theorem mExpKPDFReal_def (lam a b p q x : ℝ) :
    mExpKPDFReal lam a b p q x =
      if -b < lam / 2 then mExpKKernel lam a b p q x / mExpKNormConst lam a b p q else 0 := by rfl

/-- Mixed exponential probability distribution of Kummer type `mExpK(λ, a, b; p, q)` (`= K_⋆`). -/
def mExpKMeasure (lam a b p q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (mExpKPDFReal lam a b p q x)

theorem mExpKMeasure_def (lam a b p q : ℝ) :
    mExpKMeasure lam a b p q =
      volume.withDensity fun x ↦ ENNReal.ofReal (mExpKPDFReal lam a b p q x) := by rfl

/-- Unnormalized density kernel `e^{-λ x} 1_{x > -p - a} 1_{x < b + q}` of the mixed exponential
distribution of GIG type `mExpGIG(λ, a, b; p, q)`. -/
def mExpGIGKernel (lam a b p q x : ℝ) : ℝ :=
  Real.exp (-lam * x) * (if -p - a < x then 1 else 0) * (if x < b + q then 1 else 0)

theorem mExpGIGKernel_def (lam a b p q x : ℝ) :
    mExpGIGKernel lam a b p q x =
      Real.exp (-lam * x) * (if -p - a < x then 1 else 0) * (if x < b + q then 1 else 0) := by rfl

/-- Normalizing constant `Z` of `mExpGIG(λ, a, b; p, q)`. -/
def mExpGIGNormConst (lam a b p q : ℝ) : ℝ := ∫ x, mExpGIGKernel lam a b p q x

theorem mExpGIGNormConst_def (lam a b p q : ℝ) :
    mExpGIGNormConst lam a b p q = ∫ x, mExpGIGKernel lam a b p q x := by rfl

/-- Normalized real density of `mExpGIG(λ, a, b; p, q)` (`a + b + p + q > 0`). -/
def mExpGIGPDFReal (lam a b p q x : ℝ) : ℝ :=
  if 0 < a + b + p + q then mExpGIGKernel lam a b p q x / mExpGIGNormConst lam a b p q else 0

theorem mExpGIGPDFReal_def (lam a b p q x : ℝ) :
    mExpGIGPDFReal lam a b p q x =
      if 0 < a + b + p + q then
        mExpGIGKernel lam a b p q x / mExpGIGNormConst lam a b p q
      else 0 := by rfl

/-- Mixed exponential probability distribution of GIG type `mExpGIG(λ, a, b; p, q)` (`= GIG_⋆`). -/
def mExpGIGMeasure (lam a b p q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (mExpGIGPDFReal lam a b p q x)

theorem mExpGIGMeasure_def (lam a b p q : ℝ) :
    mExpGIGMeasure lam a b p q =
      volume.withDensity fun x ↦ ENNReal.ofReal (mExpGIGPDFReal lam a b p q x) := by rfl

/-- Symbolic alias `gBe'_⋆ = mExpB` for the ultra-discretized generalized beta prime law. -/
abbrev gBePrimeTropMeasure : ℝ → ℝ → ℝ → ℝ → ℝ → Measure ℝ := mExpBMeasure

/-- Symbolic alias `K_⋆ = mExpK` for the ultra-discretized Kummer Type 2 law. -/
abbrev kummerTropMeasure : ℝ → ℝ → ℝ → ℝ → ℝ → Measure ℝ := mExpKMeasure

/-- Symbolic alias `GIG_⋆ = mExpGIG` for the ultra-discretized generalized inverse Gaussian law. -/
abbrev gigParamTropMeasure : ℝ → ℝ → ℝ → ℝ → ℝ → Measure ℝ := mExpGIGMeasure

end Papers.arxiv_2504_21359
