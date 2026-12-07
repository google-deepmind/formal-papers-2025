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

public import Papers.arxiv_2504_21359.ParametricDistributions
public import Papers.arxiv_2504_21359.QuadrirationalMaps

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Positive-Temperature Independence Preservation for `F_Ga` and Quadrirational Yang--Baxter Maps

This module proves unconditionally under standard Lean axioms the positive-temperature independence
preserving (IP) properties used in Section 3.3 of Kondo, Nakajima, and Sasada
(`arXiv:2504.21359v3`):

1. Canonical positive-orthant `ProbabilityMeasure PosReal` constructors (`gaPosProb`,
   `gBePrimePosProb`, `kummerPosProb`, `gigParamPosProb`), non-Dirac properties, and the general
   bridge from product-measure pushforwards to independent random variables (`IndepFun` and
   `HasLaw`).
2. A reusable two-dimensional positive-orthant Jacobian change-of-variables engine deducing both
   normalizing-constant proportionality and product-measure pushforward identities directly from
   unnormalized kernel identities.
3. Classical Gamma / Beta-prime independence preservation under `F_Ga(x, y) = (x + y, x / y)`.
4. Unconditional proofs of all three cases `(i)`, `(ii)`, `(iii)` of Theorem 3.8 for
`H_I^{+,α,β}` with `gBe'`, `H_II^{+,α,β}` with `K`, and
   `H_III^{A,α,β}` with `GIG`, both as `ProbabilityMeasure PosReal` pushforward identities and as
   `IndepFun` / `HasLaw` theorems on `PosReal`-valued random variables, together with
   `HasIPProperty` corollaries.

## Main declarations

* `Papers.arxiv_2504_21359.gaPosProb`, `Papers.arxiv_2504_21359.gBePrimePosProb`,
  `Papers.arxiv_2504_21359.kummerPosProb`, `Papers.arxiv_2504_21359.gigParamPosProb`
* `Papers.arxiv_2504_21359.indepFun_and_hasLaw_of_map_prod_eq`,
  `Papers.arxiv_2504_21359.hasLaw_posRealProbOfMeasure_iff`
* `Papers.arxiv_2504_21359.bijective_fGaMap`,
  `Papers.arxiv_2504_21359.map_fGaMap_ga_prod`,
  `Papers.arxiv_2504_21359.indepFun_fGaMap_ga`,
  `Papers.arxiv_2504_21359.hasIPProperty_fGaMap`
* `Papers.arxiv_2504_21359.map_hIPlusMap_gBePrime_prod`,
  `Papers.arxiv_2504_21359.indepFun_hIPlusMap_gBePrime`,
  `Papers.arxiv_2504_21359.hasIPProperty_hIPlusMap`
* `Papers.arxiv_2504_21359.map_hIIPlusMap_kummer_prod`,
  `Papers.arxiv_2504_21359.indepFun_hIIPlusMap_kummer`,
  `Papers.arxiv_2504_21359.hasIPProperty_hIIPlusMap`
* `Papers.arxiv_2504_21359.map_hIIIAMap_gigParam_prod`,
  `Papers.arxiv_2504_21359.indepFun_hIIIAMap_gigParam`,
  `Papers.arxiv_2504_21359.hasIPProperty_hIIIAMap`

## Source correspondence

* `sigma25-084.tex`:
  Section 3.3 (`F_Ga` classical Gamma IP example, line 643; Theorem 3.8 `\label{thm:ip-quad-su}`,
  lines 651--675).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 1. Map regularity, `PosReal` probability laws, and random-variable pushforward bridge -/

/-- Continuity of `evalPair2 f` on `PosReal × PosReal` for a subtraction-free rational pair `f`. -/
theorem continuous_evalPair2 (f : PosRatFunc 2 × PosRatFunc 2) : Continuous (evalPair2 f) := by
  have hvec : Continuous (fun p : PosReal × PosReal ↦ PosRatFunc.vec2 p.1 p.2) :=
    continuous_pi fun i ↦ by fin_cases i <;> simp [continuous_fst, continuous_snd]
  have heq : evalPair2 f = fun p : PosReal × PosReal ↦
      (f.1.evalPos (PosRatFunc.vec2 p.1 p.2), f.2.evalPos (PosRatFunc.vec2 p.1 p.2)) :=
    funext (evalPair2_apply f)
  rw [heq]
  exact (f.1.continuous_evalPos.comp hvec).prodMk (f.2.continuous_evalPos.comp hvec)

/-- Measurability of `evalPair2 f` on `PosReal × PosReal`. -/
theorem measurable_evalPair2 (f : PosRatFunc 2 × PosRatFunc 2) : Measurable (evalPair2 f) :=
  (continuous_evalPair2 f).measurable

/-- Continuity of `evalParamPair f α β` on `PosReal × PosReal`. -/
theorem continuous_evalParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : PosReal) :
    Continuous (evalParamPair f α β) := by
  have hvec : Continuous (fun p : PosReal × PosReal ↦ PosRatFunc.vec4 p.1 p.2 α β) :=
    continuous_pi fun i ↦ by fin_cases i <;> simp [continuous_fst, continuous_snd, continuous_const]
  have heq : evalParamPair f α β = fun p : PosReal × PosReal ↦
      (f.1.evalPos (PosRatFunc.vec4 p.1 p.2 α β), f.2.evalPos (PosRatFunc.vec4 p.1 p.2 α β)) :=
    funext (evalParamPair_apply f α β)
  rw [heq]
  exact (f.1.continuous_evalPos.comp hvec).prodMk (f.2.continuous_evalPos.comp hvec)

/-- Measurability of `evalParamPair f α β` on `PosReal × PosReal`. -/
theorem measurable_evalParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : PosReal) :
    Measurable (evalParamPair f α β) :=
  (continuous_evalParamPair f α β).measurable

/-- Continuity of the positive-orthant Gamma map `fGaMap`. -/
theorem continuous_fGaMap : Continuous fGaMap := by
  rw [fGaMap_def]; exact continuous_evalPair2 fGaRat

/-- Measurability of `fGaMap`. -/
theorem measurable_fGaMap : Measurable fGaMap := continuous_fGaMap.measurable

/-- Bijectivity of `F_Ga(x, y) = (x + y, x / y)` on `PosReal × PosReal`, with inverse
`(u, v) ↦ (u * v / (1 + v), u / (1 + v))`. -/
theorem bijective_fGaMap : Function.Bijective fGaMap := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun q ↦ (⟨q.1.1 * q.2.1 / (1 + q.2.1), by have := q.1.2; have := q.2.2; positivity⟩,
              ⟨q.1.1 / (1 + q.2.1), by have := q.1.2; have := q.2.2; positivity⟩), ?_, ?_⟩
  · rintro ⟨x, y⟩
    have hx := x.2; have hy := y.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [fGaMap_coe_fst, fGaMap_coe_snd]; field_simp; ring
    · simp only [fGaMap_coe_fst, fGaMap_coe_snd]; field_simp; ring
  · rintro ⟨u, v⟩
    have hu := u.2; have hv := v.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [fGaMap_coe_fst]; field_simp; ring
    · simp only [fGaMap_coe_snd]; field_simp

/-- Continuity of `hIPlusMap α β` on `PosReal × PosReal`. -/
theorem continuous_hIPlusMap (α β : PosReal) : Continuous (hIPlusMap α β) := by
  rw [hIPlusMap_def]; exact continuous_evalParamPair hIPlusRat α β

/-- Measurability of `hIPlusMap α β` on `PosReal × PosReal`. -/
theorem measurable_hIPlusMap (α β : PosReal) : Measurable (hIPlusMap α β) :=
  (continuous_hIPlusMap α β).measurable

/-- Continuity of `hIIPlusMap α β` on `PosReal × PosReal`. -/
theorem continuous_hIIPlusMap (α β : PosReal) : Continuous (hIIPlusMap α β) := by
  rw [hIIPlusMap_def]; exact continuous_evalParamPair hIIPlusRat α β

/-- Measurability of `hIIPlusMap α β` on `PosReal × PosReal`. -/
theorem measurable_hIIPlusMap (α β : PosReal) : Measurable (hIIPlusMap α β) :=
  (continuous_hIIPlusMap α β).measurable

/-- Continuity of `hIIIAMap α β` on `PosReal × PosReal`. -/
theorem continuous_hIIIAMap (α β : PosReal) : Continuous (hIIIAMap α β) := by
  rw [hIIIAMap_def]; exact continuous_evalParamPair hIIIARat α β

/-- Measurability of `hIIIAMap α β` on `PosReal × PosReal`. -/
theorem measurable_hIIIAMap (α β : PosReal) : Measurable (hIIIAMap α β) :=
  (continuous_hIIIAMap α β).measurable

private def posProbOrDirac (ν : Measure ℝ) (hpos : ν (Set.Iic 0) = 0)
    (P : Prop) (hP : P → IsProbabilityMeasure ν) : ProbabilityMeasure PosReal := by
  classical
  exact if h : P then @posRealProbOfMeasure ν (hP h) hpos
    else ⟨Measure.dirac ⟨1, zero_lt_one⟩, inferInstance⟩

private lemma posProbOrDirac_eq {ν : Measure ℝ} (hpos : ν (Set.Iic 0) = 0)
    {P : Prop} (hP : P → IsProbabilityMeasure ν) (h : P) :
    posProbOrDirac ν hpos P hP = @posRealProbOfMeasure ν (hP h) hpos := by
  classical
  dsimp only [posProbOrDirac]
  exact dite_eq_left h

private lemma map_subtype_val_posProbOrDirac {ν : Measure ℝ} (hpos : ν (Set.Iic 0) = 0)
    {P : Prop} (hP : P → IsProbabilityMeasure ν) (h : P) :
    ((posProbOrDirac ν hpos P hP : Measure PosReal).map Subtype.val) = ν := by
  have : IsProbabilityMeasure ν := hP h
  rw [posProbOrDirac_eq hpos hP h, map_subtype_val_posRealProbOfMeasure]

private lemma isNonDirac_posProbOrDirac {ν : Measure ℝ} (hpos : ν (Set.Iic 0) = 0)
    {P : Prop} (hP : P → IsProbabilityMeasure ν) (h : P) [NullSingletonClass ν] :
    IsNonDirac (posProbOrDirac ν hpos P hP) := by
  have : IsProbabilityMeasure ν := hP h
  rw [posProbOrDirac_eq hpos hP h]
  exact isNonDirac_posRealProbOfMeasure ν hpos

/-- Positive-orthant Gamma probability distribution `Ga(λ, r)` on `PosReal` for `λ, r > 0`. -/
def gaPosProb (lam r : ℝ) : ProbabilityMeasure PosReal :=
  posProbOrDirac (gaMeasure lam r) (gaMeasure_Iic_zero lam r) (0 < lam ∧ 0 < r)
    fun h ↦ ProbabilityTheory.isProbabilityMeasure_gammaMeasure h.1 h.2

/-- Characterization of `gaPosProb lam r` as `posRealProbOfMeasure (gaMeasure lam r)` for
`0 < lam` and `0 < r`. -/
theorem gaPosProb_eq_posRealProbOfMeasure {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    gaPosProb lam r =
      @posRealProbOfMeasure (gaMeasure lam r)
        (ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam hr)
        (gaMeasure_Iic_zero lam r) := by
  dsimp only [gaPosProb]
  exact posProbOrDirac_eq _ _ ⟨hlam, hr⟩

@[simp] theorem map_subtype_val_gaPosProb {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    ((gaPosProb lam r : Measure PosReal).map Subtype.val) = gaMeasure lam r :=
  map_subtype_val_posProbOrDirac _ _ ⟨hlam, hr⟩

/-- For `0 < lam` and `0 < r`, `gaPosProb lam r` is non-Dirac. -/
theorem isNonDirac_gaPosProb {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    IsNonDirac (gaPosProb lam r) :=
  isNonDirac_posProbOrDirac _ _ ⟨hlam, hr⟩

/-- Positive-orthant generalized beta prime probability distribution `gBe'(λ, a, b; p, q)` on
`PosReal` for `p, q > 0` and `-b < λ / 2 < a`. -/
def gBePrimePosProb (lam a b p q : ℝ) : ProbabilityMeasure PosReal :=
  posProbOrDirac (gBePrimeMeasure lam a b p q) (gBePrimeMeasure_Iic_zero lam a b p q)
    (0 < p ∧ 0 < q ∧ -b < lam / 2 ∧ lam / 2 < a)
    fun h ↦ isProbabilityMeasure_gBePrimeMeasure h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Characterization of `gBePrimePosProb` as `posRealProbOfMeasure (gBePrimeMeasure ...)` when
`0 < p`, `0 < q`, `-b < lam / 2`, and `lam / 2 < a`. -/
theorem gBePrimePosProb_eq_posRealProbOfMeasure {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hba : -b < lam / 2) (hla : lam / 2 < a) :
    gBePrimePosProb lam a b p q =
      @posRealProbOfMeasure (gBePrimeMeasure lam a b p q)
        (isProbabilityMeasure_gBePrimeMeasure hp hq hba hla)
        (gBePrimeMeasure_Iic_zero lam a b p q) := by
  dsimp only [gBePrimePosProb]
  exact posProbOrDirac_eq _ _ ⟨hp, hq, hba, hla⟩

@[simp] theorem map_subtype_val_gBePrimePosProb {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hba : -b < lam / 2) (hla : lam / 2 < a) :
    ((gBePrimePosProb lam a b p q : Measure PosReal).map Subtype.val) =
      gBePrimeMeasure lam a b p q :=
  map_subtype_val_posProbOrDirac _ _ ⟨hp, hq, hba, hla⟩

/-- For `0 < p`, `0 < q`, `-b < lam / 2`, and `lam / 2 < a`, `gBePrimePosProb lam a b p q` is
non-Dirac. -/
theorem isNonDirac_gBePrimePosProb {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hba : -b < lam / 2) (hla : lam / 2 < a) :
    IsNonDirac (gBePrimePosProb lam a b p q) := by
  have : NullSingletonClass (gBePrimeMeasure lam a b p q) := by
    rw [gBePrimeMeasure_def]; infer_instance
  exact isNonDirac_posProbOrDirac _ _ ⟨hp, hq, hba, hla⟩

/-- Positive-orthant Kummer Type 2 probability distribution `K(λ, a, b; p, q)` on `PosReal` for
`p, q > 0`, `a > 0`, and `-b < λ / 2`. -/
def kummerPosProb (lam a b p q : ℝ) : ProbabilityMeasure PosReal :=
  posProbOrDirac (kummerMeasure lam a b p q) (kummerMeasure_Iic_zero lam a b p q)
    (0 < p ∧ 0 < q ∧ 0 < a ∧ -b < lam / 2)
    fun h ↦ isProbabilityMeasure_kummerMeasure h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Characterization of `kummerPosProb` as `posRealProbOfMeasure (kummerMeasure ...)` when
`0 < p`, `0 < q`, `0 < a`, and `-b < lam / 2`. -/
theorem kummerPosProb_eq_posRealProbOfMeasure {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hba : -b < lam / 2) :
    kummerPosProb lam a b p q =
      @posRealProbOfMeasure (kummerMeasure lam a b p q)
        (isProbabilityMeasure_kummerMeasure hp hq ha hba)
        (kummerMeasure_Iic_zero lam a b p q) := by
  dsimp only [kummerPosProb]
  exact posProbOrDirac_eq _ _ ⟨hp, hq, ha, hba⟩

@[simp] theorem map_subtype_val_kummerPosProb {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hba : -b < lam / 2) :
    ((kummerPosProb lam a b p q : Measure PosReal).map Subtype.val) =
      kummerMeasure lam a b p q :=
  map_subtype_val_posProbOrDirac _ _ ⟨hp, hq, ha, hba⟩

/-- For `0 < p`, `0 < q`, `0 < a`, and `-b < lam / 2`, `kummerPosProb lam a b p q` is non-Dirac. -/
theorem isNonDirac_kummerPosProb {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hba : -b < lam / 2) :
    IsNonDirac (kummerPosProb lam a b p q) := by
  have : NullSingletonClass (kummerMeasure lam a b p q) := by
    rw [kummerMeasure_def]; infer_instance
  exact isNonDirac_posProbOrDirac _ _ ⟨hp, hq, ha, hba⟩

/-- Positive-orthant generalized inverse Gaussian probability distribution `GIG(λ, a, b; p, q)` on
`PosReal` for `p, q > 0` and `a, b > 0`. -/
def gigParamPosProb (lam a b p q : ℝ) : ProbabilityMeasure PosReal :=
  posProbOrDirac (gigParamMeasure lam a b p q) (gigParamMeasure_Iic_zero lam a b p q)
    (0 < p ∧ 0 < q ∧ 0 < a ∧ 0 < b)
    fun h ↦ isProbabilityMeasure_gigParamMeasure lam h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Characterization of `gigParamPosProb` as `posRealProbOfMeasure (gigParamMeasure ...)` when
`0 < p`, `0 < q`, `0 < a`, and `0 < b`. -/
theorem gigParamPosProb_eq_posRealProbOfMeasure (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    gigParamPosProb lam a b p q =
      @posRealProbOfMeasure (gigParamMeasure lam a b p q)
        (isProbabilityMeasure_gigParamMeasure lam hp hq ha hb)
        (gigParamMeasure_Iic_zero lam a b p q) := by
  dsimp only [gigParamPosProb]
  exact posProbOrDirac_eq _ _ ⟨hp, hq, ha, hb⟩

@[simp] theorem map_subtype_val_gigParamPosProb (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    ((gigParamPosProb lam a b p q : Measure PosReal).map Subtype.val) =
      gigParamMeasure lam a b p q :=
  map_subtype_val_posProbOrDirac _ _ ⟨hp, hq, ha, hb⟩

/-- For `0 < p`, `0 < q`, `0 < a`, and `0 < b`, `gigParamPosProb lam a b p q` is non-Dirac. -/
theorem isNonDirac_gigParamPosProb (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    IsNonDirac (gigParamPosProb lam a b p q) := by
  have : NullSingletonClass (gigParamMeasure lam a b p q) := by
    rw [gigParamMeasure_def]; infer_instance
  exact isNonDirac_posProbOrDirac _ _ ⟨hp, hq, ha, hb⟩

/-- Characterization of `HasLaw` for a `PosReal`-valued random variable `X` with respect to
`posRealProbOfMeasure ν hpos`: it is equivalent to the coerced real-valued random variable
`ω ↦ (X ω : ℝ)` having law `ν`. -/
theorem hasLaw_posRealProbOfMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → PosReal} (ν : Measure ℝ) [IsProbabilityMeasure ν] (hpos : ν (Set.Iic 0) = 0) :
    HasLaw X (posRealProbOfMeasure ν hpos : Measure PosReal) P ↔
      HasLaw (fun ω ↦ (X ω : ℝ)) ν P := by
  have hemb : MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  refine ⟨fun h ↦ ⟨measurable_subtype_coe.comp_aemeasurable h.aemeasurable, ?_⟩, fun h ↦ ?_⟩
  · rw [← Function.comp_def,
      ← AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable h.aemeasurable,
      h.map_eq, map_subtype_val_posRealProbOfMeasure]
  · have hae : AEMeasurable X P := hemb.aemeasurable_comp_iff.mp h.aemeasurable
    refine ⟨hae, hemb.map_injective ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hae,
      Function.comp_def, h.map_eq, map_subtype_val_posRealProbOfMeasure]

/-- General random-variable bridge from product-measure pushforward: if `X` and `Y` are independent
random variables on `(Ω, P)` with probability laws `μX` and `μY`, and pushing `μX.prod μY` forward
along a measurable map `F` yields `μU.prod μV`, then the coordinates of `UV ω = F (X ω, Y ω)` are
independent and have marginal laws `μU` and `μV`. -/
theorem indepFun_and_hasLaw_of_map_prod_eq {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X Y : Ω → α}
    {μX μY : ProbabilityMeasure α} {μU μV : ProbabilityMeasure β}
    {F : α × α → β × β} (hF : Measurable F)
    (hmap : (μX.prod μY).map F = μU.prod μV)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (μX : Measure α) P) (hY : HasLaw Y (μY : Measure α) P) :
    let UV := fun ω ↦ F (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (μU : Measure β) P ∧
      HasLaw (Prod.snd ∘ UV) (μV : Measure β) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro UV
  have hXY_aem : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have hXY_map : P.map (fun ω ↦ (X ω, Y ω)) = (μX.prod μY : Measure (α × α)) := by
    rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq,
      ProbabilityMeasure.toMeasure_prod]
  have hUV_aem : AEMeasurable UV P := hF.comp_aemeasurable hXY_aem
  have hUV_map : P.map UV = (μU : Measure β).prod (μV : Measure β) := by
    change P.map (F ∘ fun ω ↦ (X ω, Y ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hXY_aem, hXY_map,
      ← ProbabilityMeasure.toMeasure_map, hmap, ProbabilityMeasure.toMeasure_prod]
  have hU_aem : AEMeasurable (Prod.fst ∘ UV) P := measurable_fst.comp_aemeasurable hUV_aem
  have hV_aem : AEMeasurable (Prod.snd ∘ UV) P := measurable_snd.comp_aemeasurable hUV_aem
  have hU_map : P.map (Prod.fst ∘ UV) = (μU : Measure β) := by
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hUV_aem, hUV_map,
      ← ProbabilityMeasure.toMeasure_prod, ← ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.map_fst_prod]
  have hV_map : P.map (Prod.snd ∘ UV) = (μV : Measure β) := by
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hUV_aem, hUV_map,
      ← ProbabilityMeasure.toMeasure_prod, ← ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.map_snd_prod]
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map hU_aem hV_aem).mpr ?_,
    ⟨hU_aem, hU_map⟩, ⟨hV_aem, hV_map⟩⟩
  rw [hU_map, hV_map]
  exact hUV_map

/-! ### 2. Two-dimensional positive-orthant Jacobian pushforward engine -/

private abbrev posQuadrant : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

private lemma isOpen_posQuadrant : IsOpen posQuadrant := isOpen_Ioi.prod isOpen_Ioi

private lemma measurableSet_posQuadrant : MeasurableSet posQuadrant :=
  measurableSet_Ioi.prod measurableSet_Ioi

private def clm2 (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a₁₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (a₂₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma det_clm2 (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    (clm2 a₁₁ a₁₂ a₂₁ a₂₂).det = a₁₁ * a₂₂ - a₁₂ * a₂₁ := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun p ↦ by simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  change LinearMap.det (clm2 a₁₁ a₁₂ a₂₁ a₂₂ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, e, clm2, LinearMap.toMatrix_apply]

private def HasGrad2 (f : ℝ × ℝ → ℝ) (fx fy : ℝ) (p : ℝ × ℝ) : Prop :=
  HasFDerivAt f (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ) p

private lemma hasGrad2_fst (p : ℝ × ℝ) : HasGrad2 Prod.fst 1 0 p := by
  simpa [HasGrad2] using hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)

private lemma hasGrad2_snd (p : ℝ × ℝ) : HasGrad2 Prod.snd 0 1 p := by
  simpa [HasGrad2] using hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)

private lemma hasGrad2_const (c : ℝ) (p : ℝ × ℝ) : HasGrad2 (fun _ ↦ c) 0 0 p := by
  simpa [HasGrad2] using hasFDerivAt_const c p

private lemma hasGrad2_add {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {p : ℝ × ℝ}
    (hf : HasGrad2 f fx fy p) (hg : HasGrad2 g gx gy p) :
    HasGrad2 (fun q ↦ f q + g q) (fx + gx) (fy + gy) p := by
  refine (hf.add hg).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp; ring

private lemma hasGrad2_mul {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {p : ℝ × ℝ}
    (hf : HasGrad2 f fx fy p) (hg : HasGrad2 g gx gy p) :
    HasGrad2 (fun q ↦ f q * g q) (fx * g p + f p * gx) (fy * g p + f p * gy) p := by
  refine (hf.mul hg).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp; ring

private lemma hasGrad2_smul (c : ℝ) {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGrad2 f fx fy p) : HasGrad2 (fun q ↦ c * f q) (c * fx) (c * fy) p := by
  refine (hasGrad2_mul (hasGrad2_const c p) hf).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp

private lemma hasGrad2_div {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {p : ℝ × ℝ}
    (hf : HasGrad2 f fx fy p) (hg : HasGrad2 g gx gy p) (hgp : g p ≠ 0) :
    HasGrad2 (fun q ↦ f q / g q)
      ((fx * g p - f p * gx) / g p ^ 2) ((fy * g p - f p * gy) / g p ^ 2) p := by
  have hinv : HasGrad2 (fun q ↦ (g q)⁻¹) (-(g p ^ 2)⁻¹ * gx) (-(g p ^ 2)⁻¹ * gy) p := by
    refine ((hasDerivAt_inv hgp).comp_hasFDerivAt p hg).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ ?_)
    simp; ring
  have hdiv := hasGrad2_mul hf hinv
  have heq : (fun q ↦ f q / g q) = (fun q ↦ f q * (g q)⁻¹) := funext fun q ↦ div_eq_mul_inv _ _
  rw [heq]
  refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp; field_simp [hgp]; ring

private lemma hasGrad2_bilin (c₀ c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) :
    HasGrad2 (fun q : ℝ × ℝ ↦ c₀ + c₁ * q.1 + c₂ * q.2 + c₃ * q.1 * q.2)
      (c₁ + c₃ * p.2) (c₂ + c₃ * p.1) p := by
  have h1 := hasGrad2_add (hasGrad2_add (hasGrad2_const c₀ p)
    (hasGrad2_smul c₁ (hasGrad2_fst p))) (hasGrad2_smul c₂ (hasGrad2_snd p))
  have h2 := hasGrad2_mul (hasGrad2_smul c₃ (hasGrad2_fst p)) (hasGrad2_snd p)
  refine (hasGrad2_add h1 h2).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp

private lemma det_grad2_div_eq {A₁ B₁ A₂ B₂ Q₁ Q₂ P₁ P₂ M : ℝ}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hM : M ≠ 0)
    (hpoly : (A₁ * B₂ - B₁ * A₂) * M = -(P₁ * P₂) * (Q₁ * Q₂)) :
    (A₁ / Q₁ ^ 2) * (B₂ / Q₂ ^ 2) - (B₁ / Q₁ ^ 2) * (A₂ / Q₂ ^ 2) =
      -(((P₁ / Q₁) * (P₂ / Q₂)) / M) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_mul_div_comm, div_div, ← neg_div,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hQ₁) (pow_ne_zero 2 hQ₂))
      (mul_ne_zero (mul_ne_zero hQ₁ hQ₂) hM)]
  calc (A₁ * B₂ - B₁ * A₂) * (Q₁ * Q₂ * M)
      = ((A₁ * B₂ - B₁ * A₂) * M) * (Q₁ * Q₂) := by ring
    _ = (-(P₁ * P₂) * (Q₁ * Q₂)) * (Q₁ * Q₂) := by rw [hpoly]
    _ = -(P₁ * P₂) * (Q₁ ^ 2 * Q₂ ^ 2) := by ring

private lemma hasFDerivAt_and_det_of_grad2
    {g₁ g₂ : ℝ × ℝ → ℝ} {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ × ℝ → ℝ}
    (hg₁ : ∀ p ∈ posQuadrant, HasGrad2 g₁ (a₁₁ p) (a₁₂ p) p)
    (hg₂ : ∀ p ∈ posQuadrant, HasGrad2 g₂ (a₂₁ p) (a₂₂ p) p)
    (hpos₁ : ∀ p ∈ posQuadrant, 0 < g₁ p)
    (hpos₂ : ∀ p ∈ posQuadrant, 0 < g₂ p)
    (hdet : ∀ p ∈ posQuadrant,
      a₁₁ p * a₂₂ p - a₁₂ p * a₂₁ p = -((g₁ p * g₂ p) / (p.1 * p.2))) :
    ∃ f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      (∀ p ∈ posQuadrant, HasFDerivAt (fun q ↦ (g₁ q, g₂ q)) (f' p) p) ∧
      (∀ p ∈ posQuadrant, |(f' p).det| = (g₁ p * g₂ p) / (p.1 * p.2)) := by
  refine ⟨fun p ↦ clm2 (a₁₁ p) (a₁₂ p) (a₂₁ p) (a₂₂ p),
    fun p hp ↦ (hg₁ p hp).prodMk (hg₂ p hp), fun p hp ↦ ?_⟩
  rw [det_clm2, hdet p hp, abs_neg, abs_of_pos
    (div_pos (mul_pos (hpos₁ p hp) (hpos₂ p hp)) (mul_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)))]

private def coeProd (q : PosReal × PosReal) : ℝ × ℝ := (q.1.1, q.2.1)

private def toPosReal (x : ℝ) : PosReal := by
  classical
  exact if hx : 0 < x then ⟨x, hx⟩ else ⟨1, zero_lt_one⟩

private lemma measurable_toPosReal : Measurable toPosReal := by
  have hemb : MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  rw [← hemb.measurable_comp_iff]
  have heq : (Subtype.val ∘ toPosReal) = fun x : ℝ ↦ if 0 < x then x else 1 := by
    ext x
    classical
    dsimp only [Function.comp_apply, toPosReal]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_id measurable_const

private lemma toPosReal_of_pos {x : ℝ} (hx : 0 < x) : toPosReal x = ⟨x, hx⟩ := by
  classical
  dsimp only [toPosReal]
  exact dite_eq_left hx

private def extPosMap (F : PosReal × PosReal → PosReal × PosReal) : ℝ × ℝ → ℝ × ℝ := by
  classical
  exact posQuadrant.piecewise (coeProd ∘ F ∘ Prod.map toPosReal toPosReal) (fun _ ↦ (0, 0))

private lemma measurable_extPosMap {F : PosReal × PosReal → PosReal × PosReal}
    (hF : Measurable F) : Measurable (extPosMap F) := by
  have hcoe : Measurable coeProd :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  exact Measurable.piecewise measurableSet_posQuadrant
    (hcoe.comp (hF.comp (measurable_toPosReal.prodMap measurable_toPosReal))) measurable_const

private lemma extPosMap_of_pos {F : PosReal × PosReal → PosReal × PosReal} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    extPosMap F (x, y) = coeProd (F (⟨x, hx⟩, ⟨y, hy⟩)) := by
  classical
  have hp : (x, y) ∈ posQuadrant := ⟨hx, hy⟩
  change posQuadrant.piecewise _ _ (x, y) = _
  rw [Set.piecewise_eq_of_mem _ _ _ hp]
  dsimp only [Function.comp_apply, Prod.map_apply]
  rw [toPosReal_of_pos hx, toPosReal_of_pos hy]

private lemma extPosMap_of_mem {F : PosReal × PosReal → PosReal × PosReal} {p : ℝ × ℝ}
    (hp : p ∈ posQuadrant) :
    extPosMap F p = coeProd (F (⟨p.1, mem_Ioi.mp hp.1⟩, ⟨p.2, mem_Ioi.mp hp.2⟩)) :=
  extPosMap_of_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)

private lemma extPosMap_coeProd (F : PosReal × PosReal → PosReal × PosReal)
    (q : PosReal × PosReal) : extPosMap F (coeProd q) = coeProd (F q) :=
  extPosMap_of_pos q.1.2 q.2.2

private lemma injOn_extPosMap {F : PosReal × PosReal → PosReal × PosReal}
    (hF : Function.Injective F) : InjOn (extPosMap F) posQuadrant := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [extPosMap_of_mem hp₁, extPosMap_of_mem hp₂] at heq
  have hF_eq : F (⟨p₁.1, mem_Ioi.mp hp₁.1⟩, ⟨p₁.2, mem_Ioi.mp hp₁.2⟩) =
      F (⟨p₂.1, mem_Ioi.mp hp₂.1⟩, ⟨p₂.2, mem_Ioi.mp hp₂.2⟩) :=
    Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
  have hp_eq := hF hF_eq
  exact Prod.ext (congrArg (fun q : PosReal × PosReal ↦ q.1.1) hp_eq)
    (congrArg (fun q : PosReal × PosReal ↦ q.2.1) hp_eq)

private lemma image_extPosMap {F : PosReal × PosReal → PosReal × PosReal}
    (hF : Function.Surjective F) : extPosMap F '' posQuadrant = posQuadrant := by
  ext r
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rw [extPosMap_of_mem hp]
    exact ⟨(F (⟨p.1, mem_Ioi.mp hp.1⟩, ⟨p.2, mem_Ioi.mp hp.2⟩)).1.2,
      (F (⟨p.1, mem_Ioi.mp hp.1⟩, ⟨p.2, mem_Ioi.mp hp.2⟩)).2.2⟩
  · obtain ⟨q, hq⟩ := hF (⟨r.1, mem_Ioi.mp hr.1⟩, ⟨r.2, mem_Ioi.mp hr.2⟩)
    refine ⟨coeProd q, ⟨q.1.2, q.2.2⟩, ?_⟩
    rw [extPosMap_coeProd, hq]
    rfl

private lemma hasFDerivWithinAt_extPosMap_of_eqOn {F : PosReal × PosReal → PosReal × PosReal}
    {g : ℝ × ℝ → ℝ × ℝ} {f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hEq : ∀ p : PosReal × PosReal, coeProd (F p) = g (coeProd p))
    (hg' : ∀ p ∈ posQuadrant, HasFDerivAt g (f' p) p) :
    ∀ p ∈ posQuadrant, HasFDerivWithinAt (extPosMap F) (f' p) posQuadrant p := by
  intro p hp
  have hev : extPosMap F =ᶠ[𝓝 p] g := by
    filter_upwards [isOpen_posQuadrant.mem_nhds hp] with q hq
    rw [extPosMap_of_mem hq, hEq (⟨q.1, mem_Ioi.mp hq.1⟩, ⟨q.2, mem_Ioi.mp hq.2⟩)]
    rfl
  exact ((hg' p hp).congr_of_eventuallyEq hev).hasFDerivWithinAt

private lemma prod_mul_eq_zero_of_notMem {w₁ w₂ : ℝ → ℝ}
    (hz₁ : ∀ x ≤ 0, w₁ x = 0) (hz₂ : ∀ y ≤ 0, w₂ y = 0) {q : ℝ × ℝ} (hq : q ∉ posQuadrant) :
    w₁ q.1 * w₂ q.2 = 0 := by
  by_cases h1 : 0 < q.1
  · rw [hz₂ q.2 (not_lt.mp fun h2 ↦ hq ⟨h1, h2⟩), mul_zero]
  · rw [hz₁ q.1 (not_lt.mp h1), zero_mul]

private lemma setLIntegral_posQuadrant_prod_mul {w₁ w₂ : ℝ → ℝ}
    (hm₁ : Measurable w₁) (hm₂ : Measurable w₂)
    (hnn₁ : ∀ x, 0 ≤ w₁ x) (hnn₂ : ∀ y, 0 ≤ w₂ y)
    (hz₁ : ∀ x ≤ 0, w₁ x = 0) (hz₂ : ∀ y ≤ 0, w₂ y = 0)
    (hi₁ : Integrable w₁) (hi₂ : Integrable w₂) :
    ∫⁻ q in posQuadrant, ENNReal.ofReal (w₁ q.1 * w₂ q.2) ∂volume =
      ENNReal.ofReal ((∫ x, w₁ x) * (∫ y, w₂ y)) := by
  have hfull : ∫⁻ q in posQuadrant, ENNReal.ofReal (w₁ q.1 * w₂ q.2) ∂volume =
      ∫⁻ q, ENNReal.ofReal (w₁ q.1) * ENNReal.ofReal (w₂ q.2) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [← lintegral_indicator measurableSet_posQuadrant]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ posQuadrant
    · rw [indicator_of_mem hq, ENNReal.ofReal_mul (hnn₁ q.1)]
    · rw [indicator_of_notMem hq, ← ENNReal.ofReal_mul (hnn₁ q.1),
        prod_mul_eq_zero_of_notMem hz₁ hz₂ hq, ENNReal.ofReal_zero]
  rw [hfull, Measure.volume_eq_prod, lintegral_prod_mul hm₁.ennreal_ofReal.aemeasurable
    hm₂.ennreal_ofReal.aemeasurable, ← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_of_all _ hnn₁),
    ← ofReal_integral_eq_lintegral_ofReal hi₂ (ae_of_all _ hnn₂),
    ← ENNReal.ofReal_mul (integral_nonneg hnn₁)]

private lemma prod_withDensity_apply_eq_posQuadrant_indicator
    {ν₁ ν₂ : Measure ℝ} {w₁ w₂ : ℝ → ℝ} {Z₁ Z₂ : ℝ}
    (hm₁ : Measurable w₁) (hm₂ : Measurable w₂)
    (hnn₁ : ∀ x, 0 ≤ w₁ x) (_hnn₂ : ∀ y, 0 ≤ w₂ y)
    (hz₁ : ∀ x ≤ 0, w₁ x = 0) (hz₂ : ∀ y ≤ 0, w₂ y = 0)
    (hZ₁ : 0 < Z₁) (_hZ₂ : 0 < Z₂)
    (hν₁ : ν₁ = volume.withDensity fun x ↦ ENNReal.ofReal (w₁ x / Z₁))
    (hν₂ : ν₂ = volume.withDensity fun y ↦ ENNReal.ofReal (w₂ y / Z₂))
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (ν₁.prod ν₂) S =
      ∫⁻ q in posQuadrant,
        S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((w₁ q.1 * w₂ q.2) / (Z₁ * Z₂))) q
          ∂volume := by
  rw [hν₁, hν₂, prod_withDensity (hm₁.div_const Z₁).ennreal_ofReal
    (hm₂.div_const Z₂).ennreal_ofReal, ← Measure.volume_eq_prod, withDensity_apply _ hS,
    ← lintegral_indicator hS, ← lintegral_indicator measurableSet_posQuadrant]
  refine lintegral_congr fun q ↦ ?_
  by_cases hqS : q ∈ S
  · by_cases hqP : q ∈ posQuadrant
    · rw [indicator_of_mem hqS, indicator_of_mem hqP, indicator_of_mem hqS,
        ← ENNReal.ofReal_mul (div_nonneg (hnn₁ q.1) hZ₁.le), div_mul_div_comm]
    · rw [indicator_of_mem hqS, indicator_of_notMem hqP,
        ← ENNReal.ofReal_mul (div_nonneg (hnn₁ q.1) hZ₁.le), div_mul_div_comm,
        prod_mul_eq_zero_of_notMem hz₁ hz₂ hqP, zero_div, ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hqS]
    by_cases hqP : q ∈ posQuadrant
    · rw [indicator_of_mem hqP, indicator_of_notMem hqS]
    · rw [indicator_of_notMem hqP]

private theorem map_posRealProb_prod_of_jacobian
    {F : PosReal × PosReal → PosReal × PosReal}
    {g : ℝ × ℝ → ℝ × ℝ} {f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hF_meas : Measurable F) (hF_bij : Function.Bijective F)
    (hEq : ∀ q : PosReal × PosReal, coeProd (F q) = g (coeProd q))
    (hg' : ∀ p ∈ posQuadrant, HasFDerivAt g (f' p) p)
    {μX μY μU μV : ProbabilityMeasure PosReal}
    {wX wY wU wV : ℝ → ℝ}
    (hmX : Measurable wX) (hmY : Measurable wY) (hmU : Measurable wU) (hmV : Measurable wV)
    (hnnX : ∀ x, 0 ≤ wX x) (hnnY : ∀ y, 0 ≤ wY y) (hnnU : ∀ u, 0 ≤ wU u) (hnnV : ∀ v, 0 ≤ wV v)
    (hzX : ∀ x ≤ 0, wX x = 0) (hzY : ∀ y ≤ 0, wY y = 0)
    (hzU : ∀ u ≤ 0, wU u = 0) (hzV : ∀ v ≤ 0, wV v = 0)
    (hiX : Integrable wX) (hiY : Integrable wY) (hiU : Integrable wU) (hiV : Integrable wV)
    (hZX : 0 < ∫ x, wX x) (hZY : 0 < ∫ y, wY y) (hZU : 0 < ∫ u, wU u) (hZV : 0 < ∫ v, wV v)
    (hμX : (μX : Measure PosReal).map Subtype.val =
      volume.withDensity fun x ↦ ENNReal.ofReal (wX x / ∫ t, wX t))
    (hμY : (μY : Measure PosReal).map Subtype.val =
      volume.withDensity fun y ↦ ENNReal.ofReal (wY y / ∫ t, wY t))
    (hμU : (μU : Measure PosReal).map Subtype.val =
      volume.withDensity fun u ↦ ENNReal.ofReal (wU u / ∫ t, wU t))
    (hμV : (μV : Measure PosReal).map Subtype.val =
      volume.withDensity fun v ↦ ENNReal.ofReal (wV v / ∫ t, wV t))
    {c : ℝ} (hc : 0 < c)
    (hjac : ∀ p ∈ posQuadrant,
      |(f' p).det| * (wU (g p).1 * wV (g p).2) = c * (wX p.1 * wY p.2)) :
    ((μX.prod μY).map F) = μU.prod μV := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  set f := extPosMap F
  have hf_meas : Measurable f := measurable_extPosMap hF_meas
  have hf_inj : InjOn f posQuadrant := injOn_extPosMap hF_bij.injective
  have hf_img : f '' posQuadrant = posQuadrant := image_extPosMap hF_bij.surjective
  have hf_deriv : ∀ p ∈ posQuadrant, HasFDerivWithinAt f (f' p) posQuadrant p :=
    hasFDerivWithinAt_extPosMap_of_eqOn hEq hg'
  have hfg : ∀ p ∈ posQuadrant, f p = g p := fun p hp ↦ by
    change extPosMap F p = g p
    rw [extPosMap_of_mem hp, hEq (⟨p.1, mem_Ioi.mp hp.1⟩, ⟨p.2, mem_Ioi.mp hp.2⟩)]
    rfl
  set ZX := ∫ x, wX x; set ZY := ∫ y, wY y; set ZU := ∫ u, wU u; set ZV := ∫ v, wV v
  have hZ_eq : ZU * ZV = c * (ZX * ZY) := by
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      measurableSet_posQuadrant hf_deriv hf_inj
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (wU q.1 * wV q.2))
    rw [hf_img, setLIntegral_posQuadrant_prod_mul hmU hmV hnnU hnnV hzU hzV hiU hiV] at hcov
    have hcongr : ∫⁻ p in posQuadrant,
        ENNReal.ofReal |(f' p).det| * ENNReal.ofReal (wU (f p).1 * wV (f p).2) ∂volume =
        ∫⁻ p in posQuadrant, ENNReal.ofReal c * ENNReal.ofReal (wX p.1 * wY p.2) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_posQuadrant fun p hp ↦ ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg _), hfg p hp, hjac p hp, ENNReal.ofReal_mul hc.le]
    rw [hcongr, lintegral_const_mul' (ENNReal.ofReal c)
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (wX p.1 * wY p.2)) ENNReal.ofReal_ne_top,
      setLIntegral_posQuadrant_prod_mul hmX hmY hnnX hnnY hzX hzY hiX hiY,
      ← ENNReal.ofReal_mul hc.le] at hcov
    have h1 := congrArg ENNReal.toReal hcov
    rwa [ENNReal.toReal_ofReal (mul_pos hZU hZV).le,
      ENNReal.toReal_ofReal (mul_pos hc (mul_pos hZX hZY)).le] at h1
  let νX : Measure ℝ := (μX : Measure PosReal).map Subtype.val
  let νY : Measure ℝ := (μY : Measure PosReal).map Subtype.val
  let νU : Measure ℝ := (μU : Measure PosReal).map Subtype.val
  let νV : Measure ℝ := (μV : Measure PosReal).map Subtype.val
  have hmap_real : (νX.prod νY).map f = νU.prod νV := by
    ext A hA
    rw [Measure.map_apply hf_meas hA,
      prod_withDensity_apply_eq_posQuadrant_indicator hmX hmY hnnX hnnY hzX hzY hZX hZY hμX hμY
        (hf_meas hA),
      prod_withDensity_apply_eq_posQuadrant_indicator hmU hmV hnnU hnnV hzU hzV hZU hZV hμU hμV hA]
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      measurableSet_posQuadrant hf_deriv hf_inj
      (A.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal ((wU q.1 * wV q.2) / (ZU * ZV)))
    rw [hf_img] at hcov
    rw [hcov]
    refine setLIntegral_congr_fun measurableSet_posQuadrant fun p hp ↦ ?_
    by_cases hpA : f p ∈ A
    · have hp_pre : p ∈ f ⁻¹' A := hpA
      rw [indicator_of_mem hp_pre, indicator_of_mem hpA, ← ENNReal.ofReal_mul (abs_nonneg _),
        mul_div_assoc', hfg p hp, hjac p hp, hZ_eq, mul_div_mul_left _ _ hc.ne']
    · have hp_pre : p ∉ f ⁻¹' A := hpA
      rw [indicator_of_notMem hp_pre, indicator_of_notMem hpA, mul_zero]
  apply ProbabilityMeasure.toMeasure_injective
  have hemb₁ : MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hemb : MeasurableEmbedding coeProd := hemb₁.prodMap hemb₁
  apply hemb.map_injective
  have hcoe : coeProd = Prod.map (Subtype.val : PosReal → ℝ) (Subtype.val : PosReal → ℝ) := rfl
  have hprod_map (A B : ProbabilityMeasure PosReal) :
      ((A.prod B : ProbabilityMeasure (PosReal × PosReal)) : Measure (PosReal × PosReal)).map
          coeProd =
        ((A : Measure PosReal).map Subtype.val).prod ((B : Measure PosReal).map Subtype.val) := by
    rw [ProbabilityMeasure.toMeasure_prod, hcoe,
      ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hemb.measurable hF_meas,
    show coeProd ∘ F = f ∘ coeProd from funext fun q ↦ (extPosMap_coeProd F q).symm,
    ← Measure.map_map hf_meas hemb.measurable, hprod_map μX μY, hmap_real, ← hprod_map μU μV]

/-! ### 3. Classical `F_Ga` Jacobian and Gamma / Beta-prime IP property -/

private def gaKernel (lam r x : ℝ) : ℝ :=
  if 0 < x then x ^ (lam - 1) * Real.exp (-(r * x)) else 0

private lemma measurable_gaKernel (lam r : ℝ) : Measurable (gaKernel lam r) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma gaKernel_nonneg (lam r x : ℝ) : 0 ≤ gaKernel lam r x := by
  dsimp only [gaKernel]; split_ifs <;> positivity

private lemma gaKernel_of_nonpos {lam r x : ℝ} (hx : x ≤ 0) : gaKernel lam r x = 0 := by
  dsimp only [gaKernel]; exact ite_eq_right (not_lt.mpr hx)

private lemma integrable_gaKernel {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    Integrable (gaKernel lam r) := by
  have heq : gaKernel lam r =
      (Ioi (0 : ℝ)).indicator (fun x ↦ x ^ (lam - 1) * Real.exp (-(r * x))) :=
    funext fun x ↦ by simp [gaKernel, indicator, mem_Ioi]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hlam hr

private lemma integral_gaKernel_eq {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    ∫ x, gaKernel lam r x = (1 / r) ^ lam * Real.Gamma lam := by
  have heq : gaKernel lam r =
      (Ioi (0 : ℝ)).indicator (fun x ↦ x ^ (lam - 1) * Real.exp (-(r * x))) :=
    funext fun x ↦ by simp [gaKernel, indicator, mem_Ioi]
  rw [heq, integral_indicator measurableSet_Ioi]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hlam hr

private lemma integral_gaKernel_pos {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    0 < ∫ x, gaKernel lam r x := by
  rw [integral_gaKernel_eq hlam hr]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos zero_lt_one hr) lam) (Real.Gamma_pos_of_pos hlam)

private lemma gaMeasure_eq_withDensity_gaKernel {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    gaMeasure lam r =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaKernel lam r x / ∫ t, gaKernel lam r t) := by
  change ProbabilityTheory.gammaMeasure lam r = _
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  congr 1
  rw [integral_gaKernel_eq hlam hr]
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hx),
      gaKernel_of_nonpos hx.le, zero_div]
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
    dsimp only [gaKernel]
    rw [ite_eq_left hx, one_div, Real.inv_rpow hr.le]
    have hG : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hrp : r ^ lam ≠ 0 := (Real.rpow_pos_of_pos hr lam).ne'
    field_simp [hG, hrp]

private lemma gBePrimeMeasure_eq_withDensity {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hba : -b < lam / 2) (hla : lam / 2 < a) :
    gBePrimeMeasure lam a b p q = volume.withDensity fun t ↦
      ENNReal.ofReal (gBePrimeKernel lam a b p q t / ∫ s, gBePrimeKernel lam a b p q s) := by
  rw [gBePrimeMeasure_def]; congr 1; ext t
  rw [gBePrimePDFReal_def, ite_eq_left ⟨hp, hq, hba, hla⟩, gBePrimeNormConst_def]

/-- Pushforward of `Ga(λ₁, r) × Ga(λ₂, r)` on `PosReal × PosReal` along
`F_Ga(x, y) = (x + y, x / y)` equals
`Ga(λ₁ + λ₂, r) × gBe'(λ₁ - λ₂, (λ₁ + λ₂) / 2, (λ₁ + λ₂) / 2; 1, 1)` for `λ₁, λ₂, r > 0`. -/
theorem map_fGaMap_ga_prod {lam₁ lam₂ r : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hr : 0 < r) :
    (((gaPosProb lam₁ r).prod (gaPosProb lam₂ r)).map fGaMap) =
      (gaPosProb (lam₁ + lam₂) r).prod
        (gBePrimePosProb (lam₁ - lam₂) ((lam₁ + lam₂) / 2) ((lam₁ + lam₂) / 2) 1 1) := by
  have h12 : 0 < lam₁ + lam₂ := add_pos hlam₁ hlam₂
  have hba : -((lam₁ + lam₂) / 2) < (lam₁ - lam₂) / 2 := by linarith
  have hla : (lam₁ - lam₂) / 2 < (lam₁ + lam₂) / 2 := by linarith
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1 / p.2)
  let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p ↦
    clm2 (1 + 0) (0 + 1) ((1 * p.2 - p.1 * 0) / p.2 ^ 2) ((0 * p.2 - p.1 * 1) / p.2 ^ 2)
  refine map_posRealProb_prod_of_jacobian (g := g) (f' := f')
    measurable_fGaMap bijective_fGaMap
    (fun q ↦ Prod.ext (fGaMap_coe_fst q) (fGaMap_coe_snd q))
    (fun p hp ↦ (hasGrad2_add (hasGrad2_fst p) (hasGrad2_snd p)).prodMk
      (hasGrad2_div (hasGrad2_fst p) (hasGrad2_snd p) (mem_Ioi.mp hp.2).ne'))
    (measurable_gaKernel lam₁ r) (measurable_gaKernel lam₂ r)
    (measurable_gaKernel (lam₁ + lam₂) r)
    (measurable_gBePrimeKernel (lam₁ - lam₂) ((lam₁ + lam₂) / 2) ((lam₁ + lam₂) / 2) 1 1)
    (gaKernel_nonneg lam₁ r) (gaKernel_nonneg lam₂ r)
    (gaKernel_nonneg (lam₁ + lam₂) r)
    (gBePrimeKernel_nonneg _ _ _ zero_le_one zero_le_one)
    (fun _ hx ↦ gaKernel_of_nonpos hx) (fun _ hy ↦ gaKernel_of_nonpos hy)
    (fun _ hu ↦ gaKernel_of_nonpos hu)
    (fun _ hv ↦ by rw [gBePrimeKernel_def, ite_eq_right (not_lt.mpr hv)])
    (integrable_gaKernel hlam₁ hr) (integrable_gaKernel hlam₂ hr)
    (integrable_gaKernel h12 hr)
    (integrable_gBePrimeKernel zero_lt_one zero_lt_one hba hla)
    (integral_gaKernel_pos hlam₁ hr) (integral_gaKernel_pos hlam₂ hr)
    (integral_gaKernel_pos h12 hr)
    (by rw [← gBePrimeNormConst_def]; exact gBePrimeNormConst_pos zero_lt_one zero_lt_one hba hla)
    (by rw [map_subtype_val_gaPosProb hlam₁ hr, gaMeasure_eq_withDensity_gaKernel hlam₁ hr])
    (by rw [map_subtype_val_gaPosProb hlam₂ hr, gaMeasure_eq_withDensity_gaKernel hlam₂ hr])
    (by rw [map_subtype_val_gaPosProb h12 hr, gaMeasure_eq_withDensity_gaKernel h12 hr])
    (by
      rw [map_subtype_val_gBePrimePosProb zero_lt_one zero_lt_one hba hla,
        gBePrimeMeasure_eq_withDensity zero_lt_one zero_lt_one hba hla])
    zero_lt_one ?_
  rintro ⟨x, y⟩ ⟨hx : 0 < x, hy : 0 < y⟩
  have hxy : 0 < x + y := add_pos hx hy
  have hdet : |(f' (x, y)).det| = (x + y) / y ^ 2 := by
    have hd : (f' (x, y)).det = -((x + y) / y ^ 2) := by
      dsimp only [f']; rw [det_clm2]; field_simp [hy.ne']; ring
    rw [hd, abs_neg, abs_of_pos (by positivity)]
  rw [hdet, one_mul]
  dsimp only [g, gaKernel]
  rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy, gBePrimeKernel_def,
    ite_eq_left (div_pos hx hy), one_mul, one_mul,
    show -((lam₁ + lam₂) / 2) - (lam₁ - lam₂) / 2 = -lam₁ by ring,
    show -((lam₁ + lam₂) / 2) + (lam₁ - lam₂) / 2 = -lam₂ by ring]
  have h1 : (1 + x / y) ^ (-lam₁) = (x + y) ^ (-lam₁) * y ^ lam₁ := by
    rw [show 1 + x / y = (x + y) / y by field_simp [hy.ne']; ring,
      Real.div_rpow hxy.le hy.le, Real.rpow_neg hy.le, div_eq_mul_inv, inv_inv]
  have h2 : (1 + (x / y)⁻¹) ^ (-lam₂) = (x + y) ^ (-lam₂) * x ^ lam₂ := by
    rw [inv_div, show 1 + y / x = (x + y) / x by field_simp [hx.ne'],
      Real.div_rpow hxy.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv, inv_inv]
  have h3 : (x / y) ^ (lam₁ - lam₂ - 1) = x ^ (lam₁ - lam₂ - 1) * y ^ (1 + lam₂ - lam₁) := by
    rw [Real.div_rpow hx.le hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le]; congr 2; ring
  have hsum_pow : (x + y) * (x + y) ^ (lam₁ + lam₂ - 1) * (x + y) ^ (-lam₁) * (x + y) ^ (-lam₂) =
      1 := by
    have hxy1 : x + y = (x + y) ^ (1 : ℝ) := (Real.rpow_one _).symm
    calc (x + y) * (x + y) ^ (lam₁ + lam₂ - 1) * (x + y) ^ (-lam₁) * (x + y) ^ (-lam₂)
        = (x + y) ^ (1 : ℝ) * (x + y) ^ (lam₁ + lam₂ - 1) * (x + y) ^ (-lam₁) *
            (x + y) ^ (-lam₂) := by rw [← hxy1]
      _ = 1 := by
          rw [← Real.rpow_add hxy, ← Real.rpow_add hxy, ← Real.rpow_add hxy,
            show 1 + (lam₁ + lam₂ - 1) + -lam₁ + -lam₂ = 0 by ring, Real.rpow_zero]
  have hx_pow : x ^ (lam₁ - lam₂ - 1) * x ^ lam₂ = x ^ (lam₁ - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hy_pow : (y ^ 2)⁻¹ * y ^ (1 + lam₂ - lam₁) * y ^ lam₁ = y ^ (lam₂ - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hy.le, ← Real.rpow_add hy, ← Real.rpow_add hy]
    congr 1; ring
  have hexp : Real.exp (-(r * (x + y))) = Real.exp (-(r * x)) * Real.exp (-(r * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, hexp, div_eq_mul_inv (x + y) (y ^ 2)]
  calc (x + y) * (y ^ 2)⁻¹ *
        ((x + y) ^ (lam₁ + lam₂ - 1) * (Real.exp (-(r * x)) * Real.exp (-(r * y))) *
          (x ^ (lam₁ - lam₂ - 1) * y ^ (1 + lam₂ - lam₁) * ((x + y) ^ (-lam₁) * y ^ lam₁) *
            ((x + y) ^ (-lam₂) * x ^ lam₂)))
      = ((x + y) * (x + y) ^ (lam₁ + lam₂ - 1) * (x + y) ^ (-lam₁) * (x + y) ^ (-lam₂)) *
          ((x ^ (lam₁ - lam₂ - 1) * x ^ lam₂) * Real.exp (-(r * x))) *
          (((y ^ 2)⁻¹ * y ^ (1 + lam₂ - lam₁) * y ^ lam₁) * Real.exp (-(r * y))) := by ring
    _ = x ^ (lam₁ - 1) * Real.exp (-(r * x)) * (y ^ (lam₂ - 1) * Real.exp (-(r * y))) := by
          rw [hsum_pow, hx_pow, hy_pow, one_mul]

/-- Random-variable form of the classical Gamma IP property: if `X ~ Ga(λ₁, r)` and
`Y ~ Ga(λ₂, r)` are independent `PosReal`-valued random variables (`λ₁, λ₂, r > 0`), then
`(U, V) = F_Ga(X, Y)` has independent coordinates with `U ~ Ga(λ₁ + λ₂, r)` and
`V ~ gBe'(λ₁ - λ₂, (λ₁ + λ₂) / 2, (λ₁ + λ₂) / 2; 1, 1)` (whose underlying real distribution is
`betaPrimeMeasure λ₁ λ₂`). -/
theorem indepFun_fGaMap_ga {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → PosReal} {lam₁ lam₂ r : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hr : 0 < r)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (gaPosProb lam₁ r : Measure PosReal) P)
    (hY : HasLaw Y (gaPosProb lam₂ r : Measure PosReal) P) :
    let UV := fun ω ↦ fGaMap (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (gaPosProb (lam₁ + lam₂) r : Measure PosReal) P ∧
      HasLaw (Prod.snd ∘ UV)
        (gBePrimePosProb (lam₁ - lam₂) ((lam₁ + lam₂) / 2) ((lam₁ + lam₂) / 2) 1 1 :
          Measure PosReal) P :=
  indepFun_and_hasLaw_of_map_prod_eq measurable_fGaMap
    (map_fGaMap_ga_prod hlam₁ hlam₂ hr) hindep hX hY

/-- The classical Gamma map `fGaMap` satisfies the independence preserving property on `PosReal`. -/
theorem hasIPProperty_fGaMap : HasIPProperty fGaMap := by
  rw [hasIPProperty_def]
  refine ⟨measurable_fGaMap, bijective_fGaMap,
    gaPosProb 1 1, gaPosProb 1 1, gaPosProb (1 + 1) 1,
    gBePrimePosProb (1 - 1) ((1 + 1) / 2) ((1 + 1) / 2) 1 1,
    isNonDirac_gaPosProb zero_lt_one zero_lt_one,
    isNonDirac_gaPosProb zero_lt_one zero_lt_one,
    isNonDirac_gaPosProb (by norm_num) zero_lt_one,
    isNonDirac_gBePrimePosProb zero_lt_one zero_lt_one (by norm_num) (by norm_num),
    map_fGaMap_ga_prod zero_lt_one zero_lt_one zero_lt_one⟩

/-! ### 4. Quadrirational Jacobians (`det DF = -(u * v) / (x * y)`) and kernel identities -/

private lemma mul_rpow_sub_one {z : ℝ} (hz : 0 < z) (μ : ℝ) : z * z ^ (μ - 1) = z ^ μ := by
  calc z * z ^ (μ - 1) = z ^ (1 : ℝ) * z ^ (μ - 1) := by rw [Real.rpow_one]
    _ = z ^ μ := by rw [← Real.rpow_add hz]; congr 1; ring

private lemma mul_rpow_sub_one_eq_sq {z : ℝ} (hz : 0 < z) (μ : ℝ) :
    z * z ^ (μ - 1) = (z ^ 2) ^ (μ / 2) := by
  rw [mul_rpow_sub_one hz μ, ← Real.rpow_two, ← Real.rpow_mul hz.le, show 2 * (μ / 2) = μ by ring]

private lemma mul_gBePrimeKernel_one_eq (μ a b : ℝ) {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    z * gBePrimeKernel μ a b p 1 z =
      (1 + p * z) ^ (-a) * (1 + z⁻¹) ^ (-b) * ((z * (z + 1)) / (1 + p * z)) ^ (μ / 2) := by
  have hpz : 0 < 1 + p * z := by positivity
  have hzinv : 0 < 1 + z⁻¹ := by positivity
  have hzz1 : 0 < z * (z + 1) := by positivity
  rw [gBePrimeKernel_def, ite_eq_left hz, one_mul]
  have h2 : (1 + p * z) ^ (-a - μ / 2) = (1 + p * z) ^ (-a) * ((1 + p * z) ^ (μ / 2))⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hpz, Real.rpow_neg hpz.le (μ / 2)]
  have h3 : (1 + z⁻¹) ^ (-b + μ / 2) = (1 + z⁻¹) ^ (-b) * (1 + z⁻¹) ^ (μ / 2) :=
    Real.rpow_add hzinv (-b) (μ / 2)
  have h4 : (z ^ 2) ^ (μ / 2) * (1 + z⁻¹) ^ (μ / 2) * ((1 + p * z) ^ (μ / 2))⁻¹ =
      ((z * (z + 1)) / (1 + p * z)) ^ (μ / 2) := by
    rw [← Real.mul_rpow (sq_nonneg z) hzinv.le,
      show z ^ 2 * (1 + z⁻¹) = z * (z + 1) by field_simp [hz.ne'],
      ← div_eq_mul_inv, ← Real.div_rpow hzz1.le hpz.le]
  calc z * (z ^ (μ - 1) * (1 + p * z) ^ (-a - μ / 2) * (1 + z⁻¹) ^ (-b + μ / 2))
      = (z * z ^ (μ - 1)) * (1 + p * z) ^ (-a - μ / 2) * (1 + z⁻¹) ^ (-b + μ / 2) := by ring
    _ = (1 + p * z) ^ (-a) * (1 + z⁻¹) ^ (-b) *
          ((z ^ 2) ^ (μ / 2) * (1 + z⁻¹) ^ (μ / 2) * ((1 + p * z) ^ (μ / 2))⁻¹) := by
          rw [mul_rpow_sub_one_eq_sq hz μ, h2, h3]; ring
    _ = (1 + p * z) ^ (-a) * (1 + z⁻¹) ^ (-b) * ((z * (z + 1)) / (1 + p * z)) ^ (μ / 2) := by
          rw [h4]

private lemma mul_kummerKernel_one_eq (μ a b : ℝ) {p z : ℝ} (hz : 0 < z) :
    z * kummerKernel μ a b p 1 z =
      Real.exp (-a * (p * z)) * (1 + z⁻¹) ^ (-b) * (z * (z + 1)) ^ (μ / 2) := by
  have hzinv : 0 < 1 + z⁻¹ := by positivity
  rw [kummerKernel_def, ite_eq_left hz, one_mul]
  have h3 : (1 + z⁻¹) ^ (-b + μ / 2) = (1 + z⁻¹) ^ (-b) * (1 + z⁻¹) ^ (μ / 2) :=
    Real.rpow_add hzinv (-b) (μ / 2)
  have h4 : (z ^ 2) ^ (μ / 2) * (1 + z⁻¹) ^ (μ / 2) = (z * (z + 1)) ^ (μ / 2) := by
    rw [← Real.mul_rpow (sq_nonneg z) hzinv.le,
      show z ^ 2 * (1 + z⁻¹) = z * (z + 1) by field_simp [hz.ne']]
  calc z * (z ^ (μ - 1) * Real.exp (-a * p * z) * (1 + z⁻¹) ^ (-b + μ / 2))
      = Real.exp (-a * (p * z)) * (1 + z⁻¹) ^ (-b) *
          ((z ^ 2) ^ (μ / 2) * (1 + z⁻¹) ^ (μ / 2)) := by
          rw [show -a * p * z = -a * (p * z) by ring, h3, ← mul_rpow_sub_one_eq_sq hz μ]; ring
    _ = Real.exp (-a * (p * z)) * (1 + z⁻¹) ^ (-b) * (z * (z + 1)) ^ (μ / 2) := by rw [h4]

private lemma mul_gigParamKernel_one_eq (μ a b p : ℝ) {z : ℝ} (hz : 0 < z) :
    z * gigParamKernel μ a b p 1 z = Real.exp (-a * (p * z) - b * z⁻¹) * z ^ μ := by
  rw [gigParamKernel_def, ite_eq_left hz, mul_one]
  calc z * (z ^ (μ - 1) * Real.exp (-a * p * z - b * z⁻¹))
      = Real.exp (-a * (p * z) - b * z⁻¹) * (z * z ^ (μ - 1)) := by
          rw [show -a * p * z = -a * (p * z) by ring]; ring
    _ = Real.exp (-a * (p * z) - b * z⁻¹) * z ^ μ := by rw [mul_rpow_sub_one hz μ]

private lemma hasFDerivAt_and_det_quad_form
    {F : PosReal × PosReal → PosReal × PosReal}
    {a b n₁ n₂ c k d₁ d₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hc : 0 ≤ c) (hk : 0 ≤ k) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hF₁ : ∀ q : PosReal × PosReal, ((F q).1 : ℝ) =
      (q.2.1 * (n₁ + a * q.1.1 + b * q.2.1 + c * q.1.1 * q.2.1)) /
        (a * (k + 1 * q.1.1 + 1 * q.2.1 + d₁ * q.1.1 * q.2.1)))
    (hF₂ : ∀ q : PosReal × PosReal, ((F q).2 : ℝ) =
      (q.1.1 * (n₂ + a * q.1.1 + b * q.2.1 + c * q.1.1 * q.2.1)) /
        (b * (k + 1 * q.1.1 + 1 * q.2.1 + d₂ * q.1.1 * q.2.1)))
    (hpoly : ∀ x y : ℝ,
      ((y * (a + c * y) * (a * (k + x + y + d₁ * x * y)) -
          y * (n₁ + a * x + b * y + c * x * y) * (a * (1 + d₁ * y))) *
         (x * (b + c * x) * (b * (k + x + y + d₂ * x * y)) -
          x * (n₂ + a * x + b * y + c * x * y) * (b * (1 + d₂ * x))) -
        ((n₁ + a * x + b * y + c * x * y + y * (b + c * x)) *
           (a * (k + x + y + d₁ * x * y)) -
          y * (n₁ + a * x + b * y + c * x * y) * (a * (1 + d₁ * x))) *
         ((n₂ + a * x + b * y + c * x * y + x * (a + c * y)) *
           (b * (k + x + y + d₂ * x * y)) -
          x * (n₂ + a * x + b * y + c * x * y) * (b * (1 + d₂ * y)))) *
        (x * y) =
      -(y * (n₁ + a * x + b * y + c * x * y) *
          (x * (n₂ + a * x + b * y + c * x * y))) *
        (a * (k + x + y + d₁ * x * y) * (b * (k + x + y + d₂ * x * y)))) :
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (∀ q : PosReal × PosReal, coeProd (F q) = g (coeProd q)) ∧
      (∀ p ∈ posQuadrant, HasFDerivAt g (f' p) p) ∧
      (∀ p ∈ posQuadrant, |(f' p).det| = ((g p).1 * (g p).2) / (p.1 * p.2)) := by
  let g₁ : ℝ × ℝ → ℝ := fun p ↦
    (p.2 * (n₁ + a * p.1 + b * p.2 + c * p.1 * p.2)) /
      (a * (k + 1 * p.1 + 1 * p.2 + d₁ * p.1 * p.2))
  let g₂ : ℝ × ℝ → ℝ := fun p ↦
    (p.1 * (n₂ + a * p.1 + b * p.2 + c * p.1 * p.2)) /
      (b * (k + 1 * p.1 + 1 * p.2 + d₂ * p.1 * p.2))
  obtain ⟨f', hf', hdet⟩ := hasFDerivAt_and_det_of_grad2 (g₁ := g₁) (g₂ := g₂)
    (fun p hp ↦ hasGrad2_div (hasGrad2_mul (hasGrad2_snd p) (hasGrad2_bilin n₁ a b c p))
      (hasGrad2_smul a (hasGrad2_bilin k 1 1 d₁ p)) (by
        have := mem_Ioi.mp hp.1; have := mem_Ioi.mp hp.2; positivity))
    (fun p hp ↦ hasGrad2_div (hasGrad2_mul (hasGrad2_fst p) (hasGrad2_bilin n₂ a b c p))
      (hasGrad2_smul b (hasGrad2_bilin k 1 1 d₂ p)) (by
        have := mem_Ioi.mp hp.1; have := mem_Ioi.mp hp.2; positivity))
    (fun p hp ↦ by
      dsimp only [g₁]; have := mem_Ioi.mp hp.1; have := mem_Ioi.mp hp.2; positivity)
    (fun p hp ↦ by
      dsimp only [g₂]; have := mem_Ioi.mp hp.1; have := mem_Ioi.mp hp.2; positivity)
    (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      have hx' : 0 < x := mem_Ioi.mp hx; have hy' : 0 < y := mem_Ioi.mp hy
      dsimp only [g₁, g₂]
      simp only [zero_mul, zero_add, one_mul]
      exact det_grad2_div_eq (by positivity) (by positivity) (mul_pos hx' hy').ne' (hpoly x y))
  exact ⟨fun p ↦ (g₁ p, g₂ p), f', fun q ↦ Prod.ext (hF₁ q) (hF₂ q), hf', hdet⟩

private lemma hasFDerivAt_and_det_hIPlus (α β : PosReal) :
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (∀ q : PosReal × PosReal, coeProd (hIPlusMap α β q) = g (coeProd q)) ∧
      (∀ p ∈ posQuadrant, HasFDerivAt g (f' p) p) ∧
      (∀ p ∈ posQuadrant, |(f' p).det| = ((g p).1 * (g p).2) / (p.1 * p.2)) :=
  hasFDerivAt_and_det_quad_form α.2 β.2 β.2.le α.2.le (mul_pos α.2 β.2).le zero_le_one
    β.2.le α.2.le
    (fun q ↦ by simp only [hIPlusMap_coe_fst, one_mul, mul_assoc, div_mul_div_comm])
    (fun q ↦ by simp only [hIPlusMap_coe_snd, one_mul, mul_assoc, div_mul_div_comm])
    (fun _ _ ↦ by ring)

private lemma hIPlus_rational_invariants {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    let u := (y * (b + a * x + b * y + a * b * x * y)) / (a * (1 + x + y + b * x * y))
    let v := (x * (a + a * x + b * y + a * b * x * y)) / (b * (1 + x + y + a * x * y))
    (1 + a * u) * (1 + b * v) = (1 + a * x) * (1 + b * y) ∧
    (1 + u⁻¹) * (1 + v⁻¹) = (1 + x⁻¹) * (1 + y⁻¹) ∧
    ((v * (v + 1)) / (1 + b * v)) / ((u * (u + 1)) / (1 + a * u)) =
      (a / b) ^ 2 * (((x * (x + 1)) / (1 + a * x)) / ((y * (y + 1)) / (1 + b * y))) := by
  intro u v
  have hu : 0 < u := by dsimp only [u]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  refine ⟨by dsimp only [u, v]; field_simp; ring, ?_, ?_⟩
  · rw [show (1 + u⁻¹) * (1 + v⁻¹) = ((u + 1) * (v + 1)) / (u * v) by field_simp [hu.ne', hv.ne'],
      show (1 + x⁻¹) * (1 + y⁻¹) = ((x + 1) * (y + 1)) / (x * y) by field_simp [hx.ne', hy.ne']]
    dsimp only [u, v]; field_simp; ring
  · have hlhs : ((v * (v + 1)) / (1 + b * v)) / ((u * (u + 1)) / (1 + a * u)) =
        (v * (v + 1) * (1 + a * u)) / (u * (u + 1) * (1 + b * v)) := by field_simp
    have hrhs : ((x * (x + 1)) / (1 + a * x)) / ((y * (y + 1)) / (1 + b * y)) =
        (x * (x + 1) * (1 + b * y)) / (y * (y + 1) * (1 + a * x)) := by field_simp
    rw [hlhs, hrhs]; dsimp only [u, v]; field_simp; ring

private lemma hasFDerivAt_and_det_hIIPlus (α β : PosReal) :
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (∀ q : PosReal × PosReal, coeProd (hIIPlusMap α β q) = g (coeProd q)) ∧
      (∀ p ∈ posQuadrant, HasFDerivAt g (f' p) p) ∧
      (∀ p ∈ posQuadrant, |(f' p).det| = ((g p).1 * (g p).2) / (p.1 * p.2)) :=
  hasFDerivAt_and_det_quad_form α.2 β.2 β.2.le α.2.le le_rfl zero_le_one le_rfl le_rfl
    (fun q ↦ by simp only [hIIPlusMap_coe_fst, one_mul, zero_mul, add_zero, div_mul_div_comm])
    (fun q ↦ by simp only [hIIPlusMap_coe_snd, one_mul, zero_mul, add_zero, div_mul_div_comm])
    (fun _ _ ↦ by ring)

private lemma hIIPlus_rational_invariants {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    let u := (y * (b + a * x + b * y)) / (a * (1 + x + y))
    let v := (x * (a + a * x + b * y)) / (b * (1 + x + y))
    a * u + b * v = a * x + b * y ∧
    (1 + u⁻¹) * (1 + v⁻¹) = (1 + x⁻¹) * (1 + y⁻¹) ∧
    (v * (v + 1)) / (u * (u + 1)) = (a / b) ^ 2 * ((x * (x + 1)) / (y * (y + 1))) := by
  intro u v
  have hu : 0 < u := by dsimp only [u]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  refine ⟨by dsimp only [u, v]; field_simp; ring, ?_, by dsimp only [u, v]; field_simp; ring⟩
  rw [show (1 + u⁻¹) * (1 + v⁻¹) = ((u + 1) * (v + 1)) / (u * v) by field_simp [hu.ne', hv.ne'],
    show (1 + x⁻¹) * (1 + y⁻¹) = ((x + 1) * (y + 1)) / (x * y) by field_simp [hx.ne', hy.ne']]
  dsimp only [u, v]; field_simp; ring

private lemma hasFDerivAt_and_det_hIIIA (α β : PosReal) :
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (∀ q : PosReal × PosReal, coeProd (hIIIAMap α β q) = g (coeProd q)) ∧
      (∀ p ∈ posQuadrant, HasFDerivAt g (f' p) p) ∧
      (∀ p ∈ posQuadrant, |(f' p).det| = ((g p).1 * (g p).2) / (p.1 * p.2)) :=
  hasFDerivAt_and_det_quad_form α.2 β.2 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun q ↦ by
      simp only [hIIIAMap_coe_fst, zero_add, one_mul, zero_mul, add_zero, div_mul_div_comm])
    (fun q ↦ by
      simp only [hIIIAMap_coe_snd, zero_add, one_mul, zero_mul, add_zero, div_mul_div_comm])
    (fun _ _ ↦ by ring)

private lemma hIIIA_rational_invariants {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    let u := (y * (a * x + b * y)) / (a * (x + y))
    let v := (x * (a * x + b * y)) / (b * (x + y))
    a * u + b * v = a * x + b * y ∧ u⁻¹ + v⁻¹ = x⁻¹ + y⁻¹ ∧ v / u = (a / b) * (x / y) := by
  intro u v
  refine ⟨by dsimp only [u, v]; field_simp; ring,
    by dsimp only [u, v]; field_simp; ring,
    by dsimp only [u, v]; field_simp⟩

/-! ### 5. Positive-temperature quadrirational IP theorems (`H_I^+`, `H_II^+`, `H_III^A`) -/

private lemma gBePrimeKernel_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gBePrimeKernel lam a b p q x = 0 := by
  rw [gBePrimeKernel_def, ite_eq_right (not_lt.mpr hx)]

private lemma kummerKernel_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kummerKernel lam a b p q x = 0 := by
  rw [kummerKernel_def, ite_eq_right (not_lt.mpr hx)]

private lemma kummerMeasure_eq_withDensity {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hba : -b < lam / 2) :
    kummerMeasure lam a b p q = volume.withDensity fun t ↦
      ENNReal.ofReal (kummerKernel lam a b p q t / ∫ s, kummerKernel lam a b p q s) := by
  rw [kummerMeasure_def]; congr 1; ext t
  rw [kummerPDFReal_def, ite_eq_left ⟨hp, hq, ha, hba⟩, kummerNormConst_def]

private lemma measurable_gigParamKernel (lam a b p q : ℝ) :
    Measurable (gigParamKernel lam a b p q) := by
  rw [funext (gigParamKernel_def lam a b p q)]
  exact Measurable.ite measurableSet_Ioi
    ((by fun_prop : Measurable fun x : ℝ ↦ x ^ (lam - 1)).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_id).sub (measurable_const.mul measurable_inv))))
    measurable_const

private lemma gigParamKernel_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gigParamKernel lam a b p q x = 0 := by
  rw [gigParamKernel_def, ite_eq_right (not_lt.mpr hx)]

private lemma gigParamMeasure_eq_withDensity (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    gigParamMeasure lam a b p q = volume.withDensity fun t ↦
      ENNReal.ofReal (gigParamKernel lam a b p q t / ∫ s, gigParamKernel lam a b p q s) := by
  rw [gigParamMeasure_def]; congr 1; ext t
  rw [gigParamPDFReal_def, ite_eq_left ⟨hp, hq, ha, hb⟩, gigParamNormConst_def]

private lemma rpow_neg_mul_rpow_of_div_eq {u v x y s μ c : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) (hs : 0 < s)
    (hdiv : v / u = s * (x / y)) (hpow : s ^ μ = c) :
    u ^ (-μ) * v ^ μ = c * (x ^ μ * y ^ (-μ)) := by
  rw [Real.rpow_neg hu.le, Real.rpow_neg hy.le, inv_mul_eq_div, ← Real.div_rpow hv.le hu.le,
    hdiv, Real.mul_rpow hs.le (div_pos hx hy).le, hpow, Real.div_rpow hx.le hy.le,
    div_eq_mul_inv (x ^ μ)]

private lemma rpow_neg_half_mul_rpow_half {u v x y s μ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) (hs : 0 < s)
    (hdiv : v / u = s ^ 2 * (x / y)) :
    u ^ (-μ / 2) * v ^ (μ / 2) = s ^ μ * (x ^ (μ / 2) * y ^ (-μ / 2)) := by
  rw [show -μ / 2 = -(μ / 2) by ring]
  exact rpow_neg_mul_rpow_of_div_eq hu hv hx hy (sq_pos_of_pos hs) hdiv
    (by rw [← Real.rpow_two, ← Real.rpow_mul hs.le, show (2 : ℝ) * (μ / 2) = μ by ring])

private lemma mul3_prod_eq {a₁ b₁ c₁ a₂ b₂ c₂ d₁ e₁ f₁ d₂ e₂ f₂ k : ℝ}
    (h1 : a₁ * a₂ = d₁ * d₂) (h2 : b₁ * b₂ = e₁ * e₂) (h3 : c₁ * c₂ = k * (f₁ * f₂)) :
    (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) = k * ((d₁ * e₁ * f₁) * (d₂ * e₂ * f₂)) := by
  calc (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) = (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) := by ring
    _ = k * ((d₁ * e₁ * f₁) * (d₂ * e₂ * f₂)) := by rw [h1, h2, h3]; ring

private theorem map_symm_quad_of_jacobian
    {F : PosReal × PosReal → PosReal × PosReal}
    {g : ℝ × ℝ → ℝ × ℝ} {f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hF_meas : Measurable F) (hF_bij : Function.Bijective F)
    (hEq : ∀ q : PosReal × PosReal, coeProd (F q) = g (coeProd q))
    (hg' : ∀ p ∈ posQuadrant, HasFDerivAt g (f' p) p)
    (hdet : ∀ p ∈ posQuadrant, |(f' p).det| = ((g p).1 * (g p).2) / (p.1 * p.2))
    {cond : ℝ → ℝ → Prop} {posProb : ℝ → ℝ → ProbabilityMeasure PosReal} {w : ℝ → ℝ → ℝ → ℝ}
    (hm : ∀ μ r, Measurable (w μ r))
    (hnn : ∀ μ {r}, 0 < r → ∀ x, 0 ≤ w μ r x)
    (hz : ∀ μ r x, x ≤ 0 → w μ r x = 0)
    (hi : ∀ {μ r}, 0 < r → cond μ r → Integrable (w μ r))
    (hZ : ∀ {μ r}, 0 < r → cond μ r → 0 < ∫ t, w μ r t)
    (hmap : ∀ {μ r}, 0 < r → cond μ r →
      ((posProb μ r : Measure PosReal).map Subtype.val) =
        volume.withDensity fun t ↦ ENNReal.ofReal (w μ r t / ∫ s, w μ r s))
    {lam : ℝ} {α β : PosReal}
    (hc1 : cond lam α.1) (hc2 : cond (-lam) β.1)
    (hc3 : cond (-lam) α.1) (hc4 : cond lam β.1)
    (hker : ∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y),
      let u := (F (⟨x, hx⟩, ⟨y, hy⟩)).1.1
      let v := (F (⟨x, hx⟩, ⟨y, hy⟩)).2.1
      (u * w (-lam) α.1 u) * (v * w lam β.1 v) =
        (α.1 / β.1) ^ lam * ((x * w lam α.1 x) * (y * w (-lam) β.1 y))) :
    (((posProb lam α.1).prod (posProb (-lam) β.1)).map F) =
      (posProb (-lam) α.1).prod (posProb lam β.1) := by
  refine map_posRealProb_prod_of_jacobian hF_meas hF_bij hEq hg'
    (hm _ _) (hm _ _) (hm _ _) (hm _ _)
    (hnn _ α.2) (hnn _ β.2) (hnn _ α.2) (hnn _ β.2)
    (hz _ _) (hz _ _) (hz _ _) (hz _ _)
    (hi α.2 hc1) (hi β.2 hc2) (hi α.2 hc3) (hi β.2 hc4)
    (hZ α.2 hc1) (hZ β.2 hc2) (hZ α.2 hc3) (hZ β.2 hc4)
    (hmap α.2 hc1) (hmap β.2 hc2) (hmap α.2 hc3) (hmap β.2 hc4)
    (Real.rpow_pos_of_pos (div_pos α.2 β.2) lam) ?_
  rintro ⟨x, y⟩ ⟨hx : 0 < x, hy : 0 < y⟩
  rw [hdet (x, y) ⟨hx, hy⟩]
  have hgp := hEq (⟨x, hx⟩, ⟨y, hy⟩)
  set u := (F (⟨x, hx⟩, ⟨y, hy⟩)).1.1
  set v := (F (⟨x, hx⟩, ⟨y, hy⟩)).2.1
  have hg1 : (g (x, y)).1 = u := (congrArg Prod.fst hgp).symm
  have hg2 : (g (x, y)).2 = v := (congrArg Prod.snd hgp).symm
  dsimp only at hg1 hg2 ⊢
  rw [hg1, hg2, div_mul_eq_mul_div, div_eq_iff (mul_pos hx hy).ne']
  calc u * v * (w (-lam) α.1 u * w lam β.1 v)
      = (u * w (-lam) α.1 u) * (v * w lam β.1 v) := by ring
    _ = (α.1 / β.1) ^ lam * ((x * w lam α.1 x) * (y * w (-lam) β.1 y)) := hker x y hx hy
    _ = (α.1 / β.1) ^ lam * (w lam α.1 x * w (-lam) β.1 y) * (x * y) := by ring

/-- Positive-temperature `H_I^{+,α,β}` product-measure pushforward identity: for `α, β > 0` and
`-min a b < λ / 2 < min a b`, pushing `gBe'(λ, a, b; α, 1) × gBe'(-λ, a, b; β, 1)` forward along
`hIPlusMap α β` yields `gBe'(-λ, a, b; α, 1) × gBe'(λ, a, b; β, 1)`. -/
theorem map_hIPlusMap_gBePrime_prod (α β : PosReal) {lam a b : ℝ}
    (hlo : -min a b < lam / 2) (hhi : lam / 2 < min a b) :
    (((gBePrimePosProb lam a b α.1 1).prod
      (gBePrimePosProb (-lam) a b β.1 1)).map (hIPlusMap α β)) =
      (gBePrimePosProb (-lam) a b α.1 1).prod (gBePrimePosProb lam a b β.1 1) := by
  have hba_pos : -b < lam / 2 := lt_of_le_of_lt (neg_le_neg (min_le_right a b)) hlo
  have hla_pos : lam / 2 < a := lt_of_lt_of_le hhi (min_le_left a b)
  have hba_neg : -b < -lam / 2 := by linarith [min_le_right a b]
  have hla_neg : -lam / 2 < a := by linarith [min_le_left a b]
  obtain ⟨g, f', hEq, hg', hdet⟩ := hasFDerivAt_and_det_hIPlus α β
  refine map_symm_quad_of_jacobian
    (cond := fun μ _ ↦ -b < μ / 2 ∧ μ / 2 < a)
    (posProb := fun μ r ↦ gBePrimePosProb μ a b r 1)
    (w := fun μ r ↦ gBePrimeKernel μ a b r 1)
    (measurable_hIPlusMap α β)
    (((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIPlusMap).2.bijective α β)
    hEq hg' hdet
    (fun μ r ↦ measurable_gBePrimeKernel μ a b r 1)
    (fun _ _ hr ↦ gBePrimeKernel_nonneg _ _ _ hr.le zero_le_one)
    (fun μ r _ hx ↦ gBePrimeKernel_of_nonpos μ a b r 1 hx)
    (fun hr h ↦ integrable_gBePrimeKernel hr zero_lt_one h.1 h.2)
    (fun hr h ↦ by rw [← gBePrimeNormConst_def]; exact gBePrimeNormConst_pos hr zero_lt_one h.1 h.2)
    (fun hr h ↦ by
      rw [map_subtype_val_gBePrimePosProb hr zero_lt_one h.1 h.2,
        gBePrimeMeasure_eq_withDensity hr zero_lt_one h.1 h.2])
    ⟨hba_pos, hla_pos⟩ ⟨hba_neg, hla_neg⟩ ⟨hba_neg, hla_neg⟩ ⟨hba_pos, hla_pos⟩ ?_
  intro x y hx hy
  dsimp only
  have ha := α.2; have hb := β.2
  set u := (hIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).1.1
  set v := (hIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).2.1
  have hu : 0 < u := (hIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).1.2
  have hv : 0 < v := (hIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).2.2
  have hu_eq : u = (y * (β.1 + α.1 * x + β.1 * y + α.1 * β.1 * x * y)) /
      (α.1 * (1 + x + y + β.1 * x * y)) := by simp [u, div_mul_div_comm]
  have hv_eq : v = (x * (α.1 + α.1 * x + β.1 * y + α.1 * β.1 * x * y)) /
      (β.1 * (1 + x + y + α.1 * x * y)) := by simp [v, div_mul_div_comm]
  rcases hIPlus_rational_invariants ha hb hx hy with ⟨hinv1, hinv2, hinv3⟩
  rw [← hu_eq, ← hv_eq] at hinv1 hinv2 hinv3
  rw [mul_gBePrimeKernel_one_eq (-lam) a b ha hu, mul_gBePrimeKernel_one_eq lam a b hb hv,
    mul_gBePrimeKernel_one_eq lam a b ha hx, mul_gBePrimeKernel_one_eq (-lam) a b hb hy]
  refine mul3_prod_eq ?_ ?_ ?_
  · rw [← Real.mul_rpow (by positivity) (by positivity), hinv1,
      Real.mul_rpow (by positivity) (by positivity)]
  · rw [← Real.mul_rpow (by positivity) (by positivity), hinv2,
      Real.mul_rpow (by positivity) (by positivity)]
  · exact rpow_neg_half_mul_rpow_half (by positivity) (by positivity)
      (by positivity) (by positivity) (div_pos ha hb) hinv3

/-- Random-variable independence preservation for `H_I^{+,α,β}`: if `X ~ gBe'(λ, a, b; α, 1)` and
`Y ~ gBe'(-λ, a, b; β, 1)` are independent `PosReal`-valued random variables with
`-min a b < λ / 2 < min a b`, then `(U, V) = H_I^{+,α,β}(X, Y)` has independent coordinates with
`U ~ gBe'(-λ, a, b; α, 1)` and `V ~ gBe'(λ, a, b; β, 1)`. -/
theorem indepFun_hIPlusMap_gBePrime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → PosReal} (α β : PosReal) {lam a b : ℝ}
    (hlo : -min a b < lam / 2) (hhi : lam / 2 < min a b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (gBePrimePosProb lam a b α.1 1 : Measure PosReal) P)
    (hY : HasLaw Y (gBePrimePosProb (-lam) a b β.1 1 : Measure PosReal) P) :
    let UV := fun ω ↦ hIPlusMap α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (gBePrimePosProb (-lam) a b α.1 1 : Measure PosReal) P ∧
      HasLaw (Prod.snd ∘ UV) (gBePrimePosProb lam a b β.1 1 : Measure PosReal) P :=
  indepFun_and_hasLaw_of_map_prod_eq (measurable_hIPlusMap α β)
    (map_hIPlusMap_gBePrime_prod α β hlo hhi) hindep hX hY

/-- Every member `hIPlusMap α β` of `H_I^+` satisfies the independence preserving property on
`PosReal`. -/
theorem hasIPProperty_hIPlusMap (α β : PosReal) : HasIPProperty (hIPlusMap α β) := by
  rw [hasIPProperty_def]
  refine ⟨measurable_hIPlusMap α β,
    ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIPlusMap).2.bijective α β,
    gBePrimePosProb 1 1 1 α.1 1, gBePrimePosProb (-1) 1 1 β.1 1,
    gBePrimePosProb (-1) 1 1 α.1 1, gBePrimePosProb 1 1 1 β.1 1,
    isNonDirac_gBePrimePosProb α.2 zero_lt_one (by norm_num) (by norm_num),
    isNonDirac_gBePrimePosProb β.2 zero_lt_one (by norm_num) (by norm_num),
    isNonDirac_gBePrimePosProb α.2 zero_lt_one (by norm_num) (by norm_num),
    isNonDirac_gBePrimePosProb β.2 zero_lt_one (by norm_num) (by norm_num),
    map_hIPlusMap_gBePrime_prod α β (by norm_num) (by norm_num)⟩

/-- Positive-temperature `H_II^{+,α,β}` product-measure pushforward identity: for `α, β > 0`,
`a > 0`, and `-b < λ / 2 < b`, pushing `K(λ, a, b; α, 1) × K(-λ, a, b; β, 1)` forward along
`hIIPlusMap α β` yields `K(-λ, a, b; α, 1) × K(λ, a, b; β, 1)`. -/
theorem map_hIIPlusMap_kummer_prod (α β : PosReal) {lam a b : ℝ}
    (ha : 0 < a) (hlo : -b < lam / 2) (hhi : lam / 2 < b) :
    (((kummerPosProb lam a b α.1 1).prod
      (kummerPosProb (-lam) a b β.1 1)).map (hIIPlusMap α β)) =
      (kummerPosProb (-lam) a b α.1 1).prod (kummerPosProb lam a b β.1 1) := by
  have hlo_neg : -b < -lam / 2 := by linarith
  obtain ⟨g, f', hEq, hg', hdet⟩ := hasFDerivAt_and_det_hIIPlus α β
  refine map_symm_quad_of_jacobian
    (cond := fun μ _ ↦ -b < μ / 2)
    (posProb := fun μ r ↦ kummerPosProb μ a b r 1)
    (w := fun μ r ↦ kummerKernel μ a b r 1)
    (measurable_hIIPlusMap α β)
    (((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIPlusMap).2.bijective α β)
    hEq hg' hdet
    (fun μ r ↦ measurable_kummerKernel μ a b r 1)
    (fun _ _ _ ↦ kummerKernel_nonneg _ _ _ _ zero_le_one)
    (fun μ r _ hx ↦ kummerKernel_of_nonpos μ a b r 1 hx)
    (fun hr h ↦ integrable_kummerKernel hr zero_lt_one ha h)
    (fun hr h ↦ by rw [← kummerNormConst_def]; exact kummerNormConst_pos hr zero_lt_one ha h)
    (fun hr h ↦ by
      rw [map_subtype_val_kummerPosProb hr zero_lt_one ha h,
        kummerMeasure_eq_withDensity hr zero_lt_one ha h])
    hlo hlo_neg hlo_neg hlo ?_
  intro x y hx hy
  dsimp only
  have ha' := α.2; have hb' := β.2
  set u := (hIIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).1.1
  set v := (hIIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).2.1
  have hu : 0 < u := (hIIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).1.2
  have hv : 0 < v := (hIIPlusMap α β (⟨x, hx⟩, ⟨y, hy⟩)).2.2
  have hu_eq : u = (y * (β.1 + α.1 * x + β.1 * y)) / (α.1 * (1 + x + y)) := by
    simp [u, div_mul_div_comm]
  have hv_eq : v = (x * (α.1 + α.1 * x + β.1 * y)) / (β.1 * (1 + x + y)) := by
    simp [v, div_mul_div_comm]
  rcases hIIPlus_rational_invariants ha' hb' hx hy with ⟨hinv1, hinv2, hinv3⟩
  rw [← hu_eq, ← hv_eq] at hinv1 hinv2 hinv3
  rw [mul_kummerKernel_one_eq (-lam) a b hu, mul_kummerKernel_one_eq lam a b hv,
    mul_kummerKernel_one_eq lam a b hx, mul_kummerKernel_one_eq (-lam) a b hy]
  refine mul3_prod_eq ?_ ?_ ?_
  · rw [← Real.exp_add, ← Real.exp_add,
      show -a * (α.1 * u) + -a * (β.1 * v) = -a * (α.1 * u + β.1 * v) by ring, hinv1]
    congr 1; ring
  · rw [← Real.mul_rpow (by positivity) (by positivity), hinv2,
      Real.mul_rpow (by positivity) (by positivity)]
  · exact rpow_neg_half_mul_rpow_half (by positivity) (by positivity)
      (by positivity) (by positivity) (div_pos ha' hb') hinv3

/-- Random-variable independence preservation for `H_II^{+,α,β}`: if `X ~ K(λ, a, b; α, 1)` and
`Y ~ K(-λ, a, b; β, 1)` are independent `PosReal`-valued random variables with `a > 0` and
`-b < λ / 2 < b`, then `(U, V) = H_II^{+,α,β}(X, Y)` has independent coordinates with
`U ~ K(-λ, a, b; α, 1)` and `V ~ K(λ, a, b; β, 1)`. -/
theorem indepFun_hIIPlusMap_kummer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → PosReal} (α β : PosReal) {lam a b : ℝ}
    (ha : 0 < a) (hlo : -b < lam / 2) (hhi : lam / 2 < b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (kummerPosProb lam a b α.1 1 : Measure PosReal) P)
    (hY : HasLaw Y (kummerPosProb (-lam) a b β.1 1 : Measure PosReal) P) :
    let UV := fun ω ↦ hIIPlusMap α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (kummerPosProb (-lam) a b α.1 1 : Measure PosReal) P ∧
      HasLaw (Prod.snd ∘ UV) (kummerPosProb lam a b β.1 1 : Measure PosReal) P :=
  indepFun_and_hasLaw_of_map_prod_eq (measurable_hIIPlusMap α β)
    (map_hIIPlusMap_kummer_prod α β ha hlo hhi) hindep hX hY

/-- Every member `hIIPlusMap α β` of `H_II^+` satisfies the independence preserving property on
`PosReal`. -/
theorem hasIPProperty_hIIPlusMap (α β : PosReal) : HasIPProperty (hIIPlusMap α β) := by
  rw [hasIPProperty_def]
  refine ⟨measurable_hIIPlusMap α β,
    ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIPlusMap).2.bijective α β,
    kummerPosProb 1 1 1 α.1 1, kummerPosProb (-1) 1 1 β.1 1,
    kummerPosProb (-1) 1 1 α.1 1, kummerPosProb 1 1 1 β.1 1,
    isNonDirac_kummerPosProb α.2 zero_lt_one zero_lt_one (by norm_num),
    isNonDirac_kummerPosProb β.2 zero_lt_one zero_lt_one (by norm_num),
    isNonDirac_kummerPosProb α.2 zero_lt_one zero_lt_one (by norm_num),
    isNonDirac_kummerPosProb β.2 zero_lt_one zero_lt_one (by norm_num),
    map_hIIPlusMap_kummer_prod α β zero_lt_one (by norm_num) (by norm_num)⟩

/-- Positive-temperature `H_III^{A,α,β}` product-measure pushforward identity: for `α, β > 0`,
`λ ∈ ℝ`, and `a, b > 0`, pushing `GIG(λ, a, b; α, 1) × GIG(-λ, a, b; β, 1)` forward along
`hIIIAMap α β` yields `GIG(-λ, a, b; α, 1) × GIG(λ, a, b; β, 1)`. -/
theorem map_hIIIAMap_gigParam_prod (α β : PosReal) (lam : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (((gigParamPosProb lam a b α.1 1).prod
      (gigParamPosProb (-lam) a b β.1 1)).map (hIIIAMap α β)) =
      (gigParamPosProb (-lam) a b α.1 1).prod (gigParamPosProb lam a b β.1 1) := by
  obtain ⟨g, f', hEq, hg', hdet⟩ := hasFDerivAt_and_det_hIIIA α β
  refine map_symm_quad_of_jacobian
    (cond := fun _ _ ↦ True)
    (posProb := fun μ r ↦ gigParamPosProb μ a b r 1)
    (w := fun μ r ↦ gigParamKernel μ a b r 1)
    (measurable_hIIIAMap α β)
    (((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIIAMap).2.bijective α β)
    hEq hg' hdet
    (fun μ r ↦ measurable_gigParamKernel μ a b r 1)
    (fun _ _ _ ↦ gigParamKernel_nonneg _ _ _ _ _)
    (fun μ r _ hx ↦ gigParamKernel_of_nonpos μ a b r 1 hx)
    (fun hr _ ↦ integrable_gigParamKernel _ hr zero_lt_one ha hb)
    (fun hr _ ↦ by rw [← gigParamNormConst_def]; exact gigParamNormConst_pos _ hr zero_lt_one ha hb)
    (fun hr _ ↦ by
      rw [map_subtype_val_gigParamPosProb _ hr zero_lt_one ha hb,
        gigParamMeasure_eq_withDensity _ hr zero_lt_one ha hb])
    trivial trivial trivial trivial ?_
  intro x y hx hy
  dsimp only
  set u := (hIIIAMap α β (⟨x, hx⟩, ⟨y, hy⟩)).1.1
  set v := (hIIIAMap α β (⟨x, hx⟩, ⟨y, hy⟩)).2.1
  have hu : 0 < u := (hIIIAMap α β (⟨x, hx⟩, ⟨y, hy⟩)).1.2
  have hv : 0 < v := (hIIIAMap α β (⟨x, hx⟩, ⟨y, hy⟩)).2.2
  have hu_eq : u = (y * (α.1 * x + β.1 * y)) / (α.1 * (x + y)) := by simp [u, div_mul_div_comm]
  have hv_eq : v = (x * (α.1 * x + β.1 * y)) / (β.1 * (x + y)) := by simp [v, div_mul_div_comm]
  rcases hIIIA_rational_invariants α.2 β.2 hx hy with ⟨hinv1, hinv2, hinv3⟩
  rw [← hu_eq, ← hv_eq] at hinv1 hinv2 hinv3
  rw [mul_gigParamKernel_one_eq (-lam) a b α.1 hu, mul_gigParamKernel_one_eq lam a b β.1 hv,
    mul_gigParamKernel_one_eq lam a b α.1 hx, mul_gigParamKernel_one_eq (-lam) a b β.1 hy]
  calc Real.exp (-a * (α.1 * u) - b * u⁻¹) * u ^ (-lam) *
        (Real.exp (-a * (β.1 * v) - b * v⁻¹) * v ^ lam)
      = (Real.exp (-a * (α.1 * u) - b * u⁻¹) * Real.exp (-a * (β.1 * v) - b * v⁻¹)) *
          (u ^ (-lam) * v ^ lam) := by ring
    _ = (Real.exp (-a * (α.1 * x) - b * x⁻¹) * Real.exp (-a * (β.1 * y) - b * y⁻¹)) *
          ((α.1 / β.1) ^ lam * (x ^ lam * y ^ (-lam))) := by
          rw [← Real.exp_add, ← Real.exp_add,
            show (-a * (α.1 * u) - b * u⁻¹) + (-a * (β.1 * v) - b * v⁻¹) =
              -a * (α.1 * u + β.1 * v) - b * (u⁻¹ + v⁻¹) by ring, hinv1, hinv2,
            show (-a * (α.1 * x) - b * x⁻¹) + (-a * (β.1 * y) - b * y⁻¹) =
              -a * (α.1 * x + β.1 * y) - b * (x⁻¹ + y⁻¹) by ring,
            rpow_neg_mul_rpow_of_div_eq hu hv hx hy (div_pos α.2 β.2) hinv3 rfl]
    _ = (α.1 / β.1) ^ lam *
          ((Real.exp (-a * (α.1 * x) - b * x⁻¹) * x ^ lam) *
            (Real.exp (-a * (β.1 * y) - b * y⁻¹) * y ^ (-lam))) := by ring

/-- Random-variable independence preservation for `H_III^{A,α,β}`: if `X ~ GIG(λ, a, b; α, 1)` and
`Y ~ GIG(-λ, a, b; β, 1)` are independent `PosReal`-valued random variables with `a, b > 0`, then
`(U, V) = H_III^{A,α,β}(X, Y)` has independent coordinates with `U ~ GIG(-λ, a, b; α, 1)` and
`V ~ GIG(λ, a, b; β, 1)`. -/
theorem indepFun_hIIIAMap_gigParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → PosReal} (α β : PosReal) (lam : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (gigParamPosProb lam a b α.1 1 : Measure PosReal) P)
    (hY : HasLaw Y (gigParamPosProb (-lam) a b β.1 1 : Measure PosReal) P) :
    let UV := fun ω ↦ hIIIAMap α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (gigParamPosProb (-lam) a b α.1 1 : Measure PosReal) P ∧
      HasLaw (Prod.snd ∘ UV) (gigParamPosProb lam a b β.1 1 : Measure PosReal) P :=
  indepFun_and_hasLaw_of_map_prod_eq (measurable_hIIIAMap α β)
    (map_hIIIAMap_gigParam_prod α β lam ha hb) hindep hX hY

/-- Every member `hIIIAMap α β` of `H_III^A` satisfies the independence preserving property on
`PosReal`. -/
theorem hasIPProperty_hIIIAMap (α β : PosReal) : HasIPProperty (hIIIAMap α β) := by
  rw [hasIPProperty_def]
  refine ⟨measurable_hIIIAMap α β,
    ((isReversibleYangBaxter_iff _).mp isReversibleYangBaxter_hIIIAMap).2.bijective α β,
    gigParamPosProb 1 1 1 α.1 1, gigParamPosProb (-1) 1 1 β.1 1,
    gigParamPosProb (-1) 1 1 α.1 1, gigParamPosProb 1 1 1 β.1 1,
    isNonDirac_gigParamPosProb 1 α.2 zero_lt_one zero_lt_one zero_lt_one,
    isNonDirac_gigParamPosProb (-1) β.2 zero_lt_one zero_lt_one zero_lt_one,
    isNonDirac_gigParamPosProb (-1) α.2 zero_lt_one zero_lt_one zero_lt_one,
    isNonDirac_gigParamPosProb 1 β.2 zero_lt_one zero_lt_one zero_lt_one,
    map_hIIIAMap_gigParam_prod α β 1 zero_lt_one zero_lt_one⟩

end Papers.arxiv_2504_21359
