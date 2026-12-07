module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Garcia, Nicole LoGiudice, Robert
   Parker, Russell Bent, "Transient Stability-Constrained OPF: Neural Network Surrogate Models
   and Pricing Stability", arXiv:2502.01844 (v1), https://arxiv.org/abs/2502.01844v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01844.InputFeaturesAndActiveSampling

import Papers.arxiv_2502_01844.NeuralSurrogate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Polar AC Branch, Pricing, Input C vs. D, and Sharpness Witnesses (`arXiv:2502.01844`)

Constructs non-degenerate witnesses and sharpness counterexamples complementing
`Papers.arxiv_2502_01844.Witnesses`:

1. **Two-bus, one-branch Polar AC transmission witness (`exists_polarAcBranch_witness`)**:
   lossless 2-bus network with a genuine `PolarAcBranch` carrying thermal apparent-power limit
   `sMax = 1` and angle-difference limits `[-Real.pi / 4, Real.pi / 4]`, verifying `ContDiff ℝ ⊤`
   smoothness and exact agreement with `(polarAcTransmissionSpec grid).feasibleSet`.
2. **Discriminatory real and reactive pricing witnesses (`exists_discriminatory_pricing_witness`)**:
   same-bus 2-generator `SectionVClassifier` KKT witnesses exhibiting distinct real-power prices
   `π_0 ≠ π_1` under Input B and distinct reactive-power prices `σ_0 ≠ σ_1` under Input A.
3. **Co-located and outed generator Input C vs. Input D witness
   (`exists_outed_and_colocated_inputC_vs_inputD_witness`)**: full KKT comparison across distinct
   dispatches showing strict bus real-power price and generator profit increases under Input D
   (`0 < α_sys`) over Input C.
4. **Sharpness counterexample for negative reserve prices
   (`exists_prop1_counterexample_of_neg_reservePrice`)**: concrete `PolarAcGrid` +
   `SectionVClassifier` KKT point satisfying every hypothesis of `prop1_incentiveAlignment` except
   `0 ≤ α`, where jumping across the non-convex reserve kink yields strictly higher profit.

## Main declarations

- `Papers.arxiv_2502_01844.exists_polarAcBranch_witness`,
- `Papers.arxiv_2502_01844.exists_discriminatory_pricing_witness`,
- `Papers.arxiv_2502_01844.exists_outed_and_colocated_inputC_vs_inputD_witness`,
- `Papers.arxiv_2502_01844.exists_prop1_counterexample_of_neg_reservePrice`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section II-A & III-A–B (Definition 1, Eqs. (6a)–(6c)): Polar AC branch limits and
    discriminatory vs. uniform pricing.
  - Section VI-D: outed-generator and co-located-generator pricing and profit comparison.

## Formalization Notes

None.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2502_01844

/-! ### Helper Derivatives for Quadratic Costs and `SectionVClassifier` -/

private noncomputable def quadCost (b : ℝ) (g r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g ^ 2 + b * g + r ^ 2

private lemma quadCost_convexOn (b : ℝ) :
    ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ quadCost b gr.1 gr.2) := by
  refine ⟨convex_univ, fun ⟨g₁, r₁⟩ _ ⟨g₂, r₂⟩ _ u v hu hv huv ↦ ?_⟩
  dsimp only [quadCost, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hid : (1 / 2 : ℝ) * (u * g₁ + v * g₂) ^ 2 + b * (u * g₁ + v * g₂) + (u * r₁ + v * r₂) ^ 2 +
      u * v * (1 / 2 : ℝ) * (g₁ - g₂) ^ 2 + u * v * (r₁ - r₂) ^ 2 =
      u * ((1 / 2 : ℝ) * g₁ ^ 2 + b * g₁ + r₁ ^ 2) +
        v * ((1 / 2 : ℝ) * g₂ ^ 2 + b * g₂ + r₂ ^ 2) := by
    calc (1 / 2 : ℝ) * (u * g₁ + v * g₂) ^ 2 + b * (u * g₁ + v * g₂) + (u * r₁ + v * r₂) ^ 2 +
          u * v * (1 / 2 : ℝ) * (g₁ - g₂) ^ 2 + u * v * (r₁ - r₂) ^ 2
        = (u + v) * ((1 / 2 : ℝ) * u * g₁ ^ 2 + (1 / 2 : ℝ) * v * g₂ ^ 2 +
            u * r₁ ^ 2 + v * r₂ ^ 2) + b * (u * g₁ + v * g₂) := by ring
      _ = u * ((1 / 2 : ℝ) * g₁ ^ 2 + b * g₁ + r₁ ^ 2) +
            v * ((1 / 2 : ℝ) * g₂ ^ 2 + b * g₂ + r₂ ^ 2) := by
          rw [huv, one_mul]; ring
  have hsq1 : 0 ≤ u * v * (1 / 2 : ℝ) * (g₁ - g₂) ^ 2 := by positivity
  have hsq2 : 0 ≤ u * v * (r₁ - r₂) ^ 2 := by positivity
  linarith

private lemma quadCost_differentiableAt (b g r : ℝ) :
    DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ quadCost b gr.1 gr.2) (g, r) := by
  simp only [quadCost]
  exact (((differentiableAt_fst.pow 2).const_mul (1 / 2 : ℝ)).add
    (differentiableAt_fst.const_mul b)).add (differentiableAt_snd.pow 2)

private lemma partialCostG_quadCost (b g r : ℝ) :
    partialCostG (quadCost b) g r = g + b := by
  rw [partialCostG_def]
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + b * t + r ^ 2) (g + b) g :=
    ((((hasDerivAt_pow 2 g).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_id g).const_mul b)).add_const (r ^ 2)).congr_deriv (by norm_num; ring)
  simpa [quadCost] using hd.deriv

private lemma partialCostR_quadCost (b g r : ℝ) :
    partialCostR (quadCost b) g r = 2 * r := by
  rw [partialCostR_def]
  simp [quadCost]

private lemma partialCostG_cond_unit (u₀ u₁ : GeneratorUnit) (j : Fin 2) (g r : ℝ) :
    partialCostG (if j = 0 then u₀ else u₁).cost g r =
      if j = 0 then partialCostG u₀.cost g r else partialCostG u₁.cost g r := by
  fin_cases j <;> rfl

private lemma partialCostR_cond_unit (u₀ u₁ : GeneratorUnit) (j : Fin 2) (g r : ℝ) :
    partialCostR (if j = 0 then u₀ else u₁).cost g r =
      if j = 0 then partialCostR u₀.cost g r else partialCostR u₁.cost g r := by
  fin_cases j <;> rfl

private noncomputable def quadCostReact (c : ℝ) (g r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g ^ 2 + r ^ 2 + c * r

private lemma quadCostReact_differentiableAt (c g r : ℝ) :
    DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ quadCostReact c gr.1 gr.2) (g, r) := by
  simp only [quadCostReact]
  exact (((differentiableAt_fst.pow 2).const_mul (1 / 2 : ℝ)).add
    (differentiableAt_snd.pow 2)).add (differentiableAt_snd.const_mul c)

private lemma diffAt_update {κ : ℕ} (v : Fin κ → ℝ) (q : Fin κ) (t₀ : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Function.update v q t) t₀ := by
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = q
  · subst hi; simp
  · simp [hi, differentiableAt_const]

private lemma diffAt_comp_of_eq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : DifferentiableAt ℝ g y) (hf : DifferentiableAt ℝ f x) (hy : f x = y) :
    DifferentiableAt ℝ (fun t ↦ g (f t)) x := by
  subst hy
  exact hg.comp x hf

private lemma partialCostG_quadCostReact (c g r : ℝ) :
    partialCostG (quadCostReact c) g r = g := by
  rw [partialCostG_def]
  simp [quadCostReact, add_assoc]

private lemma partialCostR_quadCostReact (c g r : ℝ) :
    partialCostR (quadCostReact c) g r = 2 * r + c := by
  rw [partialCostR_def]
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * g ^ 2 + t ^ 2 + c * t) (2 * r + c) r :=
    (((hasDerivAt_pow 2 r).const_add ((1 / 2 : ℝ) * g ^ 2)).add
      ((hasDerivAt_id r).const_mul c)).congr_deriv (by norm_num)
  simpa [quadCostReact] using hd.deriv

private lemma sectionVClassifier11_eval_and_deriv {inputDim : ℕ}
    (cls : SectionVClassifier inputDim 1 1) (x : Fin inputDim → ℝ)
    (hz1 : (cls.w1 *ᵥ x + cls.b1) 0 = 0) (hb2 : cls.b2 0 = 0)
    (hw3 : cls.w3 0 0 = 1) (hb3 : cls.b3 0 = -Real.log 2) :
    cls.eval x = 1 / 2 ∧
      ∀ col : Fin inputDim,
        deriv (fun t : ℝ ↦ cls.eval (Function.update x col t)) (x col) =
          (1 / 8 : ℝ) * cls.w2 0 0 * cls.w1 0 col := by
  have heval : cls.eval x = 1 / 2 := by
    rw [cls.eval_eq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    change Real.sigmoid
      (cls.w3 0 0 * Real.softplus
        (cls.w2 0 0 * Real.tanh ((cls.w1 *ᵥ x + cls.b1) 0) + cls.b2 0) + cls.b3 0) = 1 / 2
    rw [hz1, hb2, hw3, hb3]
    simp only [Real.tanh_zero, mul_zero, add_zero, one_mul, Real.softplus_def, Real.exp_zero]
    rw [one_add_one_eq_two, add_neg_cancel, Real.sigmoid_zero]
    norm_num
  refine ⟨heval, fun col ↦ ?_⟩
  rw [deriv_update_eq_fderiv_single (cls.hasFDerivAt_eval x) col, heval]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_one,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hwx : (∑ x_1, cls.w1 0 x_1 * x x_1 + cls.b1 0) = 0 := by
    have h0 := hz1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h0
    exact h0
  rw [hwx, hb2, hw3]
  simp only [Real.tanh_zero, mul_zero, add_zero, Real.exp_zero, Real.cosh_zero]
  ring

private lemma sectionVClassifier2_diffAt_zh {m : ℕ} (cls : SectionVClassifier 2 1 1)
    (p0 : ℝ) (Z : Matrix (Fin 1) (Fin m) ℝ) (h : Fin m → ℝ) :
    DifferentiableAt ℝ
      (fun zh' : Fin 1 → ℝ ↦ cls.eval ![p0, zh' 0]) (Z *ᵥ h) := by
  rw [show (fun zh' : Fin 1 → ℝ ↦ cls.eval ![p0, zh' 0]) =
      cls.eval ∘ (fun zh' : Fin 1 → ℝ ↦ ![p0, zh' 0]) from rfl]
  refine (cls.differentiable _).comp (Z *ᵥ h) ?_
  rw [differentiableAt_pi]
  intro idx
  fin_cases idx
  · exact differentiableAt_const p0
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt

private lemma update_vec1_eq {α : Type*} (a b t : α) :
    Function.update ![a, b] 1 t = ![a, t] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec3_eq_0 {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 0 t = ![t, b, c] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec3_eq_1 {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 1 t = ![a, t, c] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec6_eq_0 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 0 t = ![t, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

private lemma update_vec6_eq_1 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 1 t = ![a, t, c, d, e, f] := by ext i; fin_cases i <;> rfl

private lemma update_vec6_eq_3 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 3 t = ![a, b, c, t, e, f] := by ext i; fin_cases i <;> rfl

private lemma update_vec6_eq_4 {α : Type*} (a b c d e f t : α) :
    Function.update ![a, b, c, d, e, f] 4 t = ![a, b, c, d, t, f] := by ext i; fin_cases i <;> rfl

private def oneBusUnitGrid : PolarAcGrid 1 where
  cond := 0
  susc := 0
  vMin := ![1]
  vMax := ![1]

private lemma oneBusUnitGrid_transMem :
    ((![0] : Fin 1 → ℝ), (![0] : Fin 1 → ℝ)) ∈ polarAcTransmissionSet oneBusUnitGrid := by
  rw [mem_polarAcTransmissionSet_iff]
  refine ⟨![1], ![0], fun i ↦ by rw [Fin.eq_zero i]; exact ⟨le_rfl, le_rfl⟩,
    fun b ↦ Fin.elim0 b, ?_, ?_⟩
  · ext i; rw [Fin.eq_zero i]; simp [oneBusUnitGrid, polarAcRealInjection_apply]
  · ext i; rw [Fin.eq_zero i]; simp [oneBusUnitGrid, polarAcReactiveInjection_apply]

private abbrev mkStdMultipliers {n : ℕ} (lam mu : Fin n → ℝ) (gam : ℝ)
    (hEq cw : Fin 2 → ℝ) : TscOpfKktMultipliers n 2 1 where
  lambda := lam; mu := mu; gamma := ![gam]
  gLower := ![0, 0]; gUpper := ![0, 0]; rLower := ![0, 0]; rUpper := ![0, 0]
  hLower := ![0, 0]; hEq := hEq; clarkeWeight := cw

private lemma mkStdMultipliers_bounds {n : ℕ} (lam mu : Fin n → ℝ) (gam : ℝ)
    (hEq cw : Fin 2 → ℝ) (j : Fin 2) :
    (mkStdMultipliers lam mu gam hEq cw).gLower j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).gUpper j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).rLower j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).rUpper j = 0 ∧
    (mkStdMultipliers lam mu gam hEq cw).hLower j = 0 := by
  fin_cases j <;> simp

private lemma oneBus_isTscOpfKktPoint {m : ℕ} (prob : TscOpfProblem 1 m 1 1)
    (g r h : Fin m → ℝ) (mult : TscOpfKktMultipliers 1 m 1)
    (hgenBus : prob.genBusMat = busIncidenceMatrix (fun _ : Fin m ↦ (0 : Fin 1)))
    (htrans : prob.transmissionSet = polarAcTransmissionSet oneBusUnitGrid)
    (hthresh : prob.threshold = ![1 / 2])
    (hpbal : (∑ j : Fin m, g j) = prob.pLoad 0)
    (hqbal : (∑ j : Fin m, r j) = prob.qLoad 0)
    (hgen : ∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genFeasibleSet)
    (hstab : prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 = 1 / 2)
    (hgam : 0 ≤ mult.gamma 0)
    (hbounds : ∀ j : Fin m,
      mult.gLower j = 0 ∧ mult.gUpper j = 0 ∧
      mult.rLower j = 0 ∧ mult.rUpper j = 0 ∧ mult.hLower j = 0)
    (hbranch : ∀ j : Fin m,
      ((prob.units j).gMax - g j < (prob.units j).hMax ∧ mult.clarkeWeight j = 1) ∨
      ((prob.units j).hMax < (prob.units j).gMax - g j ∧ mult.clarkeWeight j = 0))
    (hstatG : ∀ j : Fin m,
      partialCostG (prob.units j).cost (g j) (r j) - mult.lambda 0 -
        mult.gamma 0 *
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j -
        mult.hEq j * mult.clarkeWeight j = 0)
    (hstatR : ∀ j : Fin m,
      partialCostR (prob.units j).cost (g j) (r j) - mult.mu 0 -
        mult.gamma 0 *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j = 0)
    (hstatH : ∀ j : Fin m,
      -(mult.gamma 0 *
          deriv (fun t : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) ![0] 0) (h j)) -
        mult.hEq j = 0)
    (hcostDiff : ∀ j : Fin m,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j))
    (hdiffG : ∀ (rIdx : Fin 1) (j : Fin m),
      DifferentiableAt ℝ
        (fun t ↦ prob.stabilityMap (Function.update g j t) prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ h) ![0] rIdx) (g j))
    (hdiffR : ∀ (rIdx : Fin 1) (j : Fin m),
      DifferentiableAt ℝ
        (fun t ↦ prob.stabilityMap g prob.pLoad (Function.update r j t) prob.qLoad
          (prob.zoneMat *ᵥ h) ![0] rIdx) (r j))
    (hdiffH : ∀ (rIdx : Fin 1) (j : Fin m),
      DifferentiableAt ℝ
        (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ Function.update h j t) ![0] rIdx) (h j)) :
    IsTscOpfKktPoint prob g r h ![0] ![0] mult := by
  rw [isTscOpfKktPoint_def, TscOpfProblem.isTscOpfFeasible_iff, TscOpfProblem.isAcOpfFeasible_iff]
  refine ⟨⟨⟨?_, ?_, hgen, ?_⟩, fun rIdx ↦ ?_⟩,
    fun rIdx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun rIdx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ ?_, fun j ↦ ?_, hcostDiff, hdiffG, hdiffR, hdiffH⟩
  · ext i; rw [Fin.eq_zero i, hgenBus]
    simp [Matrix.mulVec, dotProduct, busIncidenceMatrix_apply, hpbal]
  · ext i; rw [Fin.eq_zero i, hgenBus]
    simp [Matrix.mulVec, dotProduct, busIncidenceMatrix_apply, hqbal]
  · rw [htrans]; exact oneBusUnitGrid_transMem
  · rw [Fin.eq_zero rIdx, hthresh, hstab]; simp
  · rw [Fin.eq_zero rIdx]; exact hgam
  · rcases hbounds j with ⟨hgL, hgU, hrL, hrU, hhL⟩; simp [hgL, hgU, hrL, hrU, hhL]
  · rcases hbranch j with ⟨_, hcw⟩ | ⟨_, hcw⟩
    · exact ⟨by simp [hcw], by simp [hcw], fun hgt ↦ False.elim (by linarith), fun _ ↦ hcw⟩
    · exact ⟨by simp [hcw], by simp [hcw], fun _ ↦ hcw, fun hgt ↦ False.elim (by linarith)⟩
  · rw [Fin.eq_zero rIdx, hthresh, hstab]; simp
  · rcases hbounds j with ⟨hgL, hgU, hrL, hrU, hhL⟩; simp [hgL, hgU, hrL, hrU, hhL]
  · rcases hbounds j with ⟨hgL, hgU, _, _, _⟩
    have hlam : (prob.genBusMatᵀ *ᵥ mult.lambda) j = mult.lambda 0 := by
      simp [hgenBus, Matrix.mulVec, dotProduct, busIncidenceMatrix_apply]
    simp only [Fin.sum_univ_one, hlam, hgL, hgU, sub_zero, add_zero]; exact hstatG j
  · rcases hbounds j with ⟨_, _, hrL, hrU, _⟩
    have hmu : (prob.genBusMatᵀ *ᵥ mult.mu) j = mult.mu 0 := by
      simp [hgenBus, Matrix.mulVec, dotProduct, busIncidenceMatrix_apply]
    simp only [Fin.sum_univ_one, hmu, hrL, hrU, sub_zero, add_zero]; exact hstatR j
  · rcases hbounds j with ⟨_, _, _, _, hhL⟩
    simp only [Fin.sum_univ_one, hhL, sub_zero]; exact hstatH j

private lemma twoGenOneBus_isTscOpfKktPoint (prob : TscOpfProblem 1 2 1 1)
    (g r h : Fin 2 → ℝ) (lam mu : Fin 1 → ℝ) (gam : ℝ) (hEq cw : Fin 2 → ℝ)
    (hgenBus : prob.genBusMat = busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)))
    (htrans : prob.transmissionSet = polarAcTransmissionSet oneBusUnitGrid)
    (hthresh : prob.threshold = ![1 / 2])
    (hpbal : g 0 + g 1 = prob.pLoad 0) (hqbal : r 0 + r 1 = prob.qLoad 0)
    (hgen : ∀ j : Fin 2, (g j, r j, h j) ∈ (prob.units j).genFeasibleSet)
    (hstab : prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 = 1 / 2)
    (hgam : 0 ≤ gam)
    (hbranch : ∀ j : Fin 2,
      ((prob.units j).gMax - g j < (prob.units j).hMax ∧ cw j = 1) ∨
      ((prob.units j).hMax < (prob.units j).gMax - g j ∧ cw j = 0))
    (hstatG : ∀ j : Fin 2,
      partialCostG (prob.units j).cost (g j) (r j) - lam 0 -
        gam * partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j -
        hEq j * cw j = 0)
    (hstatR : ∀ j : Fin 2,
      partialCostR (prob.units j).cost (g j) (r j) - mu 0 -
        gam *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) ![0] 0 j = 0)
    (hstatH : ∀ j : Fin 2,
      -(gam *
          deriv (fun t : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) ![0] 0) (h j)) -
        hEq j = 0)
    (hcostDiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j))
    (hdiffG : ∀ (rIdx : Fin 1) (j : Fin 2),
      DifferentiableAt ℝ
        (fun t ↦ prob.stabilityMap (Function.update g j t) prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ h) ![0] rIdx) (g j))
    (hdiffR : ∀ (rIdx : Fin 1) (j : Fin 2),
      DifferentiableAt ℝ
        (fun t ↦ prob.stabilityMap g prob.pLoad (Function.update r j t) prob.qLoad
          (prob.zoneMat *ᵥ h) ![0] rIdx) (r j))
    (hdiffH : ∀ (rIdx : Fin 1) (j : Fin 2),
      DifferentiableAt ℝ
        (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ Function.update h j t) ![0] rIdx) (h j)) :
    IsTscOpfKktPoint prob g r h ![0] ![0] (mkStdMultipliers lam mu gam hEq cw) :=
  oneBus_isTscOpfKktPoint prob g r h (mkStdMultipliers lam mu gam hEq cw) hgenBus htrans hthresh
    (by rw [Fin.sum_univ_two]; exact hpbal) (by rw [Fin.sum_univ_two]; exact hqbal)
    hgen hstab hgam (mkStdMultipliers_bounds lam mu gam hEq cw) hbranch hstatG hstatR hstatH
    hcostDiff hdiffG hdiffR hdiffH

/-! ### 1. Two-Bus, One-Branch Polar AC Transmission Witness (Section II-A) -/

/-- **Two-bus, one-branch Polar AC transmission witness (`arXiv:2502.01844`, Section II-A)**:
exhibits a lossless 2-bus network with a genuine `PolarAcBranch` carrying thermal apparent-power
limit `sMax = 1` and angle-difference limits `[-Real.pi / 4, Real.pi / 4]`, verifying smooth branch
power-flow regularity (`ContDiff ℝ ⊤`), non-trivial feasible power transfer in
`polarAcTransmissionSet`, and exact agreement with `(polarAcTransmissionSpec grid).feasibleSet`. -/
theorem exists_polarAcBranch_witness :
    ∃ (grid : PolarAcGrid 2) (br : PolarAcBranch 2) (p q : Fin 2 → ℝ),
      grid.branches = [br] ∧
      br.sMax = 1 ∧
      br.dThetaMin = -Real.pi / 4 ∧
      br.dThetaMax = Real.pi / 4 ∧
      ContDiff ℝ ⊤ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        polarAcBranchFromReal br x.1 x.2) ∧
      ContDiff ℝ ⊤ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        polarAcBranchFromReactive br x.1 x.2) ∧
      p 0 ≠ 0 ∧
      (p, q) ∈ polarAcTransmissionSet grid ∧
      (p, q) ∈ (polarAcTransmissionSpec grid).feasibleSet := by
  let br : PolarAcBranch 2 :=
    { fromBus := 0, toBus := 1
      gFromFrom := 0, bFromFrom := -1, gFromTo := 0, bFromTo := 1
      gToFrom := 0, bToFrom := 1, gToTo := 0, bToTo := -1
      sMax := 1, dThetaMin := -Real.pi / 4, dThetaMax := Real.pi / 4 }
  let grid : PolarAcGrid 2 :=
    { cond := 0
      susc := !![-1, 1; 1, -1]
      vMin := fun _ ↦ 9 / 10
      vMax := fun _ ↦ 11 / 10
      branches := [br] }
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := ![Real.pi / 6, 0]
  let p : Fin 2 → ℝ := polarAcRealInjection grid v θ
  let q : Fin 2 → ℝ := polarAcReactiveInjection grid v θ
  have hmem : (p, q) ∈ polarAcTransmissionSet grid := by
    rw [mem_polarAcTransmissionSet_iff]
    refine ⟨v, θ, fun i ↦ ⟨by norm_num [v, grid], by norm_num [v, grid]⟩, fun b ↦ ?_, rfl, rfl⟩
    have hb0 : b = ⟨0, by decide⟩ := Fin.eq_zero b
    subst hb0
    have hθ : θ 0 - θ 1 = Real.pi / 6 := by simp [θ]
    have hθ' : θ 1 - θ 0 = -(Real.pi / 6) := by simp [θ]
    have hpF : polarAcBranchFromReal br v θ = 1 / 2 := by
      simp [br, v, hθ, Real.sin_pi_div_six]
    have hqF : polarAcBranchFromReactive br v θ = 1 - Real.sqrt 3 / 2 := by
      simp [br, v, hθ, Real.cos_pi_div_six]; ring
    have hpT : polarAcBranchToReal br v θ = -(1 / 2) := by
      simp [br, v, hθ', Real.sin_neg, Real.sin_pi_div_six]
    have hqT : polarAcBranchToReactive br v θ = 1 - Real.sqrt 3 / 2 := by
      simp [br, v, hθ', Real.cos_neg, Real.cos_pi_div_six]; ring
    have hsq : (1 / 2 : ℝ) ^ 2 + (1 - Real.sqrt 3 / 2) ^ 2 ≤ 1 ^ 2 := by
      have hsq3_eq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_ge : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · change polarAcBranchFromReal br v θ ^ 2 + polarAcBranchFromReactive br v θ ^ 2 ≤ br.sMax ^ 2
      rw [hpF, hqF]; simpa [br] using hsq
    · change polarAcBranchToReal br v θ ^ 2 + polarAcBranchToReactive br v θ ^ 2 ≤ br.sMax ^ 2
      rw [hpT, hqT]; simpa [br] using by nlinarith [hsq]
    · change br.dThetaMin ≤ θ br.fromBus - θ br.toBus
      simp only [br, hθ]; linarith [Real.pi_pos]
    · change θ br.fromBus - θ br.toBus ≤ br.dThetaMax
      simp only [br, hθ]; linarith [Real.pi_pos]
  have hp0 : p 0 ≠ 0 := by
    have hp0_eq : p 0 = 1 / 2 := by
      simp [p, polarAcRealInjection_apply, grid, v, θ, Fin.sum_univ_two, Real.sin_pi_div_six]
    rw [hp0_eq]
    norm_num
  have hspecMem : (p, q) ∈ (polarAcTransmissionSpec grid).feasibleSet := by
    rw [feasibleSet_polarAcTransmissionSpec]; exact hmem
  exact ⟨grid, br, p, q, rfl, rfl, rfl, rfl,
    contDiff_polarAcBranchFromReal br, contDiff_polarAcBranchFromReactive br,
    hp0, hmem, hspecMem⟩

/-! ### 2. Discriminatory Pricing Witnesses Under Input B and Input A -/

private noncomputable def discRealCls : SectionVClassifier 3 1 1 where
  w1 := !![1, 2, -3]; b1 := ![3]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

private noncomputable def discReactCls : SectionVClassifier 6 1 1 where
  w1 := !![1, 1, -1, 1, 3, 0]
  b1 := ![0]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

/-- **Discriminatory real and reactive pricing witnesses for co-located generators**:
at the exact same bus (`busOf 0 = busOf 1 = 0`) on a Polar AC network with a 2-hidden-layer
`SectionVClassifier`:
1. Under **Input B** (`(g, d)`), two co-located generators can receive strictly different
   real-power prices `π_0 ≠ π_1`, and
2. Under **Input A** (`(g, d, r, l)`), two co-located generators can receive strictly different
   reactive-power prices `σ_0 ≠ σ_1`. -/
theorem exists_discriminatory_pricing_witness :
    (∃ (probB : TscOpfProblem 1 2 1 1) (g r h : Fin 2 → ℝ) (p q : Fin 1 → ℝ)
        (mult : TscOpfKktMultipliers 1 2 1),
      IsInputBFeatureMap probB.stabilityMap ∧
      probB.busOf 0 = probB.busOf 1 ∧
      IsTscOpfKktPoint probB g r h p q mult ∧
      (tscOpfGeneratorPrices probB g r h p mult.lambda mult.mu mult.gamma 0).realPrice ≠
        (tscOpfGeneratorPrices probB g r h p mult.lambda mult.mu mult.gamma 1).realPrice) ∧
    (∃ (probA : TscOpfProblem 1 2 1 1) (g r h : Fin 2 → ℝ) (p q : Fin 1 → ℝ)
        (mult : TscOpfKktMultipliers 1 2 1),
      probA.busOf 0 = probA.busOf 1 ∧
      IsTscOpfKktPoint probA g r h p q mult ∧
      (tscOpfGeneratorPrices probA g r h p mult.lambda mult.mu mult.gamma 0).reactivePrice ≠
        (tscOpfGeneratorPrices probA g r h p mult.lambda mult.mu mult.gamma 1).reactivePrice) := by
  let g : Fin 2 → ℝ := ![1, 1]; let r : Fin 2 → ℝ := ![0, 0]; let h : Fin 2 → ℝ := ![1, 1]
  let p : Fin 1 → ℝ := ![0]; let q : Fin 1 → ℝ := ![0]
  let d : Fin 1 → ℝ := ![2]; let l : Fin 1 → ℝ := ![0]
  let unitB : Fin 2 → GeneratorUnit := fun j ↦
    { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 1,
      cost := if j = 0 then quadCost 0 else quadCost 1 }
  let probB : TscOpfProblem 1 2 1 1 :=
    { units := unitB, busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 2, pLoad := d, qLoad := l,
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun g' d' _ _ _ _ _ ↦ discRealCls.eval ![g' 0, g' 1, d' 0],
      threshold := ![1 / 2] }
  let multB : TscOpfKktMultipliers 1 2 1 := mkStdMultipliers ![0] ![0] 8 ![0, 0] ![0, 0]
  have hzB : (discRealCls.w1 *ᵥ ![g 0, g 1, d 0] + discRealCls.b1) 0 = 0 := by
    simp [discRealCls, g, d]; norm_num
  have hclsB := sectionVClassifier11_eval_and_deriv discRealCls ![g 0, g 1, d 0] hzB rfl rfl rfl
  have hpGB : ∀ j : Fin 2,
      partialG probB.stabilityMap g d r l (probB.zoneMat *ᵥ h) p 0 j =
        if j = 0 then 1 / 8 else 1 / 4 := by
    intro j; rw [partialG_def]; fin_cases j <;> dsimp
    · rw [show (fun t ↦ probB.stabilityMap (Function.update g 0 t) d r l (probB.zoneMat *ᵥ h) p 0) =
          fun t ↦ discRealCls.eval (Function.update ![g 0, g 1, d 0] 0 t) from
          funext fun t ↦ by simp [probB, update_vec3_eq_0]]
      simpa [g, discRealCls] using hclsB.2 0
    · rw [show (fun t ↦ probB.stabilityMap (Function.update g 1 t) d r l (probB.zoneMat *ᵥ h) p 0) =
          fun t ↦ discRealCls.eval (Function.update ![g 0, g 1, d 0] 1 t) from
          funext fun t ↦ by simp [probB, update_vec3_eq_1]]
      have hd1 := hclsB.2 1; simp [discRealCls, g] at hd1 ⊢; linarith
  have hkktB : IsTscOpfKktPoint probB g r h p q multB := by
    refine twoGenOneBus_isTscOpfKktPoint probB g r h ![0] ![0] 8 ![0, 0] ![0, 0] rfl rfl rfl
      (by simp [g, probB, d]; norm_num) (by simp [r, probB, l])
      (fun j ↦ by
        fin_cases j <;> rw [GeneratorUnit.mem_genFeasibleSet_iff] <;>
          simp [probB, unitB, g, r, h] <;> norm_num)
      hclsB.1 (by norm_num)
      (fun j ↦ Or.inr ⟨by fin_cases j <;> simp [probB, unitB, g] <;> norm_num,
        by fin_cases j <;> rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
      (fun j ↦ by dsimp [probB, unitB]; fin_cases j <;> exact quadCost_differentiableAt _ _ _)
      (fun _ j ↦ ?_) (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    · rw [hpGB j]; dsimp [probB, unitB]; fin_cases j <;> simp [partialCostG_quadCost, g]; norm_num
    · rw [partialR_eq_zero_of_indep (fun _ _ ↦ rfl) j]
      dsimp [probB, unitB]; fin_cases j <;> simp [partialCostR_quadCost, r]
    · simp only [probB, deriv_const, mul_zero, neg_zero]; fin_cases j <;> norm_num
    · have hinp : DifferentiableAt ℝ (fun t : ℝ ↦
          ![Function.update g j t 0, Function.update g j t 1, d 0]) (g j) := by
        rw [differentiableAt_pi]; intro idx; fin_cases idx
        · exact (differentiableAt_pi.1 (diffAt_update g j (g j))) 0
        · exact (differentiableAt_pi.1 (diffAt_update g j (g j))) 1
        · exact differentiableAt_const _
      exact (discRealCls.differentiable _).comp (g j) hinp
  have hpiNeB :
      (tscOpfGeneratorPrices probB g r h p multB.lambda multB.mu multB.gamma 0).realPrice ≠
        (tscOpfGeneratorPrices probB g r h p multB.lambda multB.mu multB.gamma 1).realPrice := by
    simp only [tscOpfGeneratorPrices_realPrice, realPowerPrice_def, Fin.sum_univ_one]
    rw [hpGB 0, hpGB 1]; norm_num [multB]
  let unitA : Fin 2 → GeneratorUnit := fun j ↦
    { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 1,
      cost := if j = 0 then quadCostReact 1 else quadCostReact 3 }
  let probA : TscOpfProblem 1 2 1 1 :=
    { units := unitA, busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 2, pLoad := d, qLoad := l,
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun g' d' r' l' _ _ _ ↦
        discReactCls.eval ![g' 0, g' 1, d' 0, r' 0, r' 1, l' 0],
      threshold := ![1 / 2] }
  let multA : TscOpfKktMultipliers 1 2 1 := mkStdMultipliers ![0] ![0] 8 ![0, 0] ![0, 0]
  have hzA : (discReactCls.w1 *ᵥ ![g 0, g 1, d 0, r 0, r 1, l 0] + discReactCls.b1) 0 = 0 := by
    simp [discReactCls, g, d, r, l]; norm_num
  have hclsA := sectionVClassifier11_eval_and_deriv discReactCls
    ![g 0, g 1, d 0, r 0, r 1, l 0] hzA rfl rfl rfl
  have hpGA : ∀ j : Fin 2,
      partialG probA.stabilityMap g d r l (probA.zoneMat *ᵥ h) p 0 j = 1 / 8 := by
    intro j; rw [partialG_def]; fin_cases j <;> dsimp
    · rw [show (fun t ↦ probA.stabilityMap (Function.update g 0 t) d r l (probA.zoneMat *ᵥ h) p 0) =
          fun t ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 0 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_0]]
      simpa [g, discReactCls] using hclsA.2 0
    · rw [show (fun t ↦ probA.stabilityMap (Function.update g 1 t) d r l (probA.zoneMat *ᵥ h) p 0) =
          fun t ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 1 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_1]]
      simpa [g, discReactCls] using hclsA.2 1
  have hpRA : ∀ j : Fin 2,
      partialR probA.stabilityMap g d r l (probA.zoneMat *ᵥ h) p 0 j =
        if j = 0 then 1 / 8 else 3 / 8 := by
    intro j; rw [partialR_def]; fin_cases j <;> dsimp
    · rw [show (fun t ↦ probA.stabilityMap g d (Function.update r 0 t) l (probA.zoneMat *ᵥ h) p 0) =
          fun t ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 3 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_3]]
      simpa [r, discReactCls] using hclsA.2 3
    · rw [show (fun t ↦ probA.stabilityMap g d (Function.update r 1 t) l (probA.zoneMat *ᵥ h) p 0) =
          fun t ↦ discReactCls.eval (Function.update ![g 0, g 1, d 0, r 0, r 1, l 0] 4 t) from
          funext fun t ↦ by simp [probA, update_vec6_eq_4]]
      have hd4 := hclsA.2 4; simp [discReactCls, r] at hd4 ⊢; linarith
  have hkktA : IsTscOpfKktPoint probA g r h p q multA := by
    refine twoGenOneBus_isTscOpfKktPoint probA g r h ![0] ![0] 8 ![0, 0] ![0, 0] rfl rfl rfl
      (by simp [g, probA, d]; norm_num) (by simp [r, probA, l])
      (fun j ↦ by
        fin_cases j <;> rw [GeneratorUnit.mem_genFeasibleSet_iff] <;>
          simp [probA, unitA, g, r, h] <;> norm_num)
      hclsA.1 (by norm_num)
      (fun j ↦ Or.inr ⟨by fin_cases j <;> simp [probA, unitA, g] <;> norm_num,
        by fin_cases j <;> rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
      (fun j ↦ by dsimp [probA, unitA]; fin_cases j <;> exact quadCostReact_differentiableAt _ _ _)
      (fun _ j ↦ ?_) (fun _ j ↦ ?_) (fun _ _ ↦ differentiableAt_const _)
    · rw [hpGA j]; dsimp [probA, unitA]; fin_cases j <;> simp [partialCostG_quadCostReact, g]
    · rw [hpRA j]; dsimp [probA, unitA]
      fin_cases j <;> simp [partialCostR_quadCostReact, r]; norm_num
    · simp only [probA, deriv_const, mul_zero, neg_zero]; fin_cases j <;> norm_num
    · have hinp : DifferentiableAt ℝ (fun t : ℝ ↦
          ![Function.update g j t 0, Function.update g j t 1, d 0, r 0, r 1, l 0]) (g j) := by
        rw [differentiableAt_pi]; intro idx; fin_cases idx
        · exact (differentiableAt_pi.1 (diffAt_update g j (g j))) 0
        · exact (differentiableAt_pi.1 (diffAt_update g j (g j))) 1
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact (discReactCls.differentiable _).comp (g j) hinp
    · have hinp : DifferentiableAt ℝ (fun t : ℝ ↦
          ![g 0, g 1, d 0, Function.update r j t 0, Function.update r j t 1, l 0]) (r j) := by
        rw [differentiableAt_pi]; intro idx; fin_cases idx
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact (differentiableAt_pi.1 (diffAt_update r j (r j))) 0
        · exact (differentiableAt_pi.1 (diffAt_update r j (r j))) 1
        · exact differentiableAt_const _
      exact (discReactCls.differentiable _).comp (r j) hinp
  have hsigmaNeA :
      (tscOpfGeneratorPrices probA g r h p multA.lambda multA.mu multA.gamma 0).reactivePrice ≠
        (tscOpfGeneratorPrices probA g r h p
          multA.lambda multA.mu multA.gamma 1).reactivePrice := by
    simp only [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, Fin.sum_univ_one]
    rw [hpRA 0, hpRA 1]; norm_num [multA]
  exact ⟨⟨probB, g, r, h, p, q, multB,
    Eq.mpr (isInputBFeatureMap_def _)
      ⟨fun g' d' _ ↦ discRealCls.eval ![g' 0, g' 1, d' 0], fun _ _ _ _ _ _ _ ↦ rfl⟩,
    rfl, hkktB, hpiNeB⟩,
    ⟨probA, g, r, h, p, q, multA, rfl, hkktA, hsigmaNeA⟩⟩

/-! ### 3. Outed-Generator and Co-Located-Generator Input C vs. Input D Witness -/

private noncomputable def compInputCCls : SectionVClassifier 1 1 1 where
  w1 := !![1]; b1 := ![0]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

private noncomputable def compInputDCls : SectionVClassifier 2 1 1 where
  w1 := !![0, 1]; b1 := ![-3]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

/-- **Outed-generator and co-located-generator Input C vs. Input D witness across distinct KKT
dispatches (Section VI-D)**:
for two co-located generators (`busOf 0 = busOf 1 = 0`) under Input C (`probC`) and Input D
(`probD`), there exist distinct KKT dispatches `(gC, rC, hC)` and `(gD, rD, hD)` such that Input D
dispatches outed generator `0` strictly downward (`gD 0 < gC 0`, `hC 0 < hD 0`), induces a
strictly positive system reserve price `0 < α_sys`, a strictly higher bus real-power price
`λ^C < λ^D`, and strictly higher profits for both the outed and co-located generators. -/
theorem exists_outed_and_colocated_inputC_vs_inputD_witness :
    ∃ (probC probD : TscOpfProblem 1 2 1 1)
      (gC rC hC : Fin 2 → ℝ) (pC qC : Fin 1 → ℝ)
      (gD rD hD : Fin 2 → ℝ) (pD qD : Fin 1 → ℝ)
      (multC multD : TscOpfKktMultipliers 1 2 1),
      probD.units = probC.units ∧
      probD.busOf = probC.busOf ∧
      IsInputCFeatureMap probC.stabilityMap ∧
      IsInputDFeatureMap probD.stabilityMap ∧
      IsTscOpfKktPoint probC gC rC hC pC qC multC ∧
      IsTscOpfKktPoint probD gD rD hD pD qD multD ∧
      gD 0 < gC 0 ∧
      hC 0 < hD 0 ∧
      multC.lambda 0 < multD.lambda 0 ∧
      ∀ j : Fin 2,
        generatorProfit (probC.units j)
          (tscOpfGeneratorPrices probC gC rC hC pC multC.lambda multC.mu multC.gamma j)
          (gC j, rC j, hC j) <
        generatorProfit (probD.units j)
          (tscOpfGeneratorPrices probD gD rD hD pD multD.lambda multD.mu multD.gamma j)
          (gD j, rD j, hD j) := by
  let sharedUnits : Fin 2 → GeneratorUnit := fun j ↦
    if j = 0 then { gMin := 0, gMax := 3, rMin := -1, rMax := 1, hMax := 4, cost := quadCost 0 }
    else { gMin := 0, gMax := 4, rMin := -1, rMax := 1, hMax := 1, cost := quadCost 1 }
  let probC : TscOpfProblem 1 2 1 1 :=
    { units := sharedUnits, busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 2, pLoad := ![3], qLoad := ![0],
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun _ _ _ _ _ p' _ ↦ compInputCCls.eval ![p' 0], threshold := ![1 / 2] }
  let probD : TscOpfProblem 1 2 1 1 :=
    { units := sharedUnits, busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 2, pLoad := ![3], qLoad := ![0],
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun _ _ _ _ zh p' _ ↦ compInputDCls.eval ![p' 0, zh 0],
      threshold := ![1 / 2] }
  let gC : Fin 2 → ℝ := ![2, 1]; let rC : Fin 2 → ℝ := ![0, 0]; let hC : Fin 2 → ℝ := ![1, 1]
  let pC : Fin 1 → ℝ := ![0]; let qC : Fin 1 → ℝ := ![0]
  let gD : Fin 2 → ℝ := ![1, 2]; let rD : Fin 2 → ℝ := ![0, 0]; let hD : Fin 2 → ℝ := ![2, 1]
  let pD : Fin 1 → ℝ := ![0]; let qD : Fin 1 → ℝ := ![0]
  let multC : TscOpfKktMultipliers 1 2 1 := mkStdMultipliers ![2] ![0] 0 ![0, 0] ![1, 0]
  let multD : TscOpfKktMultipliers 1 2 1 := mkStdMultipliers ![3] ![0] 16 ![-2, -2] ![1, 0]
  have hM : IsGeneratorBusMatrix probD.genBusMat probD.busOf :=
    isGeneratorBusMatrix_busIncidenceMatrix _
  have hZ : IsZoneMatrix probD.zoneMat probD.zoneOfGen := by
    rw [isZoneMatrix_iff]
    intro k j
    rw [Fin.eq_zero k]
    simp [probD, TscOpfProblem.zoneOfGen_apply, systemZoneMatrix_apply]
  have hfC : IsInputCFeatureMap probC.stabilityMap := by
    rw [isInputCFeatureMap_def]
    exact ⟨fun p' _ ↦ compInputCCls.eval ![p' 0], fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hfD : IsInputDFeatureMap probD.stabilityMap := by
    rw [isInputDFeatureMap_def]
    exact ⟨fun p' zh0 _ ↦ compInputDCls.eval ![p' 0, zh0], fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hzC : (compInputCCls.w1 *ᵥ ![pC 0] + compInputCCls.b1) 0 = 0 := by simp [compInputCCls, pC]
  have hclsC := sectionVClassifier11_eval_and_deriv compInputCCls ![pC 0] hzC rfl rfl rfl
  have hzD : (compInputDCls.w1 *ᵥ ![pD 0, (probD.zoneMat *ᵥ hD) 0] + compInputDCls.b1) 0 = 0 := by
    simp [compInputDCls, probD, Fin.sum_univ_two, pD, hD]; norm_num
  have hclsD := sectionVClassifier11_eval_and_deriv compInputDCls
    ![pD 0, (probD.zoneMat *ᵥ hD) 0] hzD rfl rfl rfl
  have hkktC : IsTscOpfKktPoint probC gC rC hC pC qC multC := by
    refine twoGenOneBus_isTscOpfKktPoint probC gC rC hC ![2] ![0] 0 ![0, 0] ![1, 0] rfl rfl rfl
      (by simp [gC, probC]; norm_num) (by simp [rC, probC])
      (fun j ↦ by
        fin_cases j <;> rw [GeneratorUnit.mem_genFeasibleSet_iff] <;>
          simp [probC, sharedUnits, gC, rC, hC] <;> norm_num)
      hclsC.1 le_rfl
      (fun j ↦ by fin_cases j <;>
        [exact Or.inl ⟨by simp [probC, sharedUnits, gC]; norm_num, rfl⟩;
         exact Or.inr ⟨by simp [probC, sharedUnits, gC]; norm_num, rfl⟩])
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
      (fun j ↦ by dsimp [probC, sharedUnits]; fin_cases j <;> exact quadCost_differentiableAt _ _ _)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ differentiableAt_const _)
    · rw [hfC.isBusZonalFeatureMap.partialG_eq_zero]
      dsimp [probC, sharedUnits]; rw [partialCostG_cond_unit]
      fin_cases j <;> simp [partialCostG_quadCost, gC]; norm_num
    · rw [hfC.isBusZonalFeatureMap.partialR_eq_zero]
      dsimp [probC, sharedUnits]; rw [partialCostR_cond_unit]
      fin_cases j <;> simp [partialCostR_quadCost, rC]
    · simp only [probC, deriv_const, mul_zero, neg_zero]; fin_cases j <;> norm_num
  have hzdD : ∀ rIdx : Fin 1, DifferentiableAt ℝ
      (fun zh' ↦ probD.stabilityMap gD probD.pLoad rD probD.qLoad zh' pD rIdx)
      (probD.zoneMat *ᵥ hD) := fun rIdx ↦ by
    rw [Fin.eq_zero rIdx]; exact sectionVClassifier2_diffAt_zh compInputDCls (pD 0) probD.zoneMat hD
  have hpZHD :
      partialZH probD.stabilityMap gD probD.pLoad rD probD.qLoad (probD.zoneMat *ᵥ hD) pD 0 0 =
        1 / 8 := by
    rw [partialZH_def, show (fun t ↦ probD.stabilityMap gD probD.pLoad rD probD.qLoad
          (Function.update (probD.zoneMat *ᵥ hD) 0 t) pD 0) =
        fun t ↦ compInputDCls.eval (Function.update ![pD 0, (probD.zoneMat *ᵥ hD) 0] 1 t) from
        funext fun t ↦ by simp [probD, update_vec1_eq]]
    simpa [compInputDCls] using hclsD.2 1
  have hkktD : IsTscOpfKktPoint probD gD rD hD pD qD multD := by
    refine twoGenOneBus_isTscOpfKktPoint probD gD rD hD ![3] ![0] 16 ![-2, -2] ![1, 0] rfl rfl rfl
      (by simp [gD, probD]; norm_num) (by simp [rD, probD])
      (fun j ↦ by
        fin_cases j <;> rw [GeneratorUnit.mem_genFeasibleSet_iff] <;>
          simp [probD, sharedUnits, gD, rD, hD] <;> norm_num)
      hclsD.1 (by norm_num)
      (fun j ↦ by fin_cases j <;>
        [exact Or.inl ⟨by simp [probD, sharedUnits, gD]; norm_num, rfl⟩;
         exact Or.inr ⟨by simp [probD, sharedUnits, gD]; norm_num, rfl⟩])
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
      (fun j ↦ by dsimp [probD, sharedUnits]; fin_cases j <;> exact quadCost_differentiableAt _ _ _)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _) (fun rIdx j ↦ ?_)
    · rw [hfD.isBusZonalFeatureMap.partialG_eq_zero]
      dsimp [probD, sharedUnits]; rw [partialCostG_cond_unit]
      fin_cases j <;> simp [partialCostG_quadCost, gD] <;> norm_num
    · rw [hfD.isBusZonalFeatureMap.partialR_eq_zero]
      dsimp [probD, sharedUnits]; rw [partialCostR_cond_unit]
      fin_cases j <;> simp [partialCostR_quadCost, rD]
    · rw [deriv_zoneMat_mulVec_update hZ probD.stabilityMap gD probD.pLoad rD probD.qLoad hD pD 0
        (hzdD 0) j, Fin.eq_zero (probD.zoneOfGen j), hpZHD]
      fin_cases j <;> norm_num
    · have hmv : DifferentiableAt ℝ (fun t : ℝ ↦ probD.zoneMat *ᵥ Function.update hD j t) (hD j) :=
        differentiableAt_pi.2 fun k ↦ by
          dsimp only [Matrix.mulVec, dotProduct]
          exact DifferentiableAt.fun_sum fun j' _ ↦
            ((differentiableAt_pi.1 (diffAt_update hD j (hD j))) j').const_mul _
      have hc := diffAt_comp_of_eq (hzdD rIdx) hmv (by simp [Function.update_eq_self])
      exact hc
  have hAlphaD : ∀ j : Fin 2,
      (tscOpfGeneratorPrices probD gD rD hD pD multD.lambda multD.mu multD.gamma j).reservePrice =
        2 := fun j ↦ by
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
      Fin.eq_zero (probD.zoneOfGen j), hpZHD]; norm_num [multD]
  refine ⟨probC, probD, gC, rC, hC, pC, qC, gD, rD, hD, pD, qD, multC, multD,
    rfl, rfl, hfC, hfD, hkktC, hkktD,
    by norm_num [gC, gD], by norm_num [hC, hD], by norm_num [multC, multD], fun j ↦ ?_⟩
  have hcostConv : ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (probD.units j).cost gr.1 gr.2) := by
    fin_cases j <;> exact quadCost_convexOn _
  have hcostDiff : DifferentiableAt ℝ
      (fun gr : ℝ × ℝ ↦ (probD.units j).cost gr.1 gr.2) (gD j, rD j) := by
    fin_cases j <;> exact quadCost_differentiableAt _ (gD _) (rD _)
  have hgPos : 0 < gC j := by fin_cases j <;> norm_num [gC]
  exact inputD_profit_gt_inputC probC probD rfl hM hZ hfC hfD hkktC hkktD hzdD j
    hcostConv hcostDiff (by rw [hAlphaD j]; norm_num)
    (by norm_num [probC, probD, multC, multD]) hgPos.le (by fin_cases j <;> simp [rC])
    (Or.inl ⟨by norm_num [probC, probD, multC, multD], hgPos⟩)

/-! ### 4. Sharpness Counterexample When Reserve Price Is Negative (`α < 0`) -/

private noncomputable def negAlphaCls : SectionVClassifier 2 1 1 where
  w1 := !![0, -1]; b1 := ![10]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

/-- **Sharpness counterexample showing that nonnegativity of reserve prices (`0 ≤ α_j`) is
essential for Proposition 1**:
on a concrete 1-bus Polar AC network (`PolarAcGrid 1`) with a 2-hidden-layer `SectionVClassifier`
whose total-reserve derivative is negative (`∂_h f = -1/8`), there exists a KKT point
`(g, r, h, p, q, mult)` satisfying every hypothesis of `prop1_incentiveAlignment` (including convex
quadratic cost and differentiability) except `0 ≤ α_0` (`α_0 = -30 < 0`), for which the KKT dispatch
`(40, 0, 10)` fails global profit optimality because jumping across the non-convex reserve kink
`h = min(20, 50 - g)` to `(10, 0, 20)` yields strictly higher profit (`-550 > -700`). -/
theorem exists_prop1_counterexample_of_neg_reservePrice :
    ∃ (prob : TscOpfProblem 1 1 1 1) (g r h : Fin 1 → ℝ) (p q : Fin 1 → ℝ)
      (mult : TscOpfKktMultipliers 1 1 1),
      IsGeneratorBusMatrix prob.genBusMat prob.busOf ∧
      IsZoneMatrix prob.zoneMat prob.zoneOfGen ∧
      IsTscOpfKktPoint prob g r h p q mult ∧
      (∀ rIdx : Fin 1,
        DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
          (prob.zoneMat *ᵥ h)) ∧
      (∀ j : Fin 1, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2)) ∧
      (∀ j : Fin 1,
        DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) ∧
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice < 0 ∧
      ¬ IsProfitMaxOptimal (prob.units 0)
          (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0)
          (g 0, r 0, h 0) := by
  let prob : TscOpfProblem 1 1 1 1 :=
    { units := fun _ ↦
        { gMin := 0, gMax := 50, rMin := 0, rMax := 0, hMax := 20, cost := quadCost 0 }
      busOf := fun _ ↦ 0, zoneOfBus := fun _ ↦ 0,
      genBusMat := busIncidenceMatrix (fun _ : Fin 1 ↦ (0 : Fin 1)),
      zoneMat := systemZoneMatrix 1, pLoad := ![40], qLoad := ![0],
      transmissionSet := polarAcTransmissionSet oneBusUnitGrid,
      stabilityMap := fun _ _ _ _ zh p' _ ↦ negAlphaCls.eval ![p' 0, zh 0],
      threshold := ![1 / 2] }
  let g : Fin 1 → ℝ := ![40]; let r : Fin 1 → ℝ := ![0]; let h : Fin 1 → ℝ := ![10]
  let p : Fin 1 → ℝ := ![0]; let q : Fin 1 → ℝ := ![0]
  let mult : TscOpfKktMultipliers 1 1 1 :=
    { lambda := ![10], mu := ![0], gamma := ![240], gLower := ![0], gUpper := ![0],
      rLower := ![0], rUpper := ![0], hLower := ![0], hEq := ![30], clarkeWeight := ![1] }
  have hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf :=
    isGeneratorBusMatrix_busIncidenceMatrix _
  have hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen := by
    rw [isZoneMatrix_iff]
    intro k j
    rw [Fin.eq_zero k]
    simp [prob, TscOpfProblem.zoneOfGen_apply, systemZoneMatrix_apply]
  have hz : (negAlphaCls.w1 *ᵥ ![p 0, (prob.zoneMat *ᵥ h) 0] + negAlphaCls.b1) 0 = 0 := by
    simp [negAlphaCls, prob, p, h]
  have hcls := sectionVClassifier11_eval_and_deriv negAlphaCls
    ![p 0, (prob.zoneMat *ᵥ h) 0] hz rfl rfl rfl
  have hpZH :
      partialZH prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 0 =
        -1 / 8 := by
    rw [partialZH_def, show (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
          (Function.update (prob.zoneMat *ᵥ h) 0 t) p 0) =
        fun t ↦ negAlphaCls.eval (Function.update ![p 0, (prob.zoneMat *ᵥ h) 0] 1 t) from
        funext fun t ↦ by simp [prob, update_vec1_eq]]
    have hd1 := hcls.2 1; simp [negAlphaCls] at hd1 ⊢; linarith
  have hzd : ∀ rIdx : Fin 1, DifferentiableAt ℝ
      (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
      (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    rw [Fin.eq_zero rIdx]; exact sectionVClassifier2_diffAt_zh negAlphaCls (p 0) prob.zoneMat h
  have hkkt : IsTscOpfKktPoint prob g r h p q mult := by
    refine oneBus_isTscOpfKktPoint prob g r h mult rfl rfl rfl
      (by simp [g, prob]) (by simp [r, prob])
      (fun j ↦ by rw [Fin.eq_zero j, GeneratorUnit.mem_genFeasibleSet_iff]
                  simp [prob, g, r, h]; norm_num)
      hcls.1 (by norm_num [mult]) (fun j ↦ by rw [Fin.eq_zero j]; simp [mult])
      (fun j ↦ Or.inl ⟨by rw [Fin.eq_zero j]; simp [prob, g]; norm_num,
        by rw [Fin.eq_zero j]; rfl⟩)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
      (fun j ↦ quadCost_differentiableAt 0 (g j) (r j))
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _) (fun rIdx j ↦ ?_)
    · rw [Fin.eq_zero j, partialG_eq_zero_of_indep (fun _ _ ↦ rfl) 0]
      dsimp [prob]; rw [partialCostG_quadCost]; simp [g, mult]; norm_num
    · rw [Fin.eq_zero j, partialR_eq_zero_of_indep (fun _ _ ↦ rfl) 0]
      dsimp [prob]; rw [partialCostR_quadCost]; simp [r, mult]
    · rw [Fin.eq_zero j, deriv_zoneMat_mulVec_update hZ prob.stabilityMap g prob.pLoad r
        prob.qLoad h p 0 (hzd 0) 0, Fin.eq_zero (prob.zoneOfGen 0), hpZH]
      norm_num [mult]
    · have hmv : DifferentiableAt ℝ (fun t : ℝ ↦ prob.zoneMat *ᵥ Function.update h j t) (h j) :=
        differentiableAt_pi.2 fun k ↦ by
          dsimp only [Matrix.mulVec, dotProduct]
          exact DifferentiableAt.fun_sum fun j' _ ↦
            ((differentiableAt_pi.1 (diffAt_update h j (h j))) j').const_mul _
      have hc := diffAt_comp_of_eq (hzd rIdx) hmv (by simp [Function.update_eq_self])
      exact hc
  have hAlphaNeg :
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice < 0 := by
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
      Fin.eq_zero (prob.zoneOfGen 0), hpZH]; norm_num [mult]
  have hNotOpt :
      ¬ IsProfitMaxOptimal (prob.units 0)
          (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0)
          (g 0, r 0, h 0) := by
    intro hopt
    rw [isProfitMaxOptimal_iff] at hopt
    have haltMem : (10, 0, 20) ∈ (prob.units 0).genFeasibleSet := by
      rw [GeneratorUnit.mem_genFeasibleSet_iff]; simp [prob]; norm_num
    have hle := hopt.2 haltMem
    have hEq : tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0 =
        ⟨10, 0, -30⟩ := GeneratorPrices.ext
      (by rw [tscOpfGeneratorPrices_realPrice, realPowerPrice_def, Fin.sum_univ_one,
        partialG_eq_zero_of_indep (fun _ _ ↦ rfl) 0, zero_mul, add_zero]; rfl)
      (by rw [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, Fin.sum_univ_one,
        partialR_eq_zero_of_indep (fun _ _ ↦ rfl) 0, zero_mul, add_zero]; rfl)
      (by rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
        Fin.eq_zero (prob.zoneOfGen 0), hpZH]; norm_num [mult])
    simp only [hEq, generatorProfit_apply] at hle
    simp [prob, quadCost, g, r, h] at hle; norm_num at hle
  exact ⟨prob, g, r, h, p, q, mult, hM, hZ, hkkt, hzd,
    fun j ↦ quadCost_convexOn 0, fun j ↦ quadCost_differentiableAt 0 (g j) (r j),
    hAlphaNeg, hNotOpt⟩

end Papers.arxiv_2502_01844
