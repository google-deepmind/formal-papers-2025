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

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2502_01844.InputFeaturesAndActiveSampling
public import Papers.arxiv_2502_01844.NeuralSurrogate
public import Papers.arxiv_2502_01844.SmoothNlpBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Intended-Domain Witnesses (`arXiv:2502.01844`)

Constructs non-degenerate witnesses on genuine polar AC transmission networks (`PolarAcGrid`),
2-hidden-layer `tanh`–`softplus`–`sigmoid` neural classifiers (`SectionVClassifier`), and
strictly convex nonlinear generator costs (`GeneratorUnit`), complementing
`Papers.arxiv_2502_01844.ComparisonWitnesses`:

1. **Proposition 1, Input D, Active Search, and Smooth NLP KKT witness
   (`exists_intendedDomain_prop1_witness`)**: a 2-bus, 2-generator lossless Polar AC grid with
   strictly convex quadratic generator costs, one generator on the headroom branch (`θ_0 = 1`) and
   one on the maximum-reserve branch (`θ_1 = 0`), active Input D `SectionVClassifier` reserve
   pricing (`α > 0`), and simultaneous `IsSmoothTscOpfKktPoint`,
   `Optimization.NonlinearProgram.IsKKTPoint`, `IsProfitMaxOptimal`, and `IsActiveSearchOptimal`.
2. **Active Sampling trace witness (`exists_intendedDomain_activeSamplingTrace_witness`)**:
   2-iteration, batch-size-2 `ActiveSamplingTrace` on `witnessTwoBusGrid` with `SectionVClassifier`
   surrogate achieving exact zero `activeSearchObj` on the active-search batch across pairwise
   distinct load draws.

## Main declarations

- `Papers.arxiv_2502_01844.witnessTwoBusGrid`,
- `Papers.arxiv_2502_01844.exists_intendedDomain_prop1_witness`,
- `Papers.arxiv_2502_01844.exists_intendedDomain_activeSamplingTrace_witness`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section II-A & III-A–B (Definition 1, Eqs. (6a)–(6c)).
  - Section IV & Section V-C–D (`Table I`, classifier architecture): Input D pricing
    structure and active sampling trace.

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

private lemma update_vec2_eq {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 2 t = ![a, b, t] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec3_eq_0 {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 0 t = ![t, b, c] := by ext idx; fin_cases idx <;> rfl

private lemma update_vec3_eq_1 {α : Type*} (a b c t : α) :
    Function.update ![a, b, c] 1 t = ![a, t, c] := by ext idx; fin_cases idx <;> rfl

private lemma diffAt_state_g {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (j : Fin m) :
    DifferentiableAt ℝ (fun y ↦ y.1 j) x := (differentiableAt_pi.1 differentiableAt_fst) j

private lemma diffAt_state_r {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (j : Fin m) :
    DifferentiableAt ℝ (fun y ↦ y.2.1 j) x := (differentiableAt_pi.1 differentiableAt_snd.fst) j

private lemma diffAt_state_h {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (j : Fin m) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.1 j) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.fst) j

private lemma diffAt_state_p {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.2.1 i) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.snd.fst) i

private lemma diffAt_state_q {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.2.2.1 i) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.snd.snd.fst) i

private lemma diffAt_state_u {n m nAux : ℕ} (x : SmoothTscOpfState n m nAux) (s : Fin nAux) :
    DifferentiableAt ℝ (fun y ↦ y.2.2.2.2.2 s) x :=
  (differentiableAt_pi.1 differentiableAt_snd.snd.snd.snd.snd) s

private abbrev mkStdMultipliers {n : ℕ} (lam mu : Fin n → ℝ) (gam : ℝ)
    (hEq cw : Fin 2 → ℝ) : TscOpfKktMultipliers n 2 1 where
  lambda := lam; mu := mu; gamma := ![gam]
  gLower := ![0, 0]; gUpper := ![0, 0]; rLower := ![0, 0]; rUpper := ![0, 0]
  hLower := ![0, 0]; hEq := hEq; clarkeWeight := cw

/-! ### 1. Intended-Domain Proposition 1, Input D, Active Search, and Smooth NLP KKT Witness -/

/-- Canonical 2-bus lossless polar AC transmission grid (`B_{01} = B_{10} = 1`, `v ∈ [0.9, 1.1]`)
for the non-degenerate Proposition 1, Input D, Active Search, and smooth NLP witness. -/
@[expose] noncomputable def witnessTwoBusGrid : PolarAcGrid 2 where
  cond := 0
  susc := !![0, 1; 1, 0]
  vMin := fun _ ↦ 9 / 10
  vMax := fun _ ↦ 11 / 10
  branches := []

private noncomputable def witnessInputDCls : SectionVClassifier 3 1 1 where
  w1 := !![1, 1, 1]; b1 := ![-3]; w2 := !![1]; b2 := ![0]; w3 := !![1]; b3 := ![-Real.log 2]

private noncomputable def witnessInputDProb : TscOpfProblem 2 2 1 1 where
  units j :=
    if j = 0 then
      { gMin := 0, gMax := 3, rMin := -2, rMax := 2, hMax := 4, cost := quadCost 0 }
    else
      { gMin := 0, gMax := 5, rMin := -2, rMax := 2, hMax := 1, cost := quadCost 0 }
  busOf j := j
  zoneOfBus _ := 0
  genBusMat := busIncidenceMatrix (fun j : Fin 2 ↦ j)
  zoneMat := systemZoneMatrix 2
  pLoad := ![1, 2]
  qLoad := ![1, 1]
  transmissionSet := polarAcTransmissionSet witnessTwoBusGrid
  stabilityMap _ _ _ _ zh p _ := witnessInputDCls.eval ![p 0, p 1, zh 0]
  threshold := ![1 / 2]

private lemma witnessInputDCls_eval_deriv (p : Fin 2 → ℝ) (zh : Fin 1 → ℝ)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (hzh : zh 0 = 3) :
    witnessInputDCls.eval ![p 0, p 1, zh 0] = 1 / 2 ∧
      ∀ col : Fin 3,
        deriv (fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, zh 0] col t))
          (![p 0, p 1, zh 0] col) = 1 / 8 := by
  have hz1 : (witnessInputDCls.w1 *ᵥ ![p 0, p 1, zh 0] + witnessInputDCls.b1) 0 = 0 := by
    simp [witnessInputDCls, hp0, hp1, hzh]
  obtain ⟨heval, hderiv⟩ := sectionVClassifier11_eval_and_deriv witnessInputDCls
    ![p 0, p 1, zh 0] hz1 rfl rfl rfl
  refine ⟨heval, fun col ↦ ?_⟩
  have hc := hderiv col
  fin_cases col <;> simp [witnessInputDCls] at hc ⊢ <;> linarith

private lemma witnessTwoBusGrid_transMem :
    ((![0, 0] : Fin 2 → ℝ), (![-1, -1] : Fin 2 → ℝ)) ∈
      polarAcTransmissionSet witnessTwoBusGrid := by
  rw [mem_polarAcTransmissionSet_iff]
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨v, θ,
    fun i ↦ ⟨by norm_num [witnessTwoBusGrid, v], by norm_num [witnessTwoBusGrid, v]⟩,
    fun b ↦ Fin.elim0 b, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [witnessTwoBusGrid, polarAcRealInjection_apply, v, θ]
  · ext i; fin_cases i <;>
      simp [witnessTwoBusGrid, polarAcReactiveInjection_apply, Fin.sum_univ_two, v, θ]

private lemma update_append_castAdd {n : ℕ} (v θ : Fin n → ℝ) (s : Fin n) (t : ℝ) :
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.castAdd n s) t (Fin.castAdd n i')) =
      Function.update v s t ∧
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.castAdd n s) t (Fin.natAdd n i')) = θ := by
  refine ⟨funext fun i' ↦ ?_, funext fun i' ↦ ?_⟩
  · by_cases hi : i' = s
    · subst hi; simp
    · have hne : Fin.castAdd n i' ≠ Fin.castAdd n s :=
        fun h ↦ hi (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega))
      rw [Function.update_of_ne hne, Fin.append_left, Function.update_of_ne hi]
  · rw [Function.update_of_ne ?_, Fin.append_right]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega

private lemma update_append_natAdd {n : ℕ} (v θ : Fin n → ℝ) (s : Fin n) (t : ℝ) :
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.natAdd n s) t (Fin.castAdd n i')) = v ∧
    (fun i' ↦ Function.update (Fin.append v θ) (Fin.natAdd n s) t (Fin.natAdd n i')) =
      Function.update θ s t := by
  refine ⟨funext fun i' ↦ ?_, funext fun i' ↦ ?_⟩
  · rw [Function.update_of_ne ?_, Fin.append_left]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · by_cases hi : i' = s
    · subst hi; simp
    · have hne : Fin.natAdd n i' ≠ Fin.natAdd n s :=
        fun h ↦ hi (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega))
      rw [Function.update_of_ne hne, Fin.append_right, Function.update_of_ne hi]

private lemma polarAc_twoBus_eqCon_deriv_u (s : Fin 2) (k : Fin (2 + 2))
    (p q : Fin 2 → ℝ) :
    (deriv (fun t : ℝ ↦
      (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
        (Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
          (Fin.castAdd 2 s) t)) 1 =
      Fin.addCases (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) k) ∧
    (deriv (fun t : ℝ ↦
      (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
        (Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
          (Fin.natAdd 2 s) t)) 0 =
      Fin.addCases (fun i : Fin 2 ↦ if i = s then (-1 : ℝ) else 1)
        (fun _ : Fin 2 ↦ (0 : ℝ)) k) := by
  refine ⟨?_, ?_⟩
  · induction k using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]; simp_rw [polarAcTransmissionSpec_eqCon_left]
      have hre : (fun t : ℝ ↦ p i - polarAcRealInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.natAdd 2 i')) i) = fun _ ↦ p i := by
        ext t
        rw [(update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases i <;> simp [witnessTwoBusGrid, polarAcRealInjection_apply]
      rw [hre, deriv_const]
    | right i =>
      rw [Fin.addCases_right]; simp_rw [polarAcTransmissionSpec_eqCon_right]
      have him : (fun t : ℝ ↦ q i - polarAcReactiveInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.castAdd 2 s) t (Fin.natAdd 2 i')) i) = fun t ↦ q i + t := by
        ext t
        rw [(update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_castAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases s <;> fin_cases i <;>
          simp [witnessTwoBusGrid, polarAcReactiveInjection_apply, Fin.sum_univ_two]
      rw [him]; exact ((hasDerivAt_id (1 : ℝ)).const_add (q i)).deriv
  · induction k using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]; simp_rw [polarAcTransmissionSpec_eqCon_left]
      have hre : (fun t : ℝ ↦ p i - polarAcRealInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.natAdd 2 i')) i) =
          fun t ↦ p i - (if i = s then Real.sin t else -Real.sin t) := by
        ext t
        rw [(update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases s <;> fin_cases i <;>
          simp [witnessTwoBusGrid, polarAcRealInjection_apply, Fin.sum_univ_two]
      rw [hre]
      by_cases his : i = s
      · subst his; simp [((Real.hasDerivAt_sin 0).const_sub (p i)).deriv]
      · simp only [his, ↓reduceIte]
        rw [show (fun t : ℝ ↦ p i - -Real.sin t) = fun t ↦ p i + Real.sin t from by ext t; ring]
        simp [((Real.hasDerivAt_sin 0).const_add (p i)).deriv]
    | right i =>
      rw [Fin.addCases_right]; simp_rw [polarAcTransmissionSpec_eqCon_right]
      have him : (fun t : ℝ ↦ q i - polarAcReactiveInjection witnessTwoBusGrid
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.castAdd 2 i'))
          (fun i' ↦ Function.update (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0))
            (Fin.natAdd 2 s) t (Fin.natAdd 2 i')) i) =
          fun t ↦ q i + Real.cos t := by
        ext t
        rw [(update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).1,
          (update_append_natAdd (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) s t).2]
        fin_cases s <;> fin_cases i <;>
          simp [witnessTwoBusGrid, polarAcReactiveInjection_apply, Fin.sum_univ_two]
      rw [him]; simp [((Real.hasDerivAt_cos 0).const_add (q i)).deriv]

/-- **Non-degenerate intended-domain witness for Proposition 1, Input D, Active Search OPF,
and the smooth NLP KKT bridge (`arXiv:2502.01844`)**:
there exists a 2-bus, 2-generator lossless Polar AC grid (`PolarAcGrid 2`), a 2-hidden-layer
`tanh`–`softplus`–`sigmoid` classifier (`SectionVClassifier 3 1 1`) with Input D features
`(p, 1ᵀ h)`, strictly convex quadratic generator costs, one generator strictly on the headroom
branch (`θ_0 = 1`) and one strictly on the maximum-reserve branch (`θ_1 = 0`), a strictly positive
system-wide reserve price `α_0 = α_1 = 1 > 0`, and a feasible dispatch `(g, r, h, p, q, u)` that is:
1. A full smooth-transmission KKT point (`IsSmoothTscOpfKktPoint`),
2. An equivalent KKT point of the lifted NLP (`Optimization.NonlinearProgram.IsKKTPoint`),
3. Globally profit-maximizing for every generator (`IsProfitMaxOptimal`), and
4. Globally optimal for Active Search OPF (`IsActiveSearchOptimal`) with zero uncertainty
   objective. -/
theorem exists_intendedDomain_prop1_witness :
    ∃ (prob : TscOpfProblem 2 2 1 1)
      (g r h : Fin 2 → ℝ) (p q : Fin 2 → ℝ) (u : Fin (2 + 2) → ℝ)
      (mult : TscOpfKktMultipliers 2 2 1)
      (tauEq : Fin (2 + 2) → ℝ) (tauIneq : Fin (2 + 2) → ℝ)
      (nlpMu : Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin (2 + 2) → ℝ)
      (nlpLam : Fin 1 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin (2 + 2) → ℝ),
      IsInputDFeatureMap prob.stabilityMap ∧
      (prob.units 0).gMax - g 0 < (prob.units 0).hMax ∧
      mult.clarkeWeight 0 = 1 ∧
      (prob.units 1).hMax < (prob.units 1).gMax - g 1 ∧
      mult.clarkeWeight 1 = 0 ∧
      0 < (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice ∧
      IsSmoothTscOpfKktPoint prob (polarAcTransmissionSpec witnessTwoBusGrid)
        g r h p q u mult tauEq tauIneq ∧
      (toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).IsKKTPoint
        (g, r, h, p, q, u) nlpMu nlpLam ∧
      (∀ j : Fin 2, IsProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j)) ∧
      IsActiveSearchOptimal prob g r h p q := by
  let prob := witnessInputDProb
  let g : Fin 2 → ℝ := ![1, 2]
  let r : Fin 2 → ℝ := ![0, 0]
  let h : Fin 2 → ℝ := ![2, 1]
  let p : Fin 2 → ℝ := ![0, 0]
  let q : Fin 2 → ℝ := ![-1, -1]
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  let u : Fin (2 + 2) → ℝ := Fin.append v θ
  let mult : TscOpfKktMultipliers 2 2 1 :=
    mkStdMultipliers ![2, 2] ![0, 0] 8 ![-1, -1] ![1, 0]
  let tauEq : Fin (2 + 2) → ℝ :=
    Fin.addCases (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))
  let tauIneq : Fin (2 + 2) → ℝ := fun _ ↦ 0
  have hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf :=
    isGeneratorBusMatrix_busIncidenceMatrix _
  have hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen := by
    rw [isZoneMatrix_iff]
    intro k j
    rw [Fin.eq_zero k]
    simp [prob, witnessInputDProb, TscOpfProblem.zoneOfGen_apply, systemZoneMatrix_apply]
  have hfD : IsInputDFeatureMap prob.stabilityMap := by
    rw [isInputDFeatureMap_def]
    exact ⟨fun p' zh0 _ ↦ witnessInputDCls.eval ![p' 0, p' 1, zh0], fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hk0 : (prob.units 0).gMax - g 0 < (prob.units 0).hMax := by
    simp [prob, witnessInputDProb, g]; norm_num
  have hcw0 : mult.clarkeWeight 0 = 1 := rfl
  have hk1 : (prob.units 1).hMax < (prob.units 1).gMax - g 1 := by
    simp [prob, witnessInputDProb, g]; norm_num
  have hcw1 : mult.clarkeWeight 1 = 0 := rfl
  have hzm : prob.zoneMat *ᵥ h = ![3] := by
    ext k; rw [Fin.eq_zero k]
    simp [prob, witnessInputDProb, systemZoneMatrix_mulVec, Fin.sum_univ_two, h]; norm_num
  have hcls0 := witnessInputDCls_eval_deriv p ![3] rfl rfl rfl
  have hpartZH :
      partialZH prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 0 =
        1 / 8 := by
    rw [partialZH_def, hzm]
    have hfn : (fun t : ℝ ↦
        prob.stabilityMap g prob.pLoad r prob.qLoad
          (Function.update (![3] : Fin 1 → ℝ) 0 t) p 0) =
        fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, 3] 2 t) := by
      ext t; simp [prob, witnessInputDProb, update_vec2_eq]
    rw [hfn]
    simpa using hcls0.2 2
  have hAlpha :
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice = 1 := by
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.sum_univ_one,
      TscOpfProblem.zoneOfGen_apply]
    have hz0 : prob.zoneOfBus (prob.busOf 0) = 0 := rfl
    rw [hz0, hpartZH]; norm_num [mult]
  have hAlphaPos :
      0 < (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma 0).reservePrice := by
    rw [hAlpha]; norm_num
  have htransMem : (p, q) ∈ prob.transmissionSet := witnessTwoBusGrid_transMem
  have hacFeas : prob.IsAcOpfFeasible g r h p q := by
    rw [TscOpfProblem.isAcOpfFeasible_iff]
    refine ⟨?_, ?_, fun j ↦ ?_, htransMem⟩
    · ext i; fin_cases i <;> dsimp <;>
        simp [prob, witnessInputDProb, g, p, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> dsimp <;>
        simp [prob, witnessInputDProb, r, q, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct]
    · fin_cases j <;>
        · rw [GeneratorUnit.mem_genFeasibleSet_iff]
          simp [prob, witnessInputDProb, g, r, h]; norm_num
  have htscFeas : prob.IsTscOpfFeasible g r h p q := by
    rw [TscOpfProblem.isTscOpfFeasible_iff]
    refine ⟨hacFeas, fun rIdx ↦ ?_⟩
    rw [Fin.eq_zero rIdx, hzm]
    change (1 / 2 : ℝ) ≤ witnessInputDCls.eval ![p 0, p 1, 3]
    rw [show witnessInputDCls.eval ![p 0, p 1, 3] = 1 / 2 from by simpa using hcls0.1]
  have hpartP : ∀ i : Fin 2,
      partialP prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 i =
        1 / 8 := by
    intro i
    rw [partialP_def, hzm]
    fin_cases i <;> dsimp
    · have hfn : (fun t : ℝ ↦
          prob.stabilityMap g prob.pLoad r prob.qLoad ![3] (Function.update p 0 t) 0) =
          fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, 3] 0 t) := by
        ext t; simp [prob, witnessInputDProb, update_vec3_eq_0]
      rw [hfn]; simpa [p] using hcls0.2 0
    · have hfn : (fun t : ℝ ↦
          prob.stabilityMap g prob.pLoad r prob.qLoad ![3] (Function.update p 1 t) 0) =
          fun t : ℝ ↦ witnessInputDCls.eval (Function.update ![p 0, p 1, 3] 1 t) := by
        ext t; simp [prob, witnessInputDProb, update_vec3_eq_1]
      rw [hfn]; simpa [p] using hcls0.2 1
  have hzd : ∀ rIdx : Fin 1,
      DifferentiableAt ℝ
        (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    rw [Fin.eq_zero rIdx]
    have hpi : DifferentiableAt ℝ
        (fun zh' : Fin 1 → ℝ ↦ ![p 0, p 1, zh' 0]) (prob.zoneMat *ᵥ h) := by
      rw [differentiableAt_pi]
      intro idx
      fin_cases idx
      · exact differentiableAt_const (p 0)
      · exact differentiableAt_const (p 1)
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
    rw [show (fun zh' : Fin 1 → ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p 0) =
        witnessInputDCls.eval ∘ (fun zh' : Fin 1 → ℝ ↦ ![p 0, p 1, zh' 0]) from rfl]
    exact (witnessInputDCls.differentiable _).comp (prob.zoneMat *ᵥ h) hpi
  have hkkt : IsTscOpfKktPoint prob g r h p q mult := by
    rw [isTscOpfKktPoint_def]
    refine ⟨htscFeas, fun rIdx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun rIdx ↦ ?_, fun j ↦ ?_,
      fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
      fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ differentiableAt_const _, fun rIdx j ↦ ?_⟩
    · rw [Fin.eq_zero rIdx]; norm_num [mult]
    · fin_cases j <;> simp [mult]
    · fin_cases j
      · refine ⟨by simp [mult], by simp [mult], fun hlt ↦ ?_, fun _ ↦ rfl⟩
        exfalso; simp [prob, witnessInputDProb, g] at hlt; linarith
      · refine ⟨by simp [mult], by simp [mult], fun _ ↦ rfl, fun hlt ↦ ?_⟩
        exfalso; simp [prob, witnessInputDProb, g] at hlt; linarith
    · rw [Fin.eq_zero rIdx, hzm]
      change mult.gamma 0 * (witnessInputDCls.eval ![p 0, p 1, 3] - 1 / 2) = 0
      rw [show witnessInputDCls.eval ![p 0, p 1, 3] = 1 / 2 from by simpa using hcls0.1,
        sub_self, mul_zero]
    · fin_cases j <;> simp [mult]
    · rw [hM.transpose_mulVec_apply]
      have hG0 :
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j = 0 :=
        hfD.isBusZonalFeatureMap.partialG_eq_zero
          g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j
      simp only [Fin.sum_univ_one, hG0, mul_zero, sub_zero]
      dsimp [prob, witnessInputDProb]
      rw [partialCostG_cond_unit, partialCostG_quadCost]
      fin_cases j <;> simp [g, mult]; norm_num
    · rw [hM.transpose_mulVec_apply]
      have hR0 :
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j = 0 :=
        hfD.isBusZonalFeatureMap.partialR_eq_zero
          g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 j
      simp only [Fin.sum_univ_one, hR0, mul_zero, sub_zero]
      dsimp [prob, witnessInputDProb]
      rw [partialCostR_cond_unit, partialCostR_quadCost]
      fin_cases j <;> simp [r, mult]
    · simp only [Fin.sum_univ_one]
      rw [deriv_zoneMat_mulVec_update hZ prob.stabilityMap g prob.pLoad r prob.qLoad h p 0
        (hzd 0) j, Fin.eq_zero (prob.zoneOfGen j), hpartZH]
      fin_cases j <;> norm_num [mult]
    · fin_cases j <;> exact quadCost_differentiableAt 0 (g _) (r _)
    · have hmv : DifferentiableAt ℝ (fun t : ℝ ↦ prob.zoneMat *ᵥ Function.update h j t) (h j) :=
        differentiableAt_pi.2 fun k ↦ by
          dsimp only [Matrix.mulVec, dotProduct]
          exact DifferentiableAt.fun_sum fun j' _ ↦
            ((differentiableAt_pi.1 (diffAt_update h j (h j))) j').const_mul _
      have hc := diffAt_comp_of_eq (hzd rIdx) hmv (by simp [Function.update_eq_self])
      exact hc
  have hsmooth : IsSmoothTscOpfKktPoint prob (polarAcTransmissionSpec witnessTwoBusGrid)
      g r h p q u mult tauEq tauIneq := by
    refine Eq.mpr (isSmoothTscOpfKktPoint_def _ _ _ _ _ _ _ _ _ _ _)
      ⟨hkkt, fun k ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun s ↦ ?_,
       fun rIdx i ↦ ?_, fun k i ↦ ?_, fun l i ↦ ?_, fun k i ↦ ?_, fun l i ↦ ?_,
       fun k s ↦ ?_, fun l s ↦ ?_⟩
    · induction k using Fin.addCases with
      | left i =>
        rw [polarAcTransmissionSpec_eqCon_left,
          show (fun j : Fin 2 ↦ u (Fin.castAdd 2 j)) = v from funext (Fin.append_left v θ),
          show (fun j : Fin 2 ↦ u (Fin.natAdd 2 j)) = θ from funext (Fin.append_right v θ)]
        fin_cases i <;> simp [p, witnessTwoBusGrid, polarAcRealInjection_apply, v, θ]
      | right i =>
        rw [polarAcTransmissionSpec_eqCon_right,
          show (fun j : Fin 2 ↦ u (Fin.castAdd 2 j)) = v from funext (Fin.append_left v θ),
          show (fun j : Fin 2 ↦ u (Fin.natAdd 2 j)) = θ from funext (Fin.append_right v θ)]
        fin_cases i <;> simp [q, witnessTwoBusGrid, polarAcReactiveInjection_apply, v, θ]
    · induction l using Fin.addCases with
      | left lv =>
        induction lv using Fin.addCases with
        | left i =>
          rw [polarAcTransmissionSpec_ineqCon_vMin]; dsimp [u]; simp only [Fin.append_left]
          exact ⟨by norm_num [v, witnessTwoBusGrid], le_rfl, zero_mul _⟩
        | right i =>
          rw [polarAcTransmissionSpec_ineqCon_vMax]; dsimp [u]; simp only [Fin.append_left]
          exact ⟨by norm_num [v, witnessTwoBusGrid], le_rfl, zero_mul _⟩
      | right lbr =>
        exfalso; have hl := lbr.isLt; simp [witnessTwoBusGrid] at hl
    · simp only [Fin.sum_univ_one, hpartP i, tauIneq, zero_mul, Finset.sum_const_zero, sub_zero]
      have heqSum : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
          (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k (Function.update p i t) q u)
          (p i)) = 1 := by
        rw [Fin.sum_univ_add]
        have hright : (∑ k' : Fin 2, tauEq (Fin.natAdd 2 k') * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.natAdd 2 k')
              (Function.update p i t) q u) (p i)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by dsimp [tauEq]; rw [Fin.addCases_right, zero_mul]
        rw [hright, add_zero]
        simp_rw [show ∀ k' : Fin 2, tauEq (Fin.castAdd 2 k') = 1 from
            fun _ ↦ by dsimp [tauEq]; rw [Fin.addCases_left],
          one_mul, polarAcTransmissionSpec_eqCon_left]
        have hleft : ∀ k' : Fin 2, deriv (fun t : ℝ ↦ Function.update p i t k' -
            polarAcRealInjection witnessTwoBusGrid
              (fun j' ↦ u (Fin.castAdd 2 j')) (fun j' ↦ u (Fin.natAdd 2 j')) k') (p i) =
            if k' = i then 1 else 0 := fun k' ↦ by
          by_cases hki : k' = i
          · subst hki; simp only [↓reduceIte, Function.update_self]
            exact ((hasDerivAt_id (p k')).sub_const
              (polarAcRealInjection witnessTwoBusGrid
                (fun j' ↦ u (Fin.castAdd 2 j')) (fun j' ↦ u (Fin.natAdd 2 j')) k')).deriv
          · simp only [hki, ↓reduceIte, Function.update_of_ne hki]; rw [deriv_const]
        simp_rw [hleft]; simp
      rw [heqSum]; fin_cases i <;> norm_num [mult]
    · have heq0 : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
          (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p (Function.update q i t) u)
          (q i)) = 0 := by
        rw [Fin.sum_univ_add]
        have hright : (∑ k' : Fin 2, tauEq (Fin.natAdd 2 k') * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.natAdd 2 k') p
              (Function.update q i t) u) (q i)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by dsimp [tauEq]; rw [Fin.addCases_right, zero_mul]
        have hleft : (∑ k' : Fin 2, tauEq (Fin.castAdd 2 k') * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.castAdd 2 k') p
              (Function.update q i t) u) (q i)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by
            simp_rw [polarAcTransmissionSpec_eqCon_left]; rw [deriv_const, mul_zero]
        rw [hleft, hright, add_zero]
      rw [heq0]
      simp only [tauIneq, zero_mul, Finset.sum_const_zero, sub_zero]
      fin_cases i <;> simp [mult]
    · simp only [tauIneq, zero_mul, Finset.sum_const_zero, sub_zero]
      induction s using Fin.addCases with
      | left j =>
        rw [show u (Fin.castAdd 2 j) = 1 from Fin.append_left v θ j]
        have heq0 : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
              (Function.update u (Fin.castAdd 2 j) t)) 1) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          dsimp [u]; rw [(polarAc_twoBus_eqCon_deriv_u j k p q).1]
          induction k using Fin.addCases with
          | left i => rw [Fin.addCases_left]; simp
          | right i => dsimp [tauEq]; rw [Fin.addCases_right, Fin.addCases_right]; simp
        rw [heq0, neg_zero]
      | right j =>
        rw [show u (Fin.natAdd 2 j) = 0 from Fin.append_right v θ j]
        have heq0 : (∑ k : Fin (2 + 2), tauEq k * deriv (fun t : ℝ ↦
            (polarAcTransmissionSpec witnessTwoBusGrid).eqCon k p q
              (Function.update u (Fin.natAdd 2 j) t)) 0) = 0 := by
          rw [Fin.sum_univ_add]
          have hright : (∑ k' : Fin 2, tauEq (Fin.natAdd 2 k') * deriv (fun t : ℝ ↦
              (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.natAdd 2 k') p q
                (Function.update u (Fin.natAdd 2 j) t)) 0) = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ by dsimp [tauEq]; rw [Fin.addCases_right, zero_mul]
          have hleft : (∑ k' : Fin 2, tauEq (Fin.castAdd 2 k') * deriv (fun t : ℝ ↦
              (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.castAdd 2 k') p q
                (Function.update u (Fin.natAdd 2 j) t)) 0) = 0 := by
            have hterm : ∀ k' : Fin 2, tauEq (Fin.castAdd 2 k') * deriv (fun t : ℝ ↦
                (polarAcTransmissionSpec witnessTwoBusGrid).eqCon (Fin.castAdd 2 k') p q
                  (Function.update u (Fin.natAdd 2 j) t)) 0 =
                if k' = j then (-1 : ℝ) else 1 := fun k' ↦ by
              dsimp [u]; rw [(polarAc_twoBus_eqCon_deriv_u j (Fin.castAdd 2 k') p q).2]
              dsimp [tauEq]; rw [Fin.addCases_left, one_mul, Fin.addCases_left]
            simp_rw [hterm]; fin_cases j <;> simp [Fin.sum_univ_two]
          rw [hleft, hright, add_zero]
        rw [heq0, neg_zero]
    · rw [Fin.eq_zero rIdx]
      have hinp : DifferentiableAt ℝ (fun t : ℝ ↦
          ![Function.update p i t 0, Function.update p i t 1, (prob.zoneMat *ᵥ h) 0]) (p i) := by
        rw [differentiableAt_pi]
        intro idx
        fin_cases idx
        · exact (differentiableAt_pi.1 (diffAt_update p i (p i))) 0
        · exact (differentiableAt_pi.1 (diffAt_update p i (p i))) 1
        · exact differentiableAt_const _
      exact (witnessInputDCls.differentiable _).comp (p i) hinp
    · induction k using Fin.addCases with
      | left k' =>
        simp_rw [polarAcTransmissionSpec_eqCon_left]
        exact ((differentiableAt_pi.1 (diffAt_update p i (p i))) k').sub (differentiableAt_const _)
      | right k' =>
        simp_rw [polarAcTransmissionSpec_eqCon_right]
        exact differentiableAt_const _
    · induction l using Fin.addCases with
      | left lv =>
        induction lv using Fin.addCases with
        | left k' =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMin]; exact differentiableAt_const _
        | right k' =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMax]; exact differentiableAt_const _
      | right lbr =>
        exfalso; have hl := lbr.isLt; simp [witnessTwoBusGrid] at hl
    · induction k using Fin.addCases with
      | left k' =>
        simp_rw [polarAcTransmissionSpec_eqCon_left]
        exact differentiableAt_const _
      | right k' =>
        simp_rw [polarAcTransmissionSpec_eqCon_right]
        exact ((differentiableAt_pi.1 (diffAt_update q i (q i))) k').sub (differentiableAt_const _)
    · induction l using Fin.addCases with
      | left lv =>
        induction lv using Fin.addCases with
        | left k' =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMin]; exact differentiableAt_const _
        | right k' =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMax]; exact differentiableAt_const _
      | right lbr =>
        exfalso; have hl := lbr.isLt; simp [witnessTwoBusGrid] at hl
    · have huv : DifferentiableAt ℝ (fun t : ℝ ↦
          (fun j' : Fin 2 ↦ Function.update u s t (Fin.castAdd 2 j'),
           fun j' : Fin 2 ↦ Function.update u s t (Fin.natAdd 2 j'))) (u s) :=
        (differentiableAt_pi.2 fun j' ↦
          (differentiableAt_pi.1 (diffAt_update u s (u s))) (Fin.castAdd 2 j')).prodMk
        (differentiableAt_pi.2 fun j' ↦
          (differentiableAt_pi.1 (diffAt_update u s (u s))) (Fin.natAdd 2 j'))
      induction k using Fin.addCases with
      | left k' =>
        simp_rw [polarAcTransmissionSpec_eqCon_left]
        exact (differentiableAt_const _).sub
          (((contDiff_polarAcRealInjection witnessTwoBusGrid k').differentiable
            (by decide) _).comp (u s) huv)
      | right k' =>
        simp_rw [polarAcTransmissionSpec_eqCon_right]
        exact (differentiableAt_const _).sub
          (((contDiff_polarAcReactiveInjection witnessTwoBusGrid k').differentiable
            (by decide) _).comp (u s) huv)
    · induction l using Fin.addCases with
      | left lv =>
        induction lv using Fin.addCases with
        | left k' =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMin]
          exact ((differentiableAt_pi.1 (diffAt_update u s (u s))) (Fin.castAdd 2 k')).sub
            (differentiableAt_const _)
        | right k' =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMax]
          exact (differentiableAt_const _).sub
            ((differentiableAt_pi.1 (diffAt_update u s (u s))) (Fin.castAdd 2 k'))
      | right lbr =>
        exfalso; have hl := lbr.isLt; simp [witnessTwoBusGrid] at hl
  let x0 : SmoothTscOpfState 2 2 (2 + 2) := (g, r, h, p, q, u)
  have hkink : ∀ j : Fin 2, (prob.units j).hMax ≠ (prob.units j).gMax - g j := fun j ↦ by
    fin_cases j <;> [exact hk0.ne'; exact hk1.ne]
  have hobjDiff : DifferentiableAt ℝ
      (toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).obj x0 := by
    rw [toNonlinearProgram_obj]
    simp only [TscOpfProblem.totalCost_apply]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hcost : (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦ (prob.units j).cost (y.1 j) (y.2.1 j)) =
        fun y ↦ quadCost 0 (y.1 j) (y.2.1 j) := by fin_cases j <;> rfl
    rw [hcost]
    exact (quadCost_differentiableAt 0 (g j) (r j)).comp x0
      ((diffAt_state_g x0 j).prodMk (diffAt_state_r x0 j))
  have hstabDiff : DifferentiableAt ℝ
      (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
        prob.stabilityMap y.1 prob.pLoad y.2.1 prob.qLoad (prob.zoneMat *ᵥ y.2.2.1)
          y.2.2.2.1 0) x0 := by
    have hinp : DifferentiableAt ℝ (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
        ![y.2.2.2.1 0, y.2.2.2.1 1, (prob.zoneMat *ᵥ y.2.2.1) 0]) x0 := by
      rw [differentiableAt_pi]; intro idx; fin_cases idx
      · exact diffAt_state_p x0 0
      · exact diffAt_state_p x0 1
      · simp only [prob, witnessInputDProb, systemZoneMatrix_mulVec, Fin.sum_univ_two]
        exact (diffAt_state_h x0 0).add (diffAt_state_h x0 1)
    rw [show (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
          prob.stabilityMap y.1 prob.pLoad y.2.1 prob.qLoad (prob.zoneMat *ᵥ y.2.2.1)
            y.2.2.2.1 0) =
        witnessInputDCls.eval ∘ (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
          ![y.2.2.2.1 0, y.2.2.2.1 1, (prob.zoneMat *ᵥ y.2.2.1) 0]) from rfl]
    exact (witnessInputDCls.differentiable _).comp x0 hinp
  have hvMap : DifferentiableAt ℝ (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
      (fun i : Fin 2 ↦ y.2.2.2.2.2 (Fin.castAdd 2 i),
       fun i : Fin 2 ↦ y.2.2.2.2.2 (Fin.natAdd 2 i))) x0 :=
    (differentiableAt_pi.2 fun i ↦ diffAt_state_u x0 (Fin.castAdd 2 i)).prodMk
      (differentiableAt_pi.2 fun i ↦ diffAt_state_u x0 (Fin.natAdd 2 i))
  have heqDiff : ∀ idx,
      DifferentiableAt ℝ
        ((toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).eqCon idx) x0 := by
    rintro (i | i | j | k)
    · rw [toNonlinearProgram_eqCon_p]
      exact ((DifferentiableAt.fun_sum fun j _ ↦
        (diffAt_state_g x0 j).const_mul _).sub (differentiableAt_const _)).sub
        (diffAt_state_p x0 i)
    · rw [toNonlinearProgram_eqCon_q]
      exact ((DifferentiableAt.fun_sum fun j _ ↦
        (diffAt_state_r x0 j).const_mul _).sub (differentiableAt_const _)).sub
        (diffAt_state_q x0 i)
    · rw [toNonlinearProgram_eqCon_h]
      have hmin : DifferentiableAt ℝ
          (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
            min (prob.units j).hMax ((prob.units j).gMax - y.1 j)) x0 := by
        have hc : Continuous (fun y : SmoothTscOpfState 2 2 (2 + 2) ↦
            (prob.units j).gMax - y.1 j) := by fun_prop
        rcases lt_or_gt_of_ne (hkink j) with hlt | hgt
        · exact ((Filter.EventuallyEq.differentiableAt_iff
            (by filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds (by simpa using hlt)]
                with y hy; exact min_eq_left hy.le)).mpr (differentiableAt_const _))
        · exact ((Filter.EventuallyEq.differentiableAt_iff
            (by filter_upwards [(isOpen_Iio.preimage hc).mem_nhds (by simpa using hgt)]
                with y hy; exact min_eq_right hy.le)).mpr
            ((differentiableAt_const _).sub (diffAt_state_g x0 j)))
      exact (diffAt_state_h x0 j).sub hmin
    · rw [toNonlinearProgram_eqCon_trans]
      induction k using Fin.addCases with
      | left i =>
        simp_rw [polarAcTransmissionSpec_eqCon_left]
        exact (diffAt_state_p x0 i).sub
          ((contDiff_polarAcRealInjection witnessTwoBusGrid i).differentiable
            (by decide) _ |>.comp x0 hvMap)
      | right i =>
        simp_rw [polarAcTransmissionSpec_eqCon_right]
        exact (diffAt_state_q x0 i).sub
          ((contDiff_polarAcReactiveInjection witnessTwoBusGrid i).differentiable
            (by decide) _ |>.comp x0 hvMap)
  have hineqDiff : ∀ idx,
      DifferentiableAt ℝ
        ((toNonlinearProgram prob (polarAcTransmissionSpec witnessTwoBusGrid)).ineqCon idx)
        x0 := by
    rintro (rIdx | j | j | j | j | j | l)
    · rw [Fin.eq_zero rIdx, toNonlinearProgram_ineqCon_stab]
      exact hstabDiff.sub (differentiableAt_const _)
    · rw [toNonlinearProgram_ineqCon_gMin]
      exact (diffAt_state_g x0 j).sub (differentiableAt_const _)
    · rw [toNonlinearProgram_ineqCon_gMax]
      exact (differentiableAt_const _).sub (diffAt_state_g x0 j)
    · rw [toNonlinearProgram_ineqCon_rMin]
      exact (diffAt_state_r x0 j).sub (differentiableAt_const _)
    · rw [toNonlinearProgram_ineqCon_rMax]
      exact (differentiableAt_const _).sub (diffAt_state_r x0 j)
    · rw [toNonlinearProgram_ineqCon_hMin]
      exact diffAt_state_h x0 j
    · rw [toNonlinearProgram_ineqCon_trans]
      induction l using Fin.addCases with
      | left lv =>
        induction lv using Fin.addCases with
        | left i =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMin]
          exact (diffAt_state_u x0 (Fin.castAdd 2 i)).sub (differentiableAt_const _)
        | right i =>
          simp_rw [polarAcTransmissionSpec_ineqCon_vMax]
          exact (differentiableAt_const _).sub (diffAt_state_u x0 (Fin.castAdd 2 i))
      | right lbr =>
        exfalso; have hl := lbr.isLt; simp [witnessTwoBusGrid] at hl
  obtain ⟨nlpMu, nlpLam, hnlp⟩ :=
    (isSmoothTscOpfKktPoint_iff_nlpIsKKTPoint prob (polarAcTransmissionSpec witnessTwoBusGrid)
      (feasibleSet_polarAcTransmissionSpec witnessTwoBusGrid).symm hkink hobjDiff heqDiff
      hineqDiff).1 ⟨mult, tauEq, tauIneq, hsmooth⟩
  have hprofit := hsmooth.incentiveAlignment hM hZ hzd
    (fun j ↦ by fin_cases j <;> exact quadCost_convexOn 0)
    (fun j ↦ by fin_cases j <;> exact quadCost_differentiableAt 0 (g _) (r _))
    (fun j ↦ by
      rw [IsInputDFeatureMap.systemWideReservePrice prob g r h p mult.lambda mult.mu mult.gamma j 0]
      exact hAlphaPos.le)
  have hasOpt : IsActiveSearchOptimal prob g r h p q := by
    refine isActiveSearchOptimal_of_eq_half prob hacFeas ?_; rw [hzm]; exact hcls0.1
  exact ⟨prob, g, r, h, p, q, u, mult, tauEq, tauIneq, nlpMu, nlpLam,
    hfD, hk0, hcw0, hk1, hcw1, hAlphaPos, hsmooth, hnlp, hprofit, hasOpt⟩

/-! ### 2. Intended-Domain Active Search and Active Sampling Trace Witness -/

/-- **Intended-domain witness for Active Search OPF and Algorithm 1 (`arXiv:2502.01844`,
Section IV & V-C–D)**:
on the 2-bus lossless Polar AC network `witnessTwoBusGrid` with Input D `SectionVClassifier 3 1 1`
surrogate `witnessInputDCls`, there exists a 2-iteration, batch-size-2 `ActiveSamplingTrace`
whose iteration-1 (`k = 0`) samples solve AC-OPF globally (`IsAcOpfOptimal`) and whose
iteration-2 (`k = 1`) active-search samples achieve exact zero active-search uncertainty
(`activeSearchObj = 0`, `IsActiveSearchOptimal`) across four pairwise distinct load draws, with
every sample AC-OPF feasible (`trace.all_acOpfFeasible`), iterative surrogate retraining
`trace.retrain_eq`, and accumulated dataset cardinality `(trace.dataset (Fin.last 2)).card = 4`
(`trace.card_dataset_full`). -/
theorem exists_intendedDomain_activeSamplingTrace_witness :
    ∃ (baseProb : TscOpfProblem 2 2 1 1) (cls : SectionVClassifier 3 1 1)
      (trace : ActiveSamplingTrace baseProb 2 2),
      baseProb.transmissionSet = polarAcTransmissionSet witnessTwoBusGrid ∧
      (∀ k g d r l zh p,
        trace.surrogate k g d r l zh p = ![cls.eval ![p 0, p 1, zh 0]]) ∧
      IsInputDFeatureMap baseProb.stabilityMap ∧
      Function.Injective (fun idx : Fin 2 × Fin 2 ↦ trace.batch idx.1 idx.2) ∧
      (∀ (k : Fin 2) (sIdx : Fin 2),
        let samp := trace.batch k sIdx
        (samp.toProblem baseProb).IsAcOpfFeasible
          samp.gGen samp.rGen samp.hRes samp.pBus samp.qBus) ∧
      (∀ sIdx : Fin 2,
        let samp := trace.batch ⟨1, by decide⟩ sIdx
        let prob1 : TscOpfProblem 2 2 1 1 :=
          { (samp.toProblem baseProb) with stabilityMap := trace.surrogate 1 }
        IsActiveSearchOptimal prob1 samp.gGen samp.rGen samp.hRes samp.pBus samp.qBus ∧
        activeSearchObj prob1 samp.gGen samp.rGen samp.hRes samp.pBus = 0) ∧
      (trace.dataset (Fin.last 2)).card = 4 := by
  let mkSample : Fin 2 → Fin 2 → ActiveSamplePoint 2 2 := fun k sIdx ↦
    if k.1 = 0 then
      let d0 : ℝ := 1 + (sIdx.1 : ℝ)
      { gGen := ![d0, d0], rGen := ![0, 0], hRes := ![3 - d0, 1],
        pBus := ![0, 0], qBus := ![-1, -1],
        dLoad := ![d0, d0], lLoad := ![1, 1], stableLabel := true }
    else
      let load1 : ℝ := 3 + (sIdx.1 : ℝ)
      { gGen := ![1, load1], rGen := ![0, 0], hRes := ![2, 1],
        pBus := ![0, 0], qBus := ![-1, -1],
        dLoad := ![1, load1], lLoad := ![1, 1], stableLabel := true }
  have hac : ∀ (k sIdx : Fin 2),
      ((mkSample k sIdx).toProblem witnessInputDProb).IsAcOpfFeasible
        (mkSample k sIdx).gGen (mkSample k sIdx).rGen (mkSample k sIdx).hRes
        (mkSample k sIdx).pBus (mkSample k sIdx).qBus := fun k sIdx ↦ by
    rw [TscOpfProblem.isAcOpfFeasible_iff]
    refine ⟨?_, ?_, fun j ↦ ?_, ?_⟩
    · funext i; fin_cases i <;>
        (dsimp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply];
         fin_cases k <;> fin_cases sIdx <;>
           simp [mkSample, witnessInputDProb, busIncidenceMatrix_apply,
             Matrix.mulVec, dotProduct])
    · funext i; fin_cases i <;>
        (dsimp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply];
         fin_cases k <;> fin_cases sIdx <;>
           simp [mkSample, witnessInputDProb, busIncidenceMatrix_apply, Matrix.mulVec, dotProduct])
    · fin_cases j <;>
        (rw [ActiveSamplePoint.toProblem_units, GeneratorUnit.mem_genFeasibleSet_iff];
         fin_cases k <;> fin_cases sIdx <;> simp [mkSample, witnessInputDProb] <;> norm_num)
    · rw [ActiveSamplePoint.toProblem_transmissionSet]
      fin_cases k <;> exact witnessTwoBusGrid_transMem
  have hacOpt0 : ∀ (sIdx : Fin 2),
      ((mkSample ⟨0, by decide⟩ sIdx).toProblem witnessInputDProb).IsAcOpfOptimal
        (mkSample ⟨0, by decide⟩ sIdx).gGen (mkSample ⟨0, by decide⟩ sIdx).rGen
        (mkSample ⟨0, by decide⟩ sIdx).hRes (mkSample ⟨0, by decide⟩ sIdx).pBus
        (mkSample ⟨0, by decide⟩ sIdx).qBus := fun sIdx ↦ by
    rw [TscOpfProblem.isAcOpfOptimal_iff]
    refine ⟨hac ⟨0, by decide⟩ sIdx, fun g' r' h' p' q' hfeas' ↦ ?_⟩
    rw [TscOpfProblem.isAcOpfFeasible_iff] at hfeas'
    rcases hfeas' with ⟨hpbal', _, _, htrans'⟩
    rw [ActiveSamplePoint.toProblem_transmissionSet] at htrans'
    dsimp only [witnessInputDProb] at htrans'
    rw [mem_polarAcTransmissionSet_iff] at htrans'
    rcases htrans' with ⟨v', θ', _, _, hp', _⟩
    have hpSum : p' 0 + p' 1 = 0 := by
      have hp'' : p' = polarAcRealInjection witnessTwoBusGrid v' θ' := hp'
      rw [hp'']; simp only [polarAcRealInjection_apply, witnessTwoBusGrid, Fin.sum_univ_two]
      rw [show θ' 1 - θ' 0 = -(θ' 0 - θ' 1) by ring, Real.sin_neg]; simp; ring
    have hp0 := congrFun hpbal' 0; have hp1 := congrFun hpbal' 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, ActiveSamplePoint.toProblem_genBusMat,
      ActiveSamplePoint.toProblem_pLoad, witnessInputDProb, busIncidenceMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_mul, zero_mul,
      add_zero, zero_add, Fin.reduceEq] at hp0 hp1
    have hgSum : g' 0 + g' 1 =
        (mkSample ⟨0, by decide⟩ sIdx).dLoad 0 + (mkSample ⟨0, by decide⟩ sIdx).dLoad 1 := by
      linarith
    simp only [TscOpfProblem.totalCost_apply, Fin.sum_univ_two, ActiveSamplePoint.toProblem_units]
    change quadCost 0 _ _ + quadCost 0 _ _ ≤ quadCost 0 _ _ + quadCost 0 _ _
    simp only [quadCost, zero_mul, add_zero]
    fin_cases sIdx <;> simp [mkSample] at hgSum ⊢ <;>
      nlinarith [sq_nonneg (g' 0 - g' 1), sq_nonneg (r' 0), sq_nonneg (r' 1)]
  have hstabEq : ∀ (sIdx : Fin 2),
      witnessInputDCls.eval
        ![(mkSample ⟨1, by decide⟩ sIdx).pBus 0, (mkSample ⟨1, by decide⟩ sIdx).pBus 1,
          (witnessInputDProb.zoneMat *ᵥ (mkSample ⟨1, by decide⟩ sIdx).hRes) 0] = 1 / 2 :=
    fun sIdx ↦ by
      have hzm : witnessInputDProb.zoneMat *ᵥ (mkSample ⟨1, by decide⟩ sIdx).hRes = ![3] := by
        ext idx; rw [Fin.eq_zero idx]
        simp [witnessInputDProb, mkSample, systemZoneMatrix_mulVec, Fin.sum_univ_two]; norm_num
      rw [hzm]; exact (witnessInputDCls_eval_deriv ![0, 0] ![3] rfl rfl rfl).1
  have hasOpt1 : ∀ (sIdx : Fin 2),
      IsActiveSearchOptimal
        { ((mkSample ⟨1, by decide⟩ sIdx).toProblem witnessInputDProb) with
          stabilityMap := fun _ _ _ _ zh p ↦ ![witnessInputDCls.eval ![p 0, p 1, zh 0]] }
        (mkSample ⟨1, by decide⟩ sIdx).gGen (mkSample ⟨1, by decide⟩ sIdx).rGen
        (mkSample ⟨1, by decide⟩ sIdx).hRes (mkSample ⟨1, by decide⟩ sIdx).pBus
        (mkSample ⟨1, by decide⟩ sIdx).qBus := fun sIdx ↦ by
    refine isActiveSearchOptimal_of_eq_half _ ?_ ?_
    · have h := hac ⟨1, by decide⟩ sIdx
      rw [TscOpfProblem.isAcOpfFeasible_iff] at h ⊢
      exact h
    · simpa [ActiveSamplePoint.toProblem_zoneMat] using hstabEq sIdx
  let trace : ActiveSamplingTrace witnessInputDProb 2 2 :=
    { surrogate := fun _ _ _ _ _ zh p ↦ ![witnessInputDCls.eval ![p 0, p 1, zh 0]]
      train := fun _ _ _ _ _ zh p ↦ ![witnessInputDCls.eval ![p 0, p 1, zh 0]]
      batch := mkSample
      retrain_spec := fun _ ↦ rfl
      sample_spec := fun k sIdx ↦ by
        split_ifs with hk
        · have hk0 : k = ⟨0, by decide⟩ := Fin.ext hk; subst hk0; exact hacOpt0 sIdx
        · have hk1 : k = ⟨1, by decide⟩ := by fin_cases k <;> [contradiction; rfl]
          subst hk1
          exact hasOpt1 sIdx }
  have hinj : Function.Injective (fun idx : Fin 2 × Fin 2 ↦ trace.batch idx.1 idx.2) := by
    rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h
    have hd1 := congrArg (fun s : ActiveSamplePoint 2 2 ↦ s.dLoad 1) h
    fin_cases k₁ <;> fin_cases s₁ <;> fin_cases k₂ <;> fin_cases s₂ <;>
      simp [trace, mkSample] at hd1 ⊢ <;> norm_num at hd1
  refine ⟨witnessInputDProb, witnessInputDCls, trace, rfl, fun _ _ _ _ _ _ _ ↦ rfl,
    Eq.mpr (isInputDFeatureMap_def _)
      ⟨fun p' zh0 _ ↦ witnessInputDCls.eval ![p' 0, p' 1, zh0], fun _ _ _ _ _ _ _ ↦ rfl⟩,
    hinj, fun k sIdx ↦ trace.all_acOpfFeasible k sIdx, fun sIdx ↦ ?_,
    trace.card_dataset_full hinj⟩
  have hspec1 := trace.sample_spec ⟨1, by decide⟩ sIdx
  dsimp only at hspec1
  simp only [Nat.one_ne_zero, ↓reduceIte] at hspec1
  refine ⟨hspec1, (activeSearchObj_eq_zero_iff _ _ _ _ _).2 ?_⟩
  simpa [trace, ActiveSamplePoint.toProblem_zoneMat] using hstabEq sIdx

end Papers.arxiv_2502_01844
