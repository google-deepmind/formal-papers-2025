module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
   Henan Zhu, Yudai Honma, Ram M. Pendyala, "Flow-Through Tensors: A Unified Computational Graph
   Architecture for Multi-Layer Transportation Network Optimization", arXiv:2507.02961v2,
   https://arxiv.org/abs/2507.02961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02961.FTTNetwork
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Beckmann Transformation, Network Automatic Differentiation, and KKT Adjoints

This module formalizes Section 2.3 (`main.tex` lines 398–400, Beckmann–McGuire–Winsten
transformation), Section 2.6 (gradient-based network automatic differentiation, `main.tex`
lines 651–664, `\eqref{eq:diag-link-performance}`), and Appendix B (method of adjoints, KKT
optimality, and layered FTT backpropagation, `(B.5)`–`(B.11)`) of Zhou, Kim, Ameli, Zhu, Honma,
and Pendyala (*arXiv:2507.02961*) under standard Lean axioms.

## Main declarations

* `beckmannObj`, `bprBeckmannTerm`, `hasDerivAt_bprBeckmannTerm`, `integral_bprTravelTime_eq`,
  `beckmannObj_bpr_eq`: Beckmann link-integral objective `∑ ℓ, ∫ u in 0..fL ℓ, φ ℓ u` and
  closed-form BPR antiderivative.
* `convexOn_beckmannObj`, `strictConvexOn_beckmannObj`, `hasFDerivAt_beckmannObj`,
  `beckmann_path_vi_iff_isMinOn`, `beckmann_wardrop_of_isMinOn`, `fttPathCostOp`,
  `fttPathCostOp_def`, `fttPathCostOp_apply`, `beckmann_isMinOn_iff_isVariationalInequalitySol`,
  `isMonotoneOperatorOn_fttPathCostOp`, `continuous_fttPathCostOp`, `convex_feasiblePathFlows`,
  `isCompact_feasiblePathFlows`, `exists_beckmann_wardrop_equilibrium`,
  `eq_linkFlow_of_beckmann_isMinOn_of_strictMono`: convexity, strict convexity under strictly
  monotone `φ`, Fréchet derivative `∑ ℓ, φ ℓ (fL ℓ) * v ℓ`, equivalence with
  `GameTheory.IsVariationalInequalitySol`, operator monotonicity and continuity, compactness and
  convexity of feasible path flows, Hartman–Stampacchia existence of Beckmann/VI/Wardrop equilibria,
  and uniqueness of equilibrium link flows under strict monotonicity.
* `bprLinkJacobian`, `hasDerivAt_bprTravelTime`, `hasFDerivAt_bprLinkTimes`,
  `hasFDerivAt_fttForwardBackward`, `hasFDerivAt_fttForwardBackward_bpr`: exact chain-rule
  Fréchet derivatives and Jacobian matrix factorization
  `B * A * diag(t₀ ℓ * α * β / C ℓ * (fL ℓ / C ℓ)^(β - 1)) * Aᵀ * Bᵀ`.
* `fttAdjointP3`, `fttAdjointP2`, `fttAdjointP1`, `fttAdjointGradFP`,
  `ftt_adjoint_chain_rule_eq`, `fttKKT_stationarity_iff_adjoint`, `fttReducedNLP`,
  `hasFDerivAt_fttReducedNLP_obj`, `fttReducedNLP_isKKTPoint_iff`: formalization of the
  constrained optimization program `(B.5a)`–`(B.5f)` on `Optimization.NonlinearProgram`, deriving
  the backward adjoint recursion `(B.7a)`–`(B.7d)` / `(B.9a)`–`(B.9c)` and path-flow stationarity
  gradient `(B.10)`–`(B.11)` directly from KKT conditions.

## Source correspondence

* Section 2.3 (`main.tex` lines 398–400, Beckmann–McGuire–Winsten objective): `beckmannObj`,
  `beckmannObj_bpr_eq`, `convexOn_beckmannObj`, `strictConvexOn_beckmannObj`,
  `beckmann_path_vi_iff_isMinOn`, `beckmann_wardrop_of_isMinOn`, `fttPathCostOp`,
  `beckmann_isMinOn_iff_isVariationalInequalitySol`, `isMonotoneOperatorOn_fttPathCostOp`,
  `continuous_fttPathCostOp`, `convex_feasiblePathFlows`, `isCompact_feasiblePathFlows`,
  `exists_beckmann_wardrop_equilibrium`, `eq_linkFlow_of_beckmann_isMinOn_of_strictMono`,
  `example_bpr_wardrop_equilibrium_unique`.
* Section 2.6 (`main.tex` lines 651–664, network automatic differentiation): `bprLinkJacobian`,
  `hasFDerivAt_fttForwardBackward`, `hasFDerivAt_bprLinkTimes`,
  `hasFDerivAt_fttForwardBackward_bpr`, `example_fttForwardBackward_bpr_hasFDerivAt`.
* Appendix B (`(B.5)`–`(B.11)`, method of adjoints and KKT conditions): `fttAdjointP3`,
  `fttAdjointP2`, `fttAdjointP1`, `fttAdjointGradFP`, `ftt_adjoint_chain_rule_eq`,
  `fttKKT_stationarity_iff_adjoint`, `fttReducedNLP`, `hasFDerivAt_fttReducedNLP_obj`,
  `fttReducedNLP_isKKTPoint_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2507_02961

open Finset Matrix

/-! ### 1. Beckmann Objective, Convexity, and Wardrop User Equilibrium -/

section Beckmann

/-- Beckmann–McGuire–Winsten scalar link objective `∑ ℓ, ∫ u in 0..fL ℓ, φ ℓ u`. -/
noncomputable def beckmannObj {L : Type*} [Fintype L]
    (φ : L → ℝ → ℝ) (fL : L → ℝ) : ℝ :=
  ∑ ℓ : L, ∫ u in (0 : ℝ)..fL ℓ, φ ℓ u

theorem beckmannObj_def {L : Type*} [Fintype L] (φ : L → ℝ → ℝ) (fL : L → ℝ) :
    beckmannObj φ fL = ∑ ℓ : L, ∫ u in (0 : ℝ)..fL ℓ, φ ℓ u := rfl

/-- Closed-form BPR link primitive `t₀ * (f + α * C / (β + 1) * (f / C) ^ (β + 1))`. -/
noncomputable def bprBeckmannTerm (t₀ α β C f : ℝ) : ℝ :=
  t₀ * (f + α * C / (β + 1) * (f / C) ^ (β + 1))

theorem bprBeckmannTerm_def (t₀ α β C f : ℝ) :
    bprBeckmannTerm t₀ α β C f = t₀ * (f + α * C / (β + 1) * (f / C) ^ (β + 1)) := rfl

/-- Closed-form derivative of `bprBeckmannTerm t₀ α β C` equals `bprTravelTime t₀ α β C` on
`f > 0` (and on `f ≥ 0` when `0 < β`, `0 < C`). -/
theorem hasDerivAt_bprBeckmannTerm {t₀ α β C f : ℝ} (hβ : 0 < β) (hC : 0 < C) (hf : 0 ≤ f) :
    HasDerivAt (bprBeckmannTerm t₀ α β C) (bprTravelTime t₀ α β C f) f := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / C) (1 / C) f := (hasDerivAt_id f).div_const C
  have hpow : HasDerivAt (fun x : ℝ ↦ (x / C) ^ (β + 1))
      ((1 / C) * (β + 1) * (f / C) ^ ((β + 1) - 1)) f := by
    refine hdiv.rpow_const (p := β + 1) ?_
    rcases eq_or_lt_of_le hf with rfl | hf_pos
    · right
      linarith
    · left
      exact (div_pos hf_pos hC).ne'
  have hpow' : HasDerivAt (fun x : ℝ ↦ α * C / (β + 1) * (x / C) ^ (β + 1))
      (α * (f / C) ^ β) f := by
    have hconst := hpow.const_mul (α * C / (β + 1))
    convert hconst using 1
    simp only [add_sub_cancel_right]
    have hCne : C ≠ 0 := hC.ne'
    have hβne : β + 1 ≠ 0 := by linarith
    field_simp
  have hsum := ((hasDerivAt_id f).add hpow').const_mul t₀
  convert hsum using 1 <;> [ext x; skip] <;> simp [bprBeckmannTerm_def, bprTravelTime_def]

/-- Exact BPR Beckmann integral identity on `f ≥ 0` for `0 < β` and `0 < C`. -/
theorem integral_bprTravelTime_eq {t₀ α β C f : ℝ} (hβ : 0 < β) (hC : 0 < C) (hf : 0 ≤ f) :
    ∫ u in (0 : ℝ)..f, bprTravelTime t₀ α β C u = bprBeckmannTerm t₀ α β C f := by
  have hdiff : ∀ u ∈ Set.uIcc (0 : ℝ) f,
      HasDerivAt (bprBeckmannTerm t₀ α β C) (bprTravelTime t₀ α β C u) u := by
    intro u hu
    rw [Set.uIcc_of_le hf] at hu
    exact hasDerivAt_bprBeckmannTerm hβ hC hu.1
  have hcont : ContinuousOn (bprTravelTime t₀ α β C) (Set.uIcc (0 : ℝ) f) := by
    rw [Set.uIcc_of_le hf]
    intro u _
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul ?_))
    exact ((continuousAt_id.div_const C).rpow_const (Or.inr hβ.le))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hcont.intervalIntegrable
  have h0 : bprBeckmannTerm t₀ α β C 0 = 0 := by
    rw [bprBeckmannTerm_def, zero_div, Real.zero_rpow (by linarith), mul_zero, add_zero, mul_zero]
  linarith

/-- Total BPR Beckmann objective evaluated on nonnegative link flows `fL ≥ 0`. -/
theorem beckmannObj_bpr_eq {L : Type*} [Fintype L] {t₀ C : L → ℝ} {α β : ℝ}
    (hβ : 0 < β) (hC : ∀ ℓ, 0 < C ℓ) {fL : L → ℝ} (hf : ∀ ℓ, 0 ≤ fL ℓ) :
    beckmannObj (fun ℓ u ↦ bprTravelTime (t₀ ℓ) α β (C ℓ) u) fL =
      ∑ ℓ : L, bprBeckmannTerm (t₀ ℓ) α β (C ℓ) (fL ℓ) := by
  rw [beckmannObj_def]
  exact Finset.sum_congr rfl fun ℓ _ ↦ integral_bprTravelTime_eq hβ (hC ℓ) (hf ℓ)

/-- Directional derivative of `∫ u in 0..x, g u` equals `g x` when `g` is continuous. -/
private lemma hasDerivAt_integral_zero {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- Convexity of each link integral `x ↦ ∫ u in 0..x, g u` when `g` is continuous and monotone
on `[0, ∞)`. -/
theorem convexOn_integral_of_monotoneOn {g : ℝ → ℝ} (hg : Continuous g)
    (hmono : MonotoneOn g (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) (fun x ↦ ∫ u in (0 : ℝ)..x, g u) := by
  have hcont : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (Set.Ici 0) :=
    fun t _ ↦ (hasDerivAt_integral_zero hg t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (interior (Set.Ici 0)) :=
    fun t _ ↦ (hasDerivAt_integral_zero hg t).differentiableAt.differentiableWithinAt
  have hmono_deriv :
      MonotoneOn (deriv (fun x ↦ ∫ u in (0 : ℝ)..x, g u)) (interior (Set.Ici 0)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
    have hy' : y ∈ Set.Ici (0 : ℝ) := interior_subset hy
    rw [(hasDerivAt_integral_zero hg x).deriv, (hasDerivAt_integral_zero hg y).deriv]
    exact hmono hx' hy' hxy
  exact hmono_deriv.convexOn_of_deriv (convex_Ici 0) hcont hdiff

/-- Strict convexity of each link integral `x ↦ ∫ u in 0..x, g u` on `Ici 0` when `g` is
continuous and strictly monotone on `Ici 0`. -/
theorem strictConvexOn_integral_of_strictMonoOn {g : ℝ → ℝ} (hg : Continuous g)
    (hstrict : StrictMonoOn g (Set.Ici 0)) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x ↦ ∫ u in (0 : ℝ)..x, g u) := by
  have hcont : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (Set.Ici 0) :=
    fun t _ ↦ (hasDerivAt_integral_zero hg t).continuousAt.continuousWithinAt
  have hmono_deriv :
      StrictMonoOn (deriv (fun x ↦ ∫ u in (0 : ℝ)..x, g u)) (interior (Set.Ici 0)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
    have hy' : y ∈ Set.Ici (0 : ℝ) := interior_subset hy
    rw [(hasDerivAt_integral_zero hg x).deriv, (hasDerivAt_integral_zero hg y).deriv]
    exact hstrict hx' hy' hxy
  exact hmono_deriv.strictConvexOn_of_deriv (convex_Ici 0) hcont

/-- Convexity of `beckmannObj φ` on `{fL : L → ℝ | ∀ ℓ, 0 ≤ fL ℓ}` when each link performance
function `φ ℓ` is continuous and monotone on `[0, ∞)`. -/
theorem convexOn_beckmannObj {L : Type*} [Fintype L] {φ : L → ℝ → ℝ}
    (hcont : ∀ ℓ, Continuous (φ ℓ)) (hmono : ∀ ℓ, MonotoneOn (φ ℓ) (Set.Ici 0)) :
    ConvexOn ℝ {fL : L → ℝ | ∀ ℓ, 0 ≤ fL ℓ} (beckmannObj φ) := by
  have hconv_set : Convex ℝ {fL : L → ℝ | ∀ ℓ, 0 ≤ fL ℓ} := by
    intro f hf g hg a b ha hb _ ℓ
    exact add_nonneg (mul_nonneg ha (hf ℓ)) (mul_nonneg hb (hg ℓ))
  refine ⟨hconv_set, fun f hf g hg a b ha hb hab ↦ ?_⟩
  simp only [beckmannObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hc := (convexOn_integral_of_monotoneOn (hcont ℓ) (hmono ℓ)).2 (hf ℓ) (hg ℓ) ha hb hab
  simpa [smul_eq_mul] using hc

/-- Strict convexity of `beckmannObj φ` on `{fL : L → ℝ | ∀ ℓ, 0 ≤ fL ℓ}` when each link
performance function `φ ℓ` is continuous and strictly monotone on `[0, ∞)`. -/
theorem strictConvexOn_beckmannObj {L : Type*} [Fintype L] {φ : L → ℝ → ℝ}
    (hcont : ∀ ℓ, Continuous (φ ℓ)) (hstrict : ∀ ℓ, StrictMonoOn (φ ℓ) (Set.Ici 0)) :
    StrictConvexOn ℝ {fL : L → ℝ | ∀ ℓ, 0 ≤ fL ℓ} (beckmannObj φ) := by
  have hconv_set : Convex ℝ {fL : L → ℝ | ∀ ℓ, 0 ≤ fL ℓ} :=
    (convexOn_beckmannObj hcont fun ℓ ↦ (hstrict ℓ).monotoneOn).1
  refine ⟨hconv_set, fun f hf g hg hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ ℓ₀ : L, f ℓ₀ ≠ g ℓ₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨ℓ₀, hℓ₀⟩ := hex
  simp only [beckmannObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun ℓ _ ↦ ?_) ⟨ℓ₀, Finset.mem_univ ℓ₀, ?_⟩
  · have hc := (convexOn_integral_of_monotoneOn (hcont ℓ) (hstrict ℓ).monotoneOn).2
      (hf ℓ) (hg ℓ) ha.le hb.le hab
    simpa [smul_eq_mul] using hc
  · have hsc := (strictConvexOn_integral_of_strictMonoOn (hcont ℓ₀) (hstrict ℓ₀)).2
      (hf ℓ₀) (hg ℓ₀) hℓ₀ ha hb hab
    simpa [smul_eq_mul] using hsc

/-- Fréchet derivative of `beckmannObj φ` at `fL` is the linear functional
`v ↦ ∑ ℓ, φ ℓ (fL ℓ) * v ℓ`, whenever each `φ ℓ` is continuous. -/
theorem hasFDerivAt_beckmannObj {L : Type*} [Fintype L] {φ : L → ℝ → ℝ}
    (hcont : ∀ ℓ, Continuous (φ ℓ)) (fL : L → ℝ) :
    HasFDerivAt (beckmannObj φ)
      (∑ ℓ : L, (φ ℓ (fL ℓ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ) fL := by
  have hsum : HasFDerivAt (fun x : L → ℝ ↦ ∑ ℓ : L, ∫ u in (0 : ℝ)..x ℓ, φ ℓ u)
      (∑ ℓ : L, (φ ℓ (fL ℓ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ) fL := by
    refine HasFDerivAt.fun_sum fun ℓ _ ↦ ?_
    have h1 : HasFDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, φ ℓ t)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ ℓ (fL ℓ))) (fL ℓ) :=
      (hasDerivAt_integral_zero (hcont ℓ) (fL ℓ)).hasFDerivAt
    have hp : HasFDerivAt (fun x : L → ℝ ↦ x ℓ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ) fL :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ).hasFDerivAt
    refine (h1.comp (E := L → ℝ) fL hp).congr_fderiv ?_
    ext v
    simp [mul_comm]
  exact hsum

/-- First-order variational inequality equivalence for the path-based Beckmann program:
on a convex set `K` of path flows with nonnegative link flows, `fP` minimizes
`beckmannObj φ ∘ fttLinkFlow A` over `K` iff it satisfies the Wardrop variational inequality
`0 ≤ ∑ p, fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p * (q p - fP p)` for all `q ∈ K`. -/
theorem beckmann_path_vi_iff_isMinOn {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) {φ : L → ℝ → ℝ} (hcont : ∀ ℓ, Continuous (φ ℓ))
    (hmono : ∀ ℓ, MonotoneOn (φ ℓ) (Set.Ici 0))
    {K : Set (P → ℝ)} (hconv : Convex ℝ K) (hnonneg : ∀ f ∈ K, ∀ ℓ, 0 ≤ fttLinkFlow A f ℓ)
    {fP : P → ℝ} (hfP : fP ∈ K) :
    IsMinOn (fun q ↦ beckmannObj φ (fttLinkFlow A q)) K fP ↔
      ∀ q ∈ K, 0 ≤ ∑ p : P, fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p * (q p - fP p) := by
  let Lmap : (P → ℝ) →L[ℝ] (L → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin Aᵀ)
  have hLmap : ∀ q : P → ℝ, Lmap q = fttLinkFlow A q := fun q ↦ rfl
  have hcomp_deriv : ∀ x : P → ℝ,
      HasFDerivAt (fun q ↦ beckmannObj φ (fttLinkFlow A q))
        ((∑ ℓ : L, (φ ℓ (fttLinkFlow A x ℓ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ).comp Lmap) x := fun x ↦
    (hasFDerivAt_beckmannObj hcont (fttLinkFlow A x)).comp x Lmap.hasFDerivAt
  have hgrad_eval : ∀ x v : P → ℝ,
      ((∑ ℓ : L, (φ ℓ (fttLinkFlow A x ℓ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ).comp Lmap) v =
        ∑ p : P, fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A x ℓ)) p * v p := by
    intro x v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
      hLmap, fttLinkFlow_apply, fttPathTime_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  constructor
  · intro hmin q hq
    let γ : ℝ → ℝ := fun t ↦ beckmannObj φ (fttLinkFlow A (fP + t • (q - fP)))
    have hγ_deriv : HasDerivAt γ
        (((∑ ℓ : L, (φ ℓ (fttLinkFlow A fP ℓ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ).comp Lmap) (q - fP)) 0 := by
      have hseg : HasDerivAt (fun t : ℝ ↦ fP + t • (q - fP)) (q - fP) (0 : ℝ) := by
        have h1 : HasDerivAt (fun _ : ℝ ↦ fP) (0 : P → ℝ) (0 : ℝ) := hasDerivAt_const (0 : ℝ) fP
        have h2 : HasDerivAt (fun t : ℝ ↦ t • (q - fP)) ((1 : ℝ) • (q - fP)) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).smul_const (q - fP)
        convert h1.add h2 using 1
        simp
      have h0 : fP + (0 : ℝ) • (q - fP) = fP := by simp
      have hdf := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (by simpa [h0] using hcomp_deriv fP) hseg
      exact hdf
    have hnonneg_ray : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (γ t - γ 0) / t := by
      intro t ht
      have ht_mem : fP + t • (q - fP) ∈ K := by
        have heq : fP + t • (q - fP) = (1 - t) • fP + t • q := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [heq]
        exact hconv hfP hq (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hge := hmin ht_mem
      have h0 : γ 0 = beckmannObj φ (fttLinkFlow A fP) := by simp [γ]
      exact div_nonneg (by simpa [γ, h0] using sub_nonneg.mpr hge) ht.1.le
    have hslope : Filter.Tendsto (fun t : ℝ ↦ (γ t - γ 0) / t) (nhdsWithin 0 (Set.Ioo 0 1))
        (nhds (∑ p : P, fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p * (q p - fP p))) := by
      have hge := hgrad_eval fP (q - fP)
      simp only [Pi.sub_apply] at hge
      rw [← hge]
      have ht := hasDerivAt_iff_tendsto_slope.mp hγ_deriv
      refine (ht.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦
        hx.1.ne')).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      exact ⟨by norm_num, by norm_num⟩
    exact ge_of_tendsto hslope (Filter.eventually_of_mem self_mem_nhdsWithin hnonneg_ray)
  · intro hvi q hq
    let γ : ℝ → ℝ := fun t ↦ beckmannObj φ (fttLinkFlow A ((1 - t) • fP + t • q))
    let γ' : ℝ → ℝ := fun t ↦ ∑ p : P,
      fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A ((1 - t) • fP + t • q) ℓ)) p * (q p - fP p)
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t _
      have hseg : HasDerivAt (fun s : ℝ ↦ (1 - s) • fP + s • q) (q - fP) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • fP) ((-1 : ℝ) • fP) t := by
          have hd := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const fP
          simpa [zero_sub] using hd
        have h2 : HasDerivAt (fun s : ℝ ↦ s • q) ((1 : ℝ) • q) t :=
          (hasDerivAt_id t).smul_const q
        refine (h1.add h2).congr_deriv ?_
        module
      have hc := (hcomp_deriv ((1 - t) • fP + t • q)).comp_hasDerivAt t hseg
      have hge := hgrad_eval ((1 - t) • fP + t • q) (q - fP)
      simp only [Pi.sub_apply] at hge
      exact hc.congr_deriv hge
    have hcont_γ : ContinuousOn γ (Set.Icc 0 1) := fun t ht ↦
      (hdiff t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope γ γ' zero_lt_one hcont_γ
      (fun t ht ↦ hdiff t ⟨ht.1.le, ht.2.le⟩)
    have hderiv_nonneg : 0 ≤ γ' c := by
      have hc_mem : (1 - c) • fP + c • q ∈ K :=
        hconv hfP hq (sub_nonneg.mpr hc.2.le) hc.1.le (sub_add_cancel 1 c)
      have hdiff_c : ∀ ℓ : L,
          0 ≤ (φ ℓ (fttLinkFlow A ((1 - c) • fP + c • q) ℓ) - φ ℓ (fttLinkFlow A fP ℓ)) *
            (fttLinkFlow A q ℓ - fttLinkFlow A fP ℓ) := by
        intro ℓ
        have hfl_c : fttLinkFlow A ((1 - c) • fP + c • q) ℓ =
            fttLinkFlow A fP ℓ + c * (fttLinkFlow A q ℓ - fttLinkFlow A fP ℓ) := by
          simp only [fttLinkFlow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          have h1 : ∑ p : P, A p ℓ * ((1 - c) * fP p) = (1 - c) * ∑ p : P, A p ℓ * fP p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
          have h2 : ∑ p : P, A p ℓ * (c * q p) = c * ∑ p : P, A p ℓ * q p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
          rw [h1, h2]
          ring
        have hc0 : 0 < c := hc.1
        have hfl_nonneg1 : 0 ≤ fttLinkFlow A fP ℓ := hnonneg fP hfP ℓ
        have hfl_nonneg2 : 0 ≤ fttLinkFlow A ((1 - c) • fP + c • q) ℓ := hnonneg _ hc_mem ℓ
        rcases le_total (fttLinkFlow A fP ℓ) (fttLinkFlow A q ℓ) with hle | hge
        · have hstep : fttLinkFlow A fP ℓ ≤ fttLinkFlow A ((1 - c) • fP + c • q) ℓ := by
            rw [hfl_c]; nlinarith
          exact mul_nonneg (sub_nonneg.mpr (hmono ℓ hfl_nonneg1 hfl_nonneg2 hstep))
            (sub_nonneg.mpr hle)
        · have hstep : fttLinkFlow A ((1 - c) • fP + c • q) ℓ ≤ fttLinkFlow A fP ℓ := by
            rw [hfl_c]; nlinarith
          exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hmono ℓ hfl_nonneg2 hfl_nonneg1 hstep))
            (sub_nonpos.mpr hge)
      have hdot_diff :
          γ' c -
          (∑ p : P, fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p * (q p - fP p)) =
          ∑ ℓ : L, (φ ℓ (fttLinkFlow A ((1 - c) • fP + c • q) ℓ) - φ ℓ (fttLinkFlow A fP ℓ)) *
            (fttLinkFlow A q ℓ - fttLinkFlow A fP ℓ) := by
        simp only [γ', fttPathTime_apply, fttLinkFlow_apply, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        ring
      have hsum_nonneg : 0 ≤ ∑ ℓ : L,
          (φ ℓ (fttLinkFlow A ((1 - c) • fP + c • q) ℓ) - φ ℓ (fttLinkFlow A fP ℓ)) *
            (fttLinkFlow A q ℓ - fttLinkFlow A fP ℓ) :=
        Finset.sum_nonneg fun ℓ _ ↦ hdiff_c ℓ
      linarith [hvi q hq]
    have hγ1 : γ 1 = beckmannObj φ (fttLinkFlow A q) := by simp [γ]
    have hγ0 : γ 0 = beckmannObj φ (fttLinkFlow A fP) := by simp [γ]
    rw [sub_zero, div_one, hγ1, hγ0] at hceq
    rw [hceq] at hderiv_nonneg
    exact sub_nonneg.mp hderiv_nonneg

/-- **Wardrop User Equilibrium from Beckmann Minimization**: if `fP` minimizes `beckmannObj φ ∘
fttLinkFlow A` over the feasible path-flow polytope `{q | (∀ p, 0 ≤ q p) ∧ odPathIncidence odOf
*ᵥ q = fOD}`, then for every OD pair `k` and any two paths `p₁, p₂` serving `k` with `fP p₁ > 0`,
`t_{p₁} ≤ t_{p₂}` (every used path has minimum travel time among paths for its OD pair). -/
theorem beckmann_wardrop_of_isMinOn {ι P L : Type*} [Fintype P] [Fintype L]
    [DecidableEq ι] (odOf : P → ι) (A : Matrix P L ℝ)
    {φ : L → ℝ → ℝ} (hcont : ∀ ℓ, Continuous (φ ℓ)) (hmono : ∀ ℓ, MonotoneOn (φ ℓ) (Set.Ici 0))
    (fOD : ι → ℝ) {fP : P → ℝ}
    (hfP_nonneg : ∀ p, 0 ≤ fP p) (hfP_cons : odPathIncidence odOf *ᵥ fP = fOD)
    (hA_nonneg : ∀ p ℓ, 0 ≤ A p ℓ)
    (hmin : IsMinOn (fun q ↦ beckmannObj φ (fttLinkFlow A q))
      {q : P → ℝ | (∀ p, 0 ≤ q p) ∧ odPathIncidence odOf *ᵥ q = fOD} fP)
    {p₁ p₂ : P} (hod : odOf p₁ = odOf p₂) (hpos : 0 < fP p₁) :
    fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₁ ≤
      fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₂ := by
  classical
  let K : Set (P → ℝ) := {q : P → ℝ | (∀ p, 0 ≤ q p) ∧ odPathIncidence odOf *ᵥ q = fOD}
  have hconv : Convex ℝ K := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hq₁.1 p)) (mul_nonneg hb (hq₂.1 p)), ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hq₁.2, hq₂.2, ← add_smul, hab,
      one_smul]
  have hlink_nn : ∀ q ∈ K, ∀ ℓ, 0 ≤ fttLinkFlow A q ℓ :=
    fun q hq ℓ ↦ fttLinkFlow_nonneg hA_nonneg hq.1 ℓ
  have hvi := (beckmann_path_vi_iff_isMinOn A hcont hmono hconv hlink_nn
    ⟨hfP_nonneg, hfP_cons⟩).mp hmin
  by_cases hp12 : p₁ = p₂
  · rw [hp12]
  · let q : P → ℝ := fun p ↦ if p = p₁ then 0 else if p = p₂ then fP p₂ + fP p₁ else fP p
    have hq_nonneg : ∀ p, 0 ≤ q p := by
      intro p
      dsimp only [q]
      split_ifs
      · exact le_rfl
      · linarith [hfP_nonneg p₂, hfP_nonneg p₁]
      · exact hfP_nonneg p
    have hq_cons : odPathIncidence odOf *ᵥ q = fOD := by
      rw [← hfP_cons]
      ext k
      rw [odPathIncidence_mulVec_apply, odPathIncidence_mulVec_apply, Finset.sum_filter,
        Finset.sum_filter]
      have hdiff_sum : (∑ p : P, (if odOf p = k then q p else 0) -
          ∑ p : P, (if odOf p = k then fP p else 0)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hzero : ∀ p : P, (if odOf p = k then q p else 0) -
            (if odOf p = k then fP p else 0) =
            (if p = p₂ then if odOf p₂ = k then fP p₁ else 0 else 0) -
            (if p = p₁ then if odOf p₁ = k then fP p₁ else 0 else 0) := by
          intro p
          dsimp only [q]
          by_cases h1 : p = p₁
          · subst h1
            have hne : p ≠ p₂ := hp12
            simp [hne]
          · by_cases h2 : p = p₂
            · subst h2
              simp only [h1, ↓reduceIte]
              split_ifs <;> ring
            · simp [h1, h2]
        simp_rw [hzero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp [hod]
      exact sub_eq_zero.mp hdiff_sum
    have hvi_q := hvi q ⟨hq_nonneg, hq_cons⟩
    have hsum_q : ∑ p : P, fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p * (q p - fP p) =
        fP p₁ * (fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₂ -
          fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₁) := by
      have hterm : ∀ p : P,
          fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p * (q p - fP p) =
          (if p = p₂ then fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₂ * fP p₁ else 0) -
          (if p = p₁ then fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₁ * fP p₁ else 0) := by
        intro p
        dsimp only [q]
        by_cases h1 : p = p₁
        · subst h1; simp [hp12]
        · by_cases h2 : p = p₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp [sub_eq_add_neg]
      ring
    rw [hsum_q] at hvi_q
    have hdiff_nn : 0 ≤ fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₂ -
        fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP ℓ)) p₁ :=
      (mul_nonneg_iff_of_pos_left hpos).mp hvi_q
    linarith

/-- Path travel-time operator on `EuclideanSpace ℝ P` mapping a path-flow vector `fP` to the
induced path travel times `A *ᵥ (fun ℓ ↦ φ ℓ (fttLinkFlow A fP.ofLp ℓ))`. -/
def fttPathCostOp {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (φ : L → ℝ → ℝ) (fP : EuclideanSpace ℝ P) : EuclideanSpace ℝ P :=
  WithLp.toLp 2 (fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP.ofLp ℓ)))

/-- Definitional unfolding of `fttPathCostOp`. -/
theorem fttPathCostOp_def {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (φ : L → ℝ → ℝ) (fP : EuclideanSpace ℝ P) :
    fttPathCostOp A φ fP =
      WithLp.toLp 2 (fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP.ofLp ℓ))) := rfl

/-- Coordinatewise evaluation of `fttPathCostOp`. -/
@[simp, grind =]
theorem fttPathCostOp_apply {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (φ : L → ℝ → ℝ) (fP : EuclideanSpace ℝ P) (p : P) :
    fttPathCostOp A φ fP p = fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP.ofLp ℓ)) p := rfl

/-- Equivalence between Beckmann minimization on a convex set `K : Set (EuclideanSpace ℝ P)` with
nonnegative induced link flows and Stampacchia variational inequality optimality
`GameTheory.IsVariationalInequalitySol K (fttPathCostOp A φ) fP`. -/
theorem beckmann_isMinOn_iff_isVariationalInequalitySol {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) {φ : L → ℝ → ℝ} (hcont : ∀ ℓ, Continuous (φ ℓ))
    (hmono : ∀ ℓ, MonotoneOn (φ ℓ) (Set.Ici 0))
    {K : Set (EuclideanSpace ℝ P)} (hconv : Convex ℝ K)
    (hnonneg : ∀ q ∈ K, ∀ ℓ, 0 ≤ fttLinkFlow A q.ofLp ℓ)
    {fP : EuclideanSpace ℝ P} (hfP : fP ∈ K) :
    IsMinOn (fun q : EuclideanSpace ℝ P ↦ beckmannObj φ (fttLinkFlow A q.ofLp)) K fP ↔
      GameTheory.IsVariationalInequalitySol K (fttPathCostOp A φ) fP := by
  let K' : Set (P → ℝ) := WithLp.ofLp '' K
  have hconv' : Convex ℝ K' :=
    hconv.linear_image (WithLp.linearEquiv 2 ℝ (P → ℝ)).toLinearMap
  have hnonneg' : ∀ q ∈ K', ∀ ℓ, 0 ≤ fttLinkFlow A q ℓ := by
    rintro q ⟨q₀, hq₀, rfl⟩ ℓ
    exact hnonneg q₀ hq₀ ℓ
  have hfP' : fP.ofLp ∈ K' := ⟨fP, hfP, rfl⟩
  have hmin_iff :
      IsMinOn (fun q : EuclideanSpace ℝ P ↦ beckmannObj φ (fttLinkFlow A q.ofLp)) K fP ↔
        IsMinOn (fun q : P → ℝ ↦ beckmannObj φ (fttLinkFlow A q)) K' fP.ofLp := by
    constructor
    · rintro hmin q ⟨q₀, hq₀, rfl⟩
      exact hmin hq₀
    · intro hmin q hq
      exact hmin ⟨q, hq, rfl⟩
  have hinner_eq : ∀ q : EuclideanSpace ℝ P,
      inner ℝ (fttPathCostOp A φ fP) (q - fP) =
        ∑ p : P, fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP.ofLp ℓ)) p *
          (q.ofLp p - fP.ofLp p) := by
    intro q
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [WithLp.ofLp_sub, fttPathCostOp_def, WithLp.ofLp_toLp, dotProduct, Pi.sub_apply]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hmin_iff, beckmann_path_vi_iff_isMinOn A hcont hmono hconv' hnonneg' hfP',
    GameTheory.isVariationalInequalitySol_iff, and_iff_right hfP]
  constructor
  · intro hvi q hq
    rw [hinner_eq q]
    exact hvi q.ofLp ⟨q, hq, rfl⟩
  · rintro hvi q ⟨q₀, hq₀, rfl⟩
    rw [← hinner_eq q₀]
    exact hvi q₀ hq₀

/-- Monotonicity of `fttPathCostOp A φ` on the cone of path flows inducing nonnegative link
flows whenever each link performance function `φ ℓ` is monotone on `[0, ∞)`. -/
theorem isMonotoneOperatorOn_fttPathCostOp {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) {φ : L → ℝ → ℝ} (hmono : ∀ ℓ, MonotoneOn (φ ℓ) (Set.Ici 0)) :
    GameTheory.IsMonotoneOperatorOn
      {q : EuclideanSpace ℝ P | ∀ ℓ, 0 ≤ fttLinkFlow A q.ofLp ℓ} (fttPathCostOp A φ) := by
  intro x hx y hy
  let tLx : L → ℝ := fun ℓ ↦ φ ℓ (fttLinkFlow A x.ofLp ℓ)
  let tLy : L → ℝ := fun ℓ ↦ φ ℓ (fttLinkFlow A y.ofLp ℓ)
  have hinner : inner ℝ (fttPathCostOp A φ x - fttPathCostOp A φ y) (x - y) =
      ∑ ℓ : L, (fttLinkFlow A x.ofLp ℓ - fttLinkFlow A y.ofLp ℓ) * (tLx ℓ - tLy ℓ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub, WithLp.ofLp_sub]
    change (x.ofLp - y.ofLp) ⬝ᵥ (fttPathTime A tLx - fttPathTime A tLy) = _
    rw [fttPathTime_def, fttPathTime_def, ← Matrix.mulVec_sub, ← fttPathTime_def,
      ← dotProduct_fttLinkFlow, fttLinkFlow_def, fttLinkFlow_def, Matrix.mulVec_sub]
    rfl
  rw [hinner]
  refine Finset.sum_nonneg fun ℓ _ ↦ ?_
  rcases le_total (fttLinkFlow A x.ofLp ℓ) (fttLinkFlow A y.ofLp ℓ) with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (sub_nonpos.mpr (hmono ℓ (hx ℓ) (hy ℓ) hle))
  · exact mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (hmono ℓ (hy ℓ) (hx ℓ) hge))

/-- Continuity of `fttPathCostOp A φ` on `EuclideanSpace ℝ P` whenever every link performance
function `φ ℓ` is continuous. -/
theorem continuous_fttPathCostOp {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) {φ : L → ℝ → ℝ} (hcont : ∀ ℓ, Continuous (φ ℓ)) :
    Continuous (fttPathCostOp A φ) := by
  refine (EuclideanSpace.equiv P ℝ).symm.continuous.comp (continuous_pi fun p ↦ ?_)
  have hcoord : ∀ r : P, Continuous (fun fP : EuclideanSpace ℝ P ↦ fP.ofLp r) := fun r ↦
    (continuous_apply r).comp (EuclideanSpace.equiv P ℝ).continuous
  have hlink : ∀ ℓ : L, Continuous (fun fP : EuclideanSpace ℝ P ↦ fttLinkFlow A fP.ofLp ℓ) :=
    fun ℓ ↦ by
      have hc : ∀ r : P, Continuous (fun fP : EuclideanSpace ℝ P ↦ A r ℓ * fP.ofLp r) :=
        fun r ↦ continuous_const.mul (hcoord r)
      simp only [fttLinkFlow_apply]
      fun_prop
  have hterm : ∀ ℓ : L, Continuous
      (fun fP : EuclideanSpace ℝ P ↦ A p ℓ * φ ℓ (fttLinkFlow A fP.ofLp ℓ)) := fun ℓ ↦
    continuous_const.mul ((hcont ℓ).comp (hlink ℓ))
  simp only [fttPathTime_apply]
  fun_prop

/-- Convexity of the feasible path-flow polytope
`{q : EuclideanSpace ℝ P | (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD}`. -/
theorem convex_feasiblePathFlows {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) (fOD : ι → ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ P |
      (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hq₁.1 p)) (mul_nonneg hb (hq₂.1 p)), ?_⟩
  change odPathIncidence odOf *ᵥ (a • q₁.ofLp + b • q₂.ofLp) = fOD
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hq₁.2, hq₂.2, ← add_smul, hab,
    one_smul]

/-- Compactness of the feasible path-flow polytope
`{q : EuclideanSpace ℝ P | (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD}`,
since every coordinate satisfies `0 ≤ q.ofLp p ≤ fOD (odOf p)`. -/
theorem isCompact_feasiblePathFlows {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) (fOD : ι → ℝ) :
    IsCompact {q : EuclideanSpace ℝ P |
      (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD} := by
  let K : Set (EuclideanSpace ℝ P) :=
    {q : EuclideanSpace ℝ P | (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD}
  have hclosed : IsClosed K := by
    have h1 : IsClosed (⋂ p : P, {q : EuclideanSpace ℝ P | 0 ≤ q.ofLp p}) :=
      isClosed_iInter fun p ↦ isClosed_le continuous_const
        ((continuous_apply p).comp (EuclideanSpace.equiv P ℝ).continuous)
    have h2 : IsClosed (⋂ k : ι,
        {q : EuclideanSpace ℝ P | (odPathIncidence odOf *ᵥ q.ofLp) k = fOD k}) := by
      have hcoord : ∀ p : P, Continuous (fun q : EuclideanSpace ℝ P ↦ q.ofLp p) := fun p ↦
        (continuous_apply p).comp (EuclideanSpace.equiv P ℝ).continuous
      refine isClosed_iInter fun k ↦ isClosed_eq ?_ continuous_const
      have hterm : ∀ p : P,
          Continuous (fun q : EuclideanSpace ℝ P ↦ odPathIncidence odOf k p * q.ofLp p) :=
        fun p ↦ continuous_const.mul (hcoord p)
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    have hK_eq : K = (⋂ p : P, {q : EuclideanSpace ℝ P | 0 ≤ q.ofLp p}) ∩
        (⋂ k : ι, {q : EuclideanSpace ℝ P | (odPathIncidence odOf *ᵥ q.ofLp) k = fOD k}) := by
      ext q
      simp [K, funext_iff]
    rw [hK_eq]
    exact h1.inter h2
  let B : Set (P → ℝ) := Set.pi Set.univ fun p : P ↦ Set.Icc (0 : ℝ) (fOD (odOf p))
  have hB_compact : IsCompact ((EuclideanSpace.equiv P ℝ).symm '' B) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (EuclideanSpace.equiv P ℝ).symm.continuous
  refine IsCompact.of_isClosed_subset hB_compact hclosed fun q hq ↦ ?_
  refine ⟨q.ofLp, fun p _ ↦ ⟨hq.1 p, ?_⟩, rfl⟩
  have hrow := congr_fun hq.2 (odOf p)
  rw [odPathIncidence_mulVec_apply] at hrow
  have hle : q.ofLp p ≤ ∑ p' ∈ Finset.univ.filter (fun p' ↦ odOf p' = odOf p), q.ofLp p' :=
    Finset.single_le_sum (fun p' _ ↦ hq.1 p') (by simp)
  linarith

/-- **Existence of Beckmann / Variational-Inequality / Wardrop User Equilibrium**:
under continuous monotone link performance functions `φ ℓ` on `[0, ∞)`, nonnegative incidence `A`,
nonnegative OD demand `fOD`, and at least one path serving every nonzero-demand OD pair, there
exists a feasible path flow `fP` minimizing the Beckmann objective, solving the Stampacchia
variational inequality `VI(K, fttPathCostOp A φ)`, and satisfying Wardrop's User Equilibrium
condition (`t_{p₁} ≤ t_{p₂}` whenever `odOf p₁ = odOf p₂` and `0 < fP.ofLp p₁`). -/
theorem exists_beckmann_wardrop_equilibrium {ι P L : Type*} [Fintype P] [Fintype L]
    [DecidableEq ι] (odOf : P → ι) (A : Matrix P L ℝ)
    {φ : L → ℝ → ℝ} (hcont : ∀ ℓ, Continuous (φ ℓ)) (hmono : ∀ ℓ, MonotoneOn (φ ℓ) (Set.Ici 0))
    (fOD : ι → ℝ) (hfOD : ∀ k, 0 ≤ fOD k) (hact : ∀ k, fOD k ≠ 0 → ∃ p : P, odOf p = k)
    (hA_nonneg : ∀ p ℓ, 0 ≤ A p ℓ) :
    ∃ fP : EuclideanSpace ℝ P,
      (∀ p, 0 ≤ fP.ofLp p) ∧
      odPathIncidence odOf *ᵥ fP.ofLp = fOD ∧
      IsMinOn (fun q : EuclideanSpace ℝ P ↦ beckmannObj φ (fttLinkFlow A q.ofLp))
        {q : EuclideanSpace ℝ P | (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD}
        fP ∧
      GameTheory.IsVariationalInequalitySol
        {q : EuclideanSpace ℝ P | (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD}
        (fttPathCostOp A φ) fP ∧
      ∀ ⦃p₁ p₂ : P⦄, odOf p₁ = odOf p₂ → 0 < fP.ofLp p₁ →
        fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP.ofLp ℓ)) p₁ ≤
          fttPathTime A (fun ℓ ↦ φ ℓ (fttLinkFlow A fP.ofLp ℓ)) p₂ := by
  let K : Set (EuclideanSpace ℝ P) :=
    {q : EuclideanSpace ℝ P | (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence odOf *ᵥ q.ofLp = fOD}
  let q₀ : EuclideanSpace ℝ P := WithLp.toLp 2 fun p ↦
    fOD (odOf p) / (Finset.univ.filter (fun p' : P ↦ odOf p' = odOf p)).card
  have hne : K.Nonempty := by
    refine ⟨q₀, fun p ↦ div_nonneg (hfOD (odOf p)) (Nat.cast_nonneg _), ?_⟩
    ext k
    rw [odPathIncidence_mulVec_apply]
    by_cases hk : ∃ p₀ : P, odOf p₀ = k
    · obtain ⟨p₀, hp₀⟩ := hk
      have hcard_ne : (Finset.univ.filter (fun p' : P ↦ odOf p' = k)).card ≠ 0 := by
        rw [Finset.card_ne_zero]
        exact ⟨p₀, by simp [hp₀]⟩
      have hsum : ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), q₀.ofLp p =
          ∑ _p ∈ Finset.univ.filter (fun p ↦ odOf p = k),
            fOD k / (Finset.univ.filter (fun p' : P ↦ odOf p' = k)).card := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [q₀, hp]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀]
      exact Nat.cast_ne_zero.mpr hcard_ne
    · have hf0 : fOD k = 0 := by
        by_contra hne0
        exact hk (hact k hne0)
      have hfilt : Finset.univ.filter (fun p : P ↦ odOf p = k) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hp ↦ hk ⟨p, hp⟩
      rw [hfilt, Finset.sum_empty, hf0]
  have hcomp := isCompact_feasiblePathFlows odOf fOD
  have hconv := convex_feasiblePathFlows odOf fOD
  have hG := (continuous_fttPathCostOp A hcont).continuousOn (s := K)
  obtain ⟨fP, hfP_vi⟩ :=
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv hG
  have hfP_mem : fP ∈ K := hfP_vi.mem
  have hlink_nn : ∀ q ∈ K, ∀ ℓ, 0 ≤ fttLinkFlow A q.ofLp ℓ :=
    fun q hq ℓ ↦ fttLinkFlow_nonneg hA_nonneg hq.1 ℓ
  have hfP_min : IsMinOn (fun q : EuclideanSpace ℝ P ↦ beckmannObj φ (fttLinkFlow A q.ofLp)) K fP :=
    (beckmann_isMinOn_iff_isVariationalInequalitySol A hcont hmono hconv hlink_nn hfP_mem).mpr
      hfP_vi
  have hfP_min' : IsMinOn (fun q : P → ℝ ↦ beckmannObj φ (fttLinkFlow A q))
      {q : P → ℝ | (∀ p, 0 ≤ q p) ∧ odPathIncidence odOf *ᵥ q = fOD} fP.ofLp :=
    fun q hq ↦ hfP_min hq
  refine ⟨fP, hfP_mem.1, hfP_mem.2, hfP_min, hfP_vi, fun p₁ p₂ hod hpos ↦ ?_⟩
  exact beckmann_wardrop_of_isMinOn odOf A hcont hmono fOD hfP_mem.1 hfP_mem.2 hA_nonneg hfP_min'
    hod hpos

/-- Uniqueness of equilibrium link flows under strictly monotone link performance functions:
if each `φ ℓ` is continuous and strictly monotone on `[0, ∞)`, then any two Beckmann minimizers
`fP₁, fP₂` in a convex set `K` inducing nonnegative link flows produce identical link flows
`fttLinkFlow A fP₁.ofLp = fttLinkFlow A fP₂.ofLp`. -/
theorem eq_linkFlow_of_beckmann_isMinOn_of_strictMono {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) {φ : L → ℝ → ℝ} (hcont : ∀ ℓ, Continuous (φ ℓ))
    (hstrict : ∀ ℓ, StrictMonoOn (φ ℓ) (Set.Ici 0))
    {K : Set (EuclideanSpace ℝ P)} (hconv : Convex ℝ K)
    (hnonneg : ∀ q ∈ K, ∀ ℓ, 0 ≤ fttLinkFlow A q.ofLp ℓ)
    {fP₁ fP₂ : EuclideanSpace ℝ P} (hfP₁ : fP₁ ∈ K) (hfP₂ : fP₂ ∈ K)
    (hmin₁ : IsMinOn (fun q : EuclideanSpace ℝ P ↦ beckmannObj φ (fttLinkFlow A q.ofLp)) K fP₁)
    (hmin₂ : IsMinOn (fun q : EuclideanSpace ℝ P ↦ beckmannObj φ (fttLinkFlow A q.ofLp)) K fP₂) :
    fttLinkFlow A fP₁.ofLp = fttLinkFlow A fP₂.ofLp := by
  by_contra hne
  have hsc := strictConvexOn_beckmannObj hcont hstrict
  let fmid : EuclideanSpace ℝ P := (1 / 2 : ℝ) • fP₁ + (1 / 2 : ℝ) • fP₂
  have hfmid_mem : fmid ∈ K := hconv hfP₁ hfP₂ (by norm_num) (by norm_num) (by norm_num)
  have hfmid_flow : fttLinkFlow A fmid.ofLp =
      (1 / 2 : ℝ) • fttLinkFlow A fP₁.ofLp + (1 / 2 : ℝ) • fttLinkFlow A fP₂.ofLp := by
    change Aᵀ *ᵥ ((1 / 2 : ℝ) • fP₁.ofLp + (1 / 2 : ℝ) • fP₂.ofLp) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  have hlt := hsc.2 (hnonneg fP₁ hfP₁) (hnonneg fP₂ hfP₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [← hfmid_flow] at hlt
  have hle1 : beckmannObj φ (fttLinkFlow A fP₁.ofLp) ≤ beckmannObj φ (fttLinkFlow A fmid.ofLp) :=
    hmin₁ hfmid_mem
  have hle2 : beckmannObj φ (fttLinkFlow A fP₂.ofLp) ≤ beckmannObj φ (fttLinkFlow A fmid.ofLp) :=
    hmin₂ hfmid_mem
  simp only [smul_eq_mul] at hlt
  linarith

end Beckmann

/-! ### 2. Network Automatic Differentiation Chain Rule (Section 2.6, `main.tex` lines 651–664) -/

section NetworkAD

/-- Diagonal link-performance Jacobian matrix `(∂t_L / ∂f_L)(f_L)` for BPR link travel times
(`\eqref{eq:diag-link-performance}`, `main.tex` line 654): diagonal entries
`t₀ ℓ * α * β / C ℓ * (fL ℓ / C ℓ) ^ (β - 1)`. -/
noncomputable def bprLinkJacobian {L : Type*} [DecidableEq L]
    (t₀ C : L → ℝ) (α β : ℝ) (fL : L → ℝ) : Matrix L L ℝ :=
  Matrix.diagonal fun ℓ ↦ t₀ ℓ * α * β * (1 / C ℓ) * (fL ℓ / C ℓ) ^ (β - 1)

theorem bprLinkJacobian_def {L : Type*} [DecidableEq L]
    (t₀ C : L → ℝ) (α β : ℝ) (fL : L → ℝ) :
    bprLinkJacobian t₀ C α β fL =
      Matrix.diagonal fun ℓ ↦ t₀ ℓ * α * β * (1 / C ℓ) * (fL ℓ / C ℓ) ^ (β - 1) := rfl

/-- Differentiability of scalar BPR travel time at `f ≥ 0` (when `f > 0` or `β ≥ 1`) with
exact derivative `t₀ * α * β * (1 / C) * (f / C) ^ (β - 1)`. -/
theorem hasDerivAt_bprTravelTime {t₀ α β C f : ℝ} (hC : 0 < C)
    (hreg : 0 < f ∨ 1 ≤ β) :
    HasDerivAt (bprTravelTime t₀ α β C) (t₀ * α * β * (1 / C) * (f / C) ^ (β - 1)) f := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / C) (1 / C) f := (hasDerivAt_id f).div_const C
  have hpow : HasDerivAt (fun x : ℝ ↦ (x / C) ^ β)
      ((1 / C) * β * (f / C) ^ (β - 1)) f := by
    refine hdiv.rpow_const (p := β) ?_
    rcases hreg with hf | hβ
    · exact Or.inl (div_pos hf hC).ne'
    · exact Or.inr hβ
  have hmul := ((hasDerivAt_const f (1 : ℝ)).add (hpow.const_mul α)).const_mul t₀
  convert hmul using 1 <;> [ext x; ring]
  simp [bprTravelTime_def]

/-- Fréchet derivative of vectorized `bprLinkTimes t₀ C α β` at `fL` equals the continuous linear
map induced by the diagonal Jacobian matrix `bprLinkJacobian t₀ C α β fL`. -/
theorem hasFDerivAt_bprLinkTimes {L : Type*} [Fintype L] [DecidableEq L]
    (t₀ C : L → ℝ) (α β : ℝ) (hC : ∀ ℓ, 0 < C ℓ)
    (fL : L → ℝ) (hreg : ∀ ℓ, 0 < fL ℓ ∨ 1 ≤ β) :
    HasFDerivAt (bprLinkTimes t₀ C α β)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (bprLinkJacobian t₀ C α β fL))) fL := by
  have hcomp (ℓ : L) :
      HasFDerivAt (fun x : L → ℝ ↦ bprTravelTime (t₀ ℓ) α β (C ℓ) (x ℓ))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (t₀ ℓ * α * β * (1 / C ℓ) * (fL ℓ / C ℓ) ^ (β - 1))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ)) fL := by
    have hd : HasFDerivAt (bprTravelTime (t₀ ℓ) α β (C ℓ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (t₀ ℓ * α * β * (1 / C ℓ) * (fL ℓ / C ℓ) ^ (β - 1))) (fL ℓ) :=
      (hasDerivAt_bprTravelTime (t₀ := t₀ ℓ) (α := α) (β := β) (hC ℓ) (hreg ℓ)).hasFDerivAt
    have hp : HasFDerivAt (fun x : L → ℝ ↦ x ℓ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ) fL :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ).hasFDerivAt
    exact HasFDerivAt.comp (g := bprTravelTime (t₀ ℓ) α β (C ℓ)) fL hd hp
  have hpi : HasFDerivAt (bprLinkTimes t₀ C α β)
      (ContinuousLinearMap.pi fun ℓ ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (t₀ ℓ * α * β * (1 / C ℓ) * (fL ℓ / C ℓ) ^ (β - 1))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ)) fL :=
    hasFDerivAt_pi.2 hcomp
  have heq :
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (bprLinkJacobian t₀ C α β fL)) =
        ContinuousLinearMap.pi fun ℓ ↦
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (t₀ ℓ * α * β * (1 / C ℓ) * (fL ℓ / C ℓ) ^ (β - 1))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ ℝ) ℓ) := by
    ext v ℓ
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, bprLinkJacobian_def,
      Matrix.mulVec_diagonal, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rwa [heq]

/-- **Network Automatic Differentiation Chain Rule (`main.tex` line 663)**:
If the link performance map `φ : (L → ℝ) → (L → ℝ)` has Fréchet derivative `J_φ` at
`f_L = Aᵀ *ᵥ fttPathFlow B f_OD`, then `fttForwardBackward A B φ` has overall Jacobian matrix
`B * A * J_φ * Aᵀ * Bᵀ` at `f_OD`. -/
theorem hasFDerivAt_fttForwardBackward {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (B : Matrix ι P ℝ) (φ : (L → ℝ) → (L → ℝ)) (fOD : ι → ℝ)
    (Jφ : Matrix L L ℝ)
    (hφ : HasFDerivAt φ (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ))
      (fttLinkFlow A (fttPathFlow B fOD))) :
    HasFDerivAt (fttForwardBackward A B φ)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (B * A * Jφ * Aᵀ * Bᵀ))) fOD := by
  let L_ODP : (ι → ℝ) →L[ℝ] (P → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Bᵀ)
  let L_PL : (P → ℝ) →L[ℝ] (L → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Aᵀ)
  let L_LP : (L → ℝ) →L[ℝ] (P → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  let L_POD : (P → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin B)
  have hcomp : HasFDerivAt (fun x ↦ L_POD (L_LP (φ (L_PL (L_ODP x)))))
      (L_POD.comp (L_LP.comp ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ)).comp
        (L_PL.comp L_ODP)))) fOD :=
    L_POD.hasFDerivAt.comp _ (L_LP.hasFDerivAt.comp _ (hφ.comp fOD
      (L_PL.hasFDerivAt.comp fOD L_ODP.hasFDerivAt)))
  have hfun : (fun x ↦ L_POD (L_LP (φ (L_PL (L_ODP x))))) = fttForwardBackward A B φ := by
    ext x k
    rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v k
  simp [L_ODP, L_PL, L_LP, L_POD, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- End-to-end BPR Jacobian formula (`main.tex` lines 651–664):
`∂(fttForwardBackward A B (bprLinkTimes t₀ C α β)) / ∂f_OD = B * A * bprLinkJacobian * Aᵀ * Bᵀ`. -/
theorem hasFDerivAt_fttForwardBackward_bpr {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    [DecidableEq L] (A : Matrix P L ℝ) (B : Matrix ι P ℝ) (t₀ C : L → ℝ) (α β : ℝ)
    (hC : ∀ ℓ, 0 < C ℓ) (fOD : ι → ℝ)
    (hreg : ∀ ℓ, 0 < fttLinkFlow A (fttPathFlow B fOD) ℓ ∨ 1 ≤ β) :
    HasFDerivAt (fttForwardBackward A B (bprLinkTimes t₀ C α β))
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin
          (B * A * bprLinkJacobian t₀ C α β (fttLinkFlow A (fttPathFlow B fOD)) * Aᵀ * Bᵀ)))
      fOD :=
  hasFDerivAt_fttForwardBackward A B (bprLinkTimes t₀ C α β) fOD
    (bprLinkJacobian t₀ C α β (fttLinkFlow A (fttPathFlow B fOD)))
    (hasFDerivAt_bprLinkTimes t₀ C α β hC (fttLinkFlow A (fttPathFlow B fOD)) hreg)

end NetworkAD

/-! ### 3. Appendix B: Method of Adjoints and KKT Backpropagation (Eqs. (B.5)–(B.11)) -/

section AdjointKKT

/-- Adjoint variable `p₃ = ∇_{t_P} Z` at the output path-time layer (eq. (B.9a)). -/
def fttAdjointP3 {P : Type*} (g_tP : P → ℝ) : P → ℝ := g_tP

theorem fttAdjointP3_def {P : Type*} (g_tP : P → ℝ) : fttAdjointP3 g_tP = g_tP := rfl

/-- Adjoint variable `p₂ = ∇_{t_L} Z + Aᵀ p₃` at the link-time layer (eq. (B.9b)). -/
def fttAdjointP2 {P L : Type*} [Fintype P] (A : Matrix P L ℝ) (g_tL : L → ℝ) (g_tP : P → ℝ) :
    L → ℝ :=
  g_tL + Aᵀ *ᵥ fttAdjointP3 g_tP

theorem fttAdjointP2_def {P L : Type*} [Fintype P] (A : Matrix P L ℝ) (g_tL : L → ℝ)
    (g_tP : P → ℝ) :
    fttAdjointP2 A g_tL g_tP = g_tL + Aᵀ *ᵥ fttAdjointP3 g_tP := rfl

/-- Adjoint variable `p₁ = ∇_{f_L} Z + J_φᵀ p₂` at the link-flow layer (eq. (B.9c)). -/
def fttAdjointP1 {P L : Type*} [Fintype P] [Fintype L] (A : Matrix P L ℝ) (Jφ : Matrix L L ℝ)
    (g_fL g_tL : L → ℝ) (g_tP : P → ℝ) : L → ℝ :=
  g_fL + Jφᵀ *ᵥ fttAdjointP2 A g_tL g_tP

theorem fttAdjointP1_def {P L : Type*} [Fintype P] [Fintype L] (A : Matrix P L ℝ)
    (Jφ : Matrix L L ℝ) (g_fL g_tL : L → ℝ) (g_tP : P → ℝ) :
    fttAdjointP1 A Jφ g_fL g_tL g_tP = g_fL + Jφᵀ *ᵥ fttAdjointP2 A g_tL g_tP := rfl

/-- Lagrangian gradient with respect to path flows `A p₁ - (B^I)ᵀ λ + μ` (eq. (B.10)). -/
def fttAdjointGradFP {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (BI : Matrix ι P ℝ) (Jφ : Matrix L L ℝ)
    (g_fL g_tL : L → ℝ) (g_tP : P → ℝ) (lam : ι → ℝ) (mu : P → ℝ) : P → ℝ :=
  A *ᵥ fttAdjointP1 A Jφ g_fL g_tL g_tP - BIᵀ *ᵥ lam + mu

theorem fttAdjointGradFP_def {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (BI : Matrix ι P ℝ) (Jφ : Matrix L L ℝ)
    (g_fL g_tL : L → ℝ) (g_tP : P → ℝ) (lam : ι → ℝ) (mu : P → ℝ) :
    fttAdjointGradFP A BI Jφ g_fL g_tL g_tP lam mu =
      A *ᵥ fttAdjointP1 A Jφ g_fL g_tL g_tP - BIᵀ *ᵥ lam + mu := rfl

/-- Explicit closed-form chain-rule expansion `(B.11)` matching the backward adjoint recursion:
`A *ᵥ (g_fL + J_φᵀ *ᵥ (g_tL + Aᵀ *ᵥ g_tP)) = A g_fL + A J_φᵀ g_tL + A J_φᵀ Aᵀ g_tP`. -/
theorem ftt_adjoint_chain_rule_eq {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (Jφ : Matrix L L ℝ) (g_fL g_tL : L → ℝ) (g_tP : P → ℝ) :
    A *ᵥ fttAdjointP1 A Jφ g_fL g_tL g_tP =
      A *ᵥ g_fL + (A * Jφᵀ) *ᵥ g_tL + (A * Jφᵀ * Aᵀ) *ᵥ g_tP := by
  simp only [fttAdjointP1, fttAdjointP2, fttAdjointP3, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]
  abel

/-- KKT stationarity equivalence for Appendix B `(B.7a)`–`(B.7d)` and `(B.9a)`–`(B.10)`. -/
theorem fttKKT_stationarity_iff_adjoint {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (BI : Matrix ι P ℝ) (Jφ : Matrix L L ℝ)
    (g_fL g_tL : L → ℝ) (g_tP : P → ℝ) (p₁ p₂ : L → ℝ) (p₃ : P → ℝ)
    (lam : ι → ℝ) (mu : P → ℝ) :
    (g_fL - p₁ + Jφᵀ *ᵥ p₂ = 0 ∧
     g_tL - p₂ + Aᵀ *ᵥ p₃ = 0 ∧
     g_tP - p₃ = 0 ∧
     A *ᵥ p₁ - BIᵀ *ᵥ lam + mu = 0) ↔
    (p₃ = fttAdjointP3 g_tP ∧
     p₂ = fttAdjointP2 A g_tL g_tP ∧
     p₁ = fttAdjointP1 A Jφ g_fL g_tL g_tP ∧
     fttAdjointGradFP A BI Jφ g_fL g_tL g_tP lam mu = 0) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hp3 : p₃ = fttAdjointP3 g_tP := (sub_eq_zero.mp h3).symm
    have hp2 : p₂ = fttAdjointP2 A g_tL g_tP := by
      rw [fttAdjointP2, ← hp3]
      ext ℓ
      have hℓ := congr_fun h2 ℓ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hℓ ⊢
      linarith
    have hp1 : p₁ = fttAdjointP1 A Jφ g_fL g_tL g_tP := by
      rw [fttAdjointP1, ← hp2]
      ext ℓ
      have hℓ := congr_fun h1 ℓ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hℓ ⊢
      linarith
    refine ⟨hp3, hp2, hp1, ?_⟩
    rw [fttAdjointGradFP, ← hp1]
    exact h4
  · rintro ⟨rfl, rfl, rfl, h4⟩
    refine ⟨?_, ?_, ?_, h4⟩ <;> ext i <;>
      simp [fttAdjointP1, fttAdjointP2, fttAdjointP3]

/-- Continuous linear functional `v ↦ ∑ i, g i * v i` on `ι → ℝ`. -/
noncomputable def fttDotCLM {ι : Type*} [Fintype ι] (g : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ i : ι, g i * v i
      map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }

@[simp]
theorem fttDotCLM_apply {ι : Type*} [Fintype ι] (g v : ι → ℝ) :
    fttDotCLM g v = ∑ i : ι, g i * v i := rfl

/-- Reduced `Optimization.NonlinearProgram` representing `(B.5a)`–`(B.5f)` on
`EuclideanSpace ℝ P` after substituting `f_L = Aᵀ f_P`, `t_L = φ(f_L)`, `t_P = A t_L`. -/
noncomputable def fttReducedNLP {ι P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (BI : Matrix ι P ℝ) (fOD : ι → ℝ) (φ : (L → ℝ) → (L → ℝ))
    (Z : (L → ℝ) → (L → ℝ) → (P → ℝ) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ P) ι P where
  obj x :=
    let fP : P → ℝ := x.ofLp
    let fL := fttLinkFlow A fP
    let tL := φ fL
    let tP := fttPathTime A tL
    Z fL tL tP
  eqCon k x := (BI *ᵥ x.ofLp) k - fOD k
  ineqCon p x := x.ofLp p

theorem fttReducedNLP_def {ι P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (BI : Matrix ι P ℝ) (fOD : ι → ℝ) (φ : (L → ℝ) → (L → ℝ))
    (Z : (L → ℝ) → (L → ℝ) → (P → ℝ) → ℝ) :
    fttReducedNLP A BI fOD φ Z =
      { obj := fun x ↦
          let fP : P → ℝ := x.ofLp
          let fL := fttLinkFlow A fP
          let tL := φ fL
          let tP := fttPathTime A tL
          Z fL tL tP
        eqCon := fun k x ↦ (BI *ᵥ x.ofLp) k - fOD k
        ineqCon := fun p x ↦ x.ofLp p } := rfl

private lemma innerSL_toLp_apply {P : Type*} [Fintype P] (a : P → ℝ)
    (v : EuclideanSpace ℝ P) :
    innerSL ℝ (WithLp.toLp 2 a) v = ∑ p : P, a p * v.ofLp p := by
  change inner ℝ (WithLp.toLp 2 a) v = ∑ p : P, a p * v.ofLp p
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Exact Fréchet derivative of `(fttReducedNLP A BI fOD φ Z).obj` via the backward adjoint pass
`A *ᵥ fttAdjointP1 A Jφ g_fL g_tL g_tP`, matching `(B.11)`. -/
theorem hasFDerivAt_fttReducedNLP_obj {ι P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (BI : Matrix ι P ℝ) (fOD : ι → ℝ) (φ : (L → ℝ) → (L → ℝ))
    (Z : (L → ℝ) → (L → ℝ) → (P → ℝ) → ℝ)
    (x : EuclideanSpace ℝ P) (Jφ : Matrix L L ℝ)
    (g_fL g_tL : L → ℝ) (g_tP : P → ℝ)
    (hφ : HasFDerivAt φ (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ))
      (fttLinkFlow A x.ofLp))
    (hZ : HasFDerivAt (fun u : (L → ℝ) × (L → ℝ) × (P → ℝ) ↦ Z u.1 u.2.1 u.2.2)
      ((fttDotCLM g_fL).comp (ContinuousLinearMap.fst ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))) +
        ((fttDotCLM g_tL).comp
          ((ContinuousLinearMap.fst ℝ (L → ℝ) (P → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))))) +
        ((fttDotCLM g_tP).comp
          ((ContinuousLinearMap.snd ℝ (L → ℝ) (P → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))))))
      (fttLinkFlow A x.ofLp, φ (fttLinkFlow A x.ofLp),
        fttPathTime A (φ (fttLinkFlow A x.ofLp)))) :
    HasFDerivAt (fttReducedNLP A BI fOD φ Z).obj
      (innerSL ℝ (WithLp.toLp 2 (A *ᵥ fttAdjointP1 A Jφ g_fL g_tL g_tP))) x := by
  let L_ofLp : EuclideanSpace ℝ P →L[ℝ] (P → ℝ) :=
    { toFun := fun y ↦ y.ofLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (EuclideanSpace.equiv P ℝ).continuous }
  let L_PL : (P → ℝ) →L[ℝ] (L → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Aᵀ)
  let L_LP : (L → ℝ) →L[ℝ] (P → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hfL : HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ fttLinkFlow A y.ofLp)
      (L_PL.comp L_ofLp) x :=
    L_PL.hasFDerivAt.comp x L_ofLp.hasFDerivAt
  have htL : HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ φ (fttLinkFlow A y.ofLp))
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ)).comp (L_PL.comp L_ofLp)) x :=
    hφ.comp x hfL
  have htP : HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ fttPathTime A (φ (fttLinkFlow A y.ofLp)))
      (L_LP.comp ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ)).comp
        (L_PL.comp L_ofLp))) x :=
    L_LP.hasFDerivAt.comp x htL
  have htriple : HasFDerivAt
      (fun y : EuclideanSpace ℝ P ↦
        (fttLinkFlow A y.ofLp, φ (fttLinkFlow A y.ofLp), fttPathTime A (φ (fttLinkFlow A y.ofLp))))
      ((L_PL.comp L_ofLp).prod
        (((LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ)).comp (L_PL.comp L_ofLp)).prod
          (L_LP.comp ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ)).comp
            (L_PL.comp L_ofLp))))) x :=
    hfL.prodMk (htL.prodMk htP)
  have hcomp := hZ.comp x htriple
  change HasFDerivAt (fttReducedNLP A BI fOD φ Z).obj _ x at hcomp
  have heq :
      innerSL ℝ (WithLp.toLp 2 (A *ᵥ fttAdjointP1 A Jφ g_fL g_tL g_tP)) =
        ((fttDotCLM g_fL).comp (ContinuousLinearMap.fst ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))) +
          ((fttDotCLM g_tL).comp
            ((ContinuousLinearMap.fst ℝ (L → ℝ) (P → ℝ)).comp
              (ContinuousLinearMap.snd ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))))) +
          ((fttDotCLM g_tP).comp
            ((ContinuousLinearMap.snd ℝ (L → ℝ) (P → ℝ)).comp
              (ContinuousLinearMap.snd ℝ (L → ℝ) ((L → ℝ) × (P → ℝ)))))) ∘L
          ((L_PL.comp L_ofLp).prod
            (((LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ)).comp
              (L_PL.comp L_ofLp)).prod
              (L_LP.comp ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ)).comp
                (L_PL.comp L_ofLp))))) := by
    ext v
    rw [innerSL_toLp_apply]
    change (A *ᵥ fttAdjointP1 A Jφ g_fL g_tL g_tP) ⬝ᵥ v.ofLp =
      g_fL ⬝ᵥ (Aᵀ *ᵥ v.ofLp) + g_tL ⬝ᵥ (Jφ *ᵥ (Aᵀ *ᵥ v.ofLp)) +
        g_tP ⬝ᵥ (A *ᵥ (Jφ *ᵥ (Aᵀ *ᵥ v.ofLp)))
    rw [ftt_adjoint_chain_rule_eq, add_dotProduct, add_dotProduct,
      dotProduct_comm _ v.ofLp, dotProduct_comm _ v.ofLp, dotProduct_comm _ v.ofLp,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      dotProduct_comm _ g_fL, dotProduct_comm _ g_tL, dotProduct_comm _ g_tP]
  rwa [heq]

/-- Equivalence between `Optimization.NonlinearProgram.IsKKTPoint` of `fttReducedNLP` and
primal feasibility `B^I fP = fOD`, `fP ≥ 0`, dual sign `mu ≤ 0`, complementarity `mu_p * fP_p = 0`,
and KKT stationarity `fttAdjointGradFP ... = 0`. -/
theorem fttReducedNLP_isKKTPoint_iff {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (BI : Matrix ι P ℝ) (fOD : ι → ℝ) (φ : (L → ℝ) → (L → ℝ))
    (Z : (L → ℝ) → (L → ℝ) → (P → ℝ) → ℝ)
    (x : EuclideanSpace ℝ P) (Jφ : Matrix L L ℝ)
    (g_fL g_tL : L → ℝ) (g_tP : P → ℝ)
    (hφ : HasFDerivAt φ (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Jφ))
      (fttLinkFlow A x.ofLp))
    (hZ : HasFDerivAt (fun u : (L → ℝ) × (L → ℝ) × (P → ℝ) ↦ Z u.1 u.2.1 u.2.2)
      ((fttDotCLM g_fL).comp (ContinuousLinearMap.fst ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))) +
        ((fttDotCLM g_tL).comp
          ((ContinuousLinearMap.fst ℝ (L → ℝ) (P → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))))) +
        ((fttDotCLM g_tP).comp
          ((ContinuousLinearMap.snd ℝ (L → ℝ) (P → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (L → ℝ) ((L → ℝ) × (P → ℝ))))))
      (fttLinkFlow A x.ofLp, φ (fttLinkFlow A x.ofLp),
        fttPathTime A (φ (fttLinkFlow A x.ofLp))))
    (lam : ι → ℝ) (mu : P → ℝ) :
    (fttReducedNLP A BI fOD φ Z).IsKKTPoint x lam (-mu) ↔
      (BI *ᵥ x.ofLp = fOD ∧ (∀ p, 0 ≤ x.ofLp p) ∧ (∀ p, mu p ≤ 0) ∧
        (∀ p, mu p * x.ofLp p = 0) ∧
        fttAdjointGradFP A BI Jφ g_fL g_tL g_tP lam mu = 0) := by
  classical
  have hf_obj := (hasFDerivAt_fttReducedNLP_obj A BI fOD φ Z x Jφ g_fL g_tL g_tP hφ hZ).fderiv
  have hf_eq : ∀ k : ι,
      fderiv ℝ (fun y : EuclideanSpace ℝ P ↦ (BI *ᵥ y.ofLp) k - fOD k) x =
        innerSL ℝ (WithLp.toLp 2 (BI k)) := by
    intro k
    let L_eq : EuclideanSpace ℝ P →L[ℝ] ℝ :=
      { toFun := fun y ↦ ∑ p : P, BI k p * y.ofLp p
        map_add' := fun u v ↦ by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        cont := by fun_prop }
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ (BI *ᵥ y.ofLp) k - fOD k) L_eq x := by
      simpa [L_eq, Matrix.mulVec, dotProduct] using L_eq.hasFDerivAt.sub_const (fOD k)
    rw [hd.fderiv]
    ext v
    rw [innerSL_toLp_apply]
    rfl
  have hf_ineq : ∀ p : P,
      fderiv ℝ (fun y : EuclideanSpace ℝ P ↦ y.ofLp p) x =
        EuclideanSpace.proj (𝕜 := ℝ) p := fun p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.fderiv
  rw [Optimization.NonlinearProgram.isKKTPoint_iff]
  simp only [Optimization.NonlinearProgram.isFeasible_iff, fttReducedNLP, Pi.neg_apply,
    neg_nonneg, neg_mul, neg_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨⟨heq, hineq⟩, hmu, hcs, hstat⟩
    refine ⟨funext heq, hineq, hmu, hcs, ?_⟩
    ext p
    let ep : EuclideanSpace ℝ P := WithLp.toLp 2 (Pi.single p (1 : ℝ))
    have hp := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ P) ↦ L ep) hstat
    change (fderiv ℝ (fttReducedNLP A BI fOD φ Z).obj x -
      ∑ k : ι, lam k • fderiv ℝ (fun y : EuclideanSpace ℝ P ↦ (BI *ᵥ y.ofLp) k - fOD k) x) ep =
      (∑ j : P, (-mu j) • fderiv ℝ (fun y : EuclideanSpace ℝ P ↦ y.ofLp j) x) ep at hp
    rw [hf_obj] at hp
    have hep_dot : ∀ g : P → ℝ, ∑ j : P, g j * ep.ofLp j = g p := fun g ↦ by
      simp [ep, Pi.single_apply]
    have hep_proj : ∀ j : P, (EuclideanSpace.proj (𝕜 := ℝ) j) ep = if j = p then 1 else 0 := by
      intro j
      change ep.ofLp j = if j = p then 1 else 0
      simp [ep, Pi.single_apply]
    simp only [hf_eq, hf_ineq] at hp
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, innerSL_toLp_apply, hep_dot,
      hep_proj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.mulVec, dotProduct] at hp
    have hlam_comm : (∑ k : ι, lam k * BI k p) = ∑ k : ι, BI k p * lam k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hlam_comm] at hp
    simp only [fttAdjointGradFP, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    linarith
  · rintro ⟨heq, hineq, hmu, hcs, hstat⟩
    refine ⟨⟨fun k ↦ congr_fun heq k, hineq⟩, hmu, hcs, ?_⟩
    ext v
    have hsum : ∑ p : P, fttAdjointGradFP A BI Jφ g_fL g_tL g_tP lam mu p * v.ofLp p = 0 := by
      simp [hstat]
    change (fderiv ℝ (fttReducedNLP A BI fOD φ Z).obj x -
      ∑ k : ι, lam k • fderiv ℝ (fun y : EuclideanSpace ℝ P ↦ (BI *ᵥ y.ofLp) k - fOD k) x) v =
      (∑ j : P, (-mu j) • fderiv ℝ (fun y : EuclideanSpace ℝ P ↦ y.ofLp j) x) v
    rw [hf_obj]
    simp only [hf_eq, hf_ineq]
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, innerSL_toLp_apply,
      PiLp.proj_apply, Matrix.mulVec, dotProduct]
    simp only [fttAdjointGradFP, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply] at hsum
    have hsplit : (∑ p : P, ((∑ ℓ : L, A p ℓ * fttAdjointP1 A Jφ g_fL g_tL g_tP ℓ -
        ∑ i : ι, BI i p * lam i + mu p) * v.ofLp p)) =
        (∑ p : P, (∑ ℓ : L, A p ℓ * fttAdjointP1 A Jφ g_fL g_tL g_tP ℓ) * v.ofLp p) -
        (∑ p : P, (∑ i : ι, BI i p * lam i) * v.ofLp p) +
        (∑ p : P, mu p * v.ofLp p) := by
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit] at hsum
    have hcomm2 : (∑ p : P, (∑ i : ι, BI i p * lam i) * v.ofLp p) =
        ∑ i : ι, lam i * ∑ p : P, BI i p * v.ofLp p := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hneg_mu : (∑ j : P, -mu j * v.ofLp j) = -(∑ p : P, mu p * v.ofLp p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith

end AdjointKKT

/-! ### 4. Worked-Example Network AD and Beckmann Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete Section 2.6 Jacobian witness on the Section 2.5 6-vertex network (`exampleNetwork`):
with free-flow times `t₀ = ![10, 12, 8]`, capacities `C = ![2500, 3800, 1400]`, BPR parameters
`α = 0.5, β = 1` at `fOD = exampleFOD` (yielding `fL = ![5000, 7600, 1400]`), the diagonal BPR
link Jacobian `bprLinkJacobian` has strictly positive diagonal entries and `fttForwardBackward`
has the exact end-to-end OD-to-OD Jacobian `B * A * J_φ * Aᵀ * Bᵀ`. -/
theorem example_fttForwardBackward_bpr_hasFDerivAt :
    let t₀ : Fin 3 → ℝ := ![10, 12, 8]
    let C : Fin 3 → ℝ := ![2500, 3800, 1400]
    let Jφ := bprLinkJacobian t₀ C (1 / 2) 1 exampleFL
    HasFDerivAt (fttForwardBackward exampleA exampleB (bprLinkTimes t₀ C (1 / 2) 1))
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (exampleB * exampleA * Jφ * exampleAᵀ * exampleBᵀ)))
      exampleFOD := by
  dsimp only
  have hfl : fttLinkFlow exampleA (fttPathFlow exampleB exampleFOD) = exampleFL := by
    rw [example_fttPathFlow]
    exact example_fttLinkFlow
  rw [← hfl]
  refine hasFDerivAt_fttForwardBackward_bpr exampleA exampleB ![10, 12, 8] ![2500, 3800, 1400]
    (1 / 2) 1 (fun ℓ ↦ by fin_cases ℓ <;> norm_num) exampleFOD (fun _ ↦ Or.inr le_rfl)

/-- Convexity and strict convexity witness for `beckmannObj` on the Section 2.5 3-link BPR
network with `t₀ = ![10, 12, 8]`, `C = ![2500, 3800, 1400]`, `α = 0.5`, `β = 1`:
the objective has exact closed form `∑ ℓ, t₀ ℓ * (fL ℓ + (1 / 4) * fL ℓ ^ 2 / C ℓ)` and is
strictly convex on `fL ≥ 0`. -/
theorem example_bpr_beckmann_strictConvex :
    let t₀ : Fin 3 → ℝ := ![10, 12, 8]
    let C : Fin 3 → ℝ := ![2500, 3800, 1400]
    let φ := fun (ℓ : Fin 3) (u : ℝ) ↦ bprTravelTime (t₀ ℓ) (1 / 2) 1 (C ℓ) u
    StrictConvexOn ℝ {fL : Fin 3 → ℝ | ∀ ℓ, 0 ≤ fL ℓ} (beckmannObj φ) := by
  dsimp only
  refine strictConvexOn_beckmannObj (fun ℓ ↦ ?_) (fun ℓ ↦ ?_)
  · refine continuous_const.mul (continuous_const.add (continuous_const.mul ?_))
    simpa [Real.rpow_one] using continuous_id.div_const (![2500, 3800, 1400] ℓ : ℝ)
  · intro x _ y _ hxy
    have ht₀ : (0 : ℝ) < ![10, 12, 8] ℓ := by fin_cases ℓ <;> norm_num
    have hC : (0 : ℝ) < ![2500, 3800, 1400] ℓ := by fin_cases ℓ <;> norm_num
    simp only [bprTravelTime_def, Real.rpow_one]
    have hdiv : x / ![2500, 3800, 1400] ℓ < y / ![2500, 3800, 1400] ℓ :=
      div_lt_div_of_pos_right hxy hC
    nlinarith

/-- Concrete Beckmann / Variational-Inequality / Wardrop equilibrium existence and link-flow
uniqueness witness on the Section 2.5 6-vertex network (`exampleNetwork`) with BPR travel times
`t₀ = ![10, 12, 8]`, `C = ![2500, 3800, 1400]`, `α = 0.5`, `β = 1`, and OD demand `exampleFOD`. -/
theorem example_bpr_wardrop_equilibrium_unique :
    let t₀ : Fin 3 → ℝ := ![10, 12, 8]
    let C : Fin 3 → ℝ := ![2500, 3800, 1400]
    let φ := fun (ℓ : Fin 3) (u : ℝ) ↦ bprTravelTime (t₀ ℓ) (1 / 2) 1 (C ℓ) u
    let K : Set (EuclideanSpace ℝ (Fin 5)) :=
      {q | (∀ p, 0 ≤ q.ofLp p) ∧ odPathIncidence exampleODOf *ᵥ q.ofLp = exampleFOD}
    ∃ fP : EuclideanSpace ℝ (Fin 5),
      fP ∈ K ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin 5) ↦ beckmannObj φ (fttLinkFlow exampleA q.ofLp))
        K fP ∧
      GameTheory.IsVariationalInequalitySol K (fttPathCostOp exampleA φ) fP ∧
      (∀ ⦃p₁ p₂ : Fin 5⦄, exampleODOf p₁ = exampleODOf p₂ → 0 < fP.ofLp p₁ →
        fttPathTime exampleA (fun ℓ ↦ φ ℓ (fttLinkFlow exampleA fP.ofLp ℓ)) p₁ ≤
          fttPathTime exampleA (fun ℓ ↦ φ ℓ (fttLinkFlow exampleA fP.ofLp ℓ)) p₂) ∧
      (∀ fP' ∈ K,
        IsMinOn (fun q : EuclideanSpace ℝ (Fin 5) ↦ beckmannObj φ (fttLinkFlow exampleA q.ofLp))
          K fP' →
        fttLinkFlow exampleA fP'.ofLp = fttLinkFlow exampleA fP.ofLp) := by
  dsimp only
  let t₀ : Fin 3 → ℝ := ![10, 12, 8]
  let C : Fin 3 → ℝ := ![2500, 3800, 1400]
  let φ := fun (ℓ : Fin 3) (u : ℝ) ↦ bprTravelTime (t₀ ℓ) (1 / 2) 1 (C ℓ) u
  have hcont : ∀ ℓ, Continuous (φ ℓ) := fun ℓ ↦ by
    refine continuous_const.mul (continuous_const.add (continuous_const.mul ?_))
    simpa [Real.rpow_one] using continuous_id.div_const (C ℓ)
  have hstrict : ∀ ℓ, StrictMonoOn (φ ℓ) (Set.Ici 0) := by
    intro ℓ x _ y _ hxy
    have ht₀ : (0 : ℝ) < t₀ ℓ := by fin_cases ℓ <;> norm_num [t₀]
    have hC : (0 : ℝ) < C ℓ := by fin_cases ℓ <;> norm_num [C]
    simp only [φ, bprTravelTime_def, Real.rpow_one]
    have hdiv : x / C ℓ < y / C ℓ := div_lt_div_of_pos_right hxy hC
    nlinarith
  have hA : ∀ p ℓ, 0 ≤ exampleA p ℓ := fun p ℓ ↦ by
    rw [exampleA_def]
    fin_cases p <;> fin_cases ℓ <;> simp
  have hfOD : ∀ k, 0 ≤ exampleFOD k := fun k ↦ by
    rw [exampleFOD_def]
    fin_cases k <;> norm_num
  have hact : ∀ k, exampleFOD k ≠ 0 → ∃ p : Fin 5, exampleODOf p = k := by
    intro k _
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨fP, hfP_nn, hfP_cons, hfP_min, hfP_vi, hfP_ue⟩ :=
    exists_beckmann_wardrop_equilibrium exampleODOf exampleA hcont
      (fun ℓ ↦ (hstrict ℓ).monotoneOn) exampleFOD hfOD hact hA
  refine ⟨fP, ⟨hfP_nn, hfP_cons⟩, hfP_min, hfP_vi, hfP_ue, fun fP' hfP'_mem hfP'_min ↦ ?_⟩
  exact eq_linkFlow_of_beckmann_isMinOn_of_strictMono exampleA hcont hstrict
    (convex_feasiblePathFlows exampleODOf exampleFOD)
    (fun q hq ℓ ↦ fttLinkFlow_nonneg hA hq.1 ℓ) hfP'_mem ⟨hfP_nn, hfP_cons⟩ hfP'_min hfP_min

end Witnesses

end Papers.arxiv_2507_02961
