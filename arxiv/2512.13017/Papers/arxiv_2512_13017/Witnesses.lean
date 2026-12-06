module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_13017.HPSRates
public import Papers.arxiv_2512_13017.VRHPSRates
public import Papers.arxiv_2512_13017.VRHPSAggRates
public import Papers.arxiv_2512_13017.NHPSRates
public import Papers.arxiv_2512_13017.NHPSAggRates

/-!
# Intended-Domain Non-Vacuity Witnesses for Hinge-Proximal SGD Methods

Concrete non-degenerate two-dimensional Euclidean instances (`H = EuclideanSpace ℝ (Fin 2)`,
`n = 2` objective components with nonzero gradient variance at `x⋆`, `m = 2` smooth convex
functional constraints combining a non-Lipschitz quadratic unit-disk constraint
`‖x‖ ^ 2 - 1 ≤ 0` and a halfspace constraint `-⟪e₀, x⟫_ℝ ≤ 0`) jointly satisfying Assumptions
`\ref{a1}`, `\ref{slater}`, `\ref{sc}`, `\ref{sig}`, `\ref{gstarbound}`, and `\ref{regular}` of
Rajoriya, Pradhan, and Rajawat, *Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
with Functional Constraints* (`arXiv:2512.13017`), proved under standard Lean axioms. Covers both
componentwise strongly convex objectives (`witnessF`) and aggregate-only strongly convex objectives
whose individual components fail strong convexity (`witnessAggF`).

## Main declarations

* `Papers.arxiv_2512_13017.WitnessPlane`, `Papers.arxiv_2512_13017.witnessE0`,
  `Papers.arxiv_2512_13017.witnessE1`, `Papers.arxiv_2512_13017.witnessF`,
  `Papers.arxiv_2512_13017.witnessDF`, `Papers.arxiv_2512_13017.witnessG`,
  `Papers.arxiv_2512_13017.witnessDG`, `Papers.arxiv_2512_13017.witnessSlaterPt`,
  `Papers.arxiv_2512_13017.witnessOptPt`: non-degenerate 2D benchmark problem data.
* `Papers.arxiv_2512_13017.witnessG_hasLinearRegularity`: explicit verification of linear
  regularity (`HasLinearRegularity witnessG (PMF.uniformFintype (Fin 2)) (1 / 2)`) for the
  unit-disk and halfspace intersection.
* `Papers.arxiv_2512_13017.witness_joint_assumptions_and_rates`: joint satisfiability of all
  assumptions and concrete `O(1 / T + 1 / T ^ 2)` / `O(1 / T ^ 2)` convergence bounds for HPS,
  VR-HPS, and Nested HPS under componentwise strong convexity.
* `Papers.arxiv_2512_13017.witnessAggF`, `Papers.arxiv_2512_13017.witnessAggDF`,
  `Papers.arxiv_2512_13017.witnessAggF_not_componentwise_strongConvexOn`,
  `Papers.arxiv_2512_13017.witnessAggF_aggregate_strongConvexOn`,
  `Papers.arxiv_2512_13017.witnessAgg_joint_assumptions_and_rates`: aggregate-only strongly
  convex 2D benchmark where individual components are convex but not strongly convex, jointly
  instantiating the aggregate-only convergence rates for HPS, VR-HPS, and Nested HPS.
* `Papers.arxiv_2512_13017.witnessNormReg`,
  `Papers.arxiv_2512_13017.witnessNormReg_joint_nhps`: joint N-HPS witness with non-constant
  convex regularizer `h(x) = ‖x‖` violating `h(xTil) ≤ h(y_t)` yet satisfying the adaptive
  convergence rate.
* `Papers.arxiv_2512_13017.witnessNonsmoothF`,
  `Papers.arxiv_2512_13017.witnessNonsmoothDF`,
  `Papers.arxiv_2512_13017.witnessNonsmooth_joint_hps`: genuinely non-smooth 2D witness with
  `h = TauCeti.erealIndicator (Metric.closedBall 0 1)` jointly instantiating
  `hps_nonsmooth_expected_sq_dist_le`.
* `Papers.arxiv_2512_13017.exists_nhps_thm_bstar_sq_counterexample`,
  `Papers.arxiv_2512_13017.nhps_alg3_index_counterexample`: counterexamples documenting
  Theorem `\ref{nhps-thm}` (`B_⋆^2` vs. `2 * B_⋆`) and Algorithm `\ref{algo:NHPS}` (`u_{τ_t}`)
  discrepancies.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Section 2 (`\label{a1}`–`\label{regular}`, lines 335–386), Theorem `\label{hps-thm}` (line 442),
  Theorem `\label{vrhps-thm}` (line 554), Theorem `\label{nhps-thm}` (line 722), Supplementary
  Section C (`\label{nonsmooth}`, lines 1097–1113):
  `witness_joint_assumptions_and_rates`, `witnessAgg_joint_assumptions_and_rates`,
  `witnessNormReg_joint_nhps`, `witnessNonsmooth_joint_hps`.

## Formalization notes

Documents `B_⋆^2` vs. `2 * B_⋆` (`arxiv15.tex:751, 783, 788, 809`) and `u_{τ_t}` (`line 671`)
via `exists_nhps_thm_bstar_sq_counterexample` and `nhps_alg3_index_counterexample`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Concrete 2D Quadratic-Constrained Optimization Instance -/

section WitnessInstance

/-- Ambient two-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`. -/
abbrev WitnessPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- First standard basis vector `e₀ = (1, 0)` in `WitnessPlane`. -/
def witnessE0 : WitnessPlane := EuclideanSpace.single 0 1

/-- Second standard basis vector `e₁ = (0, 1)` in `WitnessPlane`. -/
def witnessE1 : WitnessPlane := EuclideanSpace.single 1 1

/-- Two strongly convex, `2`-smooth objective components on `WitnessPlane`:
`f₀(x) = ‖x + (1 / 2) • e₀ - e₁‖ ^ 2` and `f₁(x) = ‖x + (1 / 2) • e₀ + e₁‖ ^ 2`. -/
def witnessF (i : Fin 2) (x : WitnessPlane) : ℝ :=
  if i.val = 0 then
    ‖x + (1 / 2 : ℝ) • witnessE0 - witnessE1‖ ^ 2
  else
    ‖x + (1 / 2 : ℝ) • witnessE0 + witnessE1‖ ^ 2

/-- Gradients of `witnessF`: `∇f₀(x) = 2 • (x + (1 / 2) • e₀ - e₁)` and
`∇f₁(x) = 2 • (x + (1 / 2) • e₀ + e₁)`. -/
def witnessDF (i : Fin 2) (x : WitnessPlane) : WitnessPlane :=
  if i.val = 0 then
    (2 : ℝ) • (x + (1 / 2 : ℝ) • witnessE0 - witnessE1)
  else
    (2 : ℝ) • (x + (1 / 2 : ℝ) • witnessE0 + witnessE1)

/-- Two smooth convex functional constraints on `WitnessPlane`:
`g₀(x) = ‖x‖ ^ 2 - 1` (unit disk, non-Lipschitz quadratic) and `g₁(x) = -⟪e₀, x⟫_ℝ` (halfspace). -/
def witnessG (j : Fin 2) (x : WitnessPlane) : ℝ :=
  if j.val = 0 then ‖x‖ ^ 2 - 1 else -⟪witnessE0, x⟫_ℝ

/-- Gradients of `witnessG`: `∇g₀(x) = 2 • x` and `∇g₁(x) = -e₀`. -/
def witnessDG (j : Fin 2) (x : WitnessPlane) : WitnessPlane :=
  if j.val = 0 then (2 : ℝ) • x else -witnessE0

/-- Strictly feasible Slater point `xTil = (1 / 2) • e₀` with margin `ν = 1 / 2`. -/
def witnessSlaterPt : WitnessPlane := (1 / 2 : ℝ) • witnessE0

/-- Unique constrained minimizer `x⋆ = 0` of the average objective over `{‖x‖ ≤ 1, ⟪e₀, x⟫ ≥ 0}`. -/
def witnessOptPt : WitnessPlane := 0

private lemma witnessE0_ofLp_zero : witnessE0.ofLp 0 = 1 := by
  simp [witnessE0, EuclideanSpace.single]

private lemma witnessE0_ofLp_one : witnessE0.ofLp 1 = 0 := by
  simp [witnessE0, EuclideanSpace.single]

private lemma witnessE1_ofLp_zero : witnessE1.ofLp 0 = 0 := by
  simp [witnessE1, EuclideanSpace.single]

private lemma witnessE1_ofLp_one : witnessE1.ofLp 1 = 1 := by
  simp [witnessE1, EuclideanSpace.single]

private lemma witnessPlane_norm_sq (x : WitnessPlane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma witnessE0_norm_sq : ‖witnessE0‖ ^ 2 = 1 := by
  rw [witnessPlane_norm_sq]; exact by
    change witnessE0.ofLp 0 ^ 2 + witnessE0.ofLp 1 ^ 2 = 1
    rw [witnessE0_ofLp_zero, witnessE0_ofLp_one]; norm_num

private lemma witnessE1_norm_sq : ‖witnessE1‖ ^ 2 = 1 := by
  rw [witnessPlane_norm_sq]; exact by
    change witnessE1.ofLp 0 ^ 2 + witnessE1.ofLp 1 ^ 2 = 1
    rw [witnessE1_ofLp_zero, witnessE1_ofLp_one]; norm_num

private lemma inner_witnessE0_apply (x : WitnessPlane) : ⟪witnessE0, x⟫_ℝ = x 0 := by
  simp [witnessE0, EuclideanSpace.inner_single_left]

private lemma inner_witnessE0_witnessE1 : ⟪witnessE0, witnessE1⟫_ℝ = 0 := by
  rw [inner_witnessE0_apply]; exact witnessE1_ofLp_zero

private lemma strongConvexOn_norm_sub_sq (c : WitnessPlane) :
    StrongConvexOn univ (2 : ℝ) (fun x : WitnessPlane ↦ ‖x - c‖ ^ 2) := by
  have h0 : StrongConvexOn univ (2 : ℝ) (fun y : WitnessPlane ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2) :=
    TauCeti.strongConvexOn_half_mul_norm_sq 2
  have hshift :
      StrongConvexOn univ (2 : ℝ) (fun x : WitnessPlane ↦ (2 : ℝ) / 2 * ‖x - c‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := h0.2 (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
    have hlin : a • (x - c) + b • (y - c) = (a • x + b • y) - c := by
      calc a • (x - c) + b • (y - c)
          = (a • x + b • y) - (a + b) • c := by rw [smul_sub, smul_sub, add_smul]; abel
        _ = (a • x + b • y) - c := by rw [hab, one_smul]
    have hdiff : (x - c) - (y - c) = x - y := by abel
    dsimp only at h1 ⊢
    rwa [hlin, hdiff] at h1
  convert hshift using 1
  ext x; ring

private lemma hasLipschitzGrad_norm_sub_sq (c : WitnessPlane) :
    TauCeti.HasLipschitzGrad 2 (fun x : WitnessPlane ↦ ‖x - c‖ ^ 2)
      (fun x : WitnessPlane ↦ (2 : ℝ) • (x - c)) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := (((TauCeti.hasLipschitzGrad_half_norm_sq (E := WitnessPlane)).hasFDerivAt
      (x - c)).comp x ((hasFDerivAt_id x).sub_const c)).const_mul (2 : ℝ)
    have hfun : (fun z : WitnessPlane ↦ (2 : ℝ) * (((fun w : WitnessPlane ↦ ‖w‖ ^ 2 / 2) ∘
        fun w : WitnessPlane ↦ id w - c) z)) = fun z : WitnessPlane ↦ ‖z - c‖ ^ 2 := by
      ext z; dsimp; ring
    rw [hfun] at hbase
    refine hbase.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      sub_sub_sub_cancel_right]

private lemma witnessF_zero_eq :
    witnessF 0 = fun x : WitnessPlane ↦ ‖x - (witnessE1 - (1 / 2 : ℝ) • witnessE0)‖ ^ 2 := by
  ext x; dsimp only [witnessF]; simp only [Fin.val_zero, ↓reduceIte]; congr 1; abel_nf

private lemma witnessF_one_eq :
    witnessF 1 = fun x : WitnessPlane ↦ ‖x - (-((1 / 2 : ℝ) • witnessE0) - witnessE1)‖ ^ 2 := by
  ext x; dsimp only [witnessF]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]; congr 1; abel_nf

/-- Every component `witnessF i` is `2`-strongly convex on `Set.univ`. -/
theorem witnessF_strongConvexOn (i : Fin 2) :
    StrongConvexOn univ (2 : ℝ) (witnessF i) := by
  fin_cases i
  · change StrongConvexOn univ (2 : ℝ) (witnessF 0)
    rw [witnessF_zero_eq]; exact strongConvexOn_norm_sub_sq _
  · change StrongConvexOn univ (2 : ℝ) (witnessF 1)
    rw [witnessF_one_eq]; exact strongConvexOn_norm_sub_sq _

/-- Every component `witnessF i` has `2`-Lipschitz gradient `witnessDF i`. -/
theorem witnessF_hasLipschitzGrad (i : Fin 2) :
    TauCeti.HasLipschitzGrad 2 (witnessF i) (witnessDF i) := by
  fin_cases i
  · change TauCeti.HasLipschitzGrad 2 (witnessF 0) (witnessDF 0)
    have heq2 : witnessDF 0 =
        fun x : WitnessPlane ↦ (2 : ℝ) • (x - (witnessE1 - (1 / 2 : ℝ) • witnessE0)) := by
      ext x k; fin_cases k <;>
        simp [witnessDF, Fin.zero_eta, Fin.mk_one, witnessE0_ofLp_zero, witnessE0_ofLp_one,
          witnessE1_ofLp_zero, witnessE1_ofLp_one]
    rw [witnessF_zero_eq, heq2]; exact hasLipschitzGrad_norm_sub_sq _
  · change TauCeti.HasLipschitzGrad 2 (witnessF 1) (witnessDF 1)
    have heq2 : witnessDF 1 =
        fun x : WitnessPlane ↦ (2 : ℝ) • (x - (-((1 / 2 : ℝ) • witnessE0) - witnessE1)) := by
      ext x k; fin_cases k <;>
        simp [witnessDF, Fin.zero_eta, Fin.mk_one, witnessE0_ofLp_zero, witnessE0_ofLp_one,
          witnessE1_ofLp_zero, witnessE1_ofLp_one] <;> ring
    rw [witnessF_one_eq, heq2]; exact hasLipschitzGrad_norm_sub_sq _

/-- Every constraint `witnessG j` is convex on `Set.univ`. -/
theorem witnessG_convexOn (j : Fin 2) :
    ConvexOn ℝ univ (witnessG j) := by
  fin_cases j
  · change ConvexOn ℝ univ (witnessG 0)
    have hsc : StrongConvexOn univ (2 : ℝ) (fun x : WitnessPlane ↦ (2 : ℝ) / 2 * ‖x‖ ^ 2) :=
      TauCeti.strongConvexOn_half_mul_norm_sq 2
    have hconv : ConvexOn ℝ univ (fun x : WitnessPlane ↦ ‖x‖ ^ 2) := by
      convert strongConvexOn_zero.1 (hsc.mono (by norm_num)) using 1
      ext x; ring
    have heq : witnessG 0 = (fun x : WitnessPlane ↦ ‖x‖ ^ 2) - fun _ ↦ (1 : ℝ) := by
      ext x; simp [witnessG]
    rw [heq]; exact hconv.sub (concaveOn_const 1 convex_univ)
  · change ConvexOn ℝ univ (witnessG 1)
    have heq : witnessG 1 = fun x : WitnessPlane ↦ (-(innerSL ℝ witnessE0)).toLinearMap x := by
      ext x; simp [witnessG]
    rw [heq]; exact (-(innerSL ℝ witnessE0)).toLinearMap.convexOn convex_univ

/-- Every constraint `witnessG j` has `2`-Lipschitz gradient `witnessDG j`. -/
theorem witnessG_hasLipschitzGrad (j : Fin 2) :
    TauCeti.HasLipschitzGrad 2 (witnessG j) (witnessDG j) := by
  fin_cases j
  · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hbase := (((TauCeti.hasLipschitzGrad_half_norm_sq (E := WitnessPlane)).hasFDerivAt
        x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      have hfun : (fun z : WitnessPlane ↦ (2 : ℝ) * (‖z‖ ^ 2 / 2) - 1) = witnessG 0 := by
        ext z; simp [witnessG]; ring
      rw [hfun] at hbase
      refine hbase.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [witnessDG, innerSL_apply_apply]
    · simp only [witnessDG, ↓reduceIte, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_rfl
  · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · let L : WitnessPlane →L[ℝ] ℝ := -(innerSL ℝ witnessE0)
      have hd : HasFDerivAt (witnessG 1) L x := by
        have heq : witnessG 1 = fun z : WitnessPlane ↦ L z := by
          ext z; simp [witnessG, L, innerSL_apply_apply]
        rw [heq]; exact L.hasFDerivAt
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [witnessDG, L, innerSL_apply_apply]
    · simp [witnessDG]

/-- Slater's condition holds at `witnessSlaterPt` with strict margin `ν = 1 / 2`. -/
theorem witnessSlaterPt_slater :
    ∀ j : Fin 2, witnessG j witnessSlaterPt ≤ -(1 / 2 : ℝ) := by
  intro j
  fin_cases j
  · simp only [witnessG, ↓reduceIte, witnessSlaterPt, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, witnessE0_norm_sq]
    norm_num
  · dsimp only
    simp only [witnessG, one_ne_zero, ↓reduceIte, witnessSlaterPt,
      real_inner_smul_right, inner_witnessE0_apply]
    change -((1 / 2 : ℝ) * witnessE0.ofLp 0) ≤ -(1 / 2 : ℝ)
    rw [witnessE0_ofLp_zero]; norm_num

/-- `witnessOptPt = 0` is feasible and minimizes the uniform average objective over
`feasibleSet`. -/
theorem witnessOptPt_isMinOn :
    witnessOptPt ∈ feasibleSet witnessG ∧
      IsMinOn (constrainedObj (fun z ↦ ∑ i : Fin 2, (PMF.uniformFintype (Fin 2) i).toReal *
        witnessF i z) (fun _ ↦ (0 : EReal))) (feasibleSet witnessG) witnessOptPt := by
  refine ⟨mem_feasibleSet_iff.2 fun j ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases j <;> simp [witnessG, witnessOptPt]
  · have hx0 : 0 ≤ x 0 := by
      have h := mem_feasibleSet_iff.1 hx 1
      simp only [witnessG, Fin.val_one, one_ne_zero, ↓reduceIte, inner_witnessE0_apply,
        Left.neg_nonpos_iff] at h
      exact h
    simp only [Set.mem_ofPred_eq, constrainedObj_def, Fin.sum_univ_two,
      uniformFintype_fin_apply_toReal, Nat.cast_ofNat, witnessOptPt, add_zero,
      EReal.coe_le_coe_iff]
    have h0 : witnessF 0 0 + witnessF 1 0 = 5 / 2 := by
      have hsub : ‖(1 / 2 : ℝ) • witnessE0 - witnessE1‖ ^ 2 = 5 / 4 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          mul_pow, witnessE0_norm_sq, witnessE1_norm_sq, real_inner_smul_left,
          inner_witnessE0_witnessE1]
        norm_num
      have hadd : ‖(1 / 2 : ℝ) • witnessE0 + witnessE1‖ ^ 2 = 5 / 4 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          mul_pow, witnessE0_norm_sq, witnessE1_norm_sq, real_inner_smul_left,
          inner_witnessE0_witnessE1]
        norm_num
      simp only [witnessF, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, zero_add]
      linarith
    have hx_val : witnessF 0 x + witnessF 1 x = 2 * (x 0 + 1 / 2) ^ 2 + 2 * x 1 ^ 2 + 2 := by
      have h1 : ‖x + (1 / 2 : ℝ) • witnessE0 - witnessE1‖ ^ 2 =
          (x 0 + 1 / 2) ^ 2 + (x 1 - 1) ^ 2 := by
        rw [witnessPlane_norm_sq]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, witnessE0_ofLp_zero, witnessE0_ofLp_one,
          witnessE1_ofLp_zero, witnessE1_ofLp_one]
        ring
      have h2 : ‖x + (1 / 2 : ℝ) • witnessE0 + witnessE1‖ ^ 2 =
          (x 0 + 1 / 2) ^ 2 + (x 1 + 1) ^ 2 := by
        rw [witnessPlane_norm_sq]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          witnessE0_ofLp_zero, witnessE0_ofLp_one, witnessE1_ofLp_zero, witnessE1_ofLp_one]
        ring
      simp only [witnessF, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      linarith
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Linear regularity holds on `WitnessPlane` with constant `r = 1 / 2 > 0` for the uniform
distribution on `witnessG`. -/
theorem witnessG_hasLinearRegularity :
    HasLinearRegularity witnessG (PMF.uniformFintype (Fin 2)) (1 / 2 : ℝ) := by
  intro x
  have hX_ne : (feasibleSet witnessG).Nonempty := ⟨witnessOptPt, witnessOptPt_isMinOn.1⟩
  have hX_conv : Convex ℝ (feasibleSet witnessG) := convex_feasibleSet witnessG_convexOn
  have hX_closed : IsClosed (feasibleSet witnessG) :=
    isClosed_feasibleSet fun j ↦ (witnessG_hasLipschitzGrad j).continuous
  let p₀ := Optimization.convexProj (constraintFeasibleSet witnessG 0) x
  let p₁ := Optimization.convexProj (constraintFeasibleSet witnessG 1) x
  let pX := Optimization.convexProj (feasibleSet witnessG) x
  let u : WitnessPlane := max (x 0) 0 • witnessE0 + x 1 • witnessE1
  have hu0 : u 0 = max (x 0) 0 := by
    simp [u, witnessE0_ofLp_zero, witnessE1_ofLp_zero]
  have hu1 : u 1 = x 1 := by
    simp [u, witnessE0_ofLp_one, witnessE1_ofLp_one]
  have hu_mem1 : u ∈ constraintFeasibleSet witnessG 1 := by
    rw [mem_constraintFeasibleSet_iff]
    simp only [witnessG, Fin.val_one, one_ne_zero, ↓reduceIte, inner_witnessE0_apply, hu0,
      Left.neg_nonpos_iff]
    exact le_max_right _ _
  have hxu_norm_sq : ‖x - u‖ ^ 2 = (min (x 0) 0) ^ 2 := by
    rw [witnessPlane_norm_sq]
    change (x 0 - u 0) ^ 2 + (x 1 - u 1) ^ 2 = (min (x 0) 0) ^ 2
    rw [hu0, hu1, sub_self, zero_pow (by norm_num), add_zero]
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [max_eq_right hx0, min_eq_left hx0]; ring
    · rw [max_eq_left hx0, min_eq_right hx0]; ring
  have hproj1_ge : ‖x - u‖ ^ 2 ≤ ‖x - p₁‖ ^ 2 := by
    have hmem := Optimization.convexProj_mem
      ⟨witnessOptPt, mem_feasibleSet_iff.1 witnessOptPt_isMinOn.1 1⟩
      (isClosed_constraintFeasibleSet (witnessG_hasLipschitzGrad 1).continuous)
      (convex_constraintFeasibleSet (witnessG_convexOn 1)) x
    have hy0 : 0 ≤ p₁ 0 := by
      rw [mem_constraintFeasibleSet_iff] at hmem
      simpa [witnessG, inner_witnessE0_apply] using hmem
    rw [hxu_norm_sq, witnessPlane_norm_sq]
    change (min (x 0) 0) ^ 2 ≤ (x 0 - p₁ 0) ^ 2 + (x 1 - p₁ 1) ^ 2
    have hmin_le : (min (x 0) 0) ^ 2 ≤ (x 0 - p₁ 0) ^ 2 := by
      rcases le_total (x 0) 0 with hx0 | hx0
      · rw [min_eq_left hx0]; nlinarith
      · rw [min_eq_right hx0]; nlinarith [sq_nonneg (x 0 - p₁ 0)]
    linarith [sq_nonneg (x 1 - p₁ 1)]
  have hu_le_x : ‖u‖ ≤ ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [witnessPlane_norm_sq u, witnessPlane_norm_sq x, hu0, hu1]
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [max_eq_right hx0]; nlinarith
    · rw [max_eq_left hx0]
  have hproj_sum_bound : ‖x - pX‖ ^ 2 ≤ ‖x - p₀‖ ^ 2 + ‖x - p₁‖ ^ 2 := by
    by_cases hu_norm : ‖u‖ ≤ 1
    · have hu_feas : u ∈ feasibleSet witnessG := by
        rw [mem_feasibleSet_iff]
        intro j
        fin_cases j
        · simp only [witnessG, ↓reduceIte, sub_nonpos]
          nlinarith [norm_nonneg u]
        · exact hu_mem1
      have hle :=
        Optimization.norm_convexProj_sub_sq_add_norm_sq_le hX_ne hX_closed hX_conv x hu_feas
      change ‖pX - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - ‖pX - x‖ ^ 2 at hle
      rw [norm_sub_rev x pX]
      linarith [sq_nonneg ‖pX - u‖, sq_nonneg ‖x - p₀‖]
    · push Not at hu_norm
      have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu_norm
      let w : WitnessPlane := ‖u‖⁻¹ • u
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hw_feas : w ∈ feasibleSet witnessG := by
        rw [mem_feasibleSet_iff]
        intro j
        fin_cases j
        · simp [witnessG, hw_norm]
        · simp only [witnessG, one_ne_zero, ↓reduceIte, inner_witnessE0_apply, w,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hu0, Left.neg_nonpos_iff]
          exact mul_nonneg (inv_nonneg.2 hu_pos.le) (le_max_right _ _)
      have horth : ⟪x - u, u - w⟫_ℝ = 0 := by
        have hxu_eq : x - u = min (x 0) 0 • witnessE0 := by
          ext k
          fin_cases k
          · change x 0 - u 0 = min (x 0) 0 * witnessE0.ofLp 0
            rw [hu0, witnessE0_ofLp_zero, mul_one]
            rcases le_total (x 0) 0 with hx0 | hx0
            · rw [max_eq_right hx0, min_eq_left hx0]; ring
            · rw [max_eq_left hx0, min_eq_right hx0]; ring
          · change x 1 - u 1 = min (x 0) 0 * witnessE0.ofLp 1
            rw [hu1, witnessE0_ofLp_one]; ring
        have huw_eq : u - w = (1 - ‖u‖⁻¹) • u := by
          simp only [w, sub_smul, one_smul]
        rw [hxu_eq, huw_eq, real_inner_smul_left, real_inner_smul_right, inner_witnessE0_apply, hu0]
        rcases le_total (x 0) 0 with hx0 | hx0
        · rw [max_eq_right hx0]; simp
        · rw [min_eq_right hx0]; simp
      have hxw_pyth : ‖x - w‖ ^ 2 = ‖x - u‖ ^ 2 + ‖u - w‖ ^ 2 := by
        rw [show x - w = (x - u) + (u - w) by abel, norm_add_sq_real, horth]
        ring
      have huw_norm : ‖u - w‖ = ‖u‖ - 1 := by
        have huw_eq : u - w = (1 - ‖u‖⁻¹) • u := by simp only [w, sub_smul, one_smul]
        have h1_nn : 0 ≤ 1 - ‖u‖⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hu_norm.le)
        rw [huw_eq, norm_smul, Real.norm_of_nonneg h1_nn, sub_mul, one_mul,
          inv_mul_cancel₀ hu_pos.ne']
      have hproj0_ge : ‖u - w‖ ^ 2 ≤ ‖x - p₀‖ ^ 2 := by
        have hmem0 := Optimization.convexProj_mem
          ⟨witnessOptPt, mem_feasibleSet_iff.1 witnessOptPt_isMinOn.1 0⟩
          (isClosed_constraintFeasibleSet (witnessG_hasLipschitzGrad 0).continuous)
          (convex_constraintFeasibleSet (witnessG_convexOn 0)) x
        rw [mem_constraintFeasibleSet_iff] at hmem0
        simp only [witnessG, Fin.val_zero, ↓reduceIte, sub_nonpos] at hmem0
        have hp0_le1 : ‖p₀‖ ≤ 1 := by nlinarith [norm_nonneg p₀]
        have hx_gt1 : 1 < ‖x‖ := hu_norm.trans_le hu_le_x
        have hsub_ge : ‖u‖ - 1 ≤ ‖x - p₀‖ := by
          have htri := norm_sub_norm_le x p₀
          linarith
        rw [huw_norm]
        exact pow_le_pow_left₀ (by linarith) hsub_ge 2
      have hleX :=
        Optimization.norm_convexProj_sub_sq_add_norm_sq_le hX_ne hX_closed hX_conv x hw_feas
      change ‖pX - w‖ ^ 2 ≤ ‖x - w‖ ^ 2 - ‖pX - x‖ ^ 2 at hleX
      rw [norm_sub_rev x pX]
      linarith [sq_nonneg ‖pX - w‖]
  simp only [Fin.sum_univ_two, uniformFintype_fin_apply_toReal, Nat.cast_ofNat]
  change (1 / 2 : ℝ) * ‖x - pX‖ ^ 2 ≤ (2 : ℝ)⁻¹ * ‖x - p₀‖ ^ 2 + (2 : ℝ)⁻¹ * ‖x - p₁‖ ^ 2
  linarith

private lemma witnessZeroReg_hyps :
    let h : WitnessPlane → EReal := fun _ ↦ 0
    TauCeti.IsProper h ∧ Convex ℝ {z : WitnessPlane × ℝ | h z.1 ≤ z.2} ∧
      LowerSemicontinuous h ∧
      (0 : WitnessPlane) ∈ TauCeti.subdifferential (innerₗ WitnessPlane) h witnessOptPt := by
  intro h
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hh_conv : Convex ℝ {z : WitnessPlane × ℝ | h z.1 ≤ z.2} := by
    have heq : {z : WitnessPlane × ℝ | (0 : EReal) ≤ z.2} =
        {z : WitnessPlane × ℝ | (0 : ℝ) ≤ z.2} := by ext z; simp [← EReal.coe_zero]
    rw [heq]; exact convex_halfSpace_ge ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0
  have h0_sub : (0 : WitnessPlane) ∈ TauCeti.subdifferential (innerₗ WitnessPlane) h witnessOptPt :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ WitnessPlane)
      hh_prop.ne_bot (EReal.coe_ne_top 0)).2 fun z _ ↦ by simp [h]
  exact ⟨hh_prop, hh_conv, lowerSemicontinuous_const, h0_sub⟩

private lemma witness_hG :
    (2 : ℝ)⁻¹ * ∑ j : Fin 2, ‖witnessDG j witnessOptPt‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
  simp only [Fin.sum_univ_two, witnessDG, Fin.val_zero, ↓reduceIte, witnessOptPt, smul_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Fin.val_one, one_ne_zero,
    norm_neg, zero_add, witnessE0_norm_sq]
  norm_num

private lemma witness_hx1 : ‖witnessSlaterPt - witnessOptPt‖ ^ 2 ≤ 1 := by
  simp only [witnessSlaterPt, witnessOptPt, sub_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, witnessE0_norm_sq]
  norm_num

private lemma witness_hy1_bound (df : Fin 2 → WitnessPlane → WitnessPlane) :
    let h : WitnessPlane → EReal := fun _ ↦ 0
    ∀ lamStar : Fin 2 → ℝ,
      (∀ k : Fin 2, 0 ≤ lamStar k) → (∀ k : Fin 2, lamStar k * witnessG k witnessOptPt = 0) →
      (∑ k : Fin 2, lamStar k ≤ (3 / 4 : ℝ) / (1 / 2)) →
      let vh := -((2 : ℝ)⁻¹ • ∑ i : Fin 2, df i witnessOptPt) -
        ∑ k : Fin 2, lamStar k • witnessDG k witnessOptPt
      vh ∈ TauCeti.subdifferential (innerₗ WitnessPlane) h witnessOptPt →
      ∀ j : Fin 2, ‖(0 : WitnessPlane) - (vh + ((2 : ℝ) * lamStar j) •
        witnessDG j witnessOptPt)‖ ^ 2 ≤ 36 := by
  intro h lamStar hlam_nn _ hlam_sum vh hvh j
  have hvh0 : vh = 0 := by
    have h1 := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ WitnessPlane)
      witnessZeroReg_hyps.1.ne_bot (EReal.coe_ne_top 0)).1 hvh vh (EReal.coe_ne_top 0)
    simp only [witnessOptPt, EReal.toReal_zero, innerₗ_apply_apply, sub_zero,
      real_inner_self_eq_norm_sq, zero_add] at h1
    exact norm_eq_zero.1 (by nlinarith [sq_nonneg ‖vh‖, norm_nonneg vh])
  rw [hvh0]; simp only [zero_sub, zero_add, norm_neg, norm_smul, Real.norm_eq_abs]
  fin_cases j
  · simp [witnessDG, witnessOptPt]
  · change (|(2 : ℝ) * lamStar 1| * ‖witnessDG 1 witnessOptPt‖) ^ 2 ≤ 36
    have hdg1 : ‖witnessDG 1 witnessOptPt‖ = 1 := by
      have hsq : ‖witnessDG 1 witnessOptPt‖ ^ 2 = 1 := by simp [witnessDG, witnessE0_norm_sq]
      nlinarith [norm_nonneg (witnessDG 1 witnessOptPt)]
    have hlam1_le : lamStar 1 ≤ 3 / 2 := by
      rw [Fin.sum_univ_two] at hlam_sum; linarith [hlam_nn 0]
    have habs : |(2 : ℝ) * lamStar 1| ≤ 3 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hlam_nn 1))]; linarith
    rw [hdg1, mul_one]
    nlinarith [abs_nonneg ((2 : ℝ) * lamStar 1)]

private lemma witnessPlane_comb_norm_sq (a b : ℝ) :
    ‖a • witnessE0 + b • witnessE1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [witnessPlane_norm_sq]
  change (a * witnessE0.ofLp 0 + b * witnessE1.ofLp 0) ^ 2 +
    (a * witnessE0.ofLp 1 + b * witnessE1.ofLp 1) ^ 2 = a ^ 2 + b ^ 2
  rw [witnessE0_ofLp_zero, witnessE0_ofLp_one, witnessE1_ofLp_zero, witnessE1_ofLp_one]; ring

private lemma witness_hopt_hBstar {df : Fin 2 → WitnessPlane → WitnessPlane}
    (havg : ∑ k : Fin 2,
      (PMF.uniformFintype (Fin 2) k).toReal • df k witnessOptPt = witnessE0) :
    (∀ u ∈ feasibleSet witnessG,
        0 ≤ ⟪(∑ i : Fin 2, (PMF.uniformFintype (Fin 2) i).toReal • df i witnessOptPt) +
          (0 : WitnessPlane), u - witnessOptPt⟫_ℝ) ∧
      ‖∑ i : Fin 2, (PMF.uniformFintype (Fin 2) i).toReal • df i witnessOptPt‖ ^ 2 +
        ‖(0 : WitnessPlane)‖ ^ 2 ≤ 1 := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hu0 : 0 ≤ u 0 := by
      simpa only [witnessG, Fin.val_one, one_ne_zero, ↓reduceIte, inner_witnessE0_apply,
        Left.neg_nonpos_iff] using mem_feasibleSet_iff.1 hu 1
    rwa [add_zero, havg, witnessOptPt, sub_zero, inner_witnessE0_apply]
  · rw [havg, norm_zero, zero_pow (by norm_num), add_zero, witnessE0_norm_sq]

private lemma witnessF_avg_sub_opt (h : WitnessPlane → EReal) (hh0 : h witnessSlaterPt = 0)
    (hh_opt : h witnessOptPt = 0) :
    (∑ i : Fin 2, (PMF.uniformFintype (Fin 2) i).toReal * witnessF i witnessSlaterPt) +
        (h witnessSlaterPt).toReal -
      (∑ i : Fin 2, (PMF.uniformFintype (Fin 2) i).toReal * witnessF i witnessOptPt) -
      (h witnessOptPt).toReal = 3 / 4 := by
  have h1 : ‖witnessSlaterPt + (1 / 2 : ℝ) • witnessE0 - witnessE1‖ ^ 2 = 2 := by
    rw [show witnessSlaterPt + (1 / 2 : ℝ) • witnessE0 - witnessE1 =
      (1 : ℝ) • witnessE0 + (-1 : ℝ) • witnessE1 by dsimp [witnessSlaterPt]; module,
      witnessPlane_comb_norm_sq]; norm_num
  have h2 : ‖witnessSlaterPt + (1 / 2 : ℝ) • witnessE0 + witnessE1‖ ^ 2 = 2 := by
    rw [show witnessSlaterPt + (1 / 2 : ℝ) • witnessE0 + witnessE1 =
      (1 : ℝ) • witnessE0 + (1 : ℝ) • witnessE1 by dsimp [witnessSlaterPt]; module,
      witnessPlane_comb_norm_sq]; norm_num
  have h3 : ‖(1 / 2 : ℝ) • witnessE0 - witnessE1‖ ^ 2 = 5 / 4 := by
    rw [show (1 / 2 : ℝ) • witnessE0 - witnessE1 =
      (1 / 2 : ℝ) • witnessE0 + (-1 : ℝ) • witnessE1 by module,
      witnessPlane_comb_norm_sq]; norm_num
  have h4 : ‖(1 / 2 : ℝ) • witnessE0 + witnessE1‖ ^ 2 = 5 / 4 := by
    rw [show (1 / 2 : ℝ) • witnessE0 + witnessE1 =
      (1 / 2 : ℝ) • witnessE0 + (1 : ℝ) • witnessE1 by module,
      witnessPlane_comb_norm_sq]; norm_num
  rw [hh0, hh_opt]
  simp only [Fin.sum_univ_two, uniformFintype_fin_apply_toReal, Nat.cast_ofNat, witnessF,
    Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, witnessOptPt, zero_add, EReal.toReal_zero,
    sub_zero]
  linarith

private lemma witnessF_avg_grad_and_sig :
    let p := PMF.uniformFintype (Fin 2)
    (∑ k : Fin 2, (p k).toReal • witnessDF k witnessOptPt = witnessE0) ∧
      (∑ i : Fin 2, (p i).toReal *
        ‖witnessDF i witnessOptPt - ∑ k : Fin 2, (p k).toReal • witnessDF k witnessOptPt‖ ^ 2 ≤
        (2 : ℝ) ^ 2) := by
  intro p
  have hdf0 : witnessDF 0 witnessOptPt = witnessE0 + (-2 : ℝ) • witnessE1 := by
    simp only [witnessDF, Fin.val_zero, ↓reduceIte, witnessOptPt, zero_add]; module
  have hdf1 : witnessDF 1 witnessOptPt = witnessE0 + (2 : ℝ) • witnessE1 := by
    simp only [witnessDF, Fin.val_one, one_ne_zero, ↓reduceIte, witnessOptPt, zero_add]; module
  have havg : ∑ k : Fin 2, (p k).toReal • witnessDF k witnessOptPt = witnessE0 := by
    rw [Fin.sum_univ_two, hdf0, hdf1]
    simp only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat]; module
  refine ⟨havg, ?_⟩
  rw [havg, Fin.sum_univ_two, hdf0, hdf1]
  have ha : ‖witnessE0 + (-2 : ℝ) • witnessE1 - witnessE0‖ ^ 2 = 4 := by
    rw [show witnessE0 + (-2 : ℝ) • witnessE1 - witnessE0 =
      (0 : ℝ) • witnessE0 + (-2 : ℝ) • witnessE1 by module, witnessPlane_comb_norm_sq]; norm_num
  have hb : ‖witnessE0 + (2 : ℝ) • witnessE1 - witnessE0‖ ^ 2 = 4 := by
    rw [show witnessE0 + (2 : ℝ) • witnessE1 - witnessE0 =
      (0 : ℝ) • witnessE0 + (2 : ℝ) • witnessE1 by module, witnessPlane_comb_norm_sq]; norm_num
  simp only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat]; linarith

/-- **Joint non-vacuity and concrete rate instantiation (`arXiv:2512.13017`):**
on `WitnessPlane = EuclideanSpace ℝ (Fin 2)` with `n = 2`, `m = 2`, `μ = Lf = Lg = 2`,
`ν = r = 1 / 2`, `σ⋆ = 2`, `G⋆ = 1`, `B⋆ = 1`, `Btilde = 3 / 4`, `Bx = 1`, `By = 36`, and
`x₁ = witnessSlaterPt`, all standing assumptions of Theorems `\ref{hps-thm}`, `\ref{vrhps-thm}`,
and `\ref{nhps-thm}` hold simultaneously and produce concrete positive convergence bounds for every
horizon `T ≥ 1`. -/
theorem witness_joint_assumptions_and_rates (T : ℕ) (hT : 1 ≤ T) :
    let p := PMF.uniformFintype (Fin 2)
    let q := PMF.uniformFintype (Fin 2)
    let h : WitnessPlane → EReal := fun _ ↦ 0
    let ηN := nhpsStepsizeNN 2 2
    let γN := nhpsAdaptivePenaltyFn ηN (1 / 2) (3 / 4) 1 witnessSlaterPt
    let βN := nhpsAdaptiveBetaFn ηN 2 (1 / 2) (3 / 4) 1 witnessSlaterPt
    let τN := nhpsAdaptiveInnerItersFn ηN 2 2 2 (1 / 2) (3 / 4) 1 witnessSlaterPt
    (∫ ω, ‖hpsTraj witnessDF h (hpsPenaltyParam 2 (3 / 4) (1 / 2)) witnessG witnessDG
        (hpsStepsizeNN (hpsPenaltyParam 2 (3 / 4) (1 / 2)) 2 2 2) witnessSlaterPt (T - 1) ω -
        witnessOptPt‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      16 * ((hpsPenaltyParam 2 (3 / 4) (1 / 2)) ^ 2 * 1 ^ 2 + 2 * 2 ^ 2) / (2 ^ 2 * (T : ℝ)) +
        64 * max ((hpsPenaltyParam 2 (3 / 4) (1 / 2)) ^ 2 * 2 ^ 2) (2 ^ 2) * 1 /
          (2 ^ 2 * (T : ℝ) ^ 2)) ∧
    (∫ ω, ‖(vrhpsTraj witnessDF h (vrhpsPenaltyParam 2 (3 / 4) (1 / 2)) witnessG witnessDG
        (vrhpsStepsizeNN (vrhpsPenaltyParam 2 (3 / 4) (1 / 2)) 2 2 2) witnessSlaterPt
        witnessSlaterPt (fun _ ↦ 0) (T - 1) ω).1 - witnessOptPt‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦
          (vrhpsStepPMF (by norm_num : 0 < 2) (by norm_num : 0 < 2)).toMeasure) ≤
      vrhpsRateConst (vrhpsPenaltyParam 2 (3 / 4) (1 / 2)) 2 2 2 1 36 2 2 / (T : ℝ) ^ 2) ∧
    (∫ ω, ‖nhpsTraj witnessDF h witnessG witnessDG ηN γN βN τN witnessSlaterPt (T - 1) ω -
        witnessOptPt‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      (64 * (2 + 2) ^ 4 / (2 ^ 2 * 2 ^ 2 * (T : ℝ) ^ 2)) * 1 +
        (40 * (2 + 2) ^ 2 / (2 ^ 2 * 2 ^ 2 * (T : ℝ))) * ((1 + 1 / (1 / 2 : ℝ)) * 1 + 4)) := by
  intro p q h ηN γN βN τN
  obtain ⟨hh_prop, hh_conv, hh_lsc, h0_sub⟩ := witnessZeroReg_hyps
  have hgap :
      (∑ i : Fin 2, (p i).toReal * witnessF i witnessSlaterPt) + (h witnessSlaterPt).toReal -
        (∑ i : Fin 2, (p i).toReal * witnessF i witnessOptPt) - (h witnessOptPt).toReal ≤
        3 / 4 :=
    (witnessF_avg_sub_opt h rfl rfl).le
  obtain ⟨havg_grad, hσ⟩ := witnessF_avg_grad_and_sig
  refine ⟨?_, ?_, ?_⟩
  · exact hps_expected_sq_dist_le_slater (by norm_num : 0 < 2) p (by norm_num) le_rfl
      (by norm_num) (by norm_num) witnessF_strongConvexOn witnessF_hasLipschitzGrad
      hh_prop hh_conv hh_lsc witnessG_convexOn witnessG_hasLipschitzGrad
      (EReal.coe_ne_top 0) witnessSlaterPt_slater witnessOptPt_isMinOn.1 (EReal.coe_ne_top 0)
      witnessOptPt_isMinOn.2 hgap hσ witness_hG witness_hx1 hT
  · have hvr := vrhps_expected_sq_dist_le_of_slater (by norm_num : 0 < 2) (by norm_num : 0 < 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witnessF_strongConvexOn witnessF_hasLipschitzGrad hh_prop hh_conv hh_lsc
      witnessG_convexOn witnessG_hasLipschitzGrad (EReal.coe_ne_top 0) witnessSlaterPt_slater
      witnessOptPt_isMinOn.1 (EReal.coe_ne_top 0)
      (by simpa only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat, ← Finset.mul_sum] using
        witnessOptPt_isMinOn.2)
      (by
        simpa only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat, ← Finset.mul_sum] using
          hgap)
      witness_hx1 (witness_hy1_bound witnessDF) hT
    simpa only [p, q] using hvr
  · obtain ⟨hopt, hBstar⟩ := witness_hopt_hBstar havg_grad
    have hrate := nhps_expected_sq_dist_le p q (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num)
      witnessF_strongConvexOn witnessF_hasLipschitzGrad hh_prop hh_conv hh_lsc
      witnessG_convexOn witnessG_hasLipschitzGrad witnessG_hasLinearRegularity
      witness_hx1 (EReal.coe_ne_top 0) witnessSlaterPt_slater witnessOptPt_isMinOn.1
      (EReal.coe_ne_top 0) hgap h0_sub hopt hBstar hσ hT
    dsimp only at hrate; convert hrate using 2; norm_num

end WitnessInstance

/-! ### Section 2: Concrete Aggregate-Only Strongly Convex Instance -/

section AggregateWitnessInstance

/-- Aggregate-strongly-convex, `4`-smooth objective components that fail componentwise strong
convexity: `f₀(x) = 2 * (x 0 + 1 / 2) ^ 2` and `f₁(x) = 2 * x 1 ^ 2`. -/
def witnessAggF (i : Fin 2) (x : WitnessPlane) : ℝ :=
  if i.val = 0 then 2 * (x 0 + 1 / 2) ^ 2 else 2 * x 1 ^ 2

/-- Gradients of `witnessAggF`: `∇f₀(x) = (4 * (x 0 + 1 / 2)) • e₀` and
`∇f₁(x) = (4 * x 1) • e₁`. -/
def witnessAggDF (i : Fin 2) (x : WitnessPlane) : WitnessPlane :=
  if i.val = 0 then (4 * (x 0 + 1 / 2)) • witnessE0 else (4 * x 1) • witnessE1

private lemma inner_witnessE1_apply (x : WitnessPlane) : ⟪witnessE1, x⟫_ℝ = x 1 := by
  simp [witnessE1, EuclideanSpace.inner_single_left]

private lemma witness_coord_sq_convex_smooth (e : WitnessPlane) (c : ℝ) (he : ‖e‖ ^ 2 = 1) :
    ConvexOn ℝ univ (fun x ↦ 2 * (⟪e, x⟫_ℝ + c) ^ 2) ∧
      TauCeti.HasLipschitzGrad 4 (fun x ↦ 2 * (⟪e, x⟫_ℝ + c) ^ 2)
        (fun x ↦ (4 * (⟪e, x⟫_ℝ + c)) • e) := by
  have he1 : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hid : ⟪e, a • x + b • y⟫_ℝ + c = a * (⟪e, x⟫_ℝ + c) + b * (⟪e, y⟫_ℝ + c) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination -c * hab
    have hsq : (a * (⟪e, x⟫_ℝ + c) + b * (⟪e, y⟫_ℝ + c)) ^ 2 =
        a * (⟪e, x⟫_ℝ + c) ^ 2 + b * (⟪e, y⟫_ℝ + c) ^ 2 -
          a * b * ((⟪e, x⟫_ℝ + c) - (⟪e, y⟫_ℝ + c)) ^ 2 := by
      linear_combination (a * (⟪e, x⟫_ℝ + c) ^ 2 + b * (⟪e, y⟫_ℝ + c) ^ 2) * hab
    dsimp only; simp only [smul_eq_mul]; rw [hid, hsq]
    nlinarith [mul_nonneg ha hb, sq_nonneg ((⟪e, x⟫_ℝ + c) - (⟪e, y⟫_ℝ + c))]
  · let L : WitnessPlane →L[ℝ] ℝ := innerSL ℝ e
    have hL := (L.hasFDerivAt (x := x)).add_const c
    have hd := (hL.mul hL).const_mul (2 : ℝ)
    have hfun : (fun y : WitnessPlane ↦ 2 * ((fun x ↦ L x + c) * fun x ↦ L x + c) y) =
        fun z : WitnessPlane ↦ 2 * (⟪e, z⟫_ℝ + c) ^ 2 := by
      ext z; simp [L, sq]
    rw [hfun] at hd
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [L]; ring
  · have hsub : (4 * (⟪e, x⟫_ℝ + c)) • e - (4 * (⟪e, y⟫_ℝ + c)) • e =
        (4 * ⟪e, x - y⟫_ℝ) • e := by
      rw [← sub_smul, inner_sub_right]; congr 1; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, he1, mul_one, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc 4 * |⟪e, x - y⟫_ℝ| ≤ 4 * (‖e‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm e (x - y)) (by norm_num)
      _ = 4 * ‖x - y‖ := by rw [he1, one_mul]

/-- Every component `witnessAggF i` is convex on `Set.univ`. -/
theorem witnessAggF_convexOn (i : Fin 2) : ConvexOn ℝ univ (witnessAggF i) := by
  fin_cases i
  · convert (witness_coord_sq_convex_smooth witnessE0 (1 / 2) witnessE0_norm_sq).1 using 2 with x
    simp [witnessAggF, inner_witnessE0_apply]
  · convert (witness_coord_sq_convex_smooth witnessE1 0 witnessE1_norm_sq).1 using 2 with x
    simp [witnessAggF, inner_witnessE1_apply]

/-- Every component `witnessAggF i` has `4`-Lipschitz gradient `witnessAggDF i`. -/
theorem witnessAggF_hasLipschitzGrad (i : Fin 2) :
    TauCeti.HasLipschitzGrad 4 (witnessAggF i) (witnessAggDF i) := by
  fin_cases i
  · convert (witness_coord_sq_convex_smooth witnessE0 (1 / 2) witnessE0_norm_sq).2 using 1
    · ext x; simp [witnessAggF, inner_witnessE0_apply]
    · ext x; simp [witnessAggDF, inner_witnessE0_apply]
  · convert (witness_coord_sq_convex_smooth witnessE1 0 witnessE1_norm_sq).2 using 1
    · ext x; simp [witnessAggF, inner_witnessE1_apply]
    · ext x; simp [witnessAggDF, inner_witnessE1_apply]

/-- `witnessAggF` is strictly aggregate-only strongly convex: no `μ > 0` makes every component
`witnessAggF i` strongly convex. -/
theorem witnessAggF_not_componentwise_strongConvexOn :
    ¬ ∃ μ > 0, ∀ i : Fin 2, StrongConvexOn univ μ (witnessAggF i) := by
  rintro ⟨μ, hμ, hsc⟩
  have h0 := (hsc 0).2 (mem_univ (0 : WitnessPlane)) (mem_univ witnessE1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [witnessAggF, Fin.val_zero, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
    witnessE1_ofLp_zero, zero_sub, norm_neg] at h0
  rw [witnessE1_norm_sq] at h0; linarith

/-- The uniform average of `witnessAggF` equals `‖x - (-((1 / 2) • e₀))‖ ^ 2`, so it is
`2`-strongly convex on `Set.univ`. -/
theorem witnessAggF_aggregate_strongConvexOn :
    StrongConvexOn univ (2 : ℝ) (fun z ↦ ∑ i : Fin 2,
      (PMF.uniformFintype (Fin 2) i).toReal * witnessAggF i z) := by
  have heq : (fun z ↦ ∑ i : Fin 2,
      (PMF.uniformFintype (Fin 2) i).toReal * witnessAggF i z) =
      fun x : WitnessPlane ↦ ‖x - (-((1 / 2 : ℝ) • witnessE0))‖ ^ 2 := by
    ext x; rw [Fin.sum_univ_two, witnessPlane_norm_sq]
    simp only [uniformFintype_fin_apply_toReal, Nat.cast_ofNat, witnessAggF, Fin.val_zero,
      ↓reduceIte, Fin.val_one, one_ne_zero, sub_neg_eq_add, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, witnessE0_ofLp_zero, witnessE0_ofLp_one]
    ring
  rw [heq]; exact strongConvexOn_norm_sub_sq _

/-- `witnessOptPt = 0` minimizes the uniform average of `witnessAggF` over `feasibleSet`. -/
theorem witnessAggOptPt_isMinOn :
    IsMinOn (constrainedObj (fun z ↦ ∑ i : Fin 2, (PMF.uniformFintype (Fin 2) i).toReal *
      witnessAggF i z) (fun _ ↦ (0 : EReal))) (feasibleSet witnessG) witnessOptPt := by
  intro x hx
  have hx0 : 0 ≤ x 0 := by
    have h := mem_feasibleSet_iff.1 hx 1
    simpa only [witnessG, Fin.val_one, one_ne_zero, ↓reduceIte, inner_witnessE0_apply,
      Left.neg_nonpos_iff] using h
  simp only [Set.mem_ofPred_eq, constrainedObj_def, Fin.sum_univ_two,
    uniformFintype_fin_apply_toReal, Nat.cast_ofNat, witnessAggF, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, witnessOptPt, WithLp.ofLp_zero, Pi.zero_apply, add_zero,
    EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **Aggregate-only non-vacuity and concrete rate instantiation (`arXiv:2512.13017`):**
on `WitnessPlane = EuclideanSpace ℝ (Fin 2)` with `witnessAggF` (`μ = 2, Lf = 4, Lg = 2, σ⋆ = 1`),
componentwise strong convexity fails (`witnessAggF_not_componentwise_strongConvexOn`) while all
assumptions of the aggregate-only HPS, VR-HPS, and Nested HPS theorems hold simultaneously. -/
theorem witnessAgg_joint_assumptions_and_rates (T : ℕ) (hT : 1 ≤ T) :
    let p := PMF.uniformFintype (Fin 2)
    let q := PMF.uniformFintype (Fin 2)
    let h : WitnessPlane → EReal := fun _ ↦ 0
    let ηN : ℕ → ℝ≥0 := fun s ↦ Real.toNNReal (nhpsAggStepsize 2 4 s)
    let γN := nhpsAdaptivePenaltyFn ηN (1 / 2) (3 / 4) 1 witnessSlaterPt
    let βN := nhpsAdaptiveBetaFn ηN 2 (1 / 2) (3 / 4) 1 witnessSlaterPt
    let τN : ℕ → WitnessPlane → ℕ := fun s z ↦
      nhpsAdaptiveAggInnerIters 2 4 2 (1 / 2) (ηN s)
        (nhpsAdaptiveRegBound (ηN s) (3 / 4) 1 z witnessSlaterPt) s z witnessSlaterPt
    (∫ ω, ‖hpsTraj witnessAggDF h (hpsPenaltyParam 2 (3 / 4) (1 / 2)) witnessG witnessDG
        (hpsAggStepsizeNN (hpsPenaltyParam 2 (3 / 4) (1 / 2)) 2 2 4) witnessSlaterPt
        (T - 1) ω - witnessOptPt‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      16 * ((hpsPenaltyParam 2 (3 / 4) (1 / 2)) ^ 2 * 1 ^ 2 + 2 * 1 ^ 2) / (2 ^ 2 * (T : ℝ)) +
        64 * max ((hpsPenaltyParam 2 (3 / 4) (1 / 2)) ^ 2 * 2 ^ 2) (4 ^ 2) * 1 /
          (2 ^ 2 * (T : ℝ) ^ 2)) ∧
    (∫ ω, ‖(vrhpsTraj witnessAggDF h (vrhpsPenaltyParam 2 (3 / 4) (1 / 2)) witnessG witnessDG
        (vrhpsAggStepsizeNN (vrhpsPenaltyParam 2 (3 / 4) (1 / 2)) 2 2 4) witnessSlaterPt
        witnessSlaterPt (fun _ ↦ 0) (T - 1) ω).1 - witnessOptPt‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦
          (vrhpsStepPMF (by norm_num : 0 < 2) (by norm_num : 0 < 2)).toMeasure) ≤
      vrhpsAggRateConst (vrhpsPenaltyParam 2 (3 / 4) (1 / 2)) 2 2 4 1 36 2 2 / (T : ℝ) ^ 2) ∧
    (∫ ω, ‖nhpsTraj witnessAggDF h witnessG witnessDG ηN γN βN τN witnessSlaterPt (T - 1) ω -
        witnessOptPt‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      (1024 * 4 ^ 2 / (2 ^ 2 * (T : ℝ) ^ 2)) * 1 +
        (160 / (2 ^ 2 * (T : ℝ))) * ((1 + 1 / (1 / 2 : ℝ)) * 1 + 1)) := by
  intro p q h ηN γN βN τN
  obtain ⟨hh_prop, hh_conv, hh_lsc, h0_sub⟩ := witnessZeroReg_hyps
  have hgap :
      (∑ i : Fin 2, (p i).toReal * witnessAggF i witnessSlaterPt) + (h witnessSlaterPt).toReal -
        (∑ i : Fin 2, (p i).toReal * witnessAggF i witnessOptPt) - (h witnessOptPt).toReal ≤
        3 / 4 := by
    simp only [Fin.sum_univ_two, p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat,
      witnessAggF, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, witnessSlaterPt,
      witnessOptPt, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      witnessE0_ofLp_zero, witnessE0_ofLp_one, h, EReal.toReal_zero]; norm_num
  have hdf0 : witnessAggDF 0 witnessOptPt = (2 : ℝ) • witnessE0 := by
    simp only [witnessAggDF, Fin.val_zero, ↓reduceIte, witnessOptPt, WithLp.ofLp_zero,
      Pi.zero_apply, zero_add]; norm_num
  have hdf1 : witnessAggDF 1 witnessOptPt = 0 := by
    simp only [witnessAggDF, Fin.val_one, one_ne_zero, ↓reduceIte, witnessOptPt, WithLp.ofLp_zero,
      Pi.zero_apply, mul_zero, zero_smul]
  have havg_grad : ∑ k : Fin 2, (p k).toReal • witnessAggDF k witnessOptPt = witnessE0 := by
    rw [Fin.sum_univ_two, hdf0, hdf1]
    simp only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat]; module
  have hσ : ∑ i : Fin 2, (p i).toReal * ‖witnessAggDF i witnessOptPt -
      ∑ k : Fin 2, (p k).toReal • witnessAggDF k witnessOptPt‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [havg_grad, Fin.sum_univ_two, hdf0, hdf1,
      show (2 : ℝ) • witnessE0 - witnessE0 = witnessE0 by module,
      zero_sub, norm_neg, show ‖witnessE0‖ ^ 2 = 1 from witnessE0_norm_sq]
    simp only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact hps_expected_sq_dist_le_of_aggregate_strongConvexOn_slater (by norm_num : 0 < 2) p
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witnessAggF_convexOn witnessAggF_hasLipschitzGrad witnessAggF_aggregate_strongConvexOn
      hh_prop hh_conv hh_lsc witnessG_convexOn witnessG_hasLipschitzGrad
      (EReal.coe_ne_top 0) witnessSlaterPt_slater witnessOptPt_isMinOn.1 (EReal.coe_ne_top 0)
      witnessAggOptPt_isMinOn hgap hσ witness_hG witness_hx1 hT
  · have hvr := vrhps_expected_sq_dist_le_of_slater_of_aggregate_strongConvexOn
      (hn := Nat.two_pos) (hm := Nat.two_pos)
      (μ := 2) (Lf := 4) (Lg := 2) (ν := 1 / 2) (Btilde := 3 / 4) (Bx := 1) (By := 36)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witnessAggF_convexOn witnessAggF_hasLipschitzGrad
      (by simpa only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat, ← Finset.mul_sum] using
        witnessAggF_aggregate_strongConvexOn)
      hh_prop hh_conv hh_lsc witnessG_convexOn witnessG_hasLipschitzGrad (EReal.coe_ne_top 0)
      witnessSlaterPt_slater witnessOptPt_isMinOn.1 (EReal.coe_ne_top 0)
      (by simpa only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat, ← Finset.mul_sum] using
        witnessAggOptPt_isMinOn)
      (by
        simpa only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat, ← Finset.mul_sum] using
          hgap)
      witness_hx1 (witness_hy1_bound witnessAggDF) hT
    simpa only [p, q] using hvr
  · obtain ⟨hopt, hBstar⟩ := witness_hopt_hBstar havg_grad
    have hσ' : ∑ i : Fin 2, (p i).toReal * ‖witnessAggDF i witnessOptPt -
        ∑ k : Fin 2, (p k).toReal • witnessAggDF k witnessOptPt‖ ^ 2 ≤ (1 : ℝ) := by
      simpa only [one_pow] using hσ
    exact nhpsAgg_expected_sq_dist_le p q (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) witnessAggF_convexOn witnessAggF_hasLipschitzGrad
      witnessAggF_aggregate_strongConvexOn hh_prop hh_conv hh_lsc witnessG_convexOn
      witnessG_hasLipschitzGrad witnessG_hasLinearRegularity witness_hx1 (EReal.coe_ne_top 0)
      witnessSlaterPt_slater witnessOptPt_isMinOn.1 (EReal.coe_ne_top 0) hgap h0_sub hopt hBstar
      hσ' hT

end AggregateWitnessInstance

/-! ### Section 3: Non-Constant Regularizer N-HPS Witness (`h(x) = ‖x‖`) -/

section NonConstantRegularizerWitness

/-- Non-constant proper convex continuous Euclidean norm regularizer `h(x) = ‖x‖`. -/
def witnessNormReg (x : WitnessPlane) : EReal := ((‖x‖ : ℝ) : EReal)

private lemma witnessNormReg_hyps :
    TauCeti.IsProper witnessNormReg ∧
      Convex ℝ {p : WitnessPlane × ℝ | witnessNormReg p.1 ≤ p.2} ∧
      LowerSemicontinuous witnessNormReg ∧
      (0 : WitnessPlane) ∈
        TauCeti.subdifferential (innerₗ WitnessPlane) witnessNormReg witnessOptPt := by
  have hh_prop : TauCeti.IsProper witnessNormReg :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hh_conv : Convex ℝ {p : WitnessPlane × ℝ | witnessNormReg p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, witnessNormReg, EReal.coe_le_coe_iff, Prod.fst_add,
      Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * p.2 + b * q.2 := by nlinarith
  have hh_lsc : LowerSemicontinuous witnessNormReg :=
    (EReal.continuous_coe_iff.2 continuous_norm).lowerSemicontinuous
  have h0_sub :
      (0 : WitnessPlane) ∈
        TauCeti.subdifferential (innerₗ WitnessPlane) witnessNormReg witnessOptPt :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ WitnessPlane)
      hh_prop.ne_bot (EReal.coe_ne_top _)).2 fun z _ ↦ by
      simp [witnessNormReg, witnessOptPt, norm_nonneg z]
  exact ⟨hh_prop, hh_conv, hh_lsc, h0_sub⟩

/-- **Joint non-constant regularizer N-HPS witness (`h(x) = ‖x‖`):** all standing assumptions of
Theorem `\ref{nhps-thm}` hold simultaneously with `Btilde = 5 / 4`, `Bstar = 1`, `σ⋆ = 2`, while the
unadaptive monotonicity condition `(h xTil).toReal ≤ (h y_t).toReal` fails strictly at `z = 0`
(`1 / 2 ≰ 0`). -/
theorem witnessNormReg_joint_nhps (T : ℕ) (hT : 1 ≤ T) :
    let p := PMF.uniformFintype (Fin 2)
    let q := PMF.uniformFintype (Fin 2)
    let ηN := nhpsStepsizeNN 2 2
    let γN := nhpsAdaptivePenaltyFn ηN (1 / 2) (5 / 4) 1 witnessSlaterPt
    let βN := nhpsAdaptiveBetaFn ηN 2 (1 / 2) (5 / 4) 1 witnessSlaterPt
    let τN := nhpsAdaptiveInnerItersFn ηN 2 2 2 (1 / 2) (5 / 4) 1 witnessSlaterPt
    (∫ ω, ‖nhpsTraj witnessDF witnessNormReg witnessG witnessDG ηN γN βN τN
        witnessSlaterPt (T - 1) ω - witnessOptPt‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      (64 * (2 + 2) ^ 4 / (2 ^ 2 * 2 ^ 2 * (T : ℝ) ^ 2)) * 1 +
        (40 * (2 + 2) ^ 2 / (2 ^ 2 * 2 ^ 2 * (T : ℝ))) * ((1 + 1 / (1 / 2 : ℝ)) * 1 + 4)) ∧
      ¬ ((witnessNormReg witnessSlaterPt).toReal ≤
        (witnessNormReg (nhpsSubproblemPoint witnessNormReg witnessG 0
          (Real.toNNReal (nhpsStepsize 2 2 1)) 0)).toReal) := by
  intro p q ηN γN βN τN
  obtain ⟨hh_prop, hh_conv, hh_lsc, h0_sub⟩ := witnessNormReg_hyps
  have htil_norm : (witnessNormReg witnessSlaterPt).toReal = 1 / 2 := by
    have he0 : ‖witnessE0‖ = 1 := by nlinarith [witnessE0_norm_sq, norm_nonneg witnessE0]
    simp only [witnessNormReg, EReal.toReal_coe, witnessSlaterPt, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he0, mul_one]
  have hopt_norm : (witnessNormReg witnessOptPt).toReal = 0 := by
    simp [witnessNormReg, witnessOptPt]
  have hgap :
      (∑ i : Fin 2, (p i).toReal * witnessF i witnessSlaterPt) +
          (witnessNormReg witnessSlaterPt).toReal -
        (∑ i : Fin 2, (p i).toReal * witnessF i witnessOptPt) -
        (witnessNormReg witnessOptPt).toReal ≤ 5 / 4 := by
    have havg34 := witnessF_avg_sub_opt (fun _ ↦ 0) rfl rfl
    simp only [EReal.toReal_zero, add_zero, sub_zero] at havg34
    change (∑ i : Fin 2, (p i).toReal * witnessF i witnessSlaterPt) -
      (∑ i : Fin 2, (p i).toReal * witnessF i witnessOptPt) = 3 / 4 at havg34
    linarith
  obtain ⟨havg_grad, hσ⟩ := witnessF_avg_grad_and_sig
  obtain ⟨hopt, hBstar⟩ := witness_hopt_hBstar havg_grad
  refine ⟨?_, ?_⟩
  · have hrate := nhps_expected_sq_dist_le p q (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num)
      witnessF_strongConvexOn witnessF_hasLipschitzGrad hh_prop hh_conv hh_lsc
      witnessG_convexOn witnessG_hasLipschitzGrad witnessG_hasLinearRegularity
      witness_hx1 (EReal.coe_ne_top _) witnessSlaterPt_slater witnessOptPt_isMinOn.1
      (EReal.coe_ne_top _) hgap h0_sub hopt hBstar hσ hT
    dsimp only at hrate; convert hrate using 2; norm_num
  · have hfeas0 : ∃ u₀ ∈ constraintFeasibleSet witnessG 0, witnessNormReg u₀ ≠ ⊤ :=
      ⟨0, mem_constraintFeasibleSet_iff.2 (by simp [witnessG]), EReal.coe_ne_top _⟩
    have hsc := nhpsSubproblemPoint_strong_convex_ineq (η := Real.toNNReal (nhpsStepsize 2 2 1))
      hh_prop hh_conv hh_lsc (witnessG_convexOn 0) (witnessG_hasLipschitzGrad 0).continuous hfeas0
      (Real.toNNReal_pos.2 (nhpsStepsize_pos (μ := 2) (Lf := 2) (by norm_num) (by norm_num) 1))
      (0 : WitnessPlane) (u := 0) (by simp [witnessG]) (EReal.coe_ne_top _)
    set y := nhpsSubproblemPoint witnessNormReg witnessG 0 (Real.toNNReal (nhpsStepsize 2 2 1)) 0
    have hy0 : ‖y‖ = 0 := by
      simp only [witnessNormReg, EReal.toReal_coe, norm_zero, mul_zero, zero_sub, norm_neg] at hsc
      have hη_nn : 0 ≤ (Real.toNNReal (nhpsStepsize 2 2 1) : ℝ) := NNReal.coe_nonneg _
      have hy_sq0 : ‖y‖ ^ 2 = 0 := by
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_nn) (norm_nonneg y),
          sq_nonneg ‖y‖]
      exact sq_eq_zero_iff.1 hy_sq0
    rw [htil_norm]; simp only [witnessNormReg, EReal.toReal_coe]; rw [hy0]; norm_num

end NonConstantRegularizerWitness

/-! ### Section 4: Genuinely Non-Smooth 2D Witness (Supplementary Section C) -/

section NonsmoothWitnessInstance

/-- Non-smooth strongly convex, domain-bounded-subgradient objective components on
`WitnessPlane`: `f₀(x) = ‖x‖ ^ 2 + x 0 + |x 0|` and `f₁(x) = ‖x‖ ^ 2 + x 0 + |x 1|`. -/
def witnessNonsmoothF (i : Fin 2) (x : WitnessPlane) : ℝ :=
  ‖x‖ ^ 2 + x 0 + if i.val = 0 then |x 0| else |x 1|

/-- Explicit subgradients of `witnessNonsmoothF`:
`df₀(x) = 2 • x + e₀ + sgn(x 0) • e₀` and `df₁(x) = 2 • x + e₀ + sgn(x 1) • e₁`. -/
def witnessNonsmoothDF (i : Fin 2) (x : WitnessPlane) : WitnessPlane :=
  (2 : ℝ) • x + witnessE0 +
    if i.val = 0 then (if 0 ≤ x 0 then (1 : ℝ) else -1) • witnessE0
    else (if 0 ≤ x 1 then (1 : ℝ) else -1) • witnessE1

private lemma not_differentiableAt_witnessNonsmoothF (i : Fin 2) :
    ¬ DifferentiableAt ℝ (witnessNonsmoothF i) 0 := by
  intro hd
  let L := fderiv ℝ (witnessNonsmoothF i) 0
  have hlo := (hd.hasFDerivAt.isLittleO).bound (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ, hδ_pos, hδ⟩ := hlo
  set t : ℝ := min (δ / 2) (1 / 4)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_le : t ≤ 1 / 4 := min_le_right _ _
  let e : WitnessPlane := if i.val = 0 then witnessE0 else witnessE1
  have he_norm : ‖e‖ = 1 := by
    fin_cases i <;> dsimp [e]
    · nlinarith [witnessE0_norm_sq, norm_nonneg witnessE0]
    · nlinarith [witnessE1_norm_sq, norm_nonneg witnessE1]
  have hy1_dist : dist (t • e) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hy2_dist : dist ((-t) • e) 0 < δ := by
    rw [dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have h1 := hδ hy1_dist
  have h2 := hδ hy2_dist
  rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one] at h1
  rw [sub_zero, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one] at h2
  have hf0 : witnessNonsmoothF i 0 = 0 := by simp [witnessNonsmoothF]
  have hL_neg : L ((-t) • e) = -L (t • e) := by
    rw [show (-t) • e = -(t • e) by module, map_neg]
  have he0 : ‖witnessE0‖ = 1 := by nlinarith [witnessE0_norm_sq, norm_nonneg witnessE0]
  have he1 : ‖witnessE1‖ = 1 := by nlinarith [witnessE1_norm_sq, norm_nonneg witnessE1]
  have hsum_val : witnessNonsmoothF i (t • e) + witnessNonsmoothF i ((-t) • e) =
      2 * t ^ 2 + 2 * t := by
    fin_cases i
    · simp [witnessNonsmoothF, e, norm_smul, Real.norm_of_nonneg ht_pos.le, he0,
        witnessE0_ofLp_zero, abs_of_pos ht_pos]
      ring
    · simp [witnessNonsmoothF, e, norm_smul, Real.norm_of_nonneg ht_pos.le, he1,
        witnessE1_ofLp_zero, witnessE1_ofLp_one, abs_of_pos ht_pos]
      ring
  have htri : |witnessNonsmoothF i (t • e) - witnessNonsmoothF i 0 - L (t • e) +
      (witnessNonsmoothF i ((-t) • e) - witnessNonsmoothF i 0 - L ((-t) • e))| ≤
      (1 / 4 : ℝ) * t + (1 / 4 : ℝ) * t :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [hf0, hL_neg] at htri
  have hrew : witnessNonsmoothF i (t • e) - 0 - L (t • e) +
      (witnessNonsmoothF i ((-t) • e) - 0 - -L (t • e)) = 2 * t ^ 2 + 2 * t := by linarith
  rw [hrew, abs_of_nonneg (by positivity)] at htri
  nlinarith

/-- **Genuinely non-smooth 2D HPS witness (`Supplementary Section C`):**
with domain-compactifying ball indicator `h = TauCeti.erealIndicator (Metric.closedBall 0 1)`,
constraints `witnessG`, Slater margin `ν = 1 / 2`, `Btilde = 1`, `γ = 4`, `G⋆ = 1`, `Gf = 4`,
and `Bx = 1`, `witnessNonsmoothF` is non-differentiable at `witnessOptPt = 0` yet satisfies every
hypothesis of `hps_nonsmooth_expected_sq_dist_le` cleanly. -/
theorem witnessNonsmooth_joint_hps (T : ℕ) (hT : 1 ≤ T) :
    let p := PMF.uniformFintype (Fin 2)
    let q := PMF.uniformFintype (Fin 2)
    let h : WitnessPlane → EReal := TauCeti.erealIndicator (Metric.closedBall 0 1)
    ¬ DifferentiableAt ℝ (witnessNonsmoothF 0) witnessOptPt ∧
      ¬ DifferentiableAt ℝ (witnessNonsmoothF 1) witnessOptPt ∧
      (∫ ω, ‖hpsTraj witnessNonsmoothDF h 4 witnessG witnessDG (hpsNonsmoothStepsizeNN 4 2 2)
          witnessSlaterPt (T - 1) ω - witnessOptPt‖ ^ 2
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
        (2 * 4 ^ 2 * 1 ^ 2 + 8 * 4 ^ 2) / (2 ^ 2 * (T : ℝ)) +
          4 * 1 * max (4 ^ 2 * 2 ^ 2) (2 ^ 2) / (2 ^ 2 * (T : ℝ) ^ 2)) := by
  intro p q h
  refine ⟨not_differentiableAt_witnessNonsmoothF 0, not_differentiableAt_witnessNonsmoothF 1, ?_⟩
  have hmem0 : (0 : WitnessPlane) ∈ Metric.closedBall (0 : WitnessPlane) 1 := by simp
  have hmem_til : witnessSlaterPt ∈ Metric.closedBall (0 : WitnessPlane) 1 := by
    rw [mem_closedBall_zero_iff, witnessSlaterPt, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have he0 : ‖witnessE0‖ = 1 := by nlinarith [witnessE0_norm_sq, norm_nonneg witnessE0]
    rw [he0]; norm_num
  have hh_prop := TauCeti.isProper_erealIndicator_iff.2 ⟨0, hmem0⟩
  have hh_conv :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_closedBall (0 : WitnessPlane) 1)
  have hh_lsc := TauCeti.lowerSemicontinuous_erealIndicator_iff.2
    (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : WitnessPlane) 1))
  have h_ne_top_iff (z : WitnessPlane) : h z ≠ ⊤ ↔ ‖z‖ ≤ 1 := by
    simp only [h, ne_eq, TauCeti.erealIndicator_eq_top_iff, not_not, mem_closedBall_zero_iff]
  have hxTil_top : h witnessSlaterPt ≠ ⊤ := (h_ne_top_iff _).2 (mem_closedBall_zero_iff.1 hmem_til)
  have hxStar_top : h witnessOptPt ≠ ⊤ := (h_ne_top_iff _).2 (by simp [witnessOptPt])
  have hf_agg_sc : StrongConvexOn univ (2 : ℝ)
      (fun z ↦ ∑ i : Fin 2, (p i).toReal * witnessNonsmoothF i z) := by
    have h0 := strongConvexOn_norm_sub_sq 0
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsc := h0.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [sub_zero, smul_eq_mul] at hsc
    have hlin0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    have habs0 : |(a • x + b • y) 0| ≤ a * |x 0| + b * |y 0| := by
      rw [hlin0]; exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have habs1 : |(a • x + b • y) 1| ≤ a * |x 1| + b * |y 1| := by
      change |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1|
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    simp only [Fin.sum_univ_two, p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat,
      witnessNonsmoothF, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, smul_eq_mul]
    nlinarith
  have hdf_sub : ∀ (i : Fin 2) (z : WitnessPlane), h z ≠ ⊤ →
      witnessNonsmoothDF i z ∈
        TauCeti.subdifferential (innerₗ WitnessPlane) (fun u ↦ (witnessNonsmoothF i u : EReal))
          z := by
    intro i z _
    refine (TauCeti.mem_subdifferential_coe_iff (innerₗ WitnessPlane)
      (witnessNonsmoothF i)).2 fun u ↦ ?_
    rw [innerₗ_apply_apply, real_inner_comm]
    have hquad : ‖z‖ ^ 2 + ⟪(2 : ℝ) • z, u - z⟫_ℝ ≤ ‖u‖ ^ 2 := by
      have hid : ‖u - z‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪z, u⟫_ℝ + ‖z‖ ^ 2 := by
        rw [real_inner_comm]; exact norm_sub_sq_real u z
      have hin : ⟪(2 : ℝ) • z, u - z⟫_ℝ = 2 * ⟪z, u⟫_ℝ - 2 * ‖z‖ ^ 2 := by
        rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
      linarith [sq_nonneg ‖u - z‖]
    have hlin : z 0 + ⟪witnessE0, u - z⟫_ℝ = u 0 := by
      rw [inner_witnessE0_apply]; change z 0 + (u 0 - z 0) = u 0; ring
    have hs0 : |z 0| + ⟪(if 0 ≤ z 0 then (1 : ℝ) else -1) • witnessE0, u - z⟫_ℝ ≤ |u 0| := by
      rw [real_inner_smul_left, inner_witnessE0_apply]
      change |z 0| + (if 0 ≤ z 0 then (1 : ℝ) else -1) * (u 0 - z 0) ≤ |u 0|
      split_ifs with h0
      · rw [abs_of_nonneg h0]; linarith [le_abs_self (u 0)]
      · push Not at h0; rw [abs_of_neg h0]; linarith [neg_le_abs (u 0)]
    have hs1 : |z 1| + ⟪(if 0 ≤ z 1 then (1 : ℝ) else -1) • witnessE1, u - z⟫_ℝ ≤ |u 1| := by
      rw [real_inner_smul_left, inner_witnessE1_apply]
      change |z 1| + (if 0 ≤ z 1 then (1 : ℝ) else -1) * (u 1 - z 1) ≤ |u 1|
      split_ifs with h1
      · rw [abs_of_nonneg h1]; linarith [le_abs_self (u 1)]
      · push Not at h1; rw [abs_of_neg h1]; linarith [neg_le_abs (u 1)]
    fin_cases i
    · simp only [witnessNonsmoothF, witnessNonsmoothDF, ↓reduceIte, inner_add_left]
      linarith
    · simp only [witnessNonsmoothF, witnessNonsmoothDF, one_ne_zero, ↓reduceIte,
        inner_add_left]
      linarith
  have hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : Fin 2, (p i).toReal * witnessNonsmoothF i z)
      h) (feasibleSet witnessG) witnessOptPt := by
    intro u hu
    simp only [Set.mem_ofPred_eq]
    by_cases hu_top : h u = ⊤
    · simp only [constrainedObj_def, hu_top, EReal.coe_add_top]; exact le_top
    · have hu0 : 0 ≤ u 0 := by
        simpa [witnessG, inner_witnessE0_apply] using mem_feasibleSet_iff.1 hu 1
      have hhu : h u = 0 := by
        dsimp only [h]
        rw [TauCeti.erealIndicator_of_mem (mem_closedBall_zero_iff.2 ((h_ne_top_iff u).1 hu_top))]
      have hho : h (0 : WitnessPlane) = 0 := by
        dsimp only [h]; rw [TauCeti.erealIndicator_of_mem hmem0]
      simp only [constrainedObj_def, hhu, hho, add_zero, EReal.coe_le_coe_iff, Fin.sum_univ_two,
        p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat, witnessNonsmoothF, Fin.val_zero,
        ↓reduceIte, Fin.val_one, one_ne_zero, witnessOptPt, WithLp.ofLp_zero, Pi.zero_apply,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, abs_zero]
      have hsq : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
      have habs : 0 ≤ |u 0| + |u 1| := by positivity
      rw [witnessPlane_norm_sq]; linarith
  have hgap : (∑ i : Fin 2, (p i).toReal * witnessNonsmoothF i witnessSlaterPt) +
      (h witnessSlaterPt).toReal -
      (∑ i : Fin 2, (p i).toReal * witnessNonsmoothF i witnessOptPt) -
      (h witnessOptPt).toReal ≤ 1 := by
    have h0_til : witnessSlaterPt 0 = 1 / 2 := by
      simp [witnessSlaterPt, witnessE0_ofLp_zero]
    have h1_til : witnessSlaterPt 1 = 0 := by
      simp [witnessSlaterPt, witnessE0_ofLp_one]
    have hnorm_til : ‖witnessSlaterPt‖ ^ 2 = 1 / 4 := by
      rw [witnessPlane_norm_sq, h0_til, h1_til]; norm_num
    have hhtil : (h witnessSlaterPt).toReal = 0 := by
      dsimp only [h]; rw [TauCeti.erealIndicator_of_mem hmem_til, EReal.toReal_zero]
    have hhopt : (h (0 : WitnessPlane)).toReal = 0 := by
      dsimp only [h]; rw [TauCeti.erealIndicator_of_mem hmem0, EReal.toReal_zero]
    simp only [Fin.sum_univ_two, p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat,
      witnessNonsmoothF, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, witnessOptPt,
      WithLp.ofLp_zero, Pi.zero_apply, norm_zero, add_zero, abs_zero, hhtil, hhopt,
      h0_til, h1_til, hnorm_til]
    norm_num
  have hGf : ∀ z : WitnessPlane, h z ≠ ⊤ →
      ∑ i : Fin 2, (p i).toReal * ‖witnessNonsmoothDF i z‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := (h_ne_top_iff z).1 hz
    have he0 : ‖witnessE0‖ = 1 := by nlinarith [witnessE0_norm_sq, norm_nonneg witnessE0]
    have he1 : ‖witnessE1‖ = 1 := by nlinarith [witnessE1_norm_sq, norm_nonneg witnessE1]
    have hpt (i : Fin 2) : ‖witnessNonsmoothDF i z‖ ≤ 4 := by
      have hs_abs (x : ℝ) : |if 0 ≤ x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      fin_cases i
      · simp only [witnessNonsmoothDF, ↓reduceIte]
        refine (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_eq_abs, hs_abs, he0, mul_one]; linarith
      · simp only [witnessNonsmoothDF, one_ne_zero, ↓reduceIte]
        refine (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_eq_abs, hs_abs, he0, he1, mul_one]; linarith
    have hsq (i : Fin 2) : ‖witnessNonsmoothDF i z‖ ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2
      linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
    rw [Fin.sum_univ_two]
    simp only [p, uniformFintype_fin_apply_toReal, Nat.cast_ofNat]
    linarith [hsq 0, hsq 1]
  have hr := hps_nonsmooth_expected_sq_dist_le (γ := 4) (by norm_num : 0 < 2) p
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) hf_agg_sc hdf_sub hh_prop hh_conv
    hh_lsc witnessG_convexOn witnessG_hasLipschitzGrad hxTil_top witnessSlaterPt_slater
    witnessOptPt_isMinOn.1 hxStar_top hmin hgap (by norm_num) witness_hG hGf hxTil_top
    witness_hx1 hT
  simpa only [p, q] using hr

end NonsmoothWitnessInstance

/-! ### Section 5: Theorem `\ref{nhps-thm}` and Algorithm `\ref{algo:NHPS}` Counterexamples -/

section NHPSCounterexamples

private lemma convex_real_strongConvexOn_half_shift (c : ℝ) :
    StrongConvexOn univ (1 : ℝ) (fun x : ℝ ↦ (1 / 2 : ℝ) * (x + c) ^ 2) := by
  have h0 : StrongConvexOn univ (1 : ℝ) (fun y : ℝ ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2) :=
    TauCeti.strongConvexOn_half_mul_norm_sq 1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := h0.2 (mem_univ (x + c)) (mem_univ (y + c)) ha hb hab
  have hrew : a * (x + c) + b * (y + c) = a * x + b * y + c := by linear_combination c * hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, hrew,
    show x + c - (y + c) = x - y by ring] at h1
  simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs] using h1

private lemma hasLipschitzGrad_half_shift (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * (x + c) ^ 2) (fun x : ℝ ↦ x + c) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h := (((hasFDerivAt_id (𝕜 := ℝ) x).add_const c).pow 2).const_mul (1 / 2 : ℝ)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply (𝕜 := ℝ)]; ring
  · rw [show (x + c) - (y + c) = x - y by ring, one_mul]

private lemma linearRegularity_fin2_interval :
    HasLinearRegularity (fun (j : Fin 2) (x : ℝ) ↦ if j.val = 0 then -x else x - 10)
      (PMF.uniformFintype (Fin 2)) (1 / 2 : ℝ) := by
  let g : Fin 2 → ℝ → ℝ := fun j x ↦ if j.val = 0 then -x else x - 10
  have hg_conv : ∀ j : Fin 2, ConvexOn ℝ univ (g j) := fun j ↦ by
    fin_cases j
    · exact (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ
    · exact ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ).sub (concaveOn_const 10 convex_univ)
  have hg_cont : ∀ j : Fin 2, Continuous (g j) := fun j ↦ by
    fin_cases j
    · exact continuous_neg
    · exact continuous_id.sub continuous_const
  have hX_ne : (feasibleSet g).Nonempty := ⟨0, mem_feasibleSet_iff.2 fun j ↦ by
    fin_cases j <;> simp [g]⟩
  have hX_conv : Convex ℝ (feasibleSet g) := convex_feasibleSet hg_conv
  have hX_closed : IsClosed (feasibleSet g) := isClosed_feasibleSet hg_cont
  intro x
  let pX := Optimization.convexProj (feasibleSet g) x
  let p₀ := Optimization.convexProj (constraintFeasibleSet g 0) x
  let p₁ := Optimization.convexProj (constraintFeasibleSet g 1) x
  have hproj_sum : ‖x - pX‖ ^ 2 ≤ ‖x - p₀‖ ^ 2 + ‖x - p₁‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    by_cases hx0 : x < 0
    · have h0_mem : (0 : ℝ) ∈ feasibleSet g := mem_feasibleSet_iff.2 fun j ↦ by
        fin_cases j <;> simp [g]
      have hX_le :=
        Optimization.norm_convexProj_sub_sq_add_norm_sq_le hX_ne hX_closed hX_conv x h0_mem
      have hp0_mem := Optimization.convexProj_mem
        ⟨0, mem_constraintFeasibleSet_iff.2 (by simp [g])⟩
        (isClosed_constraintFeasibleSet (hg_cont 0))
        (convex_constraintFeasibleSet (hg_conv 0)) x
      have hp0_nn : 0 ≤ p₀ := by
        simpa [p₀, mem_constraintFeasibleSet_iff, g] using hp0_mem
      simp only [Real.norm_eq_abs, sq_abs] at hX_le
      have hp_le : (x - pX) ^ 2 ≤ (x - 0) ^ 2 := by
        rw [show (x - pX) ^ 2 = (pX - x) ^ 2 by ring]
        linarith [sq_nonneg (pX - 0)]
      have h0p0 : (x - 0) ^ 2 ≤ (x - p₀) ^ 2 := by nlinarith
      linarith [sq_nonneg (x - p₁)]
    · push Not at hx0
      by_cases hx10 : x ≤ 10
      · have hx_mem : x ∈ feasibleSet g := mem_feasibleSet_iff.2 fun j ↦ by
          fin_cases j <;> simp [g] <;> linarith
        have hself : pX = x := Optimization.convexProj_eq_self_of_mem hX_conv hx_mem
        rw [hself, sub_self, zero_pow (by norm_num)]
        positivity
      · push Not at hx10
        have h10_mem : (10 : ℝ) ∈ feasibleSet g := mem_feasibleSet_iff.2 fun j ↦ by
          fin_cases j <;> simp [g]
        have hX_le :=
          Optimization.norm_convexProj_sub_sq_add_norm_sq_le hX_ne hX_closed hX_conv x h10_mem
        have hp1_mem := Optimization.convexProj_mem
          ⟨0, mem_constraintFeasibleSet_iff.2 (by simp [g])⟩
          (isClosed_constraintFeasibleSet (hg_cont 1))
          (convex_constraintFeasibleSet (hg_conv 1)) x
        have hp1_le : p₁ ≤ 10 := by
          simpa [p₁, mem_constraintFeasibleSet_iff, g, sub_nonpos] using hp1_mem
        simp only [Real.norm_eq_abs, sq_abs] at hX_le
        have hp_le : (x - pX) ^ 2 ≤ (x - 10) ^ 2 := by
          rw [show (x - pX) ^ 2 = (pX - x) ^ 2 by ring]
          linarith [sq_nonneg (pX - 10)]
        have h10p1 : (x - 10) ^ 2 ≤ (x - p₁) ^ 2 := by nlinarith
        linarith [sq_nonneg (x - p₀)]
  simp only [Fin.sum_univ_two, uniformFintype_fin_apply_toReal, Nat.cast_ofNat]
  change (1 / 2 : ℝ) * ‖x - pX‖ ^ 2 ≤ (2 : ℝ)⁻¹ * ‖x - p₀‖ ^ 2 + (2 : ℝ)⁻¹ * ‖x - p₁‖ ^ 2
  linarith

private lemma nhpsInnerLoop_beta_one_affine_upper {γ : ℝ} (hγ : 0 ≤ γ) {η : ℝ≥0} (hη : 0 < η)
    {z : ℝ} (hz : z ≤ 10) (s : ℕ) (x : ℝ) :
    let g : Fin 2 → ℝ → ℝ := fun j u ↦ if j.val = 0 then -u else u - 10
    let dg : Fin 2 → ℝ → ℝ := fun j _ ↦ if j.val = 0 then -1 else 1
    nhpsInnerLoop (fun _ ↦ (0 : EReal)) γ g dg 1 η 1 z (s + 1) x = z := by
  intro g dg
  set u := nhpsInnerLoop (fun _ ↦ (0 : EReal)) γ g dg 1 η 1 z s x
  rw [nhpsInnerLoop_succ, nhpsInnerStep_def]
  have h1η : Real.toNNReal (1 : ℝ) * η = η := by rw [Real.toNNReal_one, one_mul]
  have hpts : (1 - (1 : ℝ)) • u + (1 : ℝ) • z = z := by simp
  rw [h1η, hpts, hingeProxStep_zero_reg hγ g dg 1 hη u z]
  have hlin : linearizedConstraint g dg 1 z u = z - 10 := by
    simp [linearizedConstraint_def, g, dg]
  have hhinge : hinge (linearizedConstraint g dg 1 z u) = 0 := by
    rw [hlin, hinge_def, max_eq_left (sub_nonpos.2 hz)]
  simp [hhinge]

/-- **Theorem `\ref{nhps-thm}` (`\eqref{nhps-sfo}`) `B_⋆^2` counterexample (`arxiv15.tex:788`):**
with `H = ℝ`, `n = 1`, `m = 2`, `T = 2`, `f₀(x) = (1 / 2) * (x + 1 / 1000)^2` (`μ = Lf = 1`),
affine constraints `g₀(x) = -x`, `g₁(x) = x - 10` (`Lg = 0`, `r = 1 / 2`), `h = 0`, `x₁ = x⋆ = 0`
(`Bx = 0`), Slater point `xTil = 1` (`ν = 1, Btilde = 1`), `B⋆ = (1 / 1000)^2`, and `σ⋆^2 = 0`,
every hypothesis of Theorem `\ref{nhps-thm}` (and `\ref{sig}`) holds, yet the actual expectation
`𝔼[‖x_2 - x⋆‖^2] ≥ (1 / 2) * (4 / 33000)^2` strictly exceeds the paper's `\eqref{nhps-sfo}`
right-hand side `1.2e-10` written with `B_⋆^2` (`20` vs `40` and `B_⋆^2` vs `2 * B_⋆`). -/
theorem exists_nhps_thm_bstar_sq_counterexample :
    ∃ (n m T : ℕ) (p : PMF (Fin n)) (q : PMF (Fin m))
      (μ Lf Lg ν r Bx Btilde Bstar sigStarSq : ℝ)
      (f : Fin n → ℝ → ℝ) (df : Fin n → ℝ → ℝ) (h : ℝ → EReal)
      (g : Fin m → ℝ → ℝ) (dg : Fin m → ℝ → ℝ) (x₁ xTil xStar vh : ℝ),
      0 < μ ∧ 0 < Lf ∧ μ ≤ Lf ∧ 0 < ν ∧ 0 < r ∧ 1 ≤ T ∧
      (∀ i : Fin n, StrongConvexOn univ μ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i)) ∧
      TauCeti.IsProper h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧ LowerSemicontinuous h ∧
      (∀ j : Fin m, ConvexOn ℝ univ (g j)) ∧
      (∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j)) ∧
      HasLinearRegularity g q r ∧
      ‖x₁ - xStar‖ ≤ Bx ∧ ‖x₁ - xStar‖ ^ 2 ≤ Bx ^ 2 ∧
      h xTil ≠ ⊤ ∧ (∀ j : Fin m, g j xTil ≤ -ν) ∧
      xStar ∈ feasibleSet g ∧ h xStar ≠ ⊤ ∧
      ((∑ i : Fin n, (p i).toReal * f i xTil) + (h xTil).toReal -
        (∑ i : Fin n, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde) ∧
      vh ∈ TauCeti.subdifferential (innerₗ ℝ) h xStar ∧
      (∀ u ∈ feasibleSet g,
        0 ≤ ⟪(∑ i : Fin n, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ) ∧
      ‖∑ i : Fin n, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar ∧
      (∑ i : Fin n, (p i).toReal *
        ‖df i xStar - ∑ k : Fin n, (p k).toReal • df k xStar‖ ^ 2 ≤ sigStarSq) ∧
      let η : ℕ → ℝ≥0 := fun s ↦ Real.toNNReal (nhpsStepsize μ Lf s)
      let BhFn : ℕ → ℝ → ℝ := fun s z ↦ nhpsAdaptiveRegBound (η s) Btilde Bstar z xTil
      let γFn : ℕ → ℝ → ℝ := fun s z ↦ nhpsAdaptivePenaltyParam z xTil (η s) ν (BhFn s z)
      let βFn : ℕ → ℝ → ℝ := fun s z ↦ nhpsAdaptiveBeta ν Lg (η s) (BhFn s z) z xTil
      let τFn : ℕ → ℝ → ℕ :=
        fun s z ↦ nhpsAdaptiveInnerIters μ Lf Lg ν (η s) (BhFn s z) s z xTil
      4 * (μ + Lf) ^ 4 * Bx ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ) ^ 2) +
        20 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ)) *
          ((1 + 1 / r) * Bstar ^ 2 + 2 * sigStarSq) <
        ∫ ω, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (T - 1) ω - xStar‖ ^ 2
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) := by
  let p := PMF.uniformFintype (Fin 1)
  let q := PMF.uniformFintype (Fin 2)
  let f : Fin 1 → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x + 1 / 1000) ^ 2
  let df : Fin 1 → ℝ → ℝ := fun _ x ↦ x + 1 / 1000
  let h : ℝ → EReal := fun _ ↦ 0
  let g : Fin 2 → ℝ → ℝ := fun j x ↦ if j.val = 0 then -x else x - 10
  let dg : Fin 2 → ℝ → ℝ := fun j _ ↦ if j.val = 0 then -1 else 1
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hh_conv : Convex ℝ {z : ℝ × ℝ | h z.1 ≤ z.2} := by
    have heq : {z : ℝ × ℝ | (0 : EReal) ≤ z.2} = {z : ℝ × ℝ | (0 : ℝ) ≤ z.2} := by
      ext z; simp [← EReal.coe_zero]
    rw [heq]; exact convex_halfSpace_ge ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0
  have hg_conv : ∀ j : Fin 2, ConvexOn ℝ univ (g j) := fun j ↦ by
    fin_cases j
    · exact (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ
    · exact ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ).sub (concaveOn_const 10 convex_univ)
  have hg_smooth : ∀ j : Fin 2, TauCeti.HasLipschitzGrad 0 (g j) (dg j) := fun j ↦ by
    fin_cases j
    · refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp [dg]⟩
      have hd := (hasFDerivAt_id (𝕜 := ℝ) x).neg
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [dg, innerSL_apply_apply (𝕜 := ℝ)]
    · refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp [dg]⟩
      have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const (10 : ℝ)
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [dg, innerSL_apply_apply (𝕜 := ℝ)]
  have hvh_sub : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) h 0 :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ)
      hh_prop.ne_bot (EReal.coe_ne_top 0)).2 fun z _ ↦ by simp [h]
  refine ⟨1, 2, 2, p, q, 1, 1, 0, 1, 1 / 2, 0, 1, (1 / 1000) ^ 2, 0, f, df, h, g, dg, 0, 1, 0, 0,
    one_pos, one_pos, le_rfl, one_pos, by norm_num, by norm_num,
    fun _ ↦ convex_real_strongConvexOn_half_shift _,
    fun _ ↦ hasLipschitzGrad_half_shift _,
    hh_prop, hh_conv, lowerSemicontinuous_const, hg_conv, hg_smooth,
    linearRegularity_fin2_interval,
    by simp, by simp, EReal.coe_ne_top 0,
    fun j ↦ by fin_cases j <;> norm_num [g],
    mem_feasibleSet_iff.2 fun j ↦ by fin_cases j <;> norm_num [g],
    EReal.coe_ne_top 0,
    by simp [p, f, h]; norm_num,
    hvh_sub,
    fun u hu ↦ by
      have hu0 : 0 ≤ u := by simpa [g] using mem_feasibleSet_iff.1 hu 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, smul_eq_mul,
        Finset.sum_singleton, add_zero, sub_zero, RCLike.inner_apply, conj_trivial, ge_iff_le]
      positivity,
    by simp [p, df],
    by simp [p, df],
    ?_⟩
  intro η BhFn γFn βFn τFn
  have hT1 : (2 - 1 : ℕ) = 1 := rfl
  rw [hT1, integral_pi_toMeasure_eq_sum]
  simp_rw [smul_eq_mul]
  let ω₀ : Fin 1 → Fin 1 × Fin 2 := fun _ ↦ (0, 1)
  have hsingle :
      (∏ s : Fin 1, ((p.prod q) (ω₀ s)).toReal) *
          ‖nhpsTraj df h g dg η γFn βFn τFn 0 1 ω₀ - 0‖ ^ 2 ≤
        ∑ ω : Fin 1 → Fin 1 × Fin 2,
          (∏ s : Fin 1, ((p.prod q) (ω s)).toReal) *
            ‖nhpsTraj df h g dg η γFn βFn τFn 0 1 ω - 0‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun ω : Fin 1 → Fin 1 × Fin 2 ↦
        (∏ s : Fin 1, ((p.prod q) (ω s)).toReal) *
          ‖nhpsTraj df h g dg η γFn βFn τFn 0 1 ω - 0‖ ^ 2)
      (fun (ω : Fin 1 → Fin 1 × Fin 2) _ ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (sq_nonneg _))
      (Finset.mem_univ ω₀)
  have hη1 : (η 1 : ℝ) = 4 / 33 := by
    simp only [η, nhpsStepsize_def, Nat.cast_one]
    rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
  have hη1_pos : 0 < η 1 := Real.toNNReal_pos.2 (nhpsStepsize_pos one_pos one_pos 1)
  have hz : (0 : ℝ) - (η 1 : ℝ) * df 0 0 = -4 / 33000 := by
    simp only [hη1, df, zero_add]; norm_num
  have hβ : βFn 1 (-4 / 33000) = 1 := by
    simp only [βFn, nhpsAdaptiveBeta_def]; norm_num
  have hγ_nn : 0 ≤ γFn 1 (-4 / 33000) :=
    nhpsAdaptivePenaltyParam_nonneg _ _ (η 1) (by norm_num)
      (nhpsAdaptiveRegBound_nonneg (η 1) (by norm_num) (by norm_num) _ _)
  have hτ_pos : 1 ≤ τFn 1 (-4 / 33000) := one_le_nhpsAdaptiveInnerIters 1 1 0 1 _ _ 1 _ 1
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hτ_pos)
  have hval : nhpsTraj df h g dg η γFn βFn τFn 0 1 ω₀ = -4 / 33000 := by
    rw [nhpsTraj_succ, nhpsTraj_zero, nhpsOuterStep_def]
    simp only [ω₀, smul_eq_mul, hz, hβ, hs]
    exact nhpsInnerLoop_beta_one_affine_upper hγ_nn hη1_pos (by norm_num) s 0
  have hw₀ :
      (∏ s : Fin 1, ((p.prod q) (ω₀ s)).toReal) *
          ‖nhpsTraj df h g dg η γFn βFn τFn 0 1 ω₀ - 0‖ ^ 2 =
        (1 / 2 : ℝ) * (-4 / 33000) ^ 2 := by
    simp only [Fin.prod_univ_one, ω₀, pmf_prod_apply_toReal, p, q, uniformFintype_fin_apply_toReal,
      Nat.cast_one, Nat.cast_ofNat, hval, sub_zero]
    norm_num
  rw [hw₀] at hsingle
  norm_num at hsingle ⊢
  linarith

/-- **Algorithm `\ref{algo:NHPS}` line 10 (`arxiv15.tex:671`) `u_{τ_t}` counterexample:**
Algorithm 3 runs `τ_t` steps `u_{s+1} = nhpsInnerStep ... u_s` starting from `u₁ = x_t` and writes
`x_{t+1} = u_{τ_t}` (`τ_t - 1` steps). At `τ_t = 1` on `H = ℝ`, `g₀(x) = x`, `h = 0`, `x₁ = 1`,
`xTil = -1`, `z = 0`, `η = 1`, `y_t = 0`, `u_1 = x₁ = 1` violates Lemma `\ref{contract}`
(`1 ≰ 0`), whereas `u_{τ_t + 1} = u_2 = 0` achieves the claimed contraction `0 ≤ 0`. -/
theorem nhps_alg3_index_counterexample :
    let h : ℝ → EReal := fun _ ↦ 0
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let dg : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let η : ℝ≥0 := 1
    let ν : ℝ := 1
    let Lg : ℝ := 0
    let z : ℝ := 0
    let x₁ : ℝ := 1
    let xTil : ℝ := -1
    let γ := nhpsPenaltyParam z xTil η ν
    let β := nhpsBeta ν Lg z xTil
    let y := nhpsSubproblemPoint h g 0 η z
    (((1 - β) / (1 + β)) ^ (1 : ℕ) * ‖x₁ - y‖ ^ 2 <
        ‖nhpsInnerLoop h γ g dg 0 η β z (1 - 1) x₁ - y‖ ^ 2) ∧
      ‖nhpsInnerLoop h γ g dg 0 η β z 1 x₁ - y‖ ^ 2 ≤
        ((1 - β) / (1 + β)) ^ (1 : ℕ) * ‖x₁ - y‖ ^ 2 := by
  intro h g dg η ν Lg z x₁ xTil γ β y
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} := by
    have heq : {p : ℝ × ℝ | (0 : EReal) ≤ p.2} = {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} := by
      ext p; simp [← EReal.coe_zero]
    rw [heq]; exact convex_halfSpace_ge ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0
  have hfeas : ∃ u₀ ∈ constraintFeasibleSet g 0, h u₀ ≠ ⊤ :=
    ⟨0, mem_constraintFeasibleSet_iff.2 (by simp [g]), EReal.coe_ne_top 0⟩
  have hy0 : y = 0 := by
    have hsc := nhpsSubproblemPoint_strong_convex_ineq hh_prop hh_conv lowerSemicontinuous_const
      (convexOn_id convex_univ) continuous_id hfeas (zero_lt_one : 0 < η) z
      (u := 0) (by simp [g]) (EReal.coe_ne_top 0)
    change 2 * (1 : ℝ) * 0 + ‖0 - y‖ ^ 2 + ‖0 - y‖ ^ 2 ≤ 2 * (1 : ℝ) * 0 + ‖0 - (0 : ℝ)‖ ^ 2 at hsc
    simp only [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, mul_zero, zero_add, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsc
    nlinarith [sq_nonneg y]
  have hβ1 : β = 1 := by simp [β, nhpsBeta_def, ν, Lg]
  have hγ_half : γ = 1 / 2 := by norm_num [γ, nhpsPenaltyParam_def, z, xTil, η, ν]
  have hu2 : nhpsInnerLoop h γ g dg 0 η β z 1 x₁ = 0 := by
    rw [nhpsInnerLoop_succ, nhpsInnerLoop_zero, nhpsInnerStep_def, hβ1, hγ_half]
    simp only [Real.toNNReal_one, one_mul, sub_self, zero_smul, one_smul, zero_add]
    dsimp only [h]
    rw [hingeProxStep_zero_reg (by norm_num) g dg 0 zero_lt_one x₁ z]
    simp [linearizedConstraint_def, g, dg, z, x₁]
  rw [hu2]
  simp only [Nat.sub_self, nhpsInnerLoop_zero, hy0, hβ1, sub_self, zero_div, pow_one,
    zero_mul, sub_zero]
  norm_num

end NHPSCounterexamples

end Papers.arxiv_2512_13017

end
