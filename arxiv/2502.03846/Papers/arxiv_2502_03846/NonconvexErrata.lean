module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Mayetri Gupta, Jacob
   Westerhout, TrungTin Nguyen, "On the large-sample limits of some Bayesian model evaluation
   statistics", arXiv:2502.03846, https://arxiv.org/abs/2502.03846. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_03846.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Non-Convex Domain Counterexamples to Proposition 3 (`arXiv:2502.03846`)

Formal counterexamples, proved under standard Lean axioms, witnessing that Proposition 3 Parts 1
and 2 (`main.tex`, Section 2.4, lines 591–602) fail when the locally closed parameter domain
`T ⊆ EuclideanSpace ℝ (Fin pDim)` is non-convex (and, in Part 2, when the maximizer `θ₀` lies on
the boundary of `T`):

- **Parameter domain**: `tNonconvex = [-2, -1] ∪ [1, 2] ⊂ EuclideanSpace ℝ (Fin 1)`, which is
  compact (hence locally closed) and non-convex (`0 ∉ tNonconvex` and
  `ptPos1 ∉ interior tNonconvex`).
- **Sample space & IID observations**: `nonconvexSampleLaw = ⊗_{n ∈ ℕ} Laplace(0, 1)` on `ℕ → ℝ`
  with coordinate projections `nonconvexSampleSeq i ω = ω i`, which are mutually independent and
  identically distributed with mean `0` and second moment `2`.
- **Normalized Lebesgue probability densities**: `jumpPdfLik` and `bdryJumpPdfLik` are unit-variance
  Gaussian probability density functions `N(m(θ), 1)` on `ℝ`, satisfying `∫ x : ℝ, p x θ = 1` and
  `0 < p x θ` for every `θ : EuclideanSpace ℝ (Fin 1)` (`integral_jumpPdfLik_eq_one`,
  `integral_bdryJumpPdfLik_eq_one`).
- **Part 1 counterexample**: Under `asymPriorNonconvex = (1/3)(δ_{-3/2} + δ_{3/2} + δ_1)` and
  `jumpPdfLik`, every open ball around `ptPos32` has positive prior mass and `A1`, `A2`, `A2a`,
  `A2b`, `A5`, `A6` (with weak limit `symPriorNonconvex` of mean `0 ∉ tNonconvex`), and `A7` all
  hold, yet `posteriorMean Π_n ∉ tNonconvex` for all `(n, ω)` and `dicStat` fails to converge to
  Proposition 3 Part 1's formula (`not_dicStat_tendsto_prop3_part1_of_nonconvex`).
- **Part 2 counterexample**: Under `bdryPriorNonconvex = (1/2)(δ_{-3/2} + δ_1)` and
  `bdryJumpPdfLik`, every open ball around the unique maximizer `ptPos1` has positive prior mass
  and `A1`–`A5`, `A2a`, `A2b`, and `A7` all hold, yet `posteriorMean Π_n` converges to `ptPos1`
  from `(-1, 1) ⊂ ℝ \ tNonconvex` almost surely and `dicStat` fails to converge to
  `-2 popLogLik ptPos1` (`not_dicStat_tendsto_prop3_part2_of_nonconvex`).

## Main declarations

- `Papers.arxiv_2502_03846.tNonconvex`,
  `Papers.arxiv_2502_03846.nonconvexSampleLaw`,
  `Papers.arxiv_2502_03846.nonconvexSampleSeq`
- `Papers.arxiv_2502_03846.jumpPdfLik`,
  `Papers.arxiv_2502_03846.integral_jumpPdfLik_eq_one`,
  `Papers.arxiv_2502_03846.bdryJumpPdfLik`,
  `Papers.arxiv_2502_03846.integral_bdryJumpPdfLik_eq_one`
- `Papers.arxiv_2502_03846.posteriorMean_symPriorNonconvex_eq_zero`,
  `Papers.arxiv_2502_03846.posteriorMean_asymPriorNonconvex_not_mem`,
  `Papers.arxiv_2502_03846.eventually_posteriorMean_bdryPriorNonconvex_not_mem_ae`
- `Papers.arxiv_2502_03846.not_dicStat_tendsto_prop3_part1_of_nonconvex`,
  `Papers.arxiv_2502_03846.not_dicStat_tendsto_prop3_part2_of_nonconvex`

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 2.4 (`L591–602`): Proposition 3 Parts 1 and 2 without
    convexity of `T` or interiority of `θ₀`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_03846

section NonconvexDIC

/-- Disconnected non-convex compact subset `[-2, -1] ∪ [1, 2]` of `EuclideanSpace ℝ (Fin 1)`. -/
def tNonconvex : Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ | θ 0 ∈ Icc (-2 : ℝ) (-1) ∪ Icc (1 : ℝ) 2}

lemma T_nonconvex_def :
    tNonconvex =
      {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Icc (-2 : ℝ) (-1) ∪ Icc (1 : ℝ) 2} := by rfl

@[simp]
lemma mem_T_nonconvex_iff {θ : EuclideanSpace ℝ (Fin 1)} :
    θ ∈ tNonconvex ↔ θ 0 ∈ Icc (-2 : ℝ) (-1) ∪ Icc (1 : ℝ) 2 := by rfl

private noncomputable def euc1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)

@[simp]
private lemma euc1_apply (r : ℝ) (i : Fin 1) : euc1 r i = r := by rfl

private lemma continuous_euc1 : Continuous euc1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma continuous_eval_zero : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

private lemma ext_fin1 {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; rw [Fin.eq_zero i]; exact h

private lemma norm_eq_abs_eval_zero (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simpa [Real.norm_eq_abs] using Real.sqrt_sq_eq_abs (x 0)

private lemma euc1_mem_T_nonconvex {r : ℝ} (hr : r ∈ Icc (-2 : ℝ) (-1) ∪ Icc (1 : ℝ) 2) :
    euc1 r ∈ tNonconvex := by simpa [mem_T_nonconvex_iff] using hr

/-- `0` does not belong to `tNonconvex`. -/
theorem zero_not_mem_T_nonconvex : (0 : EuclideanSpace ℝ (Fin 1)) ∉ tNonconvex := by
  simp [mem_T_nonconvex_iff]

/-- `tNonconvex` is not convex. -/
theorem not_convex_T_nonconvex : ¬ Convex ℝ tNonconvex := by
  intro hconv
  have hm1 : euc1 (-1) ∈ tNonconvex := euc1_mem_T_nonconvex (Or.inl (by norm_num))
  have hp1 : euc1 1 ∈ tNonconvex := euc1_mem_T_nonconvex (Or.inr (by norm_num))
  have hmid := hconv hm1 hp1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • euc1 (-1) + (1 / 2 : ℝ) • euc1 1 = 0 from ext_fin1 (by simp)] at hmid
  exact zero_not_mem_T_nonconvex hmid

/-- `tNonconvex` is compact. -/
theorem isCompact_T_nonconvex : IsCompact tNonconvex := by
  have himg : tNonconvex = euc1 '' (Icc (-2 : ℝ) (-1) ∪ Icc (1 : ℝ) 2) := by
    ext θ; refine ⟨fun h ↦ ⟨θ 0, h, ext_fin1 rfl⟩, ?_⟩
    rintro ⟨r, hr, rfl⟩; exact euc1_mem_T_nonconvex hr
  rw [himg]; exact (isCompact_Icc.union isCompact_Icc).image continuous_euc1

/-- `tNonconvex` is locally closed in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isLocallyClosed_T_nonconvex : IsLocallyClosed tNonconvex :=
  isCompact_T_nonconvex.isClosed.isLocallyClosed

/-- Support point `-3 / 2` in `↥tNonconvex`. -/
noncomputable def ptNeg32 : ↥tNonconvex :=
  ⟨euc1 (-3 / 2), euc1_mem_T_nonconvex (Or.inl (by norm_num))⟩

/-- Support point `3 / 2` in `↥tNonconvex`. -/
noncomputable def ptPos32 : ↥tNonconvex :=
  ⟨euc1 (3 / 2), euc1_mem_T_nonconvex (Or.inr (by norm_num))⟩

/-- Boundary support point `1` in `↥tNonconvex`. -/
noncomputable def ptPos1 : ↥tNonconvex :=
  ⟨euc1 1, euc1_mem_T_nonconvex (Or.inr (by norm_num))⟩

@[simp] lemma coe_ptNeg32_zero : (ptNeg32 : EuclideanSpace ℝ (Fin 1)) 0 = -3 / 2 := by rfl
@[simp] lemma coe_ptPos32_zero : (ptPos32 : EuclideanSpace ℝ (Fin 1)) 0 = 3 / 2 := by rfl
@[simp] lemma coe_ptPos1_zero : (ptPos1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by rfl

/-- The boundary point `ptPos1` does not belong to `interior tNonconvex`. -/
theorem ptPos1_not_mem_interior_T_nonconvex :
    (ptPos1 : EuclideanSpace ℝ (Fin 1)) ∉ interior tNonconvex := by
  intro hmem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist : dist (euc1 (1 - δ)) (ptPos1 : EuclideanSpace ℝ (Fin 1)) < r := by
    rw [dist_eq_norm, norm_eq_abs_eval_zero]
    simp only [PiLp.sub_apply, euc1_apply, coe_ptPos1_zero, sub_sub_cancel_left, abs_neg,
      abs_of_pos hδ_pos]
    exact hδ_lt
  have hin : euc1 (1 - δ) ∈ tNonconvex := hball hdist
  rw [mem_T_nonconvex_iff, euc1_apply] at hin
  rcases hin with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

/-- Non-degenerate infinite-sample IID product probability measure `⊗_{n ∈ ℕ} Laplace(0, 1)` on
`ℕ → ℝ` used for the non-convex Proposition 3 counterexamples. -/
noncomputable def nonconvexSampleLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1

lemma nonconvexSampleLaw_def :
    nonconvexSampleLaw =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1) := by rfl

/-- Coordinate projection sequence `X_i(ω) = ω i` on `ℕ → ℝ`. -/
def nonconvexSampleSeq (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

lemma nonconvexSampleSeq_def : nonconvexSampleSeq = fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i := by rfl

@[simp]
lemma nonconvexSampleSeq_apply (i : ℕ) (ω : ℕ → ℝ) : nonconvexSampleSeq i ω = ω i := by rfl

/-- `nonconvexSampleLaw` is a probability measure on `ℕ → ℝ`. -/
instance isProbabilityMeasure_nonconvexSampleLaw : IsProbabilityMeasure nonconvexSampleLaw := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  rw [nonconvexSampleLaw_def]
  infer_instance

/-- `nonconvexSampleSeq` is mutually independent under `nonconvexSampleLaw`. -/
theorem iIndepFun_nonconvexSampleSeq :
    ProbabilityTheory.iIndepFun nonconvexSampleSeq nonconvexSampleLaw := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  rw [nonconvexSampleLaw_def, nonconvexSampleSeq_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1)
    (X := fun _ ↦ id) (fun _ ↦ measurable_id)

/-- `nonconvexSampleSeq` is identically distributed across all sample indices under
`nonconvexSampleLaw`. -/
theorem identDistrib_nonconvexSampleSeq (i j : ℕ) :
    ProbabilityTheory.IdentDistrib (nonconvexSampleSeq i) (nonconvexSampleSeq j)
      nonconvexSampleLaw nonconvexSampleLaw := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hi := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1) i
  have hj := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1) j
  refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, ?_⟩
  rw [nonconvexSampleLaw_def, nonconvexSampleSeq_def, hi.map_eq, hj.map_eq]

/-- Symmetric two-point probability prior `(1/2) δ_{-3/2} + (1/2) δ_{3/2}` on `↥tNonconvex`. -/
noncomputable def symPriorNonconvex : Measure ↥tNonconvex :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac ptNeg32 + Measure.dirac ptPos32)

lemma symPriorNonconvex_def :
    symPriorNonconvex = (1 / 2 : ℝ≥0∞) • (Measure.dirac ptNeg32 + Measure.dirac ptPos32) := by
  rfl

/-- Three-point probability prior `(1/3) (δ_{-3/2} + δ_{3/2} + δ_{1})` on `↥tNonconvex`. -/
noncomputable def asymPriorNonconvex : Measure ↥tNonconvex :=
  (1 / 3 : ℝ≥0∞) • (Measure.dirac ptNeg32 + Measure.dirac ptPos32 + Measure.dirac ptPos1)

lemma asymPriorNonconvex_def :
    asymPriorNonconvex =
      (1 / 3 : ℝ≥0∞) •
        (Measure.dirac ptNeg32 + Measure.dirac ptPos32 + Measure.dirac ptPos1) := by rfl

/-- Boundary two-point probability prior `(1/2) δ_{-3/2} + (1/2) δ_{1}` on `↥tNonconvex`. -/
noncomputable def bdryPriorNonconvex : Measure ↥tNonconvex :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac ptNeg32 + Measure.dirac ptPos1)

lemma bdryPriorNonconvex_def :
    bdryPriorNonconvex = (1 / 2 : ℝ≥0∞) • (Measure.dirac ptNeg32 + Measure.dirac ptPos1) := by
  rfl

/-- Location parameter `m₁(θ)` equal to `|θ 0| - 3/2` for `θ ≠ 0` (including all `θ ∈ tNonconvex`)
and `2` at `0 ∉ tNonconvex`. -/
noncomputable def jumpMean (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if θ = 0 then 2 else |θ 0| - (3 : ℝ) / 2

lemma jumpMean_def :
    jumpMean = fun (θ : EuclideanSpace ℝ (Fin 1)) ↦
      if θ = 0 then (2 : ℝ) else |θ 0| - (3 : ℝ) / 2 := by rfl

@[simp]
lemma jumpMean_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    jumpMean θ = if θ = 0 then 2 else |θ 0| - (3 : ℝ) / 2 := by rfl

/-- Unit-variance Gaussian Lebesgue probability density `N(jumpMean θ, 1)` on `ℝ`. -/
noncomputable def jumpPdfLik (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (jumpMean θ) 1 x

lemma jumpPdfLik_def :
    jumpPdfLik = fun (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) ↦
      ProbabilityTheory.gaussianPDFReal (jumpMean θ) 1 x := by rfl

@[simp]
lemma jumpPdfLik_apply (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    jumpPdfLik x θ = ProbabilityTheory.gaussianPDFReal (jumpMean θ) 1 x := by rfl

/-- For every `θ : EuclideanSpace ℝ (Fin 1)`, `x ↦ jumpPdfLik x θ` is a genuine normalized
probability density function with respect to Lebesgue measure (`∫ x, jumpPdfLik x θ = 1`). -/
theorem integral_jumpPdfLik_eq_one (θ : EuclideanSpace ℝ (Fin 1)) :
    ∫ x : ℝ, jumpPdfLik x θ = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one (jumpMean θ) one_ne_zero

/-- `jumpPdfLik` is strictly positive everywhere on `ℝ × EuclideanSpace ℝ (Fin 1)`. -/
theorem jumpPdfLik_pos (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : 0 < jumpPdfLik x θ :=
  ProbabilityTheory.gaussianPDFReal_pos (jumpMean θ) 1 x one_ne_zero

/-- Location parameter `m₂(θ)` equal to `θ 0 - 1` on `tNonconvex` and `4` outside `tNonconvex`. -/
noncomputable def bdryJumpMean (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if (-2 ≤ θ 0 ∧ θ 0 ≤ -1) ∨ (1 ≤ θ 0 ∧ θ 0 ≤ 2) then θ 0 - 1 else 4

lemma bdryJumpMean_def :
    bdryJumpMean = fun (θ : EuclideanSpace ℝ (Fin 1)) ↦
      if (-2 ≤ θ 0 ∧ θ 0 ≤ -1) ∨ (1 ≤ θ 0 ∧ θ 0 ≤ 2) then θ 0 - 1 else (4 : ℝ) := by rfl

@[simp]
lemma bdryJumpMean_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    bdryJumpMean θ = if (-2 ≤ θ 0 ∧ θ 0 ≤ -1) ∨ (1 ≤ θ 0 ∧ θ 0 ≤ 2) then θ 0 - 1 else 4 := by
  rfl

private lemma bdryJumpMean_of_mem {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ tNonconvex) :
    bdryJumpMean θ = θ 0 - 1 := by
  rw [bdryJumpMean_apply, ite_eq_left_iff]
  exact fun h ↦ absurd hθ h

private lemma bdryJumpMean_of_not_mem {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∉ tNonconvex) :
    bdryJumpMean θ = 4 := by
  rw [bdryJumpMean_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hθ

/-- Unit-variance Gaussian Lebesgue probability density `N(bdryJumpMean θ, 1)` on `ℝ`. -/
noncomputable def bdryJumpPdfLik (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (bdryJumpMean θ) 1 x

lemma bdryJumpPdfLik_def :
    bdryJumpPdfLik = fun (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) ↦
      ProbabilityTheory.gaussianPDFReal (bdryJumpMean θ) 1 x := by rfl

@[simp]
lemma bdryJumpPdfLik_apply (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    bdryJumpPdfLik x θ = ProbabilityTheory.gaussianPDFReal (bdryJumpMean θ) 1 x := by rfl

/-- For every `θ : EuclideanSpace ℝ (Fin 1)`, `x ↦ bdryJumpPdfLik x θ` is a genuine normalized
probability density function with respect to Lebesgue measure (`∫ x, bdryJumpPdfLik x θ = 1`). -/
theorem integral_bdryJumpPdfLik_eq_one (θ : EuclideanSpace ℝ (Fin 1)) :
    ∫ x : ℝ, bdryJumpPdfLik x θ = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one (bdryJumpMean θ) one_ne_zero

/-- `bdryJumpPdfLik` is strictly positive everywhere on `ℝ × EuclideanSpace ℝ (Fin 1)`. -/
theorem bdryJumpPdfLik_pos (x : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : 0 < bdryJumpPdfLik x θ :=
  ProbabilityTheory.gaussianPDFReal_pos (bdryJumpMean θ) 1 x one_ne_zero

private lemma isProb_twoPoint {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)) := by
  refine ⟨?_⟩
  simp only [smul_apply, smul_eq_mul, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma isProb_threePoint {α : Type*} [MeasurableSpace α] (a b c : α) :
    IsProbabilityMeasure
      ((1 / 3 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b + Measure.dirac c)) := by
  refine ⟨?_⟩
  simp only [smul_apply, smul_eq_mul, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `symPriorNonconvex` is a probability measure on `↥tNonconvex`. -/
theorem isProbabilityMeasure_symPriorNonconvex : IsProbabilityMeasure symPriorNonconvex := by
  rw [symPriorNonconvex_def]; exact isProb_twoPoint _ _

/-- `asymPriorNonconvex` is a probability measure on `↥tNonconvex`. -/
theorem isProbabilityMeasure_asymPriorNonconvex : IsProbabilityMeasure asymPriorNonconvex := by
  rw [asymPriorNonconvex_def]; exact isProb_threePoint _ _ _

/-- `bdryPriorNonconvex` is a probability measure on `↥tNonconvex`. -/
theorem isProbabilityMeasure_bdryPriorNonconvex : IsProbabilityMeasure bdryPriorNonconvex := by
  rw [bdryPriorNonconvex_def]; exact isProb_twoPoint _ _

/-- Every open ball around `ptPos32` in `↥tNonconvex` has strictly positive `asymPriorNonconvex`
mass. -/
theorem ball_pos_asymPriorNonconvex {ρ : ℝ} (hρ : 0 < ρ) :
    0 < asymPriorNonconvex (ball ptPos32 ρ) := by
  rw [asymPriorNonconvex_def]; simp only [smul_apply, smul_eq_mul, add_apply]
  have h1 : (1 : ℝ≥0∞) ≤ Measure.dirac ptPos32 (ball ptPos32 ρ) := by
    rw [Measure.dirac_apply_of_mem (mem_ball_self hρ)]
  have hge : (1 / 3 : ℝ≥0∞) * 1 ≤ (1 / 3 : ℝ≥0∞) *
      (Measure.dirac ptNeg32 (ball ptPos32 ρ) + Measure.dirac ptPos32 (ball ptPos32 ρ) +
        Measure.dirac ptPos1 (ball ptPos32 ρ)) := by
    gcongr; exact le_trans h1 (le_trans le_add_self le_self_add)
  exact lt_of_lt_of_le (by norm_num) hge

/-- Every open ball around `ptPos1` in `↥tNonconvex` has strictly positive `bdryPriorNonconvex`
mass. -/
theorem ball_pos_bdryPriorNonconvex {ρ : ℝ} (hρ : 0 < ρ) :
    0 < bdryPriorNonconvex (ball ptPos1 ρ) := by
  rw [bdryPriorNonconvex_def]; simp only [smul_apply, smul_eq_mul, add_apply]
  have h1 : (1 : ℝ≥0∞) ≤ Measure.dirac ptPos1 (ball ptPos1 ρ) := by
    rw [Measure.dirac_apply_of_mem (mem_ball_self hρ)]
  have hge : (1 / 2 : ℝ≥0∞) * 1 ≤ (1 / 2 : ℝ≥0∞) *
      (Measure.dirac ptNeg32 (ball ptPos1 ρ) + Measure.dirac ptPos1 (ball ptPos1 ρ)) := by
    gcongr; exact le_trans h1 le_add_self
  exact lt_of_lt_of_le (by norm_num) hge

private lemma integral_twoPoint {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a b : α) (f : α → E) :
    ∫ x, f x ∂((1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)) =
      (1 / 2 : ℝ) • (f a + f b) := by
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  norm_num

private lemma integral_weightedTwoPoint {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : α) {wa wb : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (f : α → E) :
    ∫ x, f x ∂(ENNReal.ofReal wa • Measure.dirac a + ENNReal.ofReal wb • Measure.dirac b) =
      wa • f a + wb • f b := by
  have ha := (integrable_dirac (f := f) (a := a) eNorm_lt_top).smul_measure
    (c := ENNReal.ofReal wa) ENNReal.ofReal_ne_top
  have hb := (integrable_dirac (f := f) (a := b) eNorm_lt_top).smul_measure
    (c := ENNReal.ofReal wb) ENNReal.ofReal_ne_top
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hwa, ENNReal.toReal_ofReal hwb]

private lemma integral_threePoint {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a b c : α) (f : α → E) :
    ∫ x, f x ∂((1 / 3 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b + Measure.dirac c)) =
      (1 / 3 : ℝ) • (f a + f b + f c) := by
  have hab := (integrable_dirac (f := f) (a := a) eNorm_lt_top).add_measure
    (integrable_dirac (a := b) eNorm_lt_top)
  rw [integral_smul_measure, integral_add_measure hab (integrable_dirac eNorm_lt_top),
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, integral_dirac]
  norm_num

private lemma integral_weightedThreePoint {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b c : α) {wa wb wc : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwc : 0 ≤ wc) (f : α → E) :
    ∫ x, f x ∂(ENNReal.ofReal wa • Measure.dirac a + ENNReal.ofReal wb • Measure.dirac b +
        ENNReal.ofReal wc • Measure.dirac c) =
      wa • f a + wb • f b + wc • f c := by
  have ha := (integrable_dirac (f := f) (a := a) eNorm_lt_top).smul_measure
    (c := ENNReal.ofReal wa) ENNReal.ofReal_ne_top
  have hb := (integrable_dirac (f := f) (a := b) eNorm_lt_top).smul_measure
    (c := ENNReal.ofReal wb) ENNReal.ofReal_ne_top
  have hc := (integrable_dirac (f := f) (a := c) eNorm_lt_top).smul_measure
    (c := ENNReal.ofReal wc) ENNReal.ofReal_ne_top
  rw [integral_add_measure (ha.add_measure hb) hc, integral_add_measure ha hb,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hwa, ENNReal.toReal_ofReal hwb, ENNReal.toReal_ofReal hwc]

/-- The mean of `symPriorNonconvex` equals `0 ∉ tNonconvex`. -/
theorem posteriorMean_symPriorNonconvex_eq_zero : posteriorMean symPriorNonconvex = 0 := by
  rw [posteriorMean_def, symPriorNonconvex_def, integral_twoPoint]
  exact ext_fin1 (by simp; norm_num)

private lemma gibbsPosterior_twoPoint {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : α) (Φ : α → ℝ) :
    ProbabilityTheory.gibbsPosterior
        ((1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)) Φ =
      ENNReal.ofReal (Real.exp (-Φ a) / (Real.exp (-Φ a) + Real.exp (-Φ b))) •
          Measure.dirac a +
        ENNReal.ofReal (Real.exp (-Φ b) / (Real.exp (-Φ a) + Real.exp (-Φ b))) •
          Measure.dirac b := by
  classical
  let ψ₀ : Measure α := (1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)
  have hZ : gibbsPartition ψ₀ Φ = (1 / 2 : ℝ) * (Real.exp (-Φ a) + Real.exp (-Φ b)) := by
    rw [gibbsPartition_eq_integral, integral_twoPoint, smul_eq_mul]
  have hpos : 0 < Real.exp (-Φ a) + Real.exp (-Φ b) := by positivity
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have ha_eq : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (gibbsDensity ψ₀ Φ a) =
      ENNReal.ofReal (Real.exp (-Φ a) / (Real.exp (-Φ a) + Real.exp (-Φ b))) := by
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), gibbsDensity_apply, hZ]; congr 1; field_simp
  have hb_eq : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (gibbsDensity ψ₀ Φ b) =
      ENNReal.ofReal (Real.exp (-Φ b) / (Real.exp (-Φ a) + Real.exp (-Φ b))) := by
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), gibbsDensity_apply, hZ]; congr 1; field_simp
  refine Measure.ext fun s hs ↦ ?_
  rw [gibbsPosterior_apply _ _ hs]
  change ∫⁻ θ, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂(ψ₀.restrict s) = _
  rw [Measure.restrict_smul, Measure.restrict_add, lintegral_smul_measure, lintegral_add_measure]
  change (1 / 2 : ℝ≥0∞) *
      ((∫⁻ θ in s, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂Measure.dirac a) +
        ∫⁻ θ in s, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂Measure.dirac b) = _
  rw [setLIntegral_dirac, setLIntegral_dirac, mul_add, mul_ite, mul_ite, mul_zero, ha_eq, hb_eq]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply,
    Pi.one_apply, mul_ite, mul_one, mul_zero]

private lemma gibbsPosterior_threePoint {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b c : α) (Φ : α → ℝ) :
    ProbabilityTheory.gibbsPosterior
        ((1 / 3 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b + Measure.dirac c)) Φ =
      ENNReal.ofReal (Real.exp (-Φ a) / (Real.exp (-Φ a) + Real.exp (-Φ b) + Real.exp (-Φ c))) •
          Measure.dirac a +
        ENNReal.ofReal (Real.exp (-Φ b) / (Real.exp (-Φ a) + Real.exp (-Φ b) + Real.exp (-Φ c))) •
          Measure.dirac b +
        ENNReal.ofReal (Real.exp (-Φ c) / (Real.exp (-Φ a) + Real.exp (-Φ b) + Real.exp (-Φ c))) •
          Measure.dirac c := by
  classical
  let ψ₀ : Measure α := (1 / 3 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b + Measure.dirac c)
  let D : ℝ := Real.exp (-Φ a) + Real.exp (-Φ b) + Real.exp (-Φ c)
  have hZ : gibbsPartition ψ₀ Φ = (1 / 3 : ℝ) * D := by
    rw [gibbsPartition_eq_integral, integral_threePoint, smul_eq_mul]
  have hpos : 0 < D := by positivity
  have hthird : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have ha_eq : (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (gibbsDensity ψ₀ Φ a) =
      ENNReal.ofReal (Real.exp (-Φ a) / D) := by
    rw [hthird, ← ENNReal.ofReal_mul (by norm_num), gibbsDensity_apply, hZ]; congr 1; field_simp
  have hb_eq : (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (gibbsDensity ψ₀ Φ b) =
      ENNReal.ofReal (Real.exp (-Φ b) / D) := by
    rw [hthird, ← ENNReal.ofReal_mul (by norm_num), gibbsDensity_apply, hZ]; congr 1; field_simp
  have hc_eq : (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (gibbsDensity ψ₀ Φ c) =
      ENNReal.ofReal (Real.exp (-Φ c) / D) := by
    rw [hthird, ← ENNReal.ofReal_mul (by norm_num), gibbsDensity_apply, hZ]; congr 1; field_simp
  refine Measure.ext fun s hs ↦ ?_
  rw [gibbsPosterior_apply _ _ hs]
  change ∫⁻ θ, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂(ψ₀.restrict s) = _
  rw [Measure.restrict_smul, Measure.restrict_add, Measure.restrict_add, lintegral_smul_measure,
    lintegral_add_measure, lintegral_add_measure]
  change (1 / 3 : ℝ≥0∞) *
      (((∫⁻ θ in s, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂Measure.dirac a) +
          ∫⁻ θ in s, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂Measure.dirac b) +
        ∫⁻ θ in s, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂Measure.dirac c) = _
  rw [setLIntegral_dirac, setLIntegral_dirac, setLIntegral_dirac, mul_add, mul_add,
    mul_ite, mul_ite, mul_ite, mul_zero, ha_eq, hb_eq, hc_eq]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply,
    Pi.one_apply, mul_ite, mul_one, mul_zero]; rfl

private noncomputable def gaussLogConst : ℝ := -Real.log (√(2 * Real.pi))

private lemma log_gaussianPDFReal_one (μ x : ℝ) :
    Real.log (ProbabilityTheory.gaussianPDFReal μ 1 x) =
      gaussLogConst - x ^ 2 / 2 + μ * x - μ ^ 2 / 2 := by
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinv_ne : (√(2 * Real.pi))⁻¹ ≠ 0 := inv_ne_zero hsqrt_pos.ne'
  have hexp_ne : Real.exp (-(x - μ) ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hdef : ProbabilityTheory.gaussianPDFReal μ 1 x =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp [mul_one]
  rw [hdef, Real.log_mul hinv_ne hexp_ne, Real.log_inv, Real.log_exp, gaussLogConst]
  ring

private noncomputable def empMean1 (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ω i

private noncomputable def empMean2 (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i) ^ 2

private lemma sum_coord_eq_mul_empMean1 (n : ℕ) (ω : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ω i) = (n : ℝ) * empMean1 n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empMean1]
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [empMean1, ← mul_assoc, mul_inv_cancel₀ hnr]

private lemma integrable_coord_nonconvexSampleLaw :
    Integrable (nonconvexSampleSeq 0) nonconvexSampleLaw := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have heval := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1) 0
  rw [nonconvexSampleLaw_def, nonconvexSampleSeq_def]
  exact heval.integrable_comp_of_integrable (TauCeti.Probability.integrable_id_laplaceMeasure 0)

private lemma integrable_sq_coord_nonconvexSampleLaw :
    Integrable (fun ω : ℕ → ℝ ↦ (nonconvexSampleSeq 0 ω) ^ 2) nonconvexSampleLaw := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have heval := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1) 0
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (TauCeti.Probability.laplaceMeasure 0 1) := by
    simpa [sub_zero, sq_abs] using
      TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 2
  rw [nonconvexSampleLaw_def, nonconvexSampleSeq_def]
  exact heval.integrable_comp_of_integrable hsq

private lemma integral_coord_nonconvexSampleLaw :
    (∫ ω, nonconvexSampleSeq 0 ω ∂nonconvexSampleLaw) = 0 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have heval := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1) 0
  have hm0 : AEMeasurable (nonconvexSampleSeq 0) nonconvexSampleLaw := by
    rw [nonconvexSampleSeq_def]
    exact (measurable_pi_apply 0).aemeasurable
  calc
    (∫ ω, nonconvexSampleSeq 0 ω ∂nonconvexSampleLaw) =
        ∫ y, y ∂(nonconvexSampleLaw.map (nonconvexSampleSeq 0)) :=
      (integral_map (φ := nonconvexSampleSeq 0) (f := fun y : ℝ ↦ y) hm0
        continuous_id.aestronglyMeasurable).symm
    _ = ∫ y, y ∂(TauCeti.Probability.laplaceMeasure 0 1) := by
      rw [nonconvexSampleLaw_def, nonconvexSampleSeq_def, heval.map_eq]
    _ = 0 := TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0

private lemma integral_sq_coord_nonconvexSampleLaw :
    (∫ ω, (nonconvexSampleSeq 0 ω) ^ 2 ∂nonconvexSampleLaw) = 2 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have heval := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1) 0
  have hm0 : AEMeasurable (nonconvexSampleSeq 0) nonconvexSampleLaw := by
    rw [nonconvexSampleSeq_def]
    exact (measurable_pi_apply 0).aemeasurable
  calc
    (∫ ω, (nonconvexSampleSeq 0 ω) ^ 2 ∂nonconvexSampleLaw) =
        ∫ y, y ^ 2 ∂(nonconvexSampleLaw.map (nonconvexSampleSeq 0)) :=
      (integral_map (φ := nonconvexSampleSeq 0) (f := fun y : ℝ ↦ y ^ 2) hm0
        (continuous_pow 2).aestronglyMeasurable).symm
    _ = ∫ y, y ^ 2 ∂(TauCeti.Probability.laplaceMeasure 0 1) := by
      rw [nonconvexSampleLaw_def, nonconvexSampleSeq_def, heval.map_eq]
    _ = 2 := by
      simpa [sub_zero, sq_abs] using
        TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure (b := 1) zero_lt_one 0 2

private lemma slln_nonconvexSampleLaw :
    ∀ᵐ ω ∂nonconvexSampleLaw,
      Tendsto (fun n ↦ empMean1 n ω) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ empMean2 n ω) atTop (𝓝 2) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hindep1 :
      Pairwise (fun i j ↦ nonconvexSampleSeq i ⟂ᵢ[nonconvexSampleLaw] nonconvexSampleSeq j) :=
    fun _ _ hij ↦ iIndepFun_nonconvexSampleSeq.indepFun hij
  have h1 := ProbabilityTheory.strong_law_ae nonconvexSampleSeq
    integrable_coord_nonconvexSampleLaw hindep1
    (fun i ↦ identDistrib_nonconvexSampleSeq i 0)
  rw [integral_coord_nonconvexSampleLaw] at h1
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ (nonconvexSampleSeq i ω) ^ 2
  have hindep2 : Pairwise (fun i j ↦ Y i ⟂ᵢ[nonconvexSampleLaw] Y j) := by
    intro i j hij
    have hiid : ProbabilityTheory.iIndepFun Y nonconvexSampleLaw := by
      rw [nonconvexSampleLaw_def]
      exact ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1)
        (X := fun _ y ↦ y ^ 2) (fun _ ↦ (continuous_pow 2).measurable)
    exact hiid.indepFun hij
  have hident2 : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0)
      nonconvexSampleLaw nonconvexSampleLaw :=
    fun i ↦ (identDistrib_nonconvexSampleSeq i 0).comp (continuous_pow 2).measurable
  have h2 := ProbabilityTheory.strong_law_ae Y integrable_sq_coord_nonconvexSampleLaw
    hindep2 hident2
  have hintY : (∫ ω, Y 0 ω ∂nonconvexSampleLaw) = 2 := integral_sq_coord_nonconvexSampleLaw
  rw [hintY] at h2
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨by simpa [empMean1, nonconvexSampleSeq_apply, smul_eq_mul] using hω1,
    by simpa [empMean2, Y, nonconvexSampleSeq_apply, smul_eq_mul] using hω2⟩

private lemma avgLogLik_unitGauss_eq (m : EuclideanSpace ℝ (Fin 1) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    avgLogLik (fun x θ' ↦ ProbabilityTheory.gaussianPDFReal (m θ') 1 x)
        nonconvexSampleSeq n ω θ =
      gaussLogConst - empMean2 n ω / 2 + m θ * empMean1 n ω - m θ ^ 2 / 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgLogLik_apply]
  have hsum : (∑ i ∈ Finset.range n,
        Real.log (ProbabilityTheory.gaussianPDFReal (m θ) 1 (nonconvexSampleSeq i ω))) =
      (n : ℝ) * (gaussLogConst - m θ ^ 2 / 2) -
        (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, (ω i) ^ 2) +
        m θ * (∑ i ∈ Finset.range n, ω i) := by
    trans ∑ i ∈ Finset.range n,
        ((gaussLogConst - m θ ^ 2 / 2) + (-(1 / 2 : ℝ) * (ω i) ^ 2 + m θ * ω i))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nonconvexSampleSeq_apply, log_gaussianPDFReal_one]
      ring
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
  rw [hsum]
  simp only [empMean1, empMean2]
  field_simp
  ring

private lemma integrable_log_unitGauss (m : EuclideanSpace ℝ (Fin 1) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    Integrable
      (fun ω ↦ Real.log (ProbabilityTheory.gaussianPDFReal (m θ) 1 (nonconvexSampleSeq 0 ω)))
      nonconvexSampleLaw := by
  have h1 : Integrable (fun _ : ℕ → ℝ ↦ gaussLogConst - m θ ^ 2 / 2) nonconvexSampleLaw :=
    integrable_const _
  have h2 : Integrable (fun ω : ℕ → ℝ ↦ (nonconvexSampleSeq 0 ω) ^ 2 / 2) nonconvexSampleLaw :=
    integrable_sq_coord_nonconvexSampleLaw.div_const 2
  have h3 : Integrable (fun ω : ℕ → ℝ ↦ m θ * nonconvexSampleSeq 0 ω) nonconvexSampleLaw :=
    integrable_coord_nonconvexSampleLaw.const_mul (m θ)
  have hcomb : Integrable (fun ω : ℕ → ℝ ↦
      (gaussLogConst - m θ ^ 2 / 2 - (nonconvexSampleSeq 0 ω) ^ 2 / 2) +
        m θ * nonconvexSampleSeq 0 ω) nonconvexSampleLaw :=
    (Integrable.sub h1 h2).add h3
  refine hcomb.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [log_gaussianPDFReal_one]
  ring

private lemma popLogLik_unitGauss_eq (m : EuclideanSpace ℝ (Fin 1) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    popLogLik nonconvexSampleLaw
        (fun x θ' ↦ ProbabilityTheory.gaussianPDFReal (m θ') 1 x)
        (nonconvexSampleSeq 0) θ =
      (gaussLogConst - 1) - m θ ^ 2 / 2 := by
  rw [popLogLik_apply]
  have h1 : Integrable (fun _ : ℕ → ℝ ↦ gaussLogConst - m θ ^ 2 / 2) nonconvexSampleLaw :=
    integrable_const _
  have h2 : Integrable (fun ω : ℕ → ℝ ↦ (nonconvexSampleSeq 0 ω) ^ 2 / 2) nonconvexSampleLaw :=
    integrable_sq_coord_nonconvexSampleLaw.div_const 2
  have h3 : Integrable (fun ω : ℕ → ℝ ↦ m θ * nonconvexSampleSeq 0 ω) nonconvexSampleLaw :=
    integrable_coord_nonconvexSampleLaw.const_mul (m θ)
  have h12 : Integrable (fun ω : ℕ → ℝ ↦
      (gaussLogConst - m θ ^ 2 / 2) - (nonconvexSampleSeq 0 ω) ^ 2 / 2) nonconvexSampleLaw :=
    Integrable.sub h1 h2
  have hcongr :
      (∫ ω, Real.log (ProbabilityTheory.gaussianPDFReal (m θ) 1 (nonconvexSampleSeq 0 ω))
          ∂nonconvexSampleLaw) =
        ∫ ω, (((gaussLogConst - m θ ^ 2 / 2) - (nonconvexSampleSeq 0 ω) ^ 2 / 2) +
          m θ * nonconvexSampleSeq 0 ω) ∂nonconvexSampleLaw := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [log_gaussianPDFReal_one]
    ring
  rw [hcongr, integral_add h12 h3, integral_sub h1 h2, integral_const, probReal_univ,
    one_smul, integral_div, integral_sq_coord_nonconvexSampleLaw, integral_const_mul,
    integral_coord_nonconvexSampleLaw]
  ring

private lemma assumesA1_unitGauss {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm : ContinuousOn m tNonconvex) :
    AssumesA1 tNonconvex (fun x θ ↦ ProbabilityTheory.gaussianPDFReal (m θ) 1 x) := by
  rw [assumesA1_iff, PaperLib.ProbabilityTheory.isCaratheodoryOn_iff]
  refine ⟨⟨fun θ _ ↦ ProbabilityTheory.measurable_gaussianPDFReal (m θ) 1, fun x ↦ ?_⟩,
    fun x θ _ ↦ ProbabilityTheory.gaussianPDFReal_pos (m θ) 1 x one_ne_zero⟩
  have hμ : Continuous (fun μ : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ 1 x) := by
    have hfun : (fun μ : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ 1 x) =
        fun μ : ℝ ↦ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
          Real.exp (-(x - μ) ^ 2 / (2 * (1 : ℝ≥0))) :=
      funext fun μ ↦ congrFun (ProbabilityTheory.gaussianPDFReal_def μ 1) x
    rw [hfun]
    exact continuous_const.mul
      (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).pow 2).neg).div_const _))
  exact hμ.comp_continuousOn hm

private lemma exists_abs_le_on_T_nonconvex {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm : ContinuousOn m tNonconvex) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ tNonconvex, |m θ| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_T_nonconvex.image_of_continuousOn hm.abs).bddAbove
  refine ⟨max B₀ 0, le_max_right _ _, fun θ hθ ↦ le_max_of_le_left (hB₀ ⟨θ, hθ, rfl⟩)⟩

private lemma assumesA2b_unitGauss {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm : ContinuousOn m tNonconvex) :
    AssumesA2b nonconvexSampleLaw tNonconvex
      (fun x θ ↦ ProbabilityTheory.gaussianPDFReal (m θ) 1 x) (nonconvexSampleSeq 0) := by
  rw [assumesA2b_iff]
  obtain ⟨B, _, hB⟩ := exists_abs_le_on_T_nonconvex hm
  intro K _ hKT
  refine ⟨fun x : ℝ ↦ |gaussLogConst| + x ^ 2 + (3 / 2 : ℝ) * B ^ 2, ?_, fun x θ hθK ↦ ?_⟩
  · exact ((integrable_const _).add integrable_sq_coord_nonconvexSampleLaw).add
      (integrable_const _)
  · have hm_le : |m θ| ≤ B := hB θ (hKT hθK)
    have hsq_m : m θ ^ 2 ≤ B ^ 2 := by
      nlinarith [sq_abs (m θ), abs_nonneg (m θ)]
    rw [log_gaussianPDFReal_one]
    have hquad : |-(x ^ 2 / 2) + m θ * x - m θ ^ 2 / 2| ≤ x ^ 2 + (3 / 2 : ℝ) * B ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x - m θ), sq_nonneg (x + m θ)]
    calc
      |gaussLogConst - x ^ 2 / 2 + m θ * x - m θ ^ 2 / 2| =
          |gaussLogConst + (-(x ^ 2 / 2) + m θ * x - m θ ^ 2 / 2)| := by ring_nf
      _ ≤ |gaussLogConst| + |-(x ^ 2 / 2) + m θ * x - m θ ^ 2 / 2| := abs_add_le _ _
      _ ≤ |gaussLogConst| + (x ^ 2 + (3 / 2 : ℝ) * B ^ 2) := by linarith
      _ = |gaussLogConst| + x ^ 2 + (3 / 2 : ℝ) * B ^ 2 := by ring

private lemma assumesA2_unitGauss {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm : ContinuousOn m tNonconvex) :
    AssumesA2 nonconvexSampleLaw tNonconvex
      (fun x θ ↦ ProbabilityTheory.gaussianPDFReal (m θ) 1 x) nonconvexSampleSeq := by
  rw [assumesA2_iff]
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_on_T_nonconvex hm
  filter_upwards [slln_nonconvexSampleLaw] with ω ⟨hω1, hω2⟩ K _ hKT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have herr : Tendsto (fun n ↦ |1 - empMean2 n ω / 2| + B * |empMean1 n ω|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ |1 - empMean2 n ω / 2|) atTop (𝓝 |(1 : ℝ) - 2 / 2|) :=
      (tendsto_const_nhds.sub (hω2.div_const 2)).abs
    have hmul : Tendsto (fun n ↦ B * |empMean1 n ω|) atTop (𝓝 (B * |(0 : ℝ)|)) :=
      hω1.abs.const_mul B
    simpa using hsub.add hmul
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp herr).2 ε hε] with n hn hlt θ hθK
  rw [avgLogLik_unitGauss_eq m hn ω θ, popLogLik_unitGauss_eq m θ, Real.dist_eq]
  have hm_le : |m θ| ≤ B := hB θ (hKT hθK)
  have hdiff : ((gaussLogConst - 1) - m θ ^ 2 / 2) -
      (gaussLogConst - empMean2 n ω / 2 + m θ * empMean1 n ω - m θ ^ 2 / 2) =
      -(1 - empMean2 n ω / 2) - m θ * empMean1 n ω := by ring
  rw [hdiff]
  calc
    |-(1 - empMean2 n ω / 2) - m θ * empMean1 n ω| =
        |(1 - empMean2 n ω / 2) + m θ * empMean1 n ω| := by
      rw [← abs_neg]; ring_nf
    _ ≤ |1 - empMean2 n ω / 2| + |m θ * empMean1 n ω| := abs_add_le _ _
    _ = |1 - empMean2 n ω / 2| + |m θ| * |empMean1 n ω| := by rw [abs_mul]
    _ ≤ |1 - empMean2 n ω / 2| + B * |empMean1 n ω| := by
      gcongr
    _ < ε := hlt

private lemma assumesA2a_unitGauss {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm : ContinuousOn m tNonconvex) :
    AssumesA2a nonconvexSampleLaw tNonconvex
      (fun x θ ↦ ProbabilityTheory.gaussianPDFReal (m θ) 1 x) nonconvexSampleSeq := by
  rw [assumesA2a_iff]
  have hA2 := (assumesA2_iff _ _ _ _).mp (assumesA2_unitGauss hm)
  intro θ hθ
  refine ⟨integrable_log_unitGauss m θ, ?_⟩
  filter_upwards [hA2] with ω hω
  exact (hω {θ} isCompact_singleton (singleton_subset_iff.mpr hθ)).tendsto_at (mem_singleton θ)

private lemma isAUI_of_eventually_bdd {Θ : Type*} [MeasurableSpace Θ] {f : ℕ → Θ → ℝ}
    {Q : ℕ → Measure Θ} {B : ℝ} (hB : ∀ᶠ n in atTop, ∀ θ, |f n θ| ≤ B) :
    IsAUI f Q := by
  rw [isAUI_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop B] with δ hδ
  have hempty : ∀ᶠ n in atTop,
      (∫⁻ θ in {τ : Θ | δ ≤ |f n τ|}, ENNReal.ofReal |f n θ| ∂(Q n)) = 0 := by
    filter_upwards [hB] with n hn
    have he : {τ : Θ | δ ≤ |f n τ|} = ∅ := by
      ext τ
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (hn τ) hδ
    simp [he]
  rw [limsup_congr hempty, limsup_const]

private lemma assumesA5_unitGauss (π₀ : Measure ↥tNonconvex)
    {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm : ContinuousOn m tNonconvex) (β : ℕ → ℝ) :
    AssumesA5 nonconvexSampleLaw tNonconvex π₀
      (fun x θ ↦ ProbabilityTheory.gaussianPDFReal (m θ) 1 x) nonconvexSampleSeq β := by
  rw [assumesA5_iff, asAUI_iff]
  obtain ⟨B, _, hB⟩ := exists_abs_le_on_T_nonconvex hm
  filter_upwards [slln_nonconvexSampleLaw] with ω ⟨hω1, hω2⟩
  have hev1 : ∀ᶠ n in atTop, |empMean1 n ω| < 1 :=
    (tendsto_order.mp hω1.abs).2 1 (by norm_num)
  have hev2 : ∀ᶠ n in atTop, empMean2 n ω < 3 :=
    (tendsto_order.mp hω2).2 3 (by norm_num)
  refine isAUI_of_eventually_bdd (B := |gaussLogConst| + 2 + B + B ^ 2 / 2) ?_
  filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn h1 h2 θ
  rw [avgLogLik_unitGauss_eq m hn ω θ]
  have hm_le : |m θ| ≤ B := hB θ θ.2
  have hsq_m : m θ ^ 2 ≤ B ^ 2 := by nlinarith [sq_abs (m θ), abs_nonneg (m θ)]
  have he2_nn : 0 ≤ empMean2 n ω := by
    unfold empMean2
    positivity
  have hprod : |m θ * empMean1 n ω| ≤ B := by
    rw [abs_mul]
    nlinarith [abs_nonneg (m θ), abs_nonneg (empMean1 n ω)]
  calc
    |gaussLogConst - empMean2 n ω / 2 + m θ * empMean1 n ω - m θ ^ 2 / 2| =
        |gaussLogConst + (-(empMean2 n ω / 2)) + m θ * empMean1 n ω + (-(m θ ^ 2 / 2))| := by
      ring_nf
    _ ≤ |gaussLogConst| + |-(empMean2 n ω / 2)| + |m θ * empMean1 n ω| + |-(m θ ^ 2 / 2)| := by
      linarith [abs_add_le (gaussLogConst + -(empMean2 n ω / 2) + m θ * empMean1 n ω)
        (-(m θ ^ 2 / 2)),
        abs_add_le (gaussLogConst + -(empMean2 n ω / 2)) (m θ * empMean1 n ω),
        abs_add_le gaussLogConst (-(empMean2 n ω / 2))]
    _ ≤ |gaussLogConst| + 2 + B + B ^ 2 / 2 := by
      rw [abs_neg, abs_of_nonneg (a := empMean2 n ω / 2) (div_nonneg he2_nn zero_le_two),
        abs_neg, abs_of_nonneg (a := m θ ^ 2 / 2) (div_nonneg (sq_nonneg _) zero_le_two)]
      linarith

private lemma assumesA7_T_nonconvex (π₀ : Measure ↥tNonconvex)
    (p : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) :
    AssumesA7 nonconvexSampleLaw tNonconvex π₀ p nonconvexSampleSeq := by
  rw [assumesA7_iff, asAUI_iff]
  refine ae_of_all _ fun _ ↦ isAUI_of_eventually_bdd (B := 2) <| Eventually.of_forall fun _ θ ↦ ?_
  rw [abs_norm, norm_eq_abs_eval_zero]
  rcases θ.2 with ⟨_, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; exact h2

private lemma sum_log_unitGauss_eq (m : EuclideanSpace ℝ (Fin 1) → ℝ)
    (n : ℕ) (ω : ℕ → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    (∑ i ∈ Finset.range n,
        Real.log (ProbabilityTheory.gaussianPDFReal (m θ) 1 (nonconvexSampleSeq i ω))) =
      (∑ i ∈ Finset.range n, (gaussLogConst - (ω i) ^ 2 / 2)) +
        (n : ℝ) * (m θ * empMean1 n ω - m θ ^ 2 / 2) := by
  have hcongr : (∑ i ∈ Finset.range n,
        Real.log (ProbabilityTheory.gaussianPDFReal (m θ) 1 (nonconvexSampleSeq i ω))) =
      ∑ i ∈ Finset.range n,
        ((gaussLogConst - (ω i) ^ 2 / 2) + (m θ * ω i - m θ ^ 2 / 2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nonconvexSampleSeq_apply, log_gaussianPDFReal_one]
    ring
  have htail : (∑ i ∈ Finset.range n, (m θ * ω i - m θ ^ 2 / 2)) =
      (n : ℝ) * (m θ * empMean1 n ω - m θ ^ 2 / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord_eq_mul_empMean1, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [hcongr, Finset.sum_add_distrib, htail]

private lemma tendsto_exp_neg_mul_of_tendsto_pos {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * f n)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun B ↦ ?_)
  have hev : ∀ᶠ n in atTop, c / 2 < f n := (tendsto_order.mp hf).1 (c / 2) (by linarith)
  have hlin : Tendsto (fun n : ℕ ↦ -(c / 2) * (n : ℝ)) atTop atBot :=
    (Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop).congr
      fun _ ↦ mul_comm _ _
  filter_upwards [hev, tendsto_atBot.mp hlin B] with n hn hB
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! #### Part 1 counterexample (`asymPriorNonconvex`, `symPriorNonconvex`, `jumpPdfLik`) -/

private lemma continuousOn_jumpMean : ContinuousOn jumpMean tNonconvex := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ |θ 0| - (3 : ℝ) / 2) :=
    continuous_eval_zero.abs.sub (continuous_const (y := (3 : ℝ) / 2))
  refine hcont.continuousOn.congr fun θ hθ ↦ ?_
  have hne : θ ≠ 0 := fun h0 ↦ zero_not_mem_T_nonconvex (h0 ▸ hθ)
  simp [jumpMean_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma jumpMean_ptNeg32 : jumpMean (ptNeg32 : EuclideanSpace ℝ (Fin 1)) = 0 := by
  have hne : (ptNeg32 : EuclideanSpace ℝ (Fin 1)) ≠ 0 :=
    fun h ↦ zero_not_mem_T_nonconvex (h ▸ ptNeg32.2)
  rw [jumpMean_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, coe_ptNeg32_zero]
  norm_num

private lemma jumpMean_ptPos32 : jumpMean (ptPos32 : EuclideanSpace ℝ (Fin 1)) = 0 := by
  have hne : (ptPos32 : EuclideanSpace ℝ (Fin 1)) ≠ 0 :=
    fun h ↦ zero_not_mem_T_nonconvex (h ▸ ptPos32.2)
  rw [jumpMean_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, coe_ptPos32_zero]
  norm_num

private lemma jumpMean_ptPos1 : jumpMean (ptPos1 : EuclideanSpace ℝ (Fin 1)) = -(1 : ℝ) / 2 := by
  have hne : (ptPos1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 :=
    fun h ↦ zero_not_mem_T_nonconvex (h ▸ ptPos1.2)
  rw [jumpMean_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, coe_ptPos1_zero]
  norm_num

/-- Assumption **A1** holds for the normalized Lebesgue PDF `jumpPdfLik` on `tNonconvex`. -/
theorem assumesA1_jumpPdfLik : AssumesA1 tNonconvex jumpPdfLik := by
  rw [jumpPdfLik_def]
  exact assumesA1_unitGauss continuousOn_jumpMean

/-- Assumption **A2** holds for `jumpPdfLik` and `nonconvexSampleSeq` on `tNonconvex`. -/
theorem assumesA2_jumpPdfLik :
    AssumesA2 nonconvexSampleLaw tNonconvex jumpPdfLik nonconvexSampleSeq := by
  rw [jumpPdfLik_def]
  exact assumesA2_unitGauss continuousOn_jumpMean

/-- Assumption **A2a** holds for `jumpPdfLik` and `nonconvexSampleSeq` on `tNonconvex`. -/
theorem assumesA2a_jumpPdfLik :
    AssumesA2a nonconvexSampleLaw tNonconvex jumpPdfLik nonconvexSampleSeq := by
  rw [jumpPdfLik_def]
  exact assumesA2a_unitGauss continuousOn_jumpMean

/-- Assumption **A2b** holds for `jumpPdfLik` and `nonconvexSampleSeq` on `tNonconvex`. -/
theorem assumesA2b_jumpPdfLik :
    AssumesA2b nonconvexSampleLaw tNonconvex jumpPdfLik (nonconvexSampleSeq 0) := by
  rw [jumpPdfLik_def]
  exact assumesA2b_unitGauss continuousOn_jumpMean

/-- Assumption **A5** holds for `asymPriorNonconvex` and `jumpPdfLik` at `β = 1`. -/
theorem assumesA5_asymPriorNonconvex_jumpPdfLik :
    AssumesA5 nonconvexSampleLaw tNonconvex asymPriorNonconvex jumpPdfLik nonconvexSampleSeq
      (fun _ ↦ 1) := by
  rw [jumpPdfLik_def]
  exact assumesA5_unitGauss asymPriorNonconvex continuousOn_jumpMean (fun _ ↦ 1)

/-- Assumption **A7** holds for `asymPriorNonconvex` and `jumpPdfLik`. -/
theorem assumesA7_asymPriorNonconvex_jumpPdfLik :
    AssumesA7 nonconvexSampleLaw tNonconvex asymPriorNonconvex jumpPdfLik nonconvexSampleSeq :=
  assumesA7_T_nonconvex asymPriorNonconvex jumpPdfLik

private noncomputable def asymWeight (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * (empMean1 n ω / 2 + 1 / 8))

private lemma asymWeight_pos (n : ℕ) (ω : ℕ → ℝ) : 0 < asymWeight n ω :=
  Real.exp_pos _

private lemma powerPosterior_asymPrior_eq (n : ℕ) (ω : ℕ → ℝ) :
    powerPosterior asymPriorNonconvex (fun x (θ : ↥tNonconvex) ↦ jumpPdfLik x θ)
        nonconvexSampleSeq (fun _ ↦ 1) n ω =
      ENNReal.ofReal (1 / (2 + asymWeight n ω)) • Measure.dirac ptNeg32 +
        ENNReal.ofReal (1 / (2 + asymWeight n ω)) • Measure.dirac ptPos32 +
        ENNReal.ofReal (asymWeight n ω / (2 + asymWeight n ω)) • Measure.dirac ptPos1 := by
  rw [powerPosterior_def, asymPriorNonconvex_def, gibbsPosterior_threePoint]
  let B : ℝ := ∑ i ∈ Finset.range n, (gaussLogConst - (ω i) ^ 2 / 2)
  have hE : 0 < Real.exp B := Real.exp_pos B
  have ha : Real.exp (-(-(1 * ∑ i ∈ Finset.range n,
      Real.log (jumpPdfLik (nonconvexSampleSeq i ω) ptNeg32)))) = Real.exp B := by
    congr 1
    rw [jumpPdfLik_def, sum_log_unitGauss_eq, jumpMean_ptNeg32]
    ring
  have hb : Real.exp (-(-(1 * ∑ i ∈ Finset.range n,
      Real.log (jumpPdfLik (nonconvexSampleSeq i ω) ptPos32)))) = Real.exp B := by
    congr 1
    rw [jumpPdfLik_def, sum_log_unitGauss_eq, jumpMean_ptPos32]
    ring
  have hc : Real.exp (-(-(1 * ∑ i ∈ Finset.range n,
      Real.log (jumpPdfLik (nonconvexSampleSeq i ω) ptPos1)))) =
      Real.exp B * asymWeight n ω := by
    symm
    rw [asymWeight, ← Real.exp_add]
    congr 1
    rw [jumpPdfLik_def, sum_log_unitGauss_eq, jumpMean_ptPos1]
    ring
  rw [ha, hb, hc]
  have hpos : 0 < 2 + asymWeight n ω := by linarith [asymWeight_pos n ω]
  have hden : 0 < Real.exp B + Real.exp B + Real.exp B * asymWeight n ω := by nlinarith
  have hw1 : Real.exp B / (Real.exp B + Real.exp B + Real.exp B * asymWeight n ω) =
      1 / (2 + asymWeight n ω) := by
    rw [div_eq_div_iff hden.ne' hpos.ne']
    ring
  have hw3 : (Real.exp B * asymWeight n ω) /
      (Real.exp B + Real.exp B + Real.exp B * asymWeight n ω) =
      asymWeight n ω / (2 + asymWeight n ω) := by
    rw [div_eq_div_iff hden.ne' hpos.ne']
    ring
  rw [hw1, hw3]

/-- Assumption **A6** holds for `asymPriorNonconvex` and `jumpPdfLik` with weak limit
`symPriorNonconvex`. -/
theorem assumesA6_asymPriorNonconvex_jumpPdfLik :
    AssumesA6 nonconvexSampleLaw tNonconvex asymPriorNonconvex jumpPdfLik nonconvexSampleSeq
      (fun _ ↦ 1) symPriorNonconvex := by
  rw [assumesA6_iff, asWeaklyConvergent_iff]
  intro f
  filter_upwards [slln_nonconvexSampleLaw] with ω ⟨hω1, _⟩
  rw [symPriorNonconvex_def, integral_twoPoint, smul_eq_mul]
  have hq : Tendsto (fun n ↦ asymWeight n ω) atTop (𝓝 0) := by
    refine tendsto_exp_neg_mul_of_tendsto_pos (c := 1 / 8) (by norm_num) ?_
    simpa using (hω1.div_const 2).add (tendsto_const_nhds (x := (1 : ℝ) / 8))
  have hinv : Tendsto (fun n ↦ (2 + asymWeight n ω)⁻¹) atTop (𝓝 (2 : ℝ)⁻¹) := by
    simpa using (tendsto_const_nhds.add hq).inv₀ (by norm_num)
  have hw3 : Tendsto (fun n ↦ asymWeight n ω * (2 + asymWeight n ω)⁻¹) atTop (𝓝 0) := by
    simpa using hq.mul hinv
  have heq : (fun n : ℕ ↦ ∫ θ, f θ ∂(powerPosterior asymPriorNonconvex
        (fun x (θ : ↥tNonconvex) ↦ jumpPdfLik x θ) nonconvexSampleSeq (fun _ ↦ 1) n ω)) =
      fun n : ℕ ↦ (2 + asymWeight n ω)⁻¹ * f ptNeg32 +
        (2 + asymWeight n ω)⁻¹ * f ptPos32 +
        (asymWeight n ω * (2 + asymWeight n ω)⁻¹) * f ptPos1 := by
    ext n
    have hw_pos := asymWeight_pos n ω
    rw [powerPosterior_asymPrior_eq, integral_weightedThreePoint _ _ _
      (by positivity) (by positivity) (by positivity)]
    simp [smul_eq_mul, div_eq_mul_inv]
  rw [heq]
  have htot := ((hinv.mul_const (f ptNeg32)).add (hinv.mul_const (f ptPos32))).add
    (hw3.mul_const (f ptPos1))
  simpa [mul_add, one_div] using htot

private lemma posteriorMean_asymPrior_eq (n : ℕ) (ω : ℕ → ℝ) :
    posteriorMean (powerPosterior asymPriorNonconvex
      (fun x (θ : ↥tNonconvex) ↦ jumpPdfLik x θ) nonconvexSampleSeq (fun _ ↦ 1) n ω) =
      euc1 (asymWeight n ω / (2 + asymWeight n ω)) := by
  have hw_pos := asymWeight_pos n ω
  rw [posteriorMean_def, powerPosterior_asymPrior_eq,
    integral_weightedThreePoint _ _ _ (by positivity) (by positivity) (by positivity)]
  refine ext_fin1 ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coe_ptNeg32_zero, coe_ptPos32_zero,
    coe_ptPos1_zero, euc1_apply]
  ring

/-- For every `n : ℕ` and every sample path `ω : ℕ → ℝ`, the posterior mean under
`asymPriorNonconvex` and `jumpPdfLik` lies strictly in `(0, 1)` and hence outside `tNonconvex`. -/
theorem posteriorMean_asymPriorNonconvex_not_mem (n : ℕ) (ω : ℕ → ℝ) :
    posteriorMean (powerPosterior asymPriorNonconvex
      (fun x (θ : ↥tNonconvex) ↦ jumpPdfLik x θ) nonconvexSampleSeq (fun _ ↦ 1) n ω) ∉
      tNonconvex := by
  rw [posteriorMean_asymPrior_eq, mem_T_nonconvex_iff, euc1_apply]
  have hq : 0 < asymWeight n ω := asymWeight_pos n ω
  have hgt : 0 < asymWeight n ω / (2 + asymWeight n ω) := by positivity
  have hlt : asymWeight n ω / (2 + asymWeight n ω) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  intro hmem
  rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

/-- Counterexample to Proposition 3 Part 1 on non-convex `tNonconvex`: although
`nonconvexSampleSeq` is IID `Laplace(0, 1)` on `nonconvexSampleLaw`, `jumpPdfLik` is a normalized
Lebesgue PDF (`∫ x, jumpPdfLik x θ = 1`), every open ball around `ptPos32` has positive prior mass,
and `A1`, `A2`, `A2a`, `A2b`, `A5`, `A6`, and `A7` all hold for `β = 1`, `dicStat` converges almost
surely to `-2 * gaussLogConst - 1 / 4` whereas Proposition 3 Part 1's formula evaluates to
`-2 * gaussLogConst - 2`. -/
theorem not_dicStat_tendsto_prop3_part1_of_nonconvex :
    ¬ ∀ᵐ ω ∂nonconvexSampleLaw,
      Tendsto (fun n ↦ dicStat asymPriorNonconvex jumpPdfLik nonconvexSampleSeq n ω) atTop
        (𝓝 (-(4 : ℝ) *
            (∫ θ : ↥tNonconvex,
              popLogLik nonconvexSampleLaw jumpPdfLik (nonconvexSampleSeq 0)
                (θ : EuclideanSpace ℝ (Fin 1)) ∂symPriorNonconvex) +
          2 * popLogLik nonconvexSampleLaw jumpPdfLik (nonconvexSampleSeq 0)
            (posteriorMean symPriorNonconvex))) := by
  intro hae
  obtain ⟨ω, hpt, hω1, hω2⟩ := (hae.and slln_nonconvexSampleLaw).exists
  have hrhs : -(4 : ℝ) *
        (∫ θ : ↥tNonconvex,
          popLogLik nonconvexSampleLaw jumpPdfLik (nonconvexSampleSeq 0)
            (θ : EuclideanSpace ℝ (Fin 1)) ∂symPriorNonconvex) +
      2 * popLogLik nonconvexSampleLaw jumpPdfLik (nonconvexSampleSeq 0)
        (posteriorMean symPriorNonconvex) = -2 * gaussLogConst - 2 := by
    rw [posteriorMean_symPriorNonconvex_eq_zero, symPriorNonconvex_def, integral_twoPoint,
      smul_eq_mul, jumpPdfLik_def, popLogLik_unitGauss_eq, popLogLik_unitGauss_eq,
      popLogLik_unitGauss_eq, jumpMean_ptNeg32, jumpMean_ptPos32]
    simp only [jumpMean_apply, ite_true]
    ring
  rw [hrhs] at hpt
  have hq : Tendsto (fun n ↦ asymWeight n ω) atTop (𝓝 0) := by
    refine tendsto_exp_neg_mul_of_tendsto_pos (c := 1 / 8) (by norm_num) ?_
    simpa using (hω1.div_const 2).add (tendsto_const_nhds (x := (1 : ℝ) / 8))
  have hinv : Tendsto (fun n ↦ (2 + asymWeight n ω)⁻¹) atTop (𝓝 (2 : ℝ)⁻¹) := by
    simpa using (tendsto_const_nhds.add hq).inv₀ (by norm_num)
  let u : ℕ → ℝ := fun n ↦ asymWeight n ω * (2 + asymWeight n ω)⁻¹
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using hq.mul hinv
  have hbase : Tendsto (fun n ↦ gaussLogConst - empMean2 n ω / 2) atTop
      (𝓝 (gaussLogConst - 1)) := by
    simpa using tendsto_const_nhds.sub (hω2.div_const 2)
  have hint_part : Tendsto (fun n ↦
        (gaussLogConst - empMean2 n ω / 2) - u n * (empMean1 n ω / 2 + 1 / 8))
      atTop (𝓝 (gaussLogConst - 1)) := by
    have htail : Tendsto (fun n ↦ u n * (empMean1 n ω / 2 + 1 / 8)) atTop (𝓝 0) := by
      simpa using hu.mul ((hω1.div_const 2).add (tendsto_const_nhds (x := (1 : ℝ) / 8)))
    simpa using hbase.sub htail
  have hplug_part : Tendsto (fun n ↦
        (gaussLogConst - empMean2 n ω / 2) + (u n - 3 / 2) * empMean1 n ω -
          (u n - 3 / 2) ^ 2 / 2)
      atTop (𝓝 (gaussLogConst - 17 / 8)) := by
    have h1 : Tendsto (fun n ↦ (u n - 3 / 2) * empMean1 n ω) atTop (𝓝 0) := by
      simpa using (hu.sub (tendsto_const_nhds (x := (3 : ℝ) / 2))).mul hω1
    have h2 : Tendsto (fun n ↦ (u n - 3 / 2) ^ 2 / 2) atTop (𝓝 ((9 : ℝ) / 8)) := by
      have hp := ((hu.sub (tendsto_const_nhds (x := (3 : ℝ) / 2))).pow 2).div_const 2
      rw [show ((0 : ℝ) - 3 / 2) ^ 2 / 2 = (9 : ℝ) / 8 by norm_num] at hp
      exact hp
    have htot := (hbase.add h1).sub h2
    rw [show (gaussLogConst - 1 + 0) - (9 : ℝ) / 8 = gaussLogConst - 17 / 8 by ring] at htot
    exact htot
  have hdic_expr : Tendsto (fun n ↦
        -(4 : ℝ) * ((gaussLogConst - empMean2 n ω / 2) - u n * (empMean1 n ω / 2 + 1 / 8)) +
          2 * ((gaussLogConst - empMean2 n ω / 2) + (u n - 3 / 2) * empMean1 n ω -
            (u n - 3 / 2) ^ 2 / 2))
      atTop (𝓝 (-2 * gaussLogConst - 1 / 4)) := by
    have htot := (hint_part.const_mul (-(4 : ℝ))).add (hplug_part.const_mul (2 : ℝ))
    rw [show -(4 : ℝ) * (gaussLogConst - 1) + 2 * (gaussLogConst - 17 / 8) =
        -2 * gaussLogConst - 1 / 4 by ring] at htot
    exact htot
  have hdic : Tendsto (fun n ↦ dicStat asymPriorNonconvex jumpPdfLik nonconvexSampleSeq n ω)
      atTop (𝓝 (-2 * gaussLogConst - 1 / 4)) := by
    refine hdic_expr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hq_pos := asymWeight_pos n ω
    have hu_pos : 0 < asymWeight n ω / (2 + asymWeight n ω) := by positivity
    have hne : euc1 (asymWeight n ω / (2 + asymWeight n ω)) ≠ 0 := by
      intro h0
      have hv : asymWeight n ω / (2 + asymWeight n ω) = 0 := congrArg (fun v ↦ v 0) h0
      linarith
    have hm_mean : jumpMean (euc1 (asymWeight n ω / (2 + asymWeight n ω))) = u n - 3 / 2 := by
      rw [jumpMean_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, euc1_apply,
        abs_of_pos hu_pos]
      simp [u, div_eq_mul_inv]
    rw [dicStat_def, posteriorMean_asymPrior_eq, powerPosterior_asymPrior_eq,
      integral_weightedThreePoint _ _ _ (by positivity) (by positivity) (by positivity),
      jumpPdfLik_def, avgLogLik_unitGauss_eq _ hn, avgLogLik_unitGauss_eq _ hn,
      avgLogLik_unitGauss_eq _ hn, avgLogLik_unitGauss_eq _ hn,
      jumpMean_ptNeg32, jumpMean_ptPos32, jumpMean_ptPos1, hm_mean]
    have h2q : 2 + asymWeight n ω ≠ 0 := by positivity
    simp only [u, smul_eq_mul]
    field_simp
    ring
  have habs : -2 * gaussLogConst - 1 / 4 = -2 * gaussLogConst - 2 :=
    tendsto_nhds_unique hdic hpt
  linarith

/-! #### Part 2 counterexample (`bdryPriorNonconvex`, `bdryJumpPdfLik`, `ptPos1`) -/

private lemma continuousOn_bdryJumpMean : ContinuousOn bdryJumpMean tNonconvex := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 - (1 : ℝ)) :=
    continuous_eval_zero.sub (continuous_const (y := (1 : ℝ)))
  exact hcont.continuousOn.congr fun _ hθ ↦ bdryJumpMean_of_mem hθ

private lemma bdryJumpMean_ptNeg32 :
    bdryJumpMean (ptNeg32 : EuclideanSpace ℝ (Fin 1)) = -(5 : ℝ) / 2 := by
  rw [bdryJumpMean_of_mem ptNeg32.2, coe_ptNeg32_zero]; norm_num

private lemma bdryJumpMean_ptPos1 : bdryJumpMean (ptPos1 : EuclideanSpace ℝ (Fin 1)) = 0 := by
  rw [bdryJumpMean_of_mem ptPos1.2, coe_ptPos1_zero]; norm_num

/-- Assumption **A1** holds for the normalized Lebesgue PDF `bdryJumpPdfLik` on `tNonconvex`. -/
theorem assumesA1_bdryJumpPdfLik : AssumesA1 tNonconvex bdryJumpPdfLik := by
  rw [bdryJumpPdfLik_def]
  exact assumesA1_unitGauss continuousOn_bdryJumpMean

/-- Assumption **A2** holds for `bdryJumpPdfLik` and `nonconvexSampleSeq` on `tNonconvex`. -/
theorem assumesA2_bdryJumpPdfLik :
    AssumesA2 nonconvexSampleLaw tNonconvex bdryJumpPdfLik nonconvexSampleSeq := by
  rw [bdryJumpPdfLik_def]
  exact assumesA2_unitGauss continuousOn_bdryJumpMean

/-- Assumption **A2a** holds for `bdryJumpPdfLik` and `nonconvexSampleSeq` on `tNonconvex`. -/
theorem assumesA2a_bdryJumpPdfLik :
    AssumesA2a nonconvexSampleLaw tNonconvex bdryJumpPdfLik nonconvexSampleSeq := by
  rw [bdryJumpPdfLik_def]
  exact assumesA2a_unitGauss continuousOn_bdryJumpMean

/-- Assumption **A2b** holds for `bdryJumpPdfLik` and `nonconvexSampleSeq` on `tNonconvex`. -/
theorem assumesA2b_bdryJumpPdfLik :
    AssumesA2b nonconvexSampleLaw tNonconvex bdryJumpPdfLik (nonconvexSampleSeq 0) := by
  rw [bdryJumpPdfLik_def]
  exact assumesA2b_unitGauss continuousOn_bdryJumpMean

/-- Assumption **A3** holds for `bdryJumpPdfLik` on `tNonconvex` at the boundary maximizer
`ptPos1`. -/
theorem assumesA3_bdryJumpPdfLik :
    AssumesA3 nonconvexSampleLaw tNonconvex bdryJumpPdfLik (nonconvexSampleSeq 0)
      (ptPos1 : EuclideanSpace ℝ (Fin 1)) := by
  rw [assumesA3_iff]
  refine ⟨ptPos1.2, fun θ hθ hne ↦ ?_⟩
  rw [bdryJumpPdfLik_def, popLogLik_unitGauss_eq, popLogLik_unitGauss_eq,
    bdryJumpMean_of_mem hθ, bdryJumpMean_ptPos1]
  have hpos : 0 < (θ 0 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr fun h0 ↦ hne (ext_fin1 h0))
  linarith

/-- Assumption **A4** holds for `bdryJumpPdfLik` on `tNonconvex` at `ptPos1`. -/
theorem assumesA4_bdryJumpPdfLik :
    AssumesA4 nonconvexSampleLaw tNonconvex bdryJumpPdfLik nonconvexSampleSeq
      (ptPos1 : EuclideanSpace ℝ (Fin 1)) := by
  rw [assumesA4_iff]
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Icc (1 : ℝ) 2}
  have hS_comp : IsCompact S := by
    have himg : S = euc1 '' Icc (1 : ℝ) 2 := by
      ext θ; refine ⟨fun h ↦ ⟨θ 0, h, ext_fin1 rfl⟩, ?_⟩
      rintro ⟨r, hr, rfl⟩; simpa [S] using hr
    rw [himg]; exact isCompact_Icc.image continuous_euc1
  have hS_ne : S ≠ tNonconvex := by
    intro heq
    have hmem : (ptNeg32 : EuclideanSpace ℝ (Fin 1)) ∈ S := by rw [heq]; exact ptNeg32.2
    simp only [S, Set.mem_ofPred_eq, mem_Icc, coe_ptNeg32_zero] at hmem
    linarith
  refine ⟨S, hS_comp, fun _ h ↦ Or.inr h, by simp [S], hS_ne, ?_⟩
  filter_upwards [slln_nonconvexSampleLaw] with ω ⟨hω1, hω2⟩
  refine ⟨gaussLogConst - 2, ?_, ?_⟩
  · rw [bdryJumpPdfLik_def, popLogLik_unitGauss_eq, bdryJumpMean_ptPos1]
    linarith
  · have hev1 : ∀ᶠ n in atTop, |empMean1 n ω| < 1 / 6 :=
      (tendsto_order.mp hω1.abs).2 (1 / 6) (by norm_num)
    have hev2 : ∀ᶠ n in atTop, 1 < empMean2 n ω :=
      (tendsto_order.mp hω2).1 1 (by norm_num)
    filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn h1 h2 θ hθ
    rw [bdryJumpPdfLik_def, avgLogLik_unitGauss_eq _ hn, bdryJumpMean_of_mem hθ.1]
    rcases hθ.1 with ⟨hleft1, hleft2⟩ | hright
    · have hprod : (θ 0 - 1) * empMean1 n ω ≤ 3 * |empMean1 n ω| := by
        have habs : |(θ 0 - 1) * empMean1 n ω| ≤ 3 * |empMean1 n ω| := by
          rw [abs_mul]
          have hsub_abs : |θ 0 - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          gcongr
        exact (le_abs_self _).trans habs
      have hsq : 4 ≤ (θ 0 - 1) ^ 2 := by nlinarith
      linarith
    · exact absurd hright hθ.2

/-- Assumption **A5** holds for `bdryPriorNonconvex` and `bdryJumpPdfLik` at `β = 1`. -/
theorem assumesA5_bdryPriorNonconvex_bdryJumpPdfLik :
    AssumesA5 nonconvexSampleLaw tNonconvex bdryPriorNonconvex bdryJumpPdfLik nonconvexSampleSeq
      (fun _ ↦ 1) := by
  rw [bdryJumpPdfLik_def]
  exact assumesA5_unitGauss bdryPriorNonconvex continuousOn_bdryJumpMean (fun _ ↦ 1)

/-- Assumption **A7** holds for `bdryPriorNonconvex` and `bdryJumpPdfLik`. -/
theorem assumesA7_bdryPriorNonconvex_bdryJumpPdfLik :
    AssumesA7 nonconvexSampleLaw tNonconvex bdryPriorNonconvex bdryJumpPdfLik
      nonconvexSampleSeq :=
  assumesA7_T_nonconvex bdryPriorNonconvex bdryJumpPdfLik

private noncomputable def bdryWeight (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * ((5 / 2 : ℝ) * empMean1 n ω + 25 / 8))

private lemma bdryWeight_pos (n : ℕ) (ω : ℕ → ℝ) : 0 < bdryWeight n ω :=
  Real.exp_pos _

private lemma powerPosterior_bdryPrior_eq (n : ℕ) (ω : ℕ → ℝ) :
    powerPosterior bdryPriorNonconvex (fun x (θ : ↥tNonconvex) ↦ bdryJumpPdfLik x θ)
        nonconvexSampleSeq (fun _ ↦ 1) n ω =
      ENNReal.ofReal (bdryWeight n ω / (bdryWeight n ω + 1)) • Measure.dirac ptNeg32 +
        ENNReal.ofReal (1 / (bdryWeight n ω + 1)) • Measure.dirac ptPos1 := by
  rw [powerPosterior_def, bdryPriorNonconvex_def, gibbsPosterior_twoPoint]
  let B : ℝ := ∑ i ∈ Finset.range n, (gaussLogConst - (ω i) ^ 2 / 2)
  have hE : 0 < Real.exp B := Real.exp_pos B
  have ha : Real.exp (-(-(1 * ∑ i ∈ Finset.range n,
      Real.log (bdryJumpPdfLik (nonconvexSampleSeq i ω) ptNeg32)))) =
      Real.exp B * bdryWeight n ω := by
    symm
    rw [bdryWeight, ← Real.exp_add]
    congr 1
    rw [bdryJumpPdfLik_def, sum_log_unitGauss_eq, bdryJumpMean_ptNeg32]
    ring
  have hb : Real.exp (-(-(1 * ∑ i ∈ Finset.range n,
      Real.log (bdryJumpPdfLik (nonconvexSampleSeq i ω) ptPos1)))) = Real.exp B := by
    congr 1
    rw [bdryJumpPdfLik_def, sum_log_unitGauss_eq, bdryJumpMean_ptPos1]
    ring
  rw [ha, hb]
  have hpos : 0 < bdryWeight n ω + 1 := by linarith [bdryWeight_pos n ω]
  have hden : 0 < Real.exp B * bdryWeight n ω + Real.exp B := by nlinarith
  have hw1 : (Real.exp B * bdryWeight n ω) / (Real.exp B * bdryWeight n ω + Real.exp B) =
      bdryWeight n ω / (bdryWeight n ω + 1) := by
    rw [div_eq_div_iff hden.ne' hpos.ne']
    ring
  have hw2 : Real.exp B / (Real.exp B * bdryWeight n ω + Real.exp B) =
      1 / (bdryWeight n ω + 1) := by
    rw [div_eq_div_iff hden.ne' hpos.ne']
    ring
  rw [hw1, hw2]

private lemma posteriorMean_bdryPrior_eq (n : ℕ) (ω : ℕ → ℝ) :
    posteriorMean (powerPosterior bdryPriorNonconvex
      (fun x (θ : ↥tNonconvex) ↦ bdryJumpPdfLik x θ) nonconvexSampleSeq (fun _ ↦ 1) n ω) =
      euc1 (((-(3 : ℝ) / 2) * bdryWeight n ω + 1) / (bdryWeight n ω + 1)) := by
  have hw_pos := bdryWeight_pos n ω
  rw [posteriorMean_def, powerPosterior_bdryPrior_eq,
    integral_weightedTwoPoint _ _ (by positivity) (by positivity)]
  refine ext_fin1 ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coe_ptNeg32_zero, coe_ptPos1_zero,
    euc1_apply]
  ring

/-- Almost surely under `nonconvexSampleLaw`, the posterior mean under `bdryPriorNonconvex` and
`bdryJumpPdfLik` eventually lies in `(-1, 1)` and hence outside `tNonconvex` while converging to
the boundary maximizer `ptPos1`. -/
theorem eventually_posteriorMean_bdryPriorNonconvex_not_mem_ae :
    ∀ᵐ ω ∂nonconvexSampleLaw, ∀ᶠ n in atTop,
      posteriorMean (powerPosterior bdryPriorNonconvex
        (fun x (θ : ↥tNonconvex) ↦ bdryJumpPdfLik x θ) nonconvexSampleSeq (fun _ ↦ 1) n ω) ∉
        tNonconvex := by
  filter_upwards [slln_nonconvexSampleLaw] with ω ⟨hω1, _⟩
  have hr : Tendsto (fun n ↦ bdryWeight n ω) atTop (𝓝 0) := by
    refine tendsto_exp_neg_mul_of_tendsto_pos (c := 25 / 8) (by norm_num) ?_
    simpa using (hω1.const_mul ((5 : ℝ) / 2)).add (tendsto_const_nhds (x := (25 : ℝ) / 8))
  filter_upwards [(tendsto_order.mp hr).2 1 zero_lt_one] with n hr_lt
  rw [posteriorMean_bdryPrior_eq, mem_T_nonconvex_iff, euc1_apply]
  have hr_pos := bdryWeight_pos n ω
  have hgt : -1 < ((-(3 : ℝ) / 2) * bdryWeight n ω + 1) / (bdryWeight n ω + 1) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hlt : ((-(3 : ℝ) / 2) * bdryWeight n ω + 1) / (bdryWeight n ω + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  intro hmem
  rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

/-- Counterexample to Proposition 3 Part 2 on non-convex `tNonconvex` with boundary maximizer
`ptPos1`: although `nonconvexSampleSeq` is IID `Laplace(0, 1)` on `nonconvexSampleLaw`,
`bdryJumpPdfLik` is a normalized Lebesgue PDF (`∫ x, bdryJumpPdfLik x θ = 1`), every open ball
around `ptPos1` has positive prior mass, and `A1`–`A5`, `A2a`, `A2b`, and `A7` all hold for `β = 1`,
`dicStat` converges almost surely to `-2 * gaussLogConst - 14` whereas Proposition 3 Part 2's
formula evaluates to `-2 * gaussLogConst + 2`. -/
theorem not_dicStat_tendsto_prop3_part2_of_nonconvex :
    ¬ ∀ᵐ ω ∂nonconvexSampleLaw,
      Tendsto (fun n ↦ dicStat bdryPriorNonconvex bdryJumpPdfLik nonconvexSampleSeq n ω) atTop
        (𝓝 (-(2 : ℝ) * popLogLik nonconvexSampleLaw bdryJumpPdfLik (nonconvexSampleSeq 0)
          (ptPos1 : EuclideanSpace ℝ (Fin 1)))) := by
  intro hae
  obtain ⟨ω, ⟨hpt, hnot_ev⟩, hω1, hω2⟩ :=
    ((hae.and eventually_posteriorMean_bdryPriorNonconvex_not_mem_ae).and
      slln_nonconvexSampleLaw).exists
  have hrhs : -(2 : ℝ) * popLogLik nonconvexSampleLaw bdryJumpPdfLik (nonconvexSampleSeq 0)
        (ptPos1 : EuclideanSpace ℝ (Fin 1)) = -2 * gaussLogConst + 2 := by
    rw [bdryJumpPdfLik_def, popLogLik_unitGauss_eq, bdryJumpMean_ptPos1]
    ring
  rw [hrhs] at hpt
  have hr : Tendsto (fun n ↦ bdryWeight n ω) atTop (𝓝 0) := by
    refine tendsto_exp_neg_mul_of_tendsto_pos (c := 25 / 8) (by norm_num) ?_
    simpa using (hω1.const_mul ((5 : ℝ) / 2)).add (tendsto_const_nhds (x := (25 : ℝ) / 8))
  have hinv : Tendsto (fun n ↦ (bdryWeight n ω + 1)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) := by
    simpa using (hr.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num)
  let v : ℕ → ℝ := fun n ↦ bdryWeight n ω * (bdryWeight n ω + 1)⁻¹
  have hv : Tendsto v atTop (𝓝 0) := by simpa [v] using hr.mul hinv
  have hbase : Tendsto (fun n ↦ gaussLogConst - empMean2 n ω / 2) atTop
      (𝓝 (gaussLogConst - 1)) := by
    simpa using tendsto_const_nhds.sub (hω2.div_const 2)
  have hint_part : Tendsto (fun n ↦
        (gaussLogConst - empMean2 n ω / 2) - v n * ((5 / 2 : ℝ) * empMean1 n ω + 25 / 8))
      atTop (𝓝 (gaussLogConst - 1)) := by
    have htail : Tendsto (fun n ↦ v n * ((5 / 2 : ℝ) * empMean1 n ω + 25 / 8)) atTop (𝓝 0) := by
      simpa using hv.mul
        ((hω1.const_mul ((5 : ℝ) / 2)).add (tendsto_const_nhds (x := (25 : ℝ) / 8)))
    simpa using hbase.sub htail
  have hplug_part : Tendsto (fun n ↦ gaussLogConst - empMean2 n ω / 2 + 4 * empMean1 n ω - 8)
      atTop (𝓝 (gaussLogConst - 9)) := by
    have h1 : Tendsto (fun n ↦ 4 * empMean1 n ω) atTop (𝓝 0) := by
      simpa using hω1.const_mul (4 : ℝ)
    have htot := (hbase.add h1).sub (tendsto_const_nhds (x := (8 : ℝ)))
    rw [show (gaussLogConst - 1 + 0) - (8 : ℝ) = gaussLogConst - 9 by ring] at htot
    exact htot
  have hdic_expr : Tendsto (fun n ↦
        -(4 : ℝ) * ((gaussLogConst - empMean2 n ω / 2) -
            v n * ((5 / 2 : ℝ) * empMean1 n ω + 25 / 8)) +
          2 * (gaussLogConst - empMean2 n ω / 2 + 4 * empMean1 n ω - 8))
      atTop (𝓝 (-2 * gaussLogConst - 14)) := by
    have htot := (hint_part.const_mul (-(4 : ℝ))).add (hplug_part.const_mul (2 : ℝ))
    rw [show -(4 : ℝ) * (gaussLogConst - 1) + 2 * (gaussLogConst - 9) =
        -2 * gaussLogConst - 14 by ring] at htot
    exact htot
  have hdic : Tendsto (fun n ↦ dicStat bdryPriorNonconvex bdryJumpPdfLik nonconvexSampleSeq n ω)
      atTop (𝓝 (-2 * gaussLogConst - 14)) := by
    refine hdic_expr.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hnot_ev] with n hn hnot
    have hr_pos := bdryWeight_pos n ω
    have h1r : bdryWeight n ω + 1 ≠ 0 := by positivity
    let θbar : EuclideanSpace ℝ (Fin 1) := posteriorMean
      (powerPosterior bdryPriorNonconvex (fun x (θ : ↥tNonconvex) ↦ bdryJumpPdfLik x θ)
        nonconvexSampleSeq (fun _ ↦ 1) n ω)
    have hm_out : bdryJumpMean θbar = 4 := bdryJumpMean_of_not_mem hnot
    have hplug_eq : avgLogLik bdryJumpPdfLik nonconvexSampleSeq n ω θbar =
        gaussLogConst - empMean2 n ω / 2 + 4 * empMean1 n ω - 8 := by
      rw [bdryJumpPdfLik_def, avgLogLik_unitGauss_eq _ hn, hm_out]
      ring
    have hint_eq :
        (∫ θ : ↥tNonconvex, avgLogLik bdryJumpPdfLik nonconvexSampleSeq n ω
          (θ : EuclideanSpace ℝ (Fin 1)) ∂(powerPosterior bdryPriorNonconvex
            (fun x (θ : ↥tNonconvex) ↦ bdryJumpPdfLik x θ) nonconvexSampleSeq (fun _ ↦ 1) n ω)) =
        (bdryWeight n ω / (bdryWeight n ω + 1)) *
            (gaussLogConst - empMean2 n ω / 2 - (5 / 2 : ℝ) * empMean1 n ω - 25 / 8) +
          (1 / (bdryWeight n ω + 1)) * (gaussLogConst - empMean2 n ω / 2) := by
      rw [powerPosterior_bdryPrior_eq,
        integral_weightedTwoPoint _ _ (by positivity) (by positivity),
        bdryJumpPdfLik_def, avgLogLik_unitGauss_eq _ hn, avgLogLik_unitGauss_eq _ hn,
        bdryJumpMean_ptNeg32, bdryJumpMean_ptPos1]
      simp only [smul_eq_mul]
      ring
    rw [dicStat_def, show avgLogLik bdryJumpPdfLik nonconvexSampleSeq n ω (posteriorMean _) =
        avgLogLik bdryJumpPdfLik nonconvexSampleSeq n ω θbar from rfl, hplug_eq, hint_eq]
    simp only [v]
    field_simp
    ring
  have habs : -2 * gaussLogConst - 14 = -2 * gaussLogConst + 2 :=
    tendsto_nhds_unique hdic hpt
  linarith

end NonconvexDIC

end Papers.arxiv_2502_03846
