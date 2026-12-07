module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Boris Shigida, "How
   Memory in Optimization Algorithms Implicitly Modifies the Loss", arXiv:2502.02132 (v3),
   https://arxiv.org/abs/2502.02132v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02132.GlobalErrorBound
public import Papers.arxiv_2502_02132.MomentumVariables
public import Papers.arxiv_2502_02132.FirstOrderExamples
public import Papers.arxiv_2502_02132.LionAndComparisons
public import Papers.arxiv_2502_02132.ModifiedEquationsAndMiniBatch

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Vacuity and Joint-Satisfiability Witnesses (`d = 2`)

Concrete, non-degenerate `d = 2` joint-satisfiability and non-vacuity witnesses for the main
theorems of Cattaneo and Shigida (`arXiv:2502.02132v3`) under standard Lean axioms.

## Main declarations

- Global trigonometric witness (`D = Set.univ : Set (Fin 2 → ℝ)`): `trigWitnessLoss`,
  `trigWitness_heavyBall_isMemoryDecaying`, `trigWitness_nesterov_isMemoryDecaying`,
  `trigWitness_oneStep_error_bound`, `trigWitness_global_error_bound`,
  `trigWitness_nondegenerate`.
- Bounded quadratic witness (`D = Metric.ball (0 : Fin 2 → ℝ) 2`): `quadWitnessLoss`,
  `IsMemoryDecaying` and global error-bound instantiations for all five algorithms (`heavyBallF`,
  `nesterovF`, `adamwF`, `nadamwF`, `lionKF` with `K = smoothedL1Norm 1` on `M = Metric.ball 0 5`,
  plus `lionK_correctionTerm_uniform_tendsto`), and explicit trajectory stay-in-`D` witnesses
  `quadWitness_heavyBall_trajectory_witness` and `quadWitness_adamw_trajectory_witness`.
- Section 4 witnesses: `kktWitnessLoss`, `kktWitness_boxKKT_and_xie_li`,
  `adamw_eq_smoothedLion_finite_witness`, `adamwModifiedLoss_witness`.
- Section 5.1 & 5.2 witnesses: `heavyBall_modifiedODE_witness`, `miniBatchWitnessLoss`,
  `miniBatchWitness_perm_expectation_witness`.

## Source correspondence

- `momentum.tex`: Theorem 3.2, Corollary 3.3, Section 4, Sections 5.1–5.2, Lemmas I.1–I.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Shared separable coordinate-calculus helpers -/

section SeparableCalculus

private lemma hasFDerivAt_proj_comp {d : ℕ} (j : Fin d) {g : ℝ → ℝ} {g' : ℝ}
    {θ : Fin d → ℝ} (hg : HasDerivAt g g' (θ j)) :
    HasFDerivAt (fun x : Fin d → ℝ ↦ g (x j))
      (g' • (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℝ) →L[ℝ] ℝ)) θ :=
  hg.comp_hasFDerivAt θ
    (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt

private lemma coordPartial_sep {g₀ g₁ : ℝ → ℝ} {g₀' g₁' : ℝ} {θ : Fin 2 → ℝ}
    (h₀ : HasDerivAt g₀ g₀' (θ 0)) (h₁ : HasDerivAt g₁ g₁' (θ 1)) :
    coordPartial (fun x ↦ g₀ (x 0) + g₁ (x 1)) θ 0 = g₀' ∧
    coordPartial (fun x ↦ g₀ (x 0) + g₁ (x 1)) θ 1 = g₁' := by
  have hfd := (hasFDerivAt_proj_comp (0 : Fin 2) h₀).fun_add
    (hasFDerivAt_proj_comp (1 : Fin 2) h₁)
  rw [coordPartial_def, coordPartial_def, hfd.fderiv]
  simp [ContinuousLinearMap.proj_apply, coordBasis_apply]

private lemma coordPartial_single_coord {d : ℕ} (r : Fin d) {g : ℝ → ℝ} {g' : ℝ}
    {θ : Fin d → ℝ} (hg : HasDerivAt g g' (θ r)) (k : Fin d) :
    coordPartial (fun x ↦ g (x r)) θ k = if k = r then g' else 0 := by
  rw [coordPartial_def, (hasFDerivAt_proj_comp r hg).fderiv]
  simp [ContinuousLinearMap.proj_apply, coordBasis_apply, eq_comm]

private lemma contDiff_sep {g₀ g₁ : ℝ → ℝ} {m : WithTop ℕ∞}
    (h₀ : ContDiff ℝ m g₀) (h₁ : ContDiff ℝ m g₁) :
    ContDiff ℝ m (fun x : Fin 2 → ℝ ↦ g₀ (x 0) + g₁ (x 1)) :=
  (h₀.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) :
    (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff).add
    (h₁.comp (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) :
      (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff)

private lemma coordPartial_const_zero {d : ℕ} (c : ℝ) (θ : Fin d → ℝ) (k : Fin d) :
    coordPartial (fun _ : Fin d → ℝ ↦ c) θ k = 0 := by
  rw [coordPartial_def, fderiv_const_apply]; simp

private lemma coordHess_sep_of_partials {L : (Fin 2 → ℝ) → ℝ} {p₀ p₁ : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L)
    (hp₀ : ∀ x : Fin 2 → ℝ, coordPartial L x 0 = p₀ (x 0))
    (hp₁ : ∀ x : Fin 2 → ℝ, coordPartial L x 1 = p₁ (x 1))
    {p₀' p₁' : ℝ} {θ : Fin 2 → ℝ}
    (h₀ : HasDerivAt p₀ p₀' (θ 0)) (h₁ : HasDerivAt p₁ p₁' (θ 1)) :
    coordHess L θ 0 0 = p₀' ∧ coordHess L θ 0 1 = 0 ∧
    coordHess L θ 1 0 = 0 ∧ coordHess L θ 1 1 = p₁' := by
  have h2 : ContDiffAt ℝ 2 L θ := hL.contDiffAt
  have hfn₀ : (fun z ↦ coordPartial L z 0) = fun z ↦ p₀ (z 0) := funext hp₀
  have hfn₁ : (fun z ↦ coordPartial L z 1) = fun z ↦ p₁ (z 1) := funext hp₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← fderiv_coordPartial_eq_coordHess h2 0 0, hfn₀, ← coordPartial_def,
      coordPartial_single_coord 0 h₀ 0]; simp
  · rw [← fderiv_coordPartial_eq_coordHess h2 0 1, hfn₀, ← coordPartial_def,
      coordPartial_single_coord 0 h₀ 1]; simp
  · rw [← fderiv_coordPartial_eq_coordHess h2 1 0, hfn₁, ← coordPartial_def,
      coordPartial_single_coord 1 h₁ 0]; simp
  · rw [← fderiv_coordPartial_eq_coordHess h2 1 1, hfn₁, ← coordPartial_def,
      coordPartial_single_coord 1 h₁ 1]; simp

end SeparableCalculus

/-! ### 1. Global smooth bounded-derivative witness (`D = Set.univ`) -/

section TrigGlobalWitness

/-- Global smooth bounded-derivative objective on `Fin 2 → ℝ`:
`L(θ) = sin(θ₀) + 2 cos(θ₁)`. -/
noncomputable def trigWitnessLoss (θ : Fin 2 → ℝ) : ℝ :=
  Real.sin (θ 0) + 2 * Real.cos (θ 1)

/-- Definitional unfolding of `trigWitnessLoss`. -/
theorem trigWitnessLoss_def :
    trigWitnessLoss = fun θ : Fin 2 → ℝ ↦ Real.sin (θ 0) + 2 * Real.cos (θ 1) := by
  ext θ; rw [trigWitnessLoss]

/-- Pointwise evaluation of `trigWitnessLoss`. -/
@[simp, grind =]
theorem trigWitnessLoss_apply (θ : Fin 2 → ℝ) :
    trigWitnessLoss θ = Real.sin (θ 0) + 2 * Real.cos (θ 1) := by
  rw [trigWitnessLoss]

/-- `trigWitnessLoss` is `C^3` on all of `Fin 2 → ℝ`. -/
theorem contDiff_trigWitnessLoss : ContDiff ℝ 3 trigWitnessLoss := by
  rw [trigWitnessLoss_def]
  exact contDiff_sep Real.contDiff_sin (contDiff_const.mul Real.contDiff_cos)

/-- Exact first coordinate partial derivatives of `trigWitnessLoss`. -/
theorem coordPartial_trigWitnessLoss (θ : Fin 2 → ℝ) (i : Fin 2) :
    coordPartial trigWitnessLoss θ i =
      if i = 0 then Real.cos (θ 0) else -2 * Real.sin (θ 1) := by
  have hsep := coordPartial_sep (Real.hasDerivAt_sin (θ 0))
    ((Real.hasDerivAt_cos (θ 1)).const_mul 2)
  rw [← trigWitnessLoss_def] at hsep
  fin_cases i
  · simpa using hsep.1
  · simpa using hsep.2.trans (by ring)

/-- Exact second coordinate partial derivatives of `trigWitnessLoss`. -/
theorem coordHess_trigWitnessLoss (θ : Fin 2 → ℝ) (i j : Fin 2) :
    coordHess trigWitnessLoss θ i j =
      if i = 0 ∧ j = 0 then -Real.sin (θ 0)
      else if i = 1 ∧ j = 1 then -2 * Real.cos (θ 1) else 0 := by
  have h0 : ∀ x, coordPartial trigWitnessLoss x 0 = Real.cos (x 0) := fun x ↦ by
    simp [coordPartial_trigWitnessLoss]
  have h1 : ∀ x, coordPartial trigWitnessLoss x 1 = -2 * Real.sin (x 1) := fun x ↦ by
    simp [coordPartial_trigWitnessLoss]
  have hh := coordHess_sep_of_partials (contDiff_trigWitnessLoss.of_le (by norm_num)) h0 h1
    (Real.hasDerivAt_cos (θ 0)) ((Real.hasDerivAt_sin (θ 1)).const_mul (-2))
  fin_cases i <;> fin_cases j
  · simpa using hh.1
  · simpa using hh.2.1
  · simpa using hh.2.2.1
  · simpa using hh.2.2.2.trans (by ring)

/-- `Set.univ : Set (Fin 2 → ℝ)` is open and convex, `trigWitnessLoss` is `C^3` on `Set.univ`,
and all 1st, 2nd, and 3rd coordinate partials are uniformly bounded by `2`. -/
theorem trigWitnessLoss_domain_and_bounds :
    IsOpen (Set.univ : Set (Fin 2 → ℝ)) ∧
    Convex ℝ (Set.univ : Set (Fin 2 → ℝ)) ∧
    ContDiffOn ℝ 3 trigWitnessLoss Set.univ ∧
    (∀ θ ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ i : Fin 2, |coordPartial trigWitnessLoss θ i| ≤ 2) ∧
    (∀ θ ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ i j : Fin 2,
      |coordHess trigWitnessLoss θ i j| ≤ 2) ∧
    (∀ θ ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ i j k : Fin 2,
      |coordPartial (fun x ↦ coordHess trigWitnessLoss x i j) θ k| ≤ 2) := by
  refine ⟨isOpen_univ, convex_univ, contDiff_trigWitnessLoss.contDiffOn, ?_, ?_, ?_⟩
  · intro θ _ i; rw [coordPartial_trigWitnessLoss]; split_ifs
    · exact (Real.abs_cos_le_one (θ 0)).trans (by norm_num)
    · rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]; linarith [Real.abs_sin_le_one (θ 1)]
  · intro θ _ i j; rw [coordHess_trigWitnessLoss]; split_ifs
    · rw [abs_neg]; exact (Real.abs_sin_le_one (θ 0)).trans (by norm_num)
    · rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]; linarith [Real.abs_cos_le_one (θ 1)]
    · norm_num
  · intro θ _ i j k
    have h00 : (fun x ↦ coordHess trigWitnessLoss x 0 0) = fun x ↦ -Real.sin (x 0) :=
      funext fun x ↦ by simp [coordHess_trigWitnessLoss]
    have h11 : (fun x ↦ coordHess trigWitnessLoss x 1 1) = fun x ↦ -2 * Real.cos (x 1) :=
      funext fun x ↦ by simp [coordHess_trigWitnessLoss]
    have h01 : (fun x ↦ coordHess trigWitnessLoss x 0 1) = fun _ ↦ 0 :=
      funext fun x ↦ by simp [coordHess_trigWitnessLoss]
    have h10 : (fun x ↦ coordHess trigWitnessLoss x 1 0) = fun _ ↦ 0 :=
      funext fun x ↦ by simp [coordHess_trigWitnessLoss]
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [h00, coordPartial_single_coord 0
        (show HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos (θ 0)) (θ 0) from
          (Real.hasDerivAt_sin (θ 0)).neg) k]
      split_ifs
      · rw [abs_neg]; exact (Real.abs_cos_le_one (θ 0)).trans (by norm_num)
      · norm_num
    · rw [h01, coordPartial_const_zero]; norm_num
    · rw [h10, coordPartial_const_zero]; norm_num
    · rw [h11, coordPartial_single_coord 1 ((Real.hasDerivAt_cos (θ 1)).const_mul (-2)) k]
      split_ifs
      · rw [abs_mul, abs_neg, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
        linarith [Real.abs_sin_le_one (θ 1)]
      · norm_num

/-- Heavy-ball (`β = 1 / 2`) satisfies `IsMemoryDecaying` globally on `Set.univ` for
`trigWitnessLoss`. -/
theorem trigWitness_heavyBall_isMemoryDecaying :
    IsMemoryDecaying (Set.univ : Set (Fin 2 → ℝ)) (heavyBallF trigWitnessLoss (1 / 2)) := by
  rcases trigWitnessLoss_domain_and_bounds with ⟨ho, hc, hL, hG₁, hG₂, hG₃⟩
  exact heavyBall_isMemoryDecaying ho hc hL ⟨2, hG₁⟩ ⟨2, hG₂⟩ ⟨2, hG₃⟩ (by norm_num) (by norm_num)

/-- Nesterov AGD (`β = 1 / 2`) satisfies `IsMemoryDecaying` globally on `Set.univ` for
`trigWitnessLoss`. -/
theorem trigWitness_nesterov_isMemoryDecaying :
    IsMemoryDecaying (Set.univ : Set (Fin 2 → ℝ)) (nesterovF trigWitnessLoss (1 / 2)) := by
  rcases trigWitnessLoss_domain_and_bounds with ⟨ho, hc, hL, hG₁, hG₂, hG₃⟩
  exact nesterov_isMemoryDecaying ho hc hL ⟨2, hG₁⟩ ⟨2, hG₂⟩ ⟨2, hG₃⟩ (by norm_num) (by norm_num)

/-- Joint satisfiability of Theorem 3.2 (`memoryless_oneStep_error_bound`) on
`heavyBallF trigWitnessLoss (1 / 2)` with `D = Set.univ` (no domain hypotheses). -/
theorem trigWitness_oneStep_error_bound :
    ∃ C₁ > 0, ∀ (h : ℝ), 0 ≤ h → ∀ (θ₀ : Fin 2 → ℝ),
      (∀ n, ‖memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ (n + 1) -
          memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ n +
          h • heavyBallF trigWitnessLoss (1 / 2) n
            (historyVec (memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀) n)‖ ≤
        C₁ * h ^ 3) ∧
      (⨆ n : ℕ, ‖memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ (n + 1) -
          memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ n +
          h • heavyBallF trigWitnessLoss (1 / 2) n
            (historyVec (memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀) n)‖) ≤
        C₁ * h ^ 3 := by
  obtain ⟨C₁, hC₁, hBd⟩ := memoryless_oneStep_error_bound trigWitness_heavyBall_isMemoryDecaying
  exact ⟨C₁, hC₁, fun h hh θ₀ ↦ hBd h hh θ₀ (fun _ ↦ Set.mem_univ _)⟩

/-- Joint satisfiability of Corollary 3.3 (`global_memoryless_error_bound`) on
`heavyBallF trigWitnessLoss (1 / 2)` with `D = Set.univ` (no domain hypotheses). -/
theorem trigWitness_global_error_bound {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin 2 → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ n -
          memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ n -
          memorylessIter (heavyBallF trigWitnessLoss (1 / 2)) h θ₀ n‖) ≤ C₂ * h ^ 2 := by
  obtain ⟨C₂, hC₂, hBd⟩ :=
    global_memoryless_error_bound trigWitness_heavyBall_isMemoryDecaying hT
  exact ⟨C₂, hC₂, fun h hh θ₀ ↦ hBd h hh θ₀ (fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)⟩

/-- Non-degeneracy of `trigWitnessLoss` at `θ₀ = fun i ↦ if i = 0 then 0 else π / 4`:
both gradient coordinates and the heavy-ball correction term are explicitly nonzero. -/
theorem trigWitness_nondegenerate :
    let θ₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else Real.pi / 4
    coordPartial trigWitnessLoss θ₀ 0 = 1 ∧
    coordPartial trigWitnessLoss θ₀ 1 = -Real.sqrt 2 ∧
    coordGrad trigWitnessLoss θ₀ ≠ 0 ∧
    correctionTerm (heavyBallF trigWitnessLoss (1 / 2)) 1 1 θ₀ 1 = 1 ∧
    correctionTerm (heavyBallF trigWitnessLoss (1 / 2)) 1 1 θ₀ 1 ≠ 0 := by
  intro θ₀
  have hθ0 : θ₀ 0 = 0 := rfl
  have hθ1 : θ₀ 1 = Real.pi / 4 := by simp [θ₀]
  have hp0 : coordPartial trigWitnessLoss θ₀ 0 = 1 := by
    simp [coordPartial_trigWitnessLoss, hθ0]
  have hp1 : coordPartial trigWitnessLoss θ₀ 1 = -Real.sqrt 2 := by
    simp [coordPartial_trigWitnessLoss, hθ1, Real.sin_pi_div_four]; ring
  have hgrad_ne : coordGrad trigWitnessLoss θ₀ ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    rw [coordGrad_apply, hp0] at this; norm_num at this
  have hcorr : correctionTerm (heavyBallF trigWitnessLoss (1 / 2)) 1 1 θ₀ 1 = 1 := by
    rw [correctionTerm_heavyBallF isOpen_univ
      (contDiff_trigWitnessLoss.of_le (by norm_num)).contDiffOn (Set.mem_univ θ₀)
      (by norm_num) 1 1 1,
      coordPartial_norm_sq_coordGrad isOpen_univ
        (contDiff_trigWitnessLoss.of_le (by norm_num)).contDiffOn (Set.mem_univ θ₀) 1,
      Fin.sum_univ_two]
    simp only [coordHess_trigWitnessLoss, Fin.isValue, one_ne_zero, zero_ne_one, and_self,
      and_true, and_false, ↓reduceIte, zero_mul, zero_add, hp1, hθ1, Real.cos_pi_div_four]
    ring_nf; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact ⟨hp0, hp1, hgrad_ne, hcorr, by rw [hcorr]; exact one_ne_zero⟩

end TrigGlobalWitness

/-! ### 2. Bounded-domain quadratic witness (`D = Metric.ball 0 2`) -/

section QuadBoundedWitness

/-- Quadratic witness objective `L(θ) = (1 / 2) * (θ₀² + 2 θ₁²)`. -/
noncomputable def quadWitnessLoss (θ : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((θ 0) ^ 2 + 2 * (θ 1) ^ 2)

/-- Definitional unfolding of `quadWitnessLoss`. -/
theorem quadWitnessLoss_def :
    quadWitnessLoss = fun θ : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ((θ 0) ^ 2 + 2 * (θ 1) ^ 2) := by
  ext θ; rw [quadWitnessLoss]

/-- Pointwise evaluation of `quadWitnessLoss`. -/
@[simp, grind =]
theorem quadWitnessLoss_apply (θ : Fin 2 → ℝ) :
    quadWitnessLoss θ = (1 / 2 : ℝ) * ((θ 0) ^ 2 + 2 * (θ 1) ^ 2) := by
  rw [quadWitnessLoss]

/-- `D = Metric.ball (0 : Fin 2 → ℝ) 2` is open, convex, and bounded. -/
theorem quadWitness_domain_props :
    IsOpen (Metric.ball (0 : Fin 2 → ℝ) 2) ∧
    Convex ℝ (Metric.ball (0 : Fin 2 → ℝ) 2) ∧
    Bornology.IsBounded (Metric.ball (0 : Fin 2 → ℝ) 2) :=
  ⟨Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball⟩

/-- `quadWitnessLoss` is `C^3` everywhere on `Fin 2 → ℝ`. -/
theorem contDiff_quadWitnessLoss : ContDiff ℝ 3 quadWitnessLoss := by
  have heq : quadWitnessLoss = fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (x 1) ^ 2 := by
    ext x; rw [quadWitnessLoss_apply]; ring
  rw [heq]
  exact contDiff_sep (contDiff_const.mul (contDiff_id.pow 2)) (contDiff_id.pow 2)

/-- Exact first partial derivatives of `quadWitnessLoss`. -/
theorem coordPartial_quadWitnessLoss (θ : Fin 2 → ℝ) (i : Fin 2) :
    coordPartial quadWitnessLoss θ i = if i = 0 then θ 0 else 2 * θ 1 := by
  have heq : quadWitnessLoss = fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (x 1) ^ 2 := by
    ext x; rw [quadWitnessLoss_apply]; ring
  have h₀ : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (θ 0) (θ 0) := by
    simpa using ((hasDerivAt_pow 2 (θ 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h₁ : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ 1) (θ 1) := by
    simpa using (hasDerivAt_pow 2 (θ 1)).congr_deriv (by ring)
  have hsep := coordPartial_sep h₀ h₁
  rw [← heq] at hsep
  fin_cases i
  · simpa using hsep.1
  · simpa using hsep.2

/-- Exact second partial derivatives of `quadWitnessLoss`. -/
theorem coordHess_quadWitnessLoss (θ : Fin 2 → ℝ) (i j : Fin 2) :
    coordHess quadWitnessLoss θ i j =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0 := by
  have h0 : ∀ x, coordPartial quadWitnessLoss x 0 = x 0 := fun x ↦ by
    simp [coordPartial_quadWitnessLoss]
  have h1 : ∀ x, coordPartial quadWitnessLoss x 1 = 2 * x 1 := fun x ↦ by
    simp [coordPartial_quadWitnessLoss]
  have hh := coordHess_sep_of_partials (contDiff_quadWitnessLoss.of_le (by norm_num)) h0 h1
    (hasDerivAt_id (θ 0))
    (show HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (θ 1) from by
      simpa using (hasDerivAt_id (θ 1)).const_mul (2 : ℝ))
  fin_cases i <;> fin_cases j
  · simpa using hh.1
  · simpa using hh.2.1
  · simpa using hh.2.2.1
  · simpa using hh.2.2.2

/-- Derivative bounds for `quadWitnessLoss` on `D = Metric.ball (0 : Fin 2 → ℝ) 2`:
`|∂_i L| ≤ 4`, `|∂_{ij} L| ≤ 2`, and `|∂_{ijk} L| = 0`. -/
theorem quadWitnessLoss_bounds_on_ball :
    (∀ θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ∀ i : Fin 2,
      |coordPartial quadWitnessLoss θ i| ≤ 4) ∧
    (∀ θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ∀ i j : Fin 2,
      |coordHess quadWitnessLoss θ i j| ≤ 2) ∧
    (∀ θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ∀ i j k : Fin 2,
      |coordPartial (fun x ↦ coordHess quadWitnessLoss x i j) θ k| = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ i
    have hnorm : ‖θ‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hθ
    have hcoord : ∀ j, |θ j| ≤ 2 := fun j ↦
      ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ j : |θ j| ≤ ‖θ‖).trans hnorm.le)
    rw [coordPartial_quadWitnessLoss]; split_ifs
    · exact (hcoord 0).trans (by norm_num)
    · rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith [hcoord 1]
  · intro θ _ i j; rw [coordHess_quadWitnessLoss]; split_ifs <;> norm_num
  · intro θ _ i j k
    have hc : ∀ (a b : Fin 2), ∃ c : ℝ, (fun x ↦ coordHess quadWitnessLoss x a b) = fun _ ↦ c :=
      fun a b ↦ ⟨coordHess quadWitnessLoss 0 a b,
        funext fun x ↦ by simp [coordHess_quadWitnessLoss]⟩
    obtain ⟨c, hfn⟩ := hc i j
    rw [hfn, coordPartial_const_zero, abs_zero]

private lemma contDiff_smoothedL1Norm_three {d : ℕ} {eps : ℝ} (hε : 0 < eps) :
    ContDiff ℝ 3 (smoothedL1Norm eps : (Fin d → ℝ) → ℝ) := by
  rw [show (smoothedL1Norm eps : (Fin d → ℝ) → ℝ) =
      fun x ↦ ∑ i : Fin d, Real.sqrt ((x i) ^ 2 + eps) by ext x; exact smoothedL1Norm_apply eps x]
  refine ContDiff.sum fun i _ ↦ ?_
  have hsq : ContDiff ℝ 3 (fun x : Fin d → ℝ ↦ (x i) ^ 2 + eps) :=
    (((ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff).pow 2).add
      contDiff_const
  exact hsq.sqrt fun x ↦ by positivity

private lemma smoothedL1Norm_one_bounds (M : Set (Fin 2 → ℝ)) :
    (∀ m ∈ M, ∀ i : Fin 2, |coordPartial (smoothedL1Norm (1 : ℝ)) m i| ≤ 1) ∧
    (∀ m ∈ M, ∀ i j : Fin 2, |coordHess (smoothedL1Norm (1 : ℝ)) m i j| ≤ 1) ∧
    (∀ m ∈ M, ∀ i j k : Fin 2,
      |coordPartial (fun y ↦ coordHess (smoothedL1Norm (1 : ℝ)) y i j) m k| ≤ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m _ i
    rw [coordPartial_smoothedL1Norm zero_lt_one m i, abs_div]
    have hpos : 0 < Real.sqrt ((m i) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_of_pos hpos, div_le_one hpos]
    calc |m i| = Real.sqrt ((m i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((m i) ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  · intro m _ i j
    rw [coordHess_smoothedL1Norm zero_lt_one m i j]; split_ifs
    · have hpow : (1 : ℝ) ≤ (Real.sqrt ((m j) ^ 2 + 1)) ^ 3 :=
        one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (m j)]))
      rw [abs_div, abs_one, abs_of_pos (lt_of_lt_of_le zero_lt_one hpow)]
      exact div_le_one_of_le₀ hpow (by positivity)
    · norm_num
  · intro m _ i j k
    by_cases hij : i = j
    · subst hij
      have hfn : (fun y ↦ coordHess (smoothedL1Norm (1 : ℝ)) y i i) =
          fun y ↦ 1 / (Real.sqrt ((y i) ^ 2 + 1)) ^ 3 :=
        funext fun y ↦ by simp [coordHess_smoothedL1Norm zero_lt_one]
      let ψ : ℝ → ℝ := fun t ↦ (Real.sqrt (t ^ 2 + 1)) ^ 3
      let s : ℝ := Real.sqrt ((m i) ^ 2 + 1)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * m i) (m i) := by
        simpa using (hasDerivAt_pow 2 (m i)).add_const (1 : ℝ)
      have hrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) (m i / s) (m i) := by
        convert hsq.sqrt (by positivity) using 1; dsimp only [s]; field_simp [hs_pos.ne']
      have hψ : HasDerivAt ψ (3 * s ^ 2 * (m i / s)) (m i) := hrt.fun_pow 3
      have hinv : HasDerivAt (fun t : ℝ ↦ 1 / ψ t) (-3 * m i / s ^ 5) (m i) := by
        convert (hasDerivAt_const (m i) (1 : ℝ)).div hψ (pow_ne_zero 3 hs_pos.ne') using 1
        dsimp only [ψ]; field_simp [hs_pos.ne']; ring
      rw [hfn, show (fun y : Fin 2 → ℝ ↦ 1 / (Real.sqrt ((y i) ^ 2 + 1)) ^ 3) =
          fun y ↦ 1 / ψ (y i) from rfl, coordPartial_single_coord i hinv k]
      split_ifs
      · rw [abs_div, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, abs_of_pos (pow_pos hs_pos 5),
          div_le_iff₀ (pow_pos hs_pos 5)]
        have hmi : |m i| ≤ s :=
          (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
        have h1s4 : 1 ≤ s ^ 4 :=
          one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (m i)]))
        nlinarith
      · norm_num
    · have hfn : (fun y ↦ coordHess (smoothedL1Norm (1 : ℝ)) y i j) = fun _ ↦ 0 :=
        funext fun y ↦ by
          rw [coordHess_smoothedL1Norm zero_lt_one, ite_eq_right_iff.mpr (by tauto)]
      rw [hfn, coordPartial_const_zero, abs_zero]; norm_num

private lemma quadWitness_lionMomArg_mem_ball :
    ∀ (n : ℕ) (u : Fin (n + 1) → Fin 2 → ℝ), u ∈ historyDomain (Metric.ball 0 2) n →
      -((1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) / (1 / 2 : ℝ))) •
          ∑ k : Fin (n + 1), ((1 / 2 : ℝ) ^ k.1) • coordGrad quadWitnessLoss (u k) -
        (1 - (1 / 2 : ℝ) / (1 / 2 : ℝ)) • coordGrad quadWitnessLoss (u 0) ∈
      Metric.ball (0 : Fin 2 → ℝ) 5 := by
  intro n u hu
  rw [Metric.mem_ball, dist_zero_right,
    show -((1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) / (1 / 2 : ℝ))) •
        ∑ k : Fin (n + 1), ((1 / 2 : ℝ) ^ k.1) • coordGrad quadWitnessLoss (u k) -
      (1 - (1 / 2 : ℝ) / (1 / 2 : ℝ)) • coordGrad quadWitnessLoss (u 0) =
      -(1 / 2 : ℝ) • ∑ k : Fin (n + 1), ((1 / 2 : ℝ) ^ k.1) • coordGrad quadWitnessLoss (u k) by
      norm_num,
    norm_smul, Real.norm_eq_abs, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hsum_le : ‖∑ k : Fin (n + 1), ((1 / 2 : ℝ) ^ k.1) • coordGrad quadWitnessLoss (u k)‖ ≤
      (∑ k : Fin (n + 1), (1 / 2 : ℝ) ^ k.1) * 4 := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro r; rw [Real.norm_eq_abs, coordGrad_apply]
    exact quadWitnessLoss_bounds_on_ball.1 (u k) ((mem_historyDomain_iff _ _ _).mp hu k) r
  have hgeom : ∑ k : Fin (n + 1), (1 / 2 : ℝ) ^ k.1 ≤ 2 := by
    rw [geom_sum_fin_eq (by norm_num) n, div_le_iff₀ (by norm_num)]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
  linarith

private lemma quadWitness_lion_seg_mem_ball :
    ∀ θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2,
      -coordGrad quadWitnessLoss θ ∈ Metric.ball (0 : Fin 2 → ℝ) 5 ∧
      ∀ s : ℕ, segment ℝ (-(1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s) • coordGrad quadWitnessLoss θ)
        (-coordGrad quadWitnessLoss θ) ⊆ Metric.ball (0 : Fin 2 → ℝ) 5 := by
  intro θ hθ
  have hgrad : ‖coordGrad quadWitnessLoss θ‖ ≤ 4 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun r ↦ by
      rw [Real.norm_eq_abs, coordGrad_apply]; exact quadWitnessLoss_bounds_on_ball.1 θ hθ r
  have hlim : -coordGrad quadWitnessLoss θ ∈ Metric.ball (0 : Fin 2 → ℝ) 5 := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg]; linarith
  refine ⟨hlim, fun s ↦ (convex_ball (0 : Fin 2 → ℝ) 5).segment_subset ?_ hlim⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
  have hp : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s ≤ 1 := by
    linarith [pow_le_one₀ (n := s) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  have h0 : 0 ≤ 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by linarith
  rw [abs_neg, abs_of_nonneg h0]
  nlinarith [norm_nonneg (coordGrad quadWitnessLoss θ),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) s]

/-- Heavy-ball (`β = 1 / 2`) satisfies `IsMemoryDecaying` and Lemma I.1 on `Metric.ball 0 2`. -/
theorem quadWitness_heavyBall_isMemoryDecaying :
    IsMemoryDecaying (Metric.ball (0 : Fin 2 → ℝ) 2) (heavyBallF quadWitnessLoss (1 / 2)) :=
  heavyBall_isMemoryDecaying quadWitness_domain_props.1 quadWitness_domain_props.2.1
    contDiff_quadWitnessLoss.contDiffOn ⟨4, quadWitnessLoss_bounds_on_ball.1⟩
    ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (by norm_num) (by norm_num)

/-- Lemma I.1 (`heavyBall_global_error_bound`) instantiated on `Metric.ball 0 2`. -/
theorem quadWitness_heavyBall_global_error_bound {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin 2 → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (heavyBallF quadWitnessLoss (1 / 2)) h θ₀ n ∈ Metric.ball 0 2 ∧
        memorylessIter (heavyBallF quadWitnessLoss (1 / 2)) h θ₀ n ∈ Metric.ball 0 2) →
      (∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (heavyBallF quadWitnessLoss (1 / 2)) h θ₀ n -
          memorylessIter (heavyBallF quadWitnessLoss (1 / 2)) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (heavyBallF quadWitnessLoss (1 / 2)) h θ₀ n -
          memorylessIter (heavyBallF quadWitnessLoss (1 / 2)) h θ₀ n‖) ≤ C₂ * h ^ 2 := by
  obtain ⟨C₂, hC₂, hBd⟩ := heavyBall_global_error_bound quadWitness_domain_props.1
    quadWitness_domain_props.2.1 contDiff_quadWitnessLoss.contDiffOn
    ⟨4, quadWitnessLoss_bounds_on_ball.1⟩ ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (β := 1 / 2) (by norm_num) (by norm_num) hT
  exact ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ (hBd h hh θ₀ hmem).1⟩

/-- Nesterov AGD (`β = 1 / 2`) satisfies `IsMemoryDecaying` and the global `O(h^2)` bound on
`Metric.ball 0 2`. -/
theorem quadWitness_nesterov_isMemoryDecaying_and_global {T : ℝ} (hT : 0 ≤ T) :
    IsMemoryDecaying (Metric.ball (0 : Fin 2 → ℝ) 2) (nesterovF quadWitnessLoss (1 / 2)) ∧
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin 2 → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (nesterovF quadWitnessLoss (1 / 2)) h θ₀ n ∈ Metric.ball 0 2 ∧
        memorylessIter (nesterovF quadWitnessLoss (1 / 2)) h θ₀ n ∈ Metric.ball 0 2) →
      (∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (nesterovF quadWitnessLoss (1 / 2)) h θ₀ n -
          memorylessIter (nesterovF quadWitnessLoss (1 / 2)) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (nesterovF quadWitnessLoss (1 / 2)) h θ₀ n -
          memorylessIter (nesterovF quadWitnessLoss (1 / 2)) h θ₀ n‖) ≤ C₂ * h ^ 2 := by
  refine ⟨nesterov_isMemoryDecaying quadWitness_domain_props.1 quadWitness_domain_props.2.1
    contDiff_quadWitnessLoss.contDiffOn ⟨4, quadWitnessLoss_bounds_on_ball.1⟩
    ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (by norm_num) (by norm_num), ?_⟩
  obtain ⟨C₂, hC₂, hBd⟩ := nesterov_global_error_bound quadWitness_domain_props.1
    quadWitness_domain_props.2.1 contDiff_quadWitnessLoss.contDiffOn
    ⟨4, quadWitnessLoss_bounds_on_ball.1⟩ ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (β := 1 / 2) (by norm_num) (by norm_num) hT
  exact ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ (hBd h hh θ₀ hmem).1⟩

/-- AdamW (`β₁ = 1 / 2, β₂ = 3 / 4, eps = 1, lam = 1 / 4`) satisfies `IsMemoryDecaying` and
Lemma I.2 on `Metric.ball 0 2`. -/
theorem quadWitness_adamw_isMemoryDecaying_and_global {T : ℝ} (hT : 0 ≤ T) :
    IsMemoryDecaying (Metric.ball (0 : Fin 2 → ℝ) 2)
      (adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) ∧
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin 2 → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n ∈ Metric.ball 0 2 ∧
        memorylessIter (adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n ∈
          Metric.ball 0 2) →
      (∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n -
          memorylessIter (adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n‖ ≤
          C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n -
          memorylessIter (adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n‖) ≤
        C₂ * h ^ 2 := by
  refine ⟨adamw_isMemoryDecaying quadWitness_domain_props.1 quadWitness_domain_props.2.1
    quadWitness_domain_props.2.2 contDiff_quadWitnessLoss.contDiffOn
    ⟨4, quadWitnessLoss_bounds_on_ball.1⟩ ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one (1 / 4), ?_⟩
  obtain ⟨C₂, hC₂, hBd⟩ := adamw_global_error_bound quadWitness_domain_props.1
    quadWitness_domain_props.2.1 quadWitness_domain_props.2.2 contDiff_quadWitnessLoss.contDiffOn
    ⟨4, quadWitnessLoss_bounds_on_ball.1⟩ ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (β₁ := 1 / 2) (β₂ := 3 / 4) (eps := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one (1 / 4) hT
  exact ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ (hBd h hh θ₀ hmem).1⟩

/-- NAdamW (`β₁ = 1 / 2, β₂ = 3 / 4, eps = 1, lam = 1 / 4`) satisfies `IsMemoryDecaying` and the
global `O(h^2)` bound on `Metric.ball 0 2`. -/
theorem quadWitness_nadamw_isMemoryDecaying_and_global {T : ℝ} (hT : 0 ≤ T) :
    IsMemoryDecaying (Metric.ball (0 : Fin 2 → ℝ) 2)
      (nadamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) ∧
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin 2 → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (nadamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n ∈ Metric.ball 0 2 ∧
        memorylessIter (nadamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n ∈
          Metric.ball 0 2) →
      (∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (nadamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n -
          memorylessIter (nadamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n‖ ≤
          C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (nadamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n -
          memorylessIter (nadamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)) h θ₀ n‖) ≤
        C₂ * h ^ 2 := by
  refine ⟨nadamw_isMemoryDecaying quadWitness_domain_props.1 quadWitness_domain_props.2.1
    quadWitness_domain_props.2.2 contDiff_quadWitnessLoss.contDiffOn
    ⟨4, quadWitnessLoss_bounds_on_ball.1⟩ ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one (1 / 4), ?_⟩
  obtain ⟨C₂, hC₂, hBd⟩ := nadamw_global_error_bound quadWitness_domain_props.1
    quadWitness_domain_props.2.1 quadWitness_domain_props.2.2 contDiff_quadWitnessLoss.contDiffOn
    ⟨4, quadWitnessLoss_bounds_on_ball.1⟩ ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    (β₁ := 1 / 2) (β₂ := 3 / 4) (eps := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one (1 / 4) hT
  exact ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ (hBd h hh θ₀ hmem).1⟩

/-- Lion-`K` (`K = smoothedL1Norm 1`, `M = Metric.ball 0 5`, `ρ₁ = 1 / 2`, `ρ₂ = 1 / 2`,
`lam = 1 / 4`) satisfies Lemma I.3 (`IsMemoryDecaying`, `lionK_global_error_bound`) and
uniform asymptotic correction convergence (`lionK_correctionTerm_uniform_tendsto`) on
`Metric.ball 0 2`. -/
theorem quadWitness_lionK_isMemoryDecaying_and_global {T : ℝ} (hT : 0 ≤ T) (h : ℝ) (r : Fin 2) :
    IsMemoryDecaying (Metric.ball (0 : Fin 2 → ℝ) 2)
      (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4)) ∧
    (∃ C₂ > 0, ∀ (h' : ℝ), 0 < h' → ∀ (θ₀ : Fin 2 → ℝ),
      (∀ n ≤ Nat.floor (T / h'),
        memoryIter (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4)) h' θ₀ n ∈
          Metric.ball 0 2 ∧
        memorylessIter (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4))
          h' θ₀ n ∈ Metric.ball 0 2) →
      (∀ n ≤ Nat.floor (T / h'),
        ‖memoryIter (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4)) h' θ₀ n -
          memorylessIter (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4))
            h' θ₀ n‖ ≤ C₂ * h' ^ 2) ∧
      (Finset.range (Nat.floor (T / h') + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4))
            h' θ₀ n -
          memorylessIter (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4))
            h' θ₀ n‖) ≤ C₂ * h' ^ 2) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2,
      |correctionTerm (lionKF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4))
            h n θ r -
          h * ((1 / 2 : ℝ) / (1 - 1 / 2)) * ∑ i : Fin 2, ∑ j : Fin 2,
            coordHess (smoothedL1Norm 1) (-coordGrad quadWitnessLoss θ) j r *
              coordHess quadWitnessLoss θ i j *
              (-coordPartial (smoothedL1Norm 1) (-coordGrad quadWitnessLoss θ) i +
                (1 / 4 : ℝ) * θ i)| < ε) := by
  have hK1 := (smoothedL1Norm_one_bounds (Metric.ball (0 : Fin 2 → ℝ) 5)).1
  have hK2 := (smoothedL1Norm_one_bounds (Metric.ball (0 : Fin 2 → ℝ) 5)).2.1
  have hK3 := (smoothedL1Norm_one_bounds (Metric.ball (0 : Fin 2 → ℝ) 5)).2.2
  have hDec := lionK_isMemoryDecaying quadWitness_domain_props.1 quadWitness_domain_props.2.1
    quadWitness_domain_props.2.2 contDiff_quadWitnessLoss.contDiffOn
    ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    Metric.isOpen_ball (contDiff_smoothedL1Norm_three zero_lt_one).contDiffOn
    ⟨1, hK1⟩ ⟨1, hK2⟩ ⟨3, hK3⟩ (by norm_num) (by norm_num) (1 / 4)
    quadWitness_lionMomArg_mem_ball
  obtain ⟨C₂, hC₂, hBd⟩ := lionK_global_error_bound quadWitness_domain_props.1
    quadWitness_domain_props.2.1 quadWitness_domain_props.2.2 contDiff_quadWitnessLoss.contDiffOn
    ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    ⟨0, fun θ hθ i j k ↦ (quadWitnessLoss_bounds_on_ball.2.2 θ hθ i j k).le⟩
    Metric.isOpen_ball (contDiff_smoothedL1Norm_three zero_lt_one).contDiffOn
    ⟨1, hK1⟩ ⟨1, hK2⟩ ⟨3, hK3⟩ (by norm_num) (by norm_num) (1 / 4)
    quadWitness_lionMomArg_mem_ball hT
  have hunif := lionK_correctionTerm_uniform_tendsto quadWitness_domain_props.1
    quadWitness_domain_props.2.2 (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn
    ⟨4, quadWitnessLoss_bounds_on_ball.1⟩ ⟨2, quadWitnessLoss_bounds_on_ball.2.1⟩
    Metric.isOpen_ball (contDiff_smoothedL1Norm_three zero_lt_one).contDiffOn
    ⟨1, hK1⟩ ⟨1, hK2⟩ ⟨3, hK3⟩ (by norm_num) (by norm_num) (1 / 4) h
    quadWitness_lion_seg_mem_ball r
  exact ⟨hDec, ⟨C₂, hC₂, fun h' hh' θ₀ hmem ↦ (hBd h' hh' θ₀ hmem).1⟩, hunif⟩

private lemma mem_ball_two_of_coords {θ : Fin 2 → ℝ} (h0 : |θ 0| < 2) (h1 : |θ 1| < 2) :
    θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hle : ‖θ‖ ≤ max |θ 0| |θ 1| := by
    rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    intro i; fin_cases i <;> simp [Real.norm_eq_abs]
  exact hle.trans_lt (max_lt h0 h1)

private lemma mem_ball_of_floor_one (F : (n : ℕ) → (Fin (n + 1) → Fin 2 → ℝ) → Fin 2 → ℝ)
    {h : ℝ} {θ₀ : Fin 2 → ℝ} (h0 : θ₀ ∈ Metric.ball (0 : Fin 2 → ℝ) 2)
    (h1 : θ₀ - h • F 0 (constHistory 0 θ₀) ∈ Metric.ball (0 : Fin 2 → ℝ) 2)
    (hfl : Nat.floor ((1 / 16 : ℝ) / (1 / 16)) = 1) :
    ∀ n ≤ Nat.floor ((1 / 16 : ℝ) / (1 / 16)),
      memoryIter F h θ₀ n ∈ Metric.ball 0 2 ∧
      memorylessIter F h θ₀ n ∈ Metric.ball 0 2 := by
  intro n hn; rw [hfl] at hn; interval_cases n
  · simp [h0]
  · have hm1 : memorylessIter F h θ₀ 1 = θ₀ - h • F 0 (constHistory 0 θ₀) := by
      rw [memorylessIter_succ, memorylessIter_zero, correctionTerm_zero, add_zero]
    rw [← memorylessIter_one_eq_memoryIter_one F h θ₀, hm1]
    exact ⟨h1, h1⟩

private lemma adamw_quadWitness_correction_pos {β₂ h : ℝ}
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hcoef : 0 < h *
      ((1 / 2 / (1 - 1 / 2) - (((1 : ℕ) : ℝ) + 1) * (1 / 2) ^ (1 + 1) / (1 - (1 / 2) ^ (1 + 1))) -
        (β₂ / (1 - β₂) - (((1 : ℕ) : ℝ) + 1) * β₂ ^ (1 + 1) / (1 - β₂ ^ (1 + 1))) +
        1 * (β₂ / (1 - β₂) - (((1 : ℕ) : ℝ) + 1) * β₂ ^ (1 + 1) / (1 - β₂ ^ (1 + 1))) /
          ((1 : ℝ) ^ 2 + 1))) :
    0 < correctionTerm (adamwF quadWitnessLoss (1 / 2) β₂ 1 (1 / 4)) h 1 ![1, 1] 0 := by
  have hmem0 : (![1, 1] : Fin 2 → ℝ) ∈ Metric.ball 0 2 :=
    mem_ball_two_of_coords (by norm_num) (by norm_num)
  rw [correctionTerm_adamwF quadWitness_domain_props.1
    (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem0
    (by norm_num) (by norm_num) hβ₂₀ hβ₂₁ zero_lt_one (1 / 4) h 1 0,
    coordPartial_smoothedL1Norm_coordGrad quadWitness_domain_props.1
      (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem0 zero_lt_one 0,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coordHess_quadWitnessLoss, coordPartial_quadWitnessLoss, Fin.isValue, one_ne_zero,
    zero_ne_one, and_self, and_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one]
  exact mul_pos hcoef (div_pos (by positivity) (Real.sqrt_pos.mpr (by norm_num)))

/-- Non-vacuous trajectory witness on `D = Metric.ball 0 2` for Heavy-Ball with `θ₀ = ![1, 1]`,
`T = 1 / 16`, `h = 1 / 16` (`Nat.floor (T / h) = 1`): iterates stay in `D`, Lemma I.1 holds with a
strictly positive `O(h^2)` bound, and `correctionTerm` at `n = 1, r = 0` is `1 / 32 ≠ 0`. -/
theorem quadWitness_heavyBall_trajectory_witness :
    let F := heavyBallF quadWitnessLoss (1 / 2)
    let θ₀ : Fin 2 → ℝ := ![1, 1]
    (∀ n ≤ Nat.floor ((1 / 16 : ℝ) / (1 / 16)),
      memoryIter F (1 / 16) θ₀ n ∈ Metric.ball 0 2 ∧
      memorylessIter F (1 / 16) θ₀ n ∈ Metric.ball 0 2) ∧
    (∃ C₂ > 0, 0 < C₂ * (1 / 16 : ℝ) ^ 2 ∧
      (∀ n ≤ Nat.floor ((1 / 16 : ℝ) / (1 / 16)),
        ‖memoryIter F (1 / 16) θ₀ n - memorylessIter F (1 / 16) θ₀ n‖ ≤
          C₂ * (1 / 16 : ℝ) ^ 2) ∧
      (Finset.range (Nat.floor ((1 / 16 : ℝ) / (1 / 16)) + 1)).sup'
        Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter F (1 / 16) θ₀ n - memorylessIter F (1 / 16) θ₀ n‖) ≤
          C₂ * (1 / 16 : ℝ) ^ 2) ∧
    correctionTerm F (1 / 16) 1 θ₀ 0 = 1 / 32 ∧
    correctionTerm F (1 / 16) 1 θ₀ 0 ≠ 0 := by
  intro F θ₀
  have hmem0 : θ₀ ∈ Metric.ball (0 : Fin 2 → ℝ) 2 :=
    mem_ball_two_of_coords (by norm_num [θ₀]) (by norm_num [θ₀])
  have hstep : θ₀ - (1 / 16 : ℝ) • F 0 (constHistory 0 θ₀) ∈ Metric.ball (0 : Fin 2 → ℝ) 2 := by
    have hF0 : F 0 (constHistory 0 θ₀) 0 = 1 := by
      rw [show F = heavyBallF quadWitnessLoss (1 / 2) from rfl,
        heavyBallF_constHistory quadWitnessLoss (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      simp [coordPartial_quadWitnessLoss, θ₀]; norm_num
    have hF1 : F 0 (constHistory 0 θ₀) 1 = 2 := by
      rw [show F = heavyBallF quadWitnessLoss (1 / 2) from rfl,
        heavyBallF_constHistory quadWitnessLoss (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      simp [coordPartial_quadWitnessLoss, θ₀]; norm_num
    refine mem_ball_two_of_coords ?_ ?_
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hF0]; norm_num [θ₀]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hF1]; norm_num [θ₀]
  have hmem := mem_ball_of_floor_one F hmem0 hstep (by norm_num)
  obtain ⟨C₂, hC₂, hBd⟩ :=
    quadWitness_heavyBall_global_error_bound (by norm_num : (0 : ℝ) ≤ 1 / 16)
  obtain ⟨hpt, hsup⟩ := hBd (1 / 16) (by norm_num) θ₀ hmem
  have hcorr : correctionTerm F (1 / 16) 1 θ₀ 0 = 1 / 32 := by
    rw [correctionTerm_heavyBallF quadWitness_domain_props.1
      (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem0 (by norm_num) _ 1 0,
      coordPartial_norm_sq_coordGrad quadWitness_domain_props.1
        (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem0 0,
      Fin.sum_univ_two]
    simp [coordHess_quadWitnessLoss, coordPartial_quadWitnessLoss, θ₀]; norm_num
  exact ⟨hmem, ⟨C₂, hC₂, mul_pos hC₂ (by norm_num), hpt, hsup⟩, hcorr, by rw [hcorr]; norm_num⟩

/-- Non-vacuous trajectory witness on `D = Metric.ball 0 2` for AdamW
(`β₁ = 1 / 2, β₂ = 3 / 4, eps = 1, lam = 1 / 4`) with `θ₀ = ![1, 1]`, `T = 1 / 16`, `h = 1 / 16`:
iterates stay in `D` for `n ≤ ⌊T/h⌋ = 1`, Lemma I.2 holds with a strictly positive `O(h^2)`
bound, and `correctionTerm` at `n = 1, r = 0` is strictly positive (`≠ 0`). -/
theorem quadWitness_adamw_trajectory_witness :
    let F := adamwF quadWitnessLoss (1 / 2) (3 / 4) 1 (1 / 4)
    let θ₀ : Fin 2 → ℝ := ![1, 1]
    (∀ n ≤ Nat.floor ((1 / 16 : ℝ) / (1 / 16)),
      memoryIter F (1 / 16) θ₀ n ∈ Metric.ball 0 2 ∧
      memorylessIter F (1 / 16) θ₀ n ∈ Metric.ball 0 2) ∧
    (∃ C₂ > 0, 0 < C₂ * (1 / 16 : ℝ) ^ 2 ∧
      (∀ n ≤ Nat.floor ((1 / 16 : ℝ) / (1 / 16)),
        ‖memoryIter F (1 / 16) θ₀ n - memorylessIter F (1 / 16) θ₀ n‖ ≤
          C₂ * (1 / 16 : ℝ) ^ 2) ∧
      (Finset.range (Nat.floor ((1 / 16 : ℝ) / (1 / 16)) + 1)).sup'
        Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter F (1 / 16) θ₀ n - memorylessIter F (1 / 16) θ₀ n‖) ≤
          C₂ * (1 / 16 : ℝ) ^ 2) ∧
    0 < correctionTerm F (1 / 16) 1 θ₀ 0 ∧
    correctionTerm F (1 / 16) 1 θ₀ 0 ≠ 0 := by
  intro F θ₀
  have hmem0 : θ₀ ∈ Metric.ball (0 : Fin 2 → ℝ) 2 :=
    mem_ball_two_of_coords (by norm_num [θ₀]) (by norm_num [θ₀])
  have hF_bd : ∀ r : Fin 2, |F 0 (constHistory 0 θ₀) r| ≤ 5 / 4 := fun r ↦ by
    rw [show F 0 (constHistory 0 θ₀) r =
      coordPartial quadWitnessLoss θ₀ r /
        Real.sqrt ((coordPartial quadWitnessLoss θ₀ r) ^ 2 + 1) + (1 / 4) * θ₀ r from
      adamwF_constHistory quadWitnessLoss (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        1 (1 / 4) 0 θ₀ r]
    have hs : 0 < Real.sqrt ((coordPartial quadWitnessLoss θ₀ r) ^ 2 + 1) :=
      Real.sqrt_pos.mpr (by positivity)
    have hq : |coordPartial quadWitnessLoss θ₀ r /
        Real.sqrt ((coordPartial quadWitnessLoss θ₀ r) ^ 2 + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]
      exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hθr : |θ₀ r| ≤ 1 := by fin_cases r <;> norm_num [θ₀]
    exact (abs_add_le _ _).trans
      (by rw [abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]; linarith)
  have hstep : θ₀ - (1 / 16 : ℝ) • F 0 (constHistory 0 θ₀) ∈ Metric.ball (0 : Fin 2 → ℝ) 2 := by
    refine mem_ball_two_of_coords ?_ ?_
    · have hb := abs_le.mp (hF_bd 0)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [abs_lt]; constructor <;> norm_num [θ₀] <;> linarith
    · have hb := abs_le.mp (hF_bd 1)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [abs_lt]; constructor <;> norm_num [θ₀] <;> linarith
  have hmem := mem_ball_of_floor_one F hmem0 hstep (by norm_num)
  obtain ⟨_, C₂, hC₂, hBd⟩ := quadWitness_adamw_isMemoryDecaying_and_global
    (by norm_num : (0 : ℝ) ≤ 1 / 16)
  obtain ⟨hpt, hsup⟩ := hBd (1 / 16) (by norm_num) θ₀ hmem
  have hcorr := adamw_quadWitness_correction_pos (β₂ := 3 / 4) (h := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hmem, ⟨C₂, hC₂, mul_pos hC₂ (by norm_num), hpt, hsup⟩, hcorr, hcorr.ne'⟩

end QuadBoundedWitness

/-! ### 3. Section 4 witnesses (`IsBoxKKT`, `adamwModifiedLoss`, `adamw_eq_smoothedLion_finite`)
-/

section Section4Witnesses

/-- Box-KKT witness objective `L(θ) = (1 / 2) θ₀² - 3 θ₁` on `Fin 2 → ℝ`. -/
noncomputable def kktWitnessLoss (θ : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (θ 0) ^ 2 - 3 * θ 1

/-- Definitional unfolding of `kktWitnessLoss`. -/
theorem kktWitnessLoss_def :
    kktWitnessLoss = fun θ : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (θ 0) ^ 2 - 3 * θ 1 := by
  ext θ; rw [kktWitnessLoss]

/-- Pointwise evaluation of `kktWitnessLoss`. -/
@[simp, grind =]
theorem kktWitnessLoss_apply (θ : Fin 2 → ℝ) :
    kktWitnessLoss θ = (1 / 2 : ℝ) * (θ 0) ^ 2 - 3 * θ 1 := by
  rw [kktWitnessLoss]

/-- Nontrivial `d = 2` interior + boundary witness for `IsBoxKKT` and `isBoxKKT_iff_xie_li` at
`lam = 1 / 2`, `θ = ![0, 2]`: coordinate `0` is strictly interior (`|θ₀| = 0 < 2`) with
`∂₀ L(θ) = 0`, while coordinate `1` hits the boundary `θ₁ = 2 = 1 / lam` with `∂₁ L(θ) = -3 < 0`.
-/
theorem kktWitness_boxKKT_and_xie_li :
    let θ : Fin 2 → ℝ := ![0, 2]
    |θ 0| < 1 / (1 / 2 : ℝ) ∧ coordPartial kktWitnessLoss θ 0 = 0 ∧
    θ 1 = 1 / (1 / 2 : ℝ) ∧ coordPartial kktWitnessLoss θ 1 = -3 ∧
    coordPartial kktWitnessLoss θ 1 < 0 ∧ IsBoxKKT kktWitnessLoss (1 / 2) θ ∧
    ∑ i : Fin 2, |coordPartial kktWitnessLoss θ i| +
      (1 / 2 : ℝ) * ∑ i : Fin 2, coordPartial kktWitnessLoss θ i * θ i = 0 := by
  intro θ
  have heq : kktWitnessLoss = fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (-3 * x 1) := by
    ext x; rw [kktWitnessLoss_apply]; ring
  have h₀ : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (θ 0) (θ 0) := by
    simpa using ((hasDerivAt_pow 2 (θ 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h₁ : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) (θ 1) := by
    simpa using (hasDerivAt_id (θ 1)).const_mul (-3 : ℝ)
  have hsep := coordPartial_sep h₀ h₁
  rw [← heq] at hsep
  have hp0 : coordPartial kktWitnessLoss θ 0 = 0 := by rw [hsep.1]; norm_num [θ]
  have hp1 : coordPartial kktWitnessLoss θ 1 = -3 := hsep.2
  have hkkt : IsBoxKKT kktWitnessLoss (1 / 2) θ := by
    rw [isBoxKKT_def, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨by norm_num [θ], by norm_num [θ]⟩, ?_, ?_⟩
    · refine ⟨fun _ ↦ hp0, fun h ↦ by exfalso; norm_num [θ] at h,
        fun h ↦ by exfalso; norm_num [θ] at h⟩
    · refine ⟨fun h ↦ by exfalso; norm_num [θ] at h, fun _ ↦ by linarith,
        fun h ↦ by exfalso; norm_num [θ] at h⟩
  have hxie := ((isBoxKKT_iff_xie_li kktWitnessLoss (by norm_num : (0 : ℝ) < 1 / 2) θ).mp hkkt).2
  exact ⟨by norm_num [θ], hp0, by norm_num [θ], hp1, by linarith, hkkt, hxie⟩

/-- Non-zero `adamw_eq_smoothedLion_finite` witness on `quadWitnessLoss` at `θ = ![1, 1]`,
`β = 1 / 2`, `eps = 1`, `lam = 1 / 4`, `h = 1 / 8`, `n = 1`, `r = 0`. -/
theorem adamw_eq_smoothedLion_finite_witness :
    let θ : Fin 2 → ℝ := ![1, 1]
    correctionTerm (adamwF quadWitnessLoss (1 / 2) (1 / 2) 1 (1 / 4)) (1 / 8) 1 θ 0 =
      correctionTerm (lionKBiasCorrF (smoothedL1Norm 1) quadWitnessLoss (1 / 2) (1 / 2) (1 / 4))
        (1 / 8) 1 θ 0 ∧
    0 < correctionTerm (adamwF quadWitnessLoss (1 / 2) (1 / 2) 1 (1 / 4)) (1 / 8) 1 θ 0 ∧
    correctionTerm (adamwF quadWitnessLoss (1 / 2) (1 / 2) 1 (1 / 4)) (1 / 8) 1 θ 0 ≠ 0 := by
  intro θ
  have hmem : θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2 :=
    mem_ball_two_of_coords (by norm_num [θ]) (by norm_num [θ])
  have heq := adamw_eq_smoothedLion_finite quadWitness_domain_props.1
    (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    zero_lt_one (1 / 4) (1 / 8) 1 0
  have hpos := adamw_quadWitness_correction_pos (β₂ := 1 / 2) (h := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨heq, hpos, hpos.ne'⟩

/-- Non-degenerate `adamwModifiedLoss` witness for `β₁ = 1 / 2 < β₂ = 3 / 4`, `lam = 1 / 4`,
`h = 1 / 8` on `quadWitnessLoss` at `θ = ![1, 1]`. -/
theorem adamwModifiedLoss_witness :
    let θ : Fin 2 → ℝ := ![1, 1]
    0 < (3 / 4 : ℝ) / (1 - 3 / 4) - (1 / 2 : ℝ) / (1 - 1 / 2) ∧
    (∀ i : Fin 2, coordPartial quadWitnessLoss θ i ≠ 0) ∧
    coordPartial (adamwModifiedLoss quadWitnessLoss (1 / 2) (3 / 4) (1 / 4) (1 / 8)) θ 0 /
        |coordPartial quadWitnessLoss θ 0| = 11 / 16 := by
  intro θ
  have hmem : θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2 :=
    mem_ball_two_of_coords (by norm_num [θ]) (by norm_num [θ])
  have hanti := adamwModifiedLoss_antiReg_coeff_pos (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hne : ∀ i : Fin 2, coordPartial quadWitnessLoss θ i ≠ 0 := by
    rw [Fin.forall_fin_two]
    simp [coordPartial_quadWitnessLoss, θ]
  have hdiv := coordPartial_adamwModifiedLoss_div_abs quadWitness_domain_props.1
    (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem hne (1 / 2) (3 / 4)
    (1 / 4) (1 / 8) 0
  rw [coordPartial_sum_abs_coordPartial quadWitness_domain_props.1
      (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem hne 0,
    Fin.sum_univ_two] at hdiv
  simp only [coordHess_quadWitnessLoss, coordPartial_quadWitnessLoss, Fin.isValue, one_ne_zero,
    zero_ne_one, and_self, and_false, ↓reduceIte] at hdiv
  have hdiv' : coordPartial (adamwModifiedLoss quadWitnessLoss (1 / 2) (3 / 4) (1 / 4) (1 / 8))
      θ 0 / |coordPartial quadWitnessLoss θ 0| = 11 / 16 := by
    simp only [coordPartial_quadWitnessLoss, Fin.isValue, ↓reduceIte]
    rw [hdiv]; norm_num [θ]
  exact ⟨hanti, hne, hdiv'⟩

end Section4Witnesses

/-! ### 4. Section 5.1 & 5.2 witnesses (modified ODE and mini-batch permutation) -/

section Section5Witnesses

/-- Non-zero modified ODE field witness (`heavyBall_modifiedODE_field`) on `quadWitnessLoss` at
`θ = ![1, 1]`, `β = 1 / 2`. -/
theorem heavyBall_modifiedODE_witness :
    let θ : Fin 2 → ℝ := ![1, 1]
    (-(((1 / 2 : ℝ) / (2 * (1 - 1 / 2) ^ 3)) •
        coordGrad (fun x ↦ ‖coordGradL2 quadWitnessLoss x‖ ^ 2) θ +
      (1 / 2 : ℝ) • fderiv ℝ (fun x ↦ -((1 - (1 / 2 : ℝ))⁻¹) • coordGrad quadWitnessLoss x) θ
        (-((1 - (1 / 2 : ℝ))⁻¹) • coordGrad quadWitnessLoss θ))) =
      -((1 + 1 / 2 : ℝ) / (4 * (1 - 1 / 2) ^ 3)) •
        coordGrad (fun x ↦ ‖coordGradL2 quadWitnessLoss x‖ ^ 2) θ ∧
    (-((1 + 1 / 2 : ℝ) / (4 * (1 - 1 / 2) ^ 3)) •
      coordGrad (fun x ↦ ‖coordGradL2 quadWitnessLoss x‖ ^ 2) θ) 0 = -6 ∧
    (-((1 + 1 / 2 : ℝ) / (4 * (1 - 1 / 2) ^ 3)) •
      coordGrad (fun x ↦ ‖coordGradL2 quadWitnessLoss x‖ ^ 2) θ) 1 = -24 := by
  intro θ
  have hmem : θ ∈ Metric.ball (0 : Fin 2 → ℝ) 2 :=
    mem_ball_two_of_coords (by norm_num [θ]) (by norm_num [θ])
  have hode := heavyBall_modifiedODE_field quadWitness_domain_props.1
    (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem (by norm_num : (1 / 2 : ℝ) ≠ 1)
  have hp0 : coordPartial (fun x ↦ ‖coordGradL2 quadWitnessLoss x‖ ^ 2) θ 0 = 2 := by
    rw [coordPartial_norm_sq_coordGrad quadWitness_domain_props.1
      (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem 0, Fin.sum_univ_two]
    simp [coordHess_quadWitnessLoss, coordPartial_quadWitnessLoss, θ]
  have hp1 : coordPartial (fun x ↦ ‖coordGradL2 quadWitnessLoss x‖ ^ 2) θ 1 = 8 := by
    rw [coordPartial_norm_sq_coordGrad quadWitness_domain_props.1
      (contDiff_quadWitnessLoss.of_le (by norm_num)).contDiffOn hmem 1, Fin.sum_univ_two]
    simp [coordHess_quadWitnessLoss, coordPartial_quadWitnessLoss, θ]; norm_num
  refine ⟨hode, ?_, ?_⟩
  · simp [coordGrad_apply, hp0]; norm_num
  · simp [coordGrad_apply, hp1]; norm_num

/-- Concrete `n = 2` (`3` distinct batch objectives) loss family on `Fin 2 → ℝ`:
`L₀(θ) = θ₀`, `L₁(θ) = -θ₀`, `L₂(θ) = θ₀² + θ₁²`. -/
def miniBatchWitnessLoss (k : ℕ) (θ : Fin 2 → ℝ) : ℝ :=
  if k = 0 then θ 0 else if k = 1 then -θ 0 else if k = 2 then (θ 0) ^ 2 + (θ 1) ^ 2 else 0

/-- Definitional unfolding of `miniBatchWitnessLoss`. -/
theorem miniBatchWitnessLoss_def (k : ℕ) (θ : Fin 2 → ℝ) :
    miniBatchWitnessLoss k θ =
      if k = 0 then θ 0 else if k = 1 then -θ 0
      else if k = 2 then (θ 0) ^ 2 + (θ 1) ^ 2 else 0 := by
  rw [miniBatchWitnessLoss]

/-- Batch `0` evaluation of `miniBatchWitnessLoss`. -/
@[simp, grind =]
theorem miniBatchWitnessLoss_zero (θ : Fin 2 → ℝ) : miniBatchWitnessLoss 0 θ = θ 0 := by
  simp [miniBatchWitnessLoss_def]

/-- Batch `1` evaluation of `miniBatchWitnessLoss`. -/
@[simp, grind =]
theorem miniBatchWitnessLoss_one (θ : Fin 2 → ℝ) : miniBatchWitnessLoss 1 θ = -θ 0 := by
  simp [miniBatchWitnessLoss_def]

/-- Batch `2` evaluation of `miniBatchWitnessLoss`. -/
@[simp, grind =]
theorem miniBatchWitnessLoss_two (θ : Fin 2 → ℝ) :
    miniBatchWitnessLoss 2 θ = (θ 0) ^ 2 + (θ 1) ^ 2 := by
  simp [miniBatchWitnessLoss_def]

private lemma coordGrad_miniBatchWitnessLoss (x : Fin 2 → ℝ) :
    coordGrad (miniBatchWitnessLoss 0) x = ![1, 0] ∧
    coordGrad (miniBatchWitnessLoss 1) x = ![-1, 0] ∧
    coordGrad (miniBatchWitnessLoss 2) x = ![2 * x 0, 2 * x 1] := by
  have h0 : coordPartial (miniBatchWitnessLoss 0) x 0 = 1 ∧
      coordPartial (miniBatchWitnessLoss 0) x 1 = 0 := by
    have heq : miniBatchWitnessLoss 0 = fun z ↦ z 0 := funext miniBatchWitnessLoss_zero
    rw [heq]
    exact ⟨by simpa using coordPartial_single_coord 0 (hasDerivAt_id (x 0)) 0,
      by simpa using coordPartial_single_coord 0 (hasDerivAt_id (x 0)) 1⟩
  have h1 : coordPartial (miniBatchWitnessLoss 1) x 0 = -1 ∧
      coordPartial (miniBatchWitnessLoss 1) x 1 = 0 := by
    have heq : miniBatchWitnessLoss 1 = fun z ↦ -z 0 := funext miniBatchWitnessLoss_one
    rw [heq]
    exact ⟨by simpa using coordPartial_single_coord 0 ((hasDerivAt_id (x 0)).neg) 0,
      by simpa using coordPartial_single_coord 0 ((hasDerivAt_id (x 0)).neg) 1⟩
  have h2 : coordPartial (miniBatchWitnessLoss 2) x 0 = 2 * x 0 ∧
      coordPartial (miniBatchWitnessLoss 2) x 1 = 2 * x 1 := by
    have heq : miniBatchWitnessLoss 2 = fun z ↦ (z 0) ^ 2 + (z 1) ^ 2 :=
      funext miniBatchWitnessLoss_two
    rw [heq]
    exact coordPartial_sep ((hasDerivAt_pow 2 (x 0)).congr_deriv (by ring))
      ((hasDerivAt_pow 2 (x 1)).congr_deriv (by ring))
  refine ⟨funext (Fin.forall_fin_two.mpr ?_), funext (Fin.forall_fin_two.mpr ?_),
    funext (Fin.forall_fin_two.mpr ?_)⟩
  · simp [coordGrad_apply, h0.1, h0.2]
  · simp [coordGrad_apply, h1.1, h1.2]
  · simp [coordGrad_apply, h2.1, h2.2]

/-- Non-vacuity witness for mini-batch permutation expectation
(`miniBatch_perm_expectation_cov_eq`) at `d = 2, n = 2` (`3` distinct batch objectives),
`β = 1 / 2`, `θ = ![1, 1]`: `0 < coeffC3 2 (1 / 2)`, the mini-batch gradient variance is
strictly positive (`22 / 9 > 0`), and the permutation expectation is strictly positive
(`7 / 6 > 0`). -/
theorem miniBatchWitness_perm_expectation_witness :
    let θ : Fin 2 → ℝ := ![1, 1]
    let g : ℕ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun k x ↦ coordGrad (miniBatchWitnessLoss k) x
    0 < coeffC3 2 (1 / 2) ∧ coeffC3 2 (1 / 2) = 7 / 8 ∧ coeffC4 2 (1 / 2) = 1 / 2 ∧
    (1 / 3 : ℝ) * ∑ k : Fin 3,
        ‖coordGradL2 (miniBatchWitnessLoss k.1) θ -
          coordGradL2 (miniBatchMeanLoss miniBatchWitnessLoss 2) θ‖ ^ 2 = 22 / 9 ∧
    0 < (1 / 3 : ℝ) * ∑ k : Fin 3,
        ‖coordGradL2 (miniBatchWitnessLoss k.1) θ -
          coordGradL2 (miniBatchMeanLoss miniBatchWitnessLoss 2) θ‖ ^ 2 ∧
    (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin 3), correctionTerm (miniBatchF g (1 / 2) 2 π) 1 2 θ 0 = 7 / 6 ∧
    0 < (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin 3), correctionTerm (miniBatchF g (1 / 2) 2 π) 1 2 θ 0 := by
  intro θ g
  have hc3 : coeffC3 2 (1 / 2) = 7 / 8 := by
    rw [coeffC3_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Finset.Icc_self, show Finset.Icc 1 2 = {1, 2} from rfl]; norm_num
  have hc4 : coeffC4 2 (1 / 2) = 1 / 2 := by
    rw [coeffC4_def, hc3, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Finset.Icc_self, show Finset.Icc 1 2 = {1, 2} from rfl]; norm_num
  have hmean_loss : miniBatchMeanLoss miniBatchWitnessLoss 2 =
      fun x : Fin 2 → ℝ ↦ (1 / 3 : ℝ) * (x 0) ^ 2 + (1 / 3 : ℝ) * (x 1) ^ 2 := by
    ext x; rw [miniBatchMeanLoss_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, miniBatchWitnessLoss_zero,
      miniBatchWitnessLoss_one, miniBatchWitnessLoss_two]; ring
  have hmean_grad : ∀ r : Fin 2,
      coordPartial (miniBatchMeanLoss miniBatchWitnessLoss 2) θ r = 2 / 3 := by
    rw [hmean_loss, Fin.forall_fin_two]
    have h0d : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 2) ((2 / 3 : ℝ) * θ 0) (θ 0) :=
      ((hasDerivAt_pow 2 (θ 0)).const_mul (1 / 3 : ℝ)).congr_deriv (by
        change (1 / 3 : ℝ) * (2 * θ 0 ^ (2 - 1)) = (2 / 3 : ℝ) * θ 0; ring)
    have h1d : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 2) ((2 / 3 : ℝ) * θ 1) (θ 1) :=
      ((hasDerivAt_pow 2 (θ 1)).const_mul (1 / 3 : ℝ)).congr_deriv (by
        change (1 / 3 : ℝ) * (2 * θ 1 ^ (2 - 1)) = (2 / 3 : ℝ) * θ 1; ring)
    have hsep := coordPartial_sep h0d h1d
    exact ⟨by rw [hsep.1]; norm_num [θ], by rw [hsep.2]; norm_num [θ]⟩
  have hvar : (1 / 3 : ℝ) * ∑ k : Fin 3,
      ‖coordGradL2 (miniBatchWitnessLoss k.1) θ -
        coordGradL2 (miniBatchMeanLoss miniBatchWitnessLoss 2) θ‖ ^ 2 = 22 / 9 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, EuclideanSpace.real_norm_sq_eq,
      coordGradL2_def, PiLp.sub_apply, coordGrad_apply, Fin.sum_univ_two,
      hmean_grad 0, hmean_grad 1]
    have h00 : coordPartial (miniBatchWitnessLoss 0) θ 0 = 1 := by
      rw [← coordGrad_apply, (coordGrad_miniBatchWitnessLoss θ).1]; rfl
    have h01 : coordPartial (miniBatchWitnessLoss 0) θ 1 = 0 := by
      rw [← coordGrad_apply, (coordGrad_miniBatchWitnessLoss θ).1]; rfl
    have h10 : coordPartial (miniBatchWitnessLoss 1) θ 0 = -1 := by
      rw [← coordGrad_apply, (coordGrad_miniBatchWitnessLoss θ).2.1]; rfl
    have h11 : coordPartial (miniBatchWitnessLoss 1) θ 1 = 0 := by
      rw [← coordGrad_apply, (coordGrad_miniBatchWitnessLoss θ).2.1]; rfl
    have h20 : coordPartial (miniBatchWitnessLoss 2) θ 0 = 2 := by
      rw [← coordGrad_apply, (coordGrad_miniBatchWitnessLoss θ).2.2]; norm_num [θ]
    have h21 : coordPartial (miniBatchWitnessLoss 2) θ 1 = 2 := by
      rw [← coordGrad_apply, (coordGrad_miniBatchWitnessLoss θ).2.2]; norm_num [θ]
    simp only [h00, h01, h10, h11, h20, h21]; norm_num
  have hg_fn0 : ∀ x, g 0 x 0 = 1 := fun x ↦ by
    dsimp only [g]; rw [(coordGrad_miniBatchWitnessLoss x).1]; rfl
  have hg_fn1 : ∀ x, g 1 x 0 = -1 := fun x ↦ by
    dsimp only [g]; rw [(coordGrad_miniBatchWitnessLoss x).2.1]; rfl
  have hg_fn2 : ∀ x, g 2 x 0 = 2 * x 0 := fun x ↦ by
    dsimp only [g]; rw [(coordGrad_miniBatchWitnessLoss x).2.2]; rfl
  have hg_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ g j.1 x 0) θ := fun j ↦ by
    fin_cases j
    · rw [funext hg_fn0]; exact differentiableAt_const 1
    · rw [funext hg_fn1]; exact differentiableAt_const (-1)
    · rw [funext hg_fn2]
      exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) :
        (Fin 2 → ℝ) →L[ℝ] ℝ).differentiableAt.const_mul 2)
  have hcov := miniBatch_perm_expectation_cov_eq g (1 / 2) 1 (by norm_num : 1 ≤ 2) θ 0 hg_diff
  have hmv_eq : (fun x ↦ miniBatchMeanVec g 2 x 0) = fun x : Fin 2 → ℝ ↦ (2 / 3 : ℝ) * x 0 := by
    ext x; rw [miniBatchMeanVec_apply, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hg_fn0, hg_fn1, hg_fn2]; ring
  have hmv_part : ∀ c : Fin 2, coordPartial (fun x ↦ miniBatchMeanVec g 2 x 0) θ c =
      if c = 0 then 2 / 3 else 0 := fun c ↦ by
    rw [hmv_eq]
    exact coordPartial_single_coord 0
      (((hasDerivAt_id (θ 0)).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)) c
  have hgi_part : ∀ (i : Fin 3) (c : Fin 2),
      coordPartial (fun x ↦ g i.1 x 0) θ c = if i = 2 ∧ c = 0 then 2 else 0 := fun i c ↦ by
    fin_cases i
    · rw [funext hg_fn0, coordPartial_const_zero]; simp
    · rw [funext hg_fn1, coordPartial_const_zero]; simp
    · rw [funext hg_fn2]
      simpa using coordPartial_single_coord 0
        (((hasDerivAt_id (θ 0)).const_mul (2 : ℝ)).congr_deriv (by ring)) c
  have hperm : (Nat.factorial 3 : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin 3), correctionTerm (miniBatchF g (1 / 2) 2 π) 1 2 θ 0 = 7 / 6 := by
    rw [hcov, hc3, hc4]
    simp only [Fin.sum_univ_two, hmv_part, hgi_part]
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, ite_true, ite_false, one_ne_zero, Fin.val_zero,
      Fin.val_one, Fin.val_two, miniBatchMeanVec_apply, and_false]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hg_fn0, hg_fn1, hg_fn2]
    have hg01 : g 0 θ 1 = 0 := by dsimp only [g]; rw [(coordGrad_miniBatchWitnessLoss θ).1]; rfl
    have hg11 : g 1 θ 1 = 0 := by dsimp only [g]; rw [(coordGrad_miniBatchWitnessLoss θ).2.1]; rfl
    have hg21 : g 2 θ 1 = 2 * θ 1 := by
      dsimp only [g]; rw [(coordGrad_miniBatchWitnessLoss θ).2.2]; rfl
    rw [hg01, hg11, hg21]; norm_num [θ]
  exact ⟨by rw [hc3]; norm_num, hc3, hc4, hvar, by rw [hvar]; norm_num, hperm,
    by rw [hperm]; norm_num⟩

end Section5Witnesses

end Papers.arxiv_2502_02132
