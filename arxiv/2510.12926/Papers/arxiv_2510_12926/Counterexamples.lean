module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v1), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12926.AppendixCalculations
public import Papers.arxiv_2510_12926.Defs
import Papers.arxiv_2510_12926.DeterminantAndRegularization
import Papers.arxiv_2510_12926.GeometryAndModels
import Papers.arxiv_2510_12926.ReplicaAndSaddlePoint

/-!
# Counterexamples to Section 3, Section 3.5, and Appendix A Statement Discrepancies

This module formalizes compiling counterexamples for the source discrepancies documented in
`README.md#formalization-notes` (`arXiv:2510.12926v1`):

1. **Naive configuration-ball radius, violation inequality, and Euclidean domain in Section 3
   (lines 290–297)**:
   - In a `1D` random Lorentz gas (`N = 1`, `M = 1`, obstacle at `0` of radius `R = 1`, `κ = 0`,
     `r = 3`), at `x = (12 / 5) e₀` we have `0 ∉ gapOpenBall P 0 3 x` (`h⁰(x) = 119 / 25 ≥ 3`),
     yet the open ball of naive radius `h⁻¹(3) = 2` contains `x' = (1 / 2) e₀` violating
     `h⁰(x') = -3 / 4 < 0` (`not_mem_gapOpenBall_iff_naive_radius`), whereas the sharp radius
     `h⁻¹(κ + r) - h⁻¹(κ) = 1` contains only feasible configurations.
   - Replacing `h^μ(x') < κ` by `h^μ(x') ≥ κ` also fails (`not_mem_gapOpenBall_iff_nonviolating`).
   - Restricting `x'` to a curved manifold `Ω = perceptronSphere 2` with Euclidean chordal distance
     fails even under the sharp radius (`curvedConfigSpace_gapOpenBall_counterexample`).
2. **Inscribed bordered Jacobian auxiliary coefficient in Section 3.5 (line 662)**: for `D = 1`
   with zero constraint gradients `v = ![0, 0]`, `s = 0`, and `s₀ = 1`, the `(2 × 2)` bordered
   inscribed-sphere Jacobian `M` satisfies `wᵀ (M Mᵀ) w = (1 + 1) * 1² = 2 ≠ 1 = D * s₀²`.
3. **Appendix A normalization and large-`N` load consistency (lines 1635, 1670, 1816–1824)**:
   - Normalizing `finiteOmegaRsTransfer 2` by `ω⁻¹` instead of `ω⁻²` diverges to `+∞` as
     `ω → ∞` (`inv_omega_mul_finiteOmegaRsTransfer_diverges_at_two`).
   - Using `β ≠ α` in place of `α` in Eq. (59)'s `ω^{1 - β}` factor prevents Eq. (60)'s
     `finiteOmegaOptimalD α κ ω` from being a stationary point
     (`finiteOmegaRsActionWithRatio_deriv_ne_zero`).

## Main declarations

* `Papers.arxiv_2510_12926.not_mem_gapOpenBall_iff_naive_radius`
* `Papers.arxiv_2510_12926.not_mem_gapOpenBall_iff_nonviolating`
* `Papers.arxiv_2510_12926.curvedConfigSpace_gapOpenBall_counterexample`
* `Papers.arxiv_2510_12926.inscribedBordered_coeff_counterexample`
* `Papers.arxiv_2510_12926.inv_omega_mul_finiteOmegaRsTransfer_diverges_at_two`
* `Papers.arxiv_2510_12926.finiteOmegaRsActionWithRatio_deriv_ne_zero`

## Source correspondence

* `inscribed_spheres.tex`, Section 3 (lines 290–297), Section 3.5 (line 662),
  Appendix A.1 (lines 1633–1670), and Appendix A.3 (lines 1815–1825).
* `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_12926

/-- Radial constraint profile `h(t) = t² - 1` for the `1D` random Lorentz gas with obstacle
radius `R = 1`. -/
def lorentz1DProfile (t : ℝ) : ℝ :=
  t ^ 2 - 1

theorem lorentz1DProfile_def (t : ℝ) :
    lorentz1DProfile t = t ^ 2 - 1 := by
  unfold lorentz1DProfile; rfl

/-- Right inverse `h⁻¹(y) = √(y + 1)` of `lorentz1DProfile` on `[-1, ∞)`. -/
noncomputable def lorentz1DProfileInv (y : ℝ) : ℝ :=
  Real.sqrt (y + 1)

theorem lorentz1DProfileInv_def (y : ℝ) :
    lorentz1DProfileInv y = Real.sqrt (y + 1) := by
  unfold lorentz1DProfileInv; rfl

/-- One-dimensional random Lorentz gas (`N = 1`, `M = 1`) with a single obstacle at the origin
of radius `R = 1`. -/
noncomputable def lorentz1DCounterexampleCSP : ContinuousCSP 1 1 :=
  randomLorentzGasCSP (fun _ : Fin 1 ↦ 0) 1

theorem lorentz1DCounterexampleCSP_def :
    lorentz1DCounterexampleCSP = randomLorentzGasCSP (fun _ : Fin 1 ↦ 0) 1 := by
  unfold lorentz1DCounterexampleCSP; rfl

/-- Feasible test configuration `x = (12 / 5) e₀` at distance `12 / 5` from the origin. -/
noncomputable def lorentz1DCounterexamplePoint : EuclideanSpace ℝ (Fin 1) :=
  (12 / 5 : ℝ) • EuclideanSpace.single 0 1

theorem lorentz1DCounterexamplePoint_def :
    lorentz1DCounterexamplePoint = (12 / 5 : ℝ) • EuclideanSpace.single 0 1 := by
  unfold lorentz1DCounterexamplePoint; rfl

/-- Violating configuration `x' = (1 / 2) e₀` inside the naive ball of radius `h⁻¹(3) = 2`
around `x = (12 / 5) e₀`. -/
noncomputable def lorentz1DCounterexampleWitness : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 1

theorem lorentz1DCounterexampleWitness_def :
    lorentz1DCounterexampleWitness = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
  unfold lorentz1DCounterexampleWitness; rfl

private lemma norm_euclideanSingle_one :
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- At `x = (12 / 5) e₀`, the constraint value is `h⁰(x) = (12 / 5)² - 1 = 119 / 25`. -/
theorem lorentz1DCounterexamplePoint_constraint :
    lorentz1DCounterexampleCSP.constraint 0 lorentz1DCounterexamplePoint = 119 / 25 := by
  rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint,
    lorentz1DCounterexamplePoint_def, zero_sub, norm_neg, norm_smul, norm_euclideanSingle_one,
    Real.norm_eq_abs]
  norm_num

/-- `x = (12 / 5) e₀` is a feasible solution at margin `κ = 0`. -/
theorem lorentz1DCounterexamplePoint_mem_solutionSet :
    lorentz1DCounterexamplePoint ∈ lorentz1DCounterexampleCSP.solutionSet 0 := by
  rw [ContinuousCSP.mem_solutionSet_iff, lorentz1DCounterexampleCSP_def,
    randomLorentzGasCSP_configSpace]
  refine ⟨Set.mem_univ _, fun μ ↦ ?_⟩
  obtain rfl : μ = 0 := Subsingleton.elim μ 0
  rw [← lorentz1DCounterexampleCSP_def, lorentz1DCounterexamplePoint_constraint]
  norm_num

/-- Because `h⁰(x) - 0 = 119 / 25 ≥ 3`, the unique constraint `0` does not belong to the open
gap ball of radius `r = 3` at margin `κ = 0`. -/
theorem zero_notMem_lorentz1DCounterexample_gapOpenBall :
    (0 : Fin 1) ∉ gapOpenBall lorentz1DCounterexampleCSP 0 3 lorentz1DCounterexamplePoint := by
  rw [mem_gapOpenBall_iff, lorentz1DCounterexamplePoint_constraint]
  norm_num

/-- The naive radius `h⁻¹(3) = √(3 + 1) = 2` admits `x' = (1 / 2) e₀` at distance
`‖x - x'‖ = 19 / 10 < 2` with `h⁰(x') = -3 / 4 < 0`. -/
theorem lorentz1DCounterexample_naive_radius_violated :
    ‖lorentz1DCounterexamplePoint - lorentz1DCounterexampleWitness‖ < lorentz1DProfileInv 3 ∧
      lorentz1DCounterexampleCSP.constraint 0 lorentz1DCounterexampleWitness < 0 := by
  have hinv3 : lorentz1DProfileInv 3 = 2 := by
    rw [lorentz1DProfileInv_def]
    have h4 : (3 : ℝ) + 1 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hdist :
      ‖lorentz1DCounterexamplePoint - lorentz1DCounterexampleWitness‖ = 19 / 10 := by
    rw [lorentz1DCounterexamplePoint_def, lorentz1DCounterexampleWitness_def, ← sub_smul,
      norm_smul, norm_euclideanSingle_one, Real.norm_eq_abs]
    norm_num
  have hviol :
      lorentz1DCounterexampleCSP.constraint 0 lorentz1DCounterexampleWitness = -3 / 4 := by
    rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint,
      lorentz1DCounterexampleWitness_def, zero_sub, norm_neg, norm_smul,
      norm_euclideanSingle_one, Real.norm_eq_abs]
    norm_num
  rw [hinv3, hdist, hviol]
  constructor <;> norm_num

/-- Direct refutation of the Section 3 (lines 290–297) equivalence with naive radius `h⁻¹(r)`:
at `κ = 0`, `r = 3`, `0 ∉ gapOpenBall P 0 3 x` whereas the open ball of radius `h⁻¹(3)` around
`x` contains a violating configuration `x'`. -/
theorem not_mem_gapOpenBall_iff_naive_radius :
    ¬((0 : Fin 1) ∈ gapOpenBall lorentz1DCounterexampleCSP 0 3 lorentz1DCounterexamplePoint ↔
      ∃ x' : EuclideanSpace ℝ (Fin 1),
        ‖lorentz1DCounterexamplePoint - x'‖ < lorentz1DProfileInv 3 ∧
          lorentz1DCounterexampleCSP.constraint 0 x' < 0) := by
  intro hiff
  exact zero_notMem_lorentz1DCounterexample_gapOpenBall
    (hiff.mpr ⟨lorentz1DCounterexampleWitness, lorentz1DCounterexample_naive_radius_violated⟩)

/-- Under the corrected sharp radius `h⁻¹(κ + r) - h⁻¹(κ) = h⁻¹(3) - h⁻¹(0) = 2 - 1 = 1`,
no configuration in the open ball of radius `1` around `x = (12 / 5) e₀` violates `h⁰(x') ≥ 0`,
in agreement with `mem_gapOpenBall_iff_exists_violating_in_ball`. -/
theorem lorentz1DCounterexample_sharp_radius_safe :
    ∀ x' : EuclideanSpace ℝ (Fin 1),
      ‖lorentz1DCounterexamplePoint - x'‖ <
        lorentz1DProfileInv (0 + 3) - lorentz1DProfileInv 0 →
      0 ≤ lorentz1DCounterexampleCSP.constraint 0 x' := by
  intro x' hx'
  by_contra hlt
  push Not at hlt
  have hmono : StrictMonoOn lorentz1DProfile (Set.Ici (0 : ℝ)) := by
    intro a ha b hb hab
    rw [lorentz1DProfile_def, lorentz1DProfile_def]
    nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
  have hcorr :=
    (mem_gapOpenBall_iff_exists_violating_in_ball
      lorentz1DCounterexampleCSP (fun _ : Fin 1 ↦ 0) lorentz1DProfile lorentz1DProfileInv 0
      (fun y ↦ by
        rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint, lorentz1DProfile_def]
        ring)
      hmono
      (fun y hy ↦ by
        rw [lorentz1DProfile_def, lorentz1DProfileInv_def]
        rw [lorentz1DProfile_def] at hy
        rw [Real.sq_sqrt (by linarith : 0 ≤ y + 1)]
        ring)
      (fun y ↦ Real.sqrt_nonneg _)
      (fun y hy ↦ by
        rw [lorentz1DProfileInv_def]
        rw [lorentz1DProfile_def] at hy
        exact Real.sqrt_eq_zero_of_nonpos (by linarith : y + 1 ≤ 0))
      (by
        rw [lorentz1DProfileInv_def]
        norm_num)
      (by
        have hc := lorentz1DCounterexamplePoint_constraint
        rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint] at hc
        rw [lorentz1DProfile_def]
        linarith)).mpr
      ⟨x', hx', by
        rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint] at hlt
        rw [lorentz1DProfile_def]
        linarith⟩
  exact zero_notMem_lorentz1DCounterexample_gapOpenBall hcorr

/-! ### Counterexample to the `D s₀²` coefficient in Section 3.5 Eq. (17) (line 662) -/

open scoped Matrix in
/-- For `D = 1` with zero constraint gradients `v = ![0, 0]`, `s = 0`, and `s₀ = 1`, the `(2 × 2)`
bordered inscribed-sphere Jacobian `M` has `wᵀ (M Mᵀ) w = (1 + 1) * 1² = 2 ≠ 1 = D * s₀²`,
confirming the `(D + 1) s₀²` coefficient in `quadForm_inscribedBordered_mul_transpose`
(Section 3.5, line 662; `README.md#formalization-notes` item 2). -/
theorem inscribedBordered_coeff_counterexample :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let s : EuclideanSpace ℝ (Fin 1) := 0
    let w : Fin 2 → ℝ := Fin.lastCases (1 : ℝ) (fun i ↦ s i)
    (∑ a : Fin 2, ∑ b : Fin 2,
      w a * (inscribedBorderedMatrix v * (inscribedBorderedMatrix v)ᵀ) a b * w b) = 2 ∧
    (∑ a : Fin 2, ∑ b : Fin 2,
      w a * (inscribedBorderedMatrix v * (inscribedBorderedMatrix v)ᵀ) a b * w b) ≠
      (1 : ℝ) * (1 : ℝ) ^ 2 := by
  intro v s w
  have hq := quadForm_inscribedBordered_mul_transpose v s 1
  dsimp only at hq
  have hzero : ∀ μ : Fin 2, @inner ℝ _ _ s (v μ) = 0 := by
    intro μ; simp [s]
  simp only [hzero, sq, mul_zero, sub_zero, Finset.sum_const_zero, add_zero] at hq
  norm_num at hq
  refine ⟨hq, ?_⟩
  rw [hq]
  norm_num

/-! ### Reversed inequality and curved-manifold counterexamples (Section 3, lines 290–297) -/

/-- Direct refutation of the reversed violation inequality `h^μ(x') ≥ κ` in Section 3
(lines 296–297): `x' = x` satisfies `‖x - x‖ < h⁻¹(3)` and `0 ≤ h⁰(x)`, yet
`0 ∉ gapOpenBall P 0 3 x`. -/
theorem not_mem_gapOpenBall_iff_nonviolating :
    ¬((0 : Fin 1) ∈ gapOpenBall lorentz1DCounterexampleCSP 0 3 lorentz1DCounterexamplePoint ↔
      ∃ x' : EuclideanSpace ℝ (Fin 1),
        ‖lorentz1DCounterexamplePoint - x'‖ < lorentz1DProfileInv 3 ∧
          0 ≤ lorentz1DCounterexampleCSP.constraint 0 x') := by
  intro hiff
  refine zero_notMem_lorentz1DCounterexample_gapOpenBall (hiff.mpr ?_)
  refine ⟨lorentz1DCounterexamplePoint, ?_, ?_⟩
  · rw [sub_self, norm_zero, lorentz1DProfileInv_def]
    positivity
  · rw [lorentz1DCounterexamplePoint_constraint]
    norm_num

/-- Restricting the configuration-ball correspondence to a curved manifold `Ω = perceptronSphere 2`
(`‖x‖² = 2`) with Euclidean chordal distance `‖x - x'‖` fails even under the sharp radius
`h⁻¹(κ + r) - h⁻¹(κ)`: for `h(t) = t²`, `x⁰ = (√2, 0)`, `x = (0, √2)`, `κ = 1`, and
`r = 341 / 100`, we have `0 ∈ gapOpenBall P κ r x`, yet no `x' ∈ Ω` satisfies
`‖x - x'‖ < 11 / 10` and `‖x⁰ - x'‖² < 1`. -/
theorem curvedConfigSpace_gapOpenBall_counterexample :
    let obs : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ Real.sqrt 2 • EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 2) := Real.sqrt 2 • EuclideanSpace.single 1 1
    let P : ContinuousCSP 2 1 :=
      { dim := 1
        configSpace := perceptronSphere 2
        constraint := fun μ y ↦ ‖obs μ - y‖ ^ 2 }
    (0 : Fin 1) ∈ gapOpenBall P 1 (341 / 100) x ∧
      ¬∃ x' ∈ P.configSpace,
        ‖x - x'‖ < Real.sqrt (1 + 341 / 100) - Real.sqrt 1 ∧
          ‖obs 0 - x'‖ ^ 2 < 1 := by
  intro obs x P
  have hx0_norm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have hx1_norm : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have hx_sq : ‖x‖ ^ 2 = 2 := by
    dsimp only [x]
    rw [norm_smul, hx1_norm, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num)]
  have hobs_sq : ‖obs 0‖ ^ 2 = 2 := by
    dsimp only [obs]
    rw [norm_smul, hx0_norm, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num)]
  have hinner_0x : @inner ℝ _ _ (obs 0) x = 0 := by
    dsimp only [obs, x]
    rw [inner_smul_left, inner_smul_right, PiLp.inner_apply]
    simp
  have hdist0x : ‖obs 0 - x‖ ^ 2 = 4 := by
    rw [norm_sub_sq_real, hobs_sq, hx_sq, hinner_0x]
    norm_num
  constructor
  · rw [mem_gapOpenBall_iff]
    change ‖obs 0 - x‖ ^ 2 - 1 < 341 / 100
    rw [hdist0x]
    norm_num
  · rintro ⟨x', hx'_mem, hx'_ball, hx'_viol⟩
    change x' ∈ perceptronSphere 2 at hx'_mem
    rw [mem_perceptronSphere_iff] at hx'_mem
    have hnorm_x' : ‖x'‖ ^ 2 = (x' 0) ^ 2 + (x' 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hinner_x : @inner ℝ _ _ x x' = Real.sqrt 2 * x' 1 := by
      dsimp only [x]
      rw [inner_smul_left, real_inner_comm, PiLp.inner_apply]
      simp
    have hinner_obs : @inner ℝ _ _ (obs 0) x' = Real.sqrt 2 * x' 0 := by
      dsimp only [obs]
      rw [inner_smul_left, real_inner_comm, PiLp.inner_apply]
      simp
    have hrad_val : Real.sqrt (1 + 341 / 100) - Real.sqrt 1 = 11 / 10 := by
      have h441 : (1 : ℝ) + 341 / 100 = (21 / 10) ^ 2 := by norm_num
      rw [h441, Real.sqrt_sq (by norm_num), Real.sqrt_one]
      norm_num
    rw [hrad_val] at hx'_ball
    have hx_ball_sq : ‖x - x'‖ ^ 2 < (11 / 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hx'_ball (norm_nonneg _) (by norm_num)
    have hball_eq : ‖x - x'‖ ^ 2 = 4 - 2 * (Real.sqrt 2 * x' 1) := by
      rw [norm_sub_sq_real, hx_sq, hx'_mem, hinner_x]
      ring
    have hviol_eq : ‖obs 0 - x'‖ ^ 2 = 4 - 2 * (Real.sqrt 2 * x' 0) := by
      rw [norm_sub_sq_real, hobs_sq, hx'_mem, hinner_obs]
      ring
    rw [hball_eq] at hx_ball_sq
    rw [hviol_eq] at hx'_viol
    have ha : (3 : ℝ) < 2 * (Real.sqrt 2 * x' 0) := by linarith
    have hb : (279 / 100 : ℝ) < 2 * (Real.sqrt 2 * x' 1) := by linarith
    have ha_sq : (9 : ℝ) < (2 * (Real.sqrt 2 * x' 0)) ^ 2 := by nlinarith
    have hb_sq : (279 / 100 : ℝ) ^ 2 < (2 * (Real.sqrt 2 * x' 1)) ^ 2 := by nlinarith
    have hsum_sq :
        (2 * (Real.sqrt 2 * x' 0)) ^ 2 + (2 * (Real.sqrt 2 * x' 1)) ^ 2 = 16 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        (2 * (Real.sqrt 2 * x' 0)) ^ 2 + (2 * (Real.sqrt 2 * x' 1)) ^ 2
            = 4 * (Real.sqrt 2 ^ 2 * ((x' 0) ^ 2 + (x' 1) ^ 2)) := by ring
        _ = 4 * (2 * ‖x'‖ ^ 2) := by rw [hsq2, hnorm_x']
        _ = 16 := by rw [hx'_mem]; norm_num
    linarith

/-! ### Appendix A normalization and `M / D` vs. `α` counterexamples (lines 1635, 1816–1824) -/

/-- For `n = 2` replicas (`α = 2, κ = 0, q₀ = 1/2, ρ = 1`), normalizing `finiteOmegaRsTransfer 2`
by `ω⁻¹` instead of `ω⁻²` (as written in `inscribed_spheres.tex`, lines 1635 and 1670) diverges
to `+∞` as `ω → ∞`, confirming the `ω^{-n}` normalization in
`tendsto_omega_pow_neg_mul_finiteOmegaRsTransfer`. -/
theorem inv_omega_mul_finiteOmegaRsTransfer_diverges_at_two :
    Filter.Tendsto
      (fun ω : ℝ ↦ ω⁻¹ * finiteOmegaRsTransfer 2 2 0 (1 / 2) 1 ω)
      Filter.atTop Filter.atTop := by
  have htend := tendsto_omega_pow_neg_mul_finiteOmegaRsTransfer 2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) 0
  set L : ℝ := ∫ h : ℝ, gaussianDensity (1 / 2) (h + 0) *
    (gaussianCdf (1 - 1 / 2) h + 1 * gaussianDensity (1 - 1 / 2) h) ^ 2
  let f : ℝ → ℝ := fun h ↦ gaussianDensity (1 / 2) (h + 0) *
    (gaussianCdf (1 - 1 / 2) h + 1 * gaussianDensity (1 - 1 / 2) h) ^ 2
  have hf_int : MeasureTheory.Integrable f MeasureTheory.volume := by
    let K : ℝ := (1 + (Real.sqrt (2 * Real.pi * (1 - 1 / 2)))⁻¹) ^ 2
    have hK_nn : 0 ≤ K := by positivity
    have hf_cont : Continuous f := by
      have hpdf0 : Continuous (fun h : ℝ ↦ gaussianDensity (1 / 2) (h + 0)) := by
        have heq : (fun h : ℝ ↦ gaussianDensity (1 / 2) (h + 0)) = fun h : ℝ ↦
            (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ *
              Real.exp (-((h + 0) ^ 2) / (2 * (1 / 2))) := by
          ext h; exact gaussianDensity_def (1 / 2) (h + 0)
        rw [heq]; fun_prop
      have hpdf1 : Continuous (gaussianDensity (1 - 1 / 2)) := by
        have heq : gaussianDensity (1 - 1 / 2) = fun h : ℝ ↦
            (Real.sqrt (2 * Real.pi * (1 - 1 / 2)))⁻¹ *
              Real.exp (-(h ^ 2) / (2 * (1 - 1 / 2))) := by
          ext h; exact gaussianDensity_def (1 - 1 / 2) h
        rw [heq]; fun_prop
      exact hpdf0.mul (((continuous_gaussianCdf (by norm_num : (0 : ℝ) < 1 - 1 / 2)).add
        (continuous_const.mul hpdf1)).pow 2)
    have hbound_int : MeasureTheory.Integrable
        (fun h : ℝ ↦ K * gaussianDensity (1 / 2) (h + 0)) MeasureTheory.volume := by
      have hdens_int : MeasureTheory.Integrable
          (fun h : ℝ ↦ gaussianDensity (1 / 2) (h + 0)) MeasureTheory.volume := by
        have heq : (fun h : ℝ ↦ gaussianDensity (1 / 2) (h + 0)) = fun h : ℝ ↦
            ProbabilityTheory.gaussianPDFReal 0 ⟨1 / 2, by norm_num⟩ (h + 0) := by
          ext h; exact gaussianDensity_eq_gaussianPDFReal (by norm_num : (0 : ℝ) < 1 / 2) (h + 0)
        rw [heq]
        exact (ProbabilityTheory.integrable_gaussianPDFReal 0 ⟨1 / 2, by norm_num⟩).comp_add_right 0
      exact hdens_int.const_mul K
    refine hbound_int.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun h ↦ ?_)
    have hv : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    have hcdf_le : gaussianCdf (1 - 1 / 2) h ≤ 1 := le_of_lt (gaussianCdf_lt_one hv h)
    have hpdf_le : gaussianDensity (1 - 1 / 2) h ≤
        (Real.sqrt (2 * Real.pi * (1 - 1 / 2)))⁻¹ := by
      rw [gaussianDensity_def]
      calc (Real.sqrt (2 * Real.pi * (1 - 1 / 2)))⁻¹ *
            Real.exp (-(h ^ 2) / (2 * (1 - 1 / 2)))
          ≤ (Real.sqrt (2 * Real.pi * (1 - 1 / 2)))⁻¹ * 1 := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_)
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg h]) (by positivity)
        _ = (Real.sqrt (2 * Real.pi * (1 - 1 / 2)))⁻¹ := mul_one _
    have hbase_nn : 0 ≤ gaussianCdf (1 - 1 / 2) h + 1 * gaussianDensity (1 - 1 / 2) h := by
      have h1 := gaussianCdf_pos hv h
      have h2 := gaussianDensity_pos hv h
      linarith
    have hpow_le : (gaussianCdf (1 - 1 / 2) h + 1 * gaussianDensity (1 - 1 / 2) h) ^ 2 ≤ K :=
      pow_le_pow_left₀ hbase_nn (by linarith) 2
    have hf_nn : 0 ≤ f h :=
      mul_nonneg (le_of_lt (gaussianDensity_pos (by norm_num : (0 : ℝ) < 1 / 2) (h + 0)))
        (sq_nonneg _)
    rw [Real.norm_of_nonneg hf_nn]
    calc f h ≤ gaussianDensity (1 / 2) (h + 0) * K :=
          mul_le_mul_of_nonneg_left hpow_le
            (le_of_lt (gaussianDensity_pos (by norm_num : (0 : ℝ) < 1 / 2) (h + 0)))
      _ = K * gaussianDensity (1 / 2) (h + 0) := mul_comm _ _
  have hL_pos : 0 < L := by
    let c₀ : ℝ := (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ * Real.exp (-1)
    have hc₀_pos : 0 < c₀ := by positivity
    let c : ℝ := c₀ ^ 3
    have hc_pos : 0 < c := pow_pos hc₀_pos 3
    let g : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ c)
    have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
      MeasureTheory.integrable_indicator_iff measurableSet_Icc |>.mpr
        (MeasureTheory.integrableOn_const (hs := by simp))
    have hg_le : ∀ h : ℝ, g h ≤ f h := by
      intro h
      by_cases hh : h ∈ Set.Icc (0 : ℝ) 1
      · have hh0 : 0 ≤ h := hh.1
        have hh1 : h ≤ 1 := hh.2
        have hdens : c₀ ≤ gaussianDensity (1 / 2) h := by
          rw [gaussianDensity_def]
          have h2 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h2, div_one]
          have hsq1 : -1 ≤ -(h ^ 2) := by nlinarith
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq1)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        have hcdf_nn : 0 ≤ gaussianCdf (1 - 1 / 2) h :=
          le_of_lt (gaussianCdf_pos (by norm_num) h)
        have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
        have hbase : c₀ ≤ gaussianCdf (1 - 1 / 2) h + 1 * gaussianDensity (1 - 1 / 2) h := by
          rw [h12]; linarith
        have hpow : c₀ ^ 2 ≤ (gaussianCdf (1 - 1 / 2) h + 1 * gaussianDensity (1 - 1 / 2) h) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hc₀_pos) hbase 2
        have hmul : c ≤ f h := by
          dsimp only [c, f]
          rw [add_zero]
          calc c₀ ^ 3 = c₀ * c₀ ^ 2 := by ring
            _ ≤ gaussianDensity (1 / 2) h *
                  (gaussianCdf (1 - 1 / 2) h + 1 * gaussianDensity (1 - 1 / 2) h) ^ 2 :=
                mul_le_mul hdens hpow (sq_nonneg c₀)
                  (le_of_lt (gaussianDensity_pos (by norm_num) h))
        simpa [g, hh] using hmul
      · have hf_nn : 0 ≤ f h :=
          mul_nonneg (le_of_lt (gaussianDensity_pos (by norm_num) (h + 0))) (sq_nonneg _)
        simpa [g, hh] using hf_nn
    have hg_val : ∫ h : ℝ, g h = c := by
      dsimp only [g]
      rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
        Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp
    have hmono : ∫ h : ℝ, g h ≤ L := MeasureTheory.integral_mono hg_int hf_int hg_le
    linarith
  have hprod : Filter.Tendsto
      (fun ω : ℝ ↦ ω * (ω ^ (-(2 : ℕ) : ℝ) * finiteOmegaRsTransfer 2 2 0 (1 / 2) 1 ω))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos hL_pos Filter.tendsto_id htend
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hrpow : ω ^ (-(2 : ℕ) : ℝ) = (ω ^ 2)⁻¹ := by
    rw [Nat.cast_ofNat, Real.rpow_neg (le_of_lt hω), Real.rpow_two]
  rw [hrpow]
  field_simp [hω_ne]

/-- Finite-`N` version of `finiteOmegaRsAction` retaining `β = M / D` in `ω^{1 - β}` as written in
Eq. (59) (`inscribed_spheres.tex`, line 1816). -/
noncomputable def finiteOmegaRsActionWithRatio (α β κ ω d : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (d / (2 * Real.pi)) +
    α * Real.log (ω * gaussianCdf 1 (-κ) + ω ^ (1 - β) * Real.sqrt (1 + d) * gaussianDensity 1 (-κ))

theorem finiteOmegaRsActionWithRatio_def (α β κ ω d : ℝ) :
    finiteOmegaRsActionWithRatio α β κ ω d =
      -(1 / 2 : ℝ) * Real.log (d / (2 * Real.pi)) +
        α * Real.log (ω * gaussianCdf 1 (-κ) +
          ω ^ (1 - β) * Real.sqrt (1 + d) * gaussianDensity 1 (-κ)) := by
  unfold finiteOmegaRsActionWithRatio; rfl

/-- When `β = M / D ≠ α` (here `α = 2, β = 3, κ = 0, ω = 2`), Eq. (60)'s `finiteOmegaOptimalD α κ ω`
is not a stationary point of the Eq. (59) action retaining `β` in `ω^{1 - β}`, confirming why
`finiteOmegaRsAction` identifies `M / D` with the large-`N` load `α`. -/
theorem finiteOmegaRsActionWithRatio_deriv_ne_zero :
    ∃ d' : ℝ, d' < 0 ∧
      HasDerivAt (finiteOmegaRsActionWithRatio 2 3 0 2) d' (finiteOmegaOptimalD 2 0 2) := by
  set d₀ := finiteOmegaOptimalD 2 0 2
  have hd₀ : 0 < d₀ :=
    finiteOmegaOptimalD_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
  have h1d : 0 < 1 + d₀ := by linarith
  have h1d_ne : 1 + d₀ ≠ 0 := ne_of_gt h1d
  set Γ := gaussianCdf 1 (-0)
  set γ := gaussianDensity 1 (-0)
  set A : ℝ := 2 * Γ
  set B₂ : ℝ := (2 : ℝ) ^ (1 - (2 : ℝ)) * γ
  set B₃ : ℝ := (2 : ℝ) ^ (1 - (3 : ℝ)) * γ
  have hΓ : 0 < Γ := gaussianCdf_pos zero_lt_one (-0)
  have hγ : 0 < γ := gaussianDensity_pos zero_lt_one (-0)
  have hA : 0 < A := by positivity
  have hB₂ : 0 < B₂ := by dsimp only [B₂]; positivity
  have hB₃ : 0 < B₃ := by dsimp only [B₃]; positivity
  set s := Real.sqrt (1 + d₀)
  have hs : 0 < s := Real.sqrt_pos.mpr h1d
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hAB₃ : 0 < A + B₃ * s := by positivity
  have hAB₃_ne : A + B₃ * s ≠ 0 := ne_of_gt hAB₃
  have hAB₂ : 0 < A + B₂ * s := by positivity
  have hterm1 : HasDerivAt (fun d : ℝ ↦ -(1 / 2 : ℝ) * Real.log (d / (2 * Real.pi)))
      (-1 / (2 * d₀)) d₀ := by
    have hdiv : HasDerivAt (fun d : ℝ ↦ d / (2 * Real.pi)) (1 / (2 * Real.pi)) d₀ := by
      simpa using (hasDerivAt_id d₀).div_const (2 * Real.pi)
    have hlog := hdiv.log (div_ne_zero hd₀_ne (by positivity))
    convert hlog.const_mul (-(1 / 2 : ℝ)) using 1
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hd₀_ne, hpi_ne]
  have hterm2 : HasDerivAt
      (fun d : ℝ ↦ (2 : ℝ) * Real.log (A + B₃ * Real.sqrt (1 + d)))
      (2 * B₃ / (2 * s * (A + B₃ * s))) d₀ := by
    have hadd : HasDerivAt (fun d : ℝ ↦ 1 + d) 1 d₀ := by
      simpa using (hasDerivAt_id d₀).const_add (1 : ℝ)
    have hsqrt : HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 + d)) (1 / (2 * s)) d₀ := by
      have hc : HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 + d)) (1 / (2 * s) * 1) d₀ :=
        (Real.hasDerivAt_sqrt h1d_ne).comp d₀ hadd
      simpa only [mul_one] using hc
    have harg := (hsqrt.const_mul B₃).const_add A
    have hlog := harg.log hAB₃_ne
    convert hlog.const_mul (2 : ℝ) using 1
    field_simp [hs_ne, hAB₃_ne]
    ring
  have hderiv3 : HasDerivAt (finiteOmegaRsActionWithRatio 2 3 0 2)
      (-1 / (2 * d₀) + 2 * B₃ / (2 * s * (A + B₃ * s))) d₀ := by
    refine (hterm1.add hterm2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun d ↦ ?_)
    dsimp only [Pi.add_apply, finiteOmegaRsActionWithRatio, A, B₃, Γ, γ]
    congr 3
    ring
  have hstat2 : HasDerivAt (finiteOmegaRsAction 2 0 2) 0 d₀ :=
    hasDerivAt_finiteOmegaRsAction_eq_zero (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
  have hderiv2 : HasDerivAt (finiteOmegaRsAction 2 0 2)
      (-1 / (2 * d₀) + 2 * B₂ / (2 * s * (A + B₂ * s))) d₀ := by
    have hterm2' : HasDerivAt
        (fun d : ℝ ↦ (2 : ℝ) * Real.log (A + B₂ * Real.sqrt (1 + d)))
        (2 * B₂ / (2 * s * (A + B₂ * s))) d₀ := by
      have hadd : HasDerivAt (fun d : ℝ ↦ 1 + d) 1 d₀ := by
        simpa using (hasDerivAt_id d₀).const_add (1 : ℝ)
      have hsqrt : HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 + d)) (1 / (2 * s)) d₀ := by
        have hc : HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 + d)) (1 / (2 * s) * 1) d₀ :=
          (Real.hasDerivAt_sqrt h1d_ne).comp d₀ hadd
        simpa only [mul_one] using hc
      have harg := (hsqrt.const_mul B₂).const_add A
      have hlog := harg.log (ne_of_gt hAB₂)
      convert hlog.const_mul (2 : ℝ) using 1
      field_simp [hs_ne, ne_of_gt hAB₂]
      ring
    refine (hterm1.add hterm2').congr_of_eventuallyEq (Filter.Eventually.of_forall fun d ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [finiteOmegaRsAction_def]
    simp only [A, B₂, Γ, γ]
    congr 3
    ring
  have hzero2 : -1 / (2 * d₀) + 2 * B₂ / (2 * s * (A + B₂ * s)) = 0 :=
    hderiv2.unique hstat2
  have hB3_lt_B2 : B₃ < B₂ := by
    have hpow : (2 : ℝ) ^ (1 - (3 : ℝ)) < (2 : ℝ) ^ (1 - (2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)
    exact mul_lt_mul_of_pos_right hpow hγ
  have hfrac_lt : 2 * B₃ / (2 * s * (A + B₃ * s)) < 2 * B₂ / (2 * s * (A + B₂ * s)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        2 * B₂ * (2 * s * (A + B₃ * s)) - 2 * B₃ * (2 * s * (A + B₂ * s)) =
          4 * s * A * (B₂ - B₃) := by
      ring
    have hdiff_pos : 0 < 2 * B₂ * (2 * s * (A + B₃ * s)) - 2 * B₃ * (2 * s * (A + B₂ * s)) := by
      rw [hdiff]
      have hB_pos : 0 < B₂ - B₃ := sub_pos.mpr hB3_lt_B2
      positivity
    linarith
  refine ⟨-1 / (2 * d₀) + 2 * B₃ / (2 * s * (A + B₃ * s)), ?_, hderiv3⟩
  linarith

attribute [nolint defsWithUnderscore]
  lorentz1DProfile lorentz1DProfileInv lorentz1DCounterexampleCSP
  lorentz1DCounterexamplePoint lorentz1DCounterexampleWitness finiteOmegaRsActionWithRatio

end Papers.arxiv_2510_12926
