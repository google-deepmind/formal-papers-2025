module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21460.WildOptimismBound
public import Papers.arxiv_2506_21460.EstimationErrorBound
public import Papers.arxiv_2506_21460.GeneralNoiseGuarantees
public import Papers.arxiv_2506_21460.MasterBound
public import Papers.arxiv_2506_21460.NRSFM

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module verifies joint intended-domain non-vacuity of the main definitions, assumptions, and
theorems in the formalization of Martin J. Wainwright, *"Wild refitting for black box prediction"*
(`arXiv:2506.21460v2`), under standard Lean axioms:

1. **Convex 3-point regression witness (`nonvacuous_wild_refitting_guarantees`)**: $n = 3$, nonzero
   noise, strictly positive approximation bias $\|f^\dagger - f^*\|_n > 0$, strictly positive wild
   refit radius $\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n = 2r = 6 > 0$, jointly
   instantiating the wild optimism-complexity identity, Theorem 1, Theorem 2(a)/(b), and the
   master bound $B(\rho)$.
2. **Self-recentered general-noise CLSE witness
   (`nonvacuous_convex_constrained_least_squares_wild_refit`)**: $n = 2$, $\widetilde{f} =
   \widehat{f}$, $\rho = 1$, $t = 3$, $6 \|w\|_\infty < t$, instantiating `IsIndepSymmetricNoise`,
   Theorem 1, Theorem 2(a)/(b), and the linear master bound.
3. **Non-convex non-CLSE firmly non-expansive witness
   (`nonvacuous_nonconvex_firmlyNonExpansive_wild_refit`)**: compact non-convex L-shaped class
   (`¬ Convex ℝ F`), Borel-measurable selector strictly not constrained least squares, strictly
   positive bias, jointly instantiating Theorem 1 and Theorem 2(a) under `IsIndepSymmetricNoise`.
4. **NRSFM nuclear-norm witness (`nonvacuous_nrsfm_nuclearNorm_est`)** and **penalty witness
   (`nonvacuous_qVariationPenalty_zero_and_pos`)**.

## Main declarations

- Joint intended-domain non-vacuity witnesses (in `Papers.arxiv_2506_21460`):
  `nonvacuous_wild_refitting_guarantees`,
  `nonvacuous_convex_constrained_least_squares_wild_refit`,
  `nonvacuous_nonconvex_firmlyNonExpansive_wild_refit`,
  `nonvacuous_nrsfm_nuclearNorm_est`,
  `nonvacuous_qVariationPenalty_zero_and_pos`.

## Source correspondence

- Cross-module non-vacuity verification for `Papers/arxiv_2506_21460/*.lean`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2506_21460

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private def constRegressionClass : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∀ z : ℝ, f z = f 0}

private lemma convex_constRegressionClass : Convex ℝ constRegressionClass := by
  intro f₁ hf₁ f₂ hf₂ a b _ _ _ z
  simp only [constRegressionClass, Set.mem_ofPred_eq] at hf₁ hf₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁ z, hf₂ z]

private noncomputable def twoPointMeanEst (y : Fin 2 → ℝ) : ℝ → ℝ :=
  fun _ ↦ (y 0 + y 1) / 2

private lemma isConstrainedLeastSquaresEst_twoPointMeanEst (y : Fin 2 → ℝ) :
    IsConstrainedLeastSquaresEst (equispacedGrid 2) constRegressionClass y
      (twoPointMeanEst y) := by
  refine ⟨fun _ ↦ rfl, fun f hf ↦ ?_⟩
  simp only [constRegressionClass, Set.mem_ofPred_eq] at hf
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [twoPointMeanEst]
  rw [hf (equispacedGrid 2 0), hf (equispacedGrid 2 1)]
  nlinarith [sq_nonneg (f 0 - (y 0 + y 1) / 2)]

private noncomputable def threePointMeanEst (y : Fin 3 → ℝ) : ℝ → ℝ :=
  fun _ ↦ (y 0 + y 1 + y 2) / 3

private lemma isConstrainedLeastSquaresEst_threePointMeanEst (y : Fin 3 → ℝ) :
    IsConstrainedLeastSquaresEst (equispacedGrid 3) constRegressionClass y
      (threePointMeanEst y) := by
  refine ⟨fun _ ↦ rfl, fun f hf ↦ ?_⟩
  simp only [constRegressionClass, Set.mem_ofPred_eq] at hf
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [threePointMeanEst]
  rw [hf (equispacedGrid 3 0), hf (equispacedGrid 3 1), hf (equispacedGrid 3 2)]
  have hdiff :
      ((y 0 - f 0) ^ 2 + (y 1 - f 0) ^ 2 + (y 2 - f 0) ^ 2) -
        ((y 0 - (y 0 + y 1 + y 2) / 3) ^ 2 +
          (y 1 - (y 0 + y 1 + y 2) / 3) ^ 2 +
          (y 2 - (y 0 + y 1 + y 2) / 3) ^ 2) =
        3 * (f 0 - (y 0 + y 1 + y 2) / 3) ^ 2 := by ring
  nlinarith [sq_nonneg (f 0 - (y 0 + y 1 + y 2) / 3)]

private noncomputable def threePointWildSlope (εw ε : RademacherVec 3) : ℝ :=
  (1 / 3 : ℝ) * ∑ i : Fin 3,
    ProbabilityTheory.rademacherSign (ε i) *
      wildResidual (equispacedGrid 3)
        (fun j ↦ equispacedGrid 3 j + signedNoise (fun _ ↦ 3) εw j) (fun _ ↦ 0) i

private lemma threePointWildSlope_ne_zero (εw ε : RademacherVec 3) :
    threePointWildSlope εw ε ≠ 0 := by
  have hx0 : equispacedGrid 3 0 = 1 / 3 := by
    change ((0 + 1 : ℕ) : ℝ) / (3 : ℝ) = 1 / 3; norm_num
  have hx1 : equispacedGrid 3 1 = 2 / 3 := by
    change ((1 + 1 : ℕ) : ℝ) / (3 : ℝ) = 2 / 3; norm_num
  have hx2 : equispacedGrid 3 2 = 1 := by
    change ((2 + 1 : ℕ) : ℝ) / (3 : ℝ) = 1; norm_num
  have hterm0 : ∃ k : ℤ,
      ProbabilityTheory.rademacherSign (ε 0) *
        (1 + 3 * (ProbabilityTheory.rademacherSign (εw 0) * 3)) = ((2 * k : ℤ) : ℝ) := by
    cases ε 0 <;> cases εw 0
    · exact ⟨4, by norm_num⟩
    · exact ⟨-5, by norm_num⟩
    · exact ⟨-4, by norm_num⟩
    · exact ⟨5, by norm_num⟩
  have hterm1 : ∃ k : ℤ,
      ProbabilityTheory.rademacherSign (ε 1) *
        (2 + 3 * (ProbabilityTheory.rademacherSign (εw 1) * 3)) = ((2 * k + 1 : ℤ) : ℝ) := by
    cases ε 1 <;> cases εw 1
    · exact ⟨3, by norm_num⟩
    · exact ⟨-6, by norm_num⟩
    · exact ⟨-4, by norm_num⟩
    · exact ⟨5, by norm_num⟩
  have hterm2 : ∃ k : ℤ,
      ProbabilityTheory.rademacherSign (ε 2) *
        (3 + 3 * (ProbabilityTheory.rademacherSign (εw 2) * 3)) = ((2 * k : ℤ) : ℝ) := by
    cases ε 2 <;> cases εw 2
    · exact ⟨3, by norm_num⟩
    · exact ⟨-6, by norm_num⟩
    · exact ⟨-3, by norm_num⟩
    · exact ⟨6, by norm_num⟩
  obtain ⟨k₀, hk₀⟩ := hterm0
  obtain ⟨k₁, hk₁⟩ := hterm1
  obtain ⟨k₂, hk₂⟩ := hterm2
  have h9 : 9 * threePointWildSlope εw ε = ((2 * (k₀ + k₁ + k₂) + 1 : ℤ) : ℝ) := by
    unfold threePointWildSlope
    rw [Fin.sum_univ_three]
    change 9 * ((1 / 3 : ℝ) *
        (ProbabilityTheory.rademacherSign (ε 0) *
            (equispacedGrid 3 0 + ProbabilityTheory.rademacherSign (εw 0) * 3 - 0) +
          ProbabilityTheory.rademacherSign (ε 1) *
            (equispacedGrid 3 1 + ProbabilityTheory.rademacherSign (εw 1) * 3 - 0) +
          ProbabilityTheory.rademacherSign (ε 2) *
            (equispacedGrid 3 2 + ProbabilityTheory.rademacherSign (εw 2) * 3 - 0))) =
      ((2 * (k₀ + k₁ + k₂) + 1 : ℤ) : ℝ)
    rw [hx0, hx1, hx2]
    have hmul :
        9 * ((1 / 3 : ℝ) *
          (ProbabilityTheory.rademacherSign (ε 0) *
              (1 / 3 + ProbabilityTheory.rademacherSign (εw 0) * 3 - 0) +
            ProbabilityTheory.rademacherSign (ε 1) *
              (2 / 3 + ProbabilityTheory.rademacherSign (εw 1) * 3 - 0) +
            ProbabilityTheory.rademacherSign (ε 2) *
              (1 + ProbabilityTheory.rademacherSign (εw 2) * 3 - 0))) =
        ProbabilityTheory.rademacherSign (ε 0) *
            (1 + 3 * (ProbabilityTheory.rademacherSign (εw 0) * 3)) +
          ProbabilityTheory.rademacherSign (ε 1) *
            (2 + 3 * (ProbabilityTheory.rademacherSign (εw 1) * 3)) +
          ProbabilityTheory.rademacherSign (ε 2) *
            (3 + 3 * (ProbabilityTheory.rademacherSign (εw 2) * 3)) := by ring
    rw [hmul, hk₀, hk₁, hk₂]
    push_cast
    ring
  intro hzero
  rw [hzero, mul_zero] at h9
  have hint : (2 * (k₀ + k₁ + k₂) + 1 : ℤ) = 0 := by exact_mod_cast h9.symm
  omega

/-- Joint intended-domain non-vacuity witness on a $3$-point equispaced regression model ($n = 3$,
$r = 3 > 0$, $t = 3$, $w_{\mathrm{mag}} = (3, 3, 3) \ne 0$, strictly positive approximation bias
$\|f^\dagger - f^*\|_n > 0$, and strictly positive wild refit distance
$\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n = 2 r = 6 > 0$ across all $64$ sign pairs)
simultaneously instantiating the wild optimism-complexity identity, Theorem 1, Theorem 2(a)/(b),
and the master bound $B(\rho)$. -/
theorem nonvacuous_wild_refitting_guarantees :
    ∃ (n : ℕ) (x : Fin n → ℝ) (F : Set (ℝ → ℝ)) (M : (Fin n → ℝ) → (ℝ → ℝ))
      (fstar fproj : ℝ → ℝ) (fhat ftil : RademacherVec n → (ℝ → ℝ))
      (fwild : RademacherVec n → RademacherVec n → (ℝ → ℝ))
      (wMag : Fin n → ℝ) (ρ : RademacherVec n → RademacherVec n → ℝ) (r t : ℝ),
      n = 3 ∧
      1 < n ∧
      0 < r ∧
      3 ≤ t ∧
      wMag ≠ 0 ∧
      0 < empNorm x (fproj - fstar) ∧
      Convex ℝ F ∧
      (∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y)) ∧
      IsFirmlyNonExpansiveAround x M fstar ∧
      fproj = M (fun i ↦ fstar (x i)) ∧
      (∀ εw, fhat εw = M (fun i ↦ fstar (x i) + signedNoise wMag εw i)) ∧
      (∀ εw, empNorm x (fhat εw - fproj) ≤ r) ∧
      (∀ εw ε, 0 < ρ εw ε) ∧
      (∀ εw ε, IsConstrainedLeastSquaresEst x F
        (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
          (fhat εw) (ftil εw) (ρ εw ε) ε)
        (fwild εw ε)) ∧
      (∀ εw ε, empNorm x (fwild εw ε - fhat εw) = 2 * r) ∧
      (∀ εw ε, 0 < empNorm x (fwild εw ε - fhat εw)) ∧
      (∀ εw ε,
        let y := fun i ↦ fstar (x i) + signedNoise wMag εw i
        wildOptimism x y (fhat εw) (ftil εw) (fwild εw ε) ε =
          wildComplexity x F y (fhat εw) (ftil εw) ε (empNorm x (fwild εw ε - fhat εw))) ∧
      1 - 4 * Real.exp (-(t ^ 2)) ≤
        (jointRademacherMeasure n).real
          {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
            wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
              (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              (probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t +
                pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 (2 * r))} ∧
      1 - 2 * Real.exp (-(t ^ 2)) ≤
        (jointRademacherMeasure n).real
          {ω | (empNorm x (fhat ω.1 - fproj)) ^ 2 ≤
            max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                  (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj)))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm wMag / t) * (empNorm x (fhat ω.1 - fproj)) ^ 2 +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2
                ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj))} ∧
      1 - 2 * Real.exp (-(t ^ 2)) ≤
        (jointRademacherMeasure n).real
          {ω | let rhat := empNorm x (fhat ω.1 - fproj)
            let rwild := empNorm x (fwild ω.1 ω.2 - fhat ω.1)
            rhat ^ 2 ≤
              max (max (rwild ^ 2)
                    (if rwild = 0 then 0 else
                      (rhat / rwild) *
                        wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                          (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rwild)))
                  (t ^ 4 / (n : ℝ)) +
                (6 * vecInfNorm wMag / t) * rhat ^ 2 +
                pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} ∧
      (∀ εw ε,
        let y := fun i ↦ fstar (x i) + signedNoise wMag εw i
        max (empNorm x (fwild εw ε - fhat εw))
            (wildComplexity x F y (fhat εw) (ftil εw) ε
              (2 * empNorm x (fwild εw ε - fhat εw)) /
              empNorm x (fwild εw ε - fhat εw)) ≤
          masterBoundB x F y (fhat εw) (ftil εw) (fwild εw ε) ε ∧
        masterBoundB x F y (fhat εw) (ftil εw) (fwild εw ε) ε =
          max (empNorm x (fwild εw ε - fhat εw))
            (2 * wildOptimism x y (fhat εw) (ftil εw) (fwild εw ε) ε /
              empNorm x (fwild εw ε - fhat εw))) := by
  let x : Fin 3 → ℝ := equispacedGrid 3
  let F : Set (ℝ → ℝ) := constRegressionClass
  let M : (Fin 3 → ℝ) → (ℝ → ℝ) := threePointMeanEst
  let fstar : ℝ → ℝ := id
  let wMag : Fin 3 → ℝ := fun _ ↦ 3
  let fproj : ℝ → ℝ := M (fun i ↦ fstar (x i))
  let fhat : RademacherVec 3 → (ℝ → ℝ) := fun εw ↦ M (fun i ↦ fstar (x i) + signedNoise wMag εw i)
  let ftil : RademacherVec 3 → (ℝ → ℝ) := fun _ _ ↦ 0
  let ρ : RademacherVec 3 → RademacherVec 3 → ℝ := fun εw ε ↦ 6 / |threePointWildSlope εw ε|
  let fwild : RademacherVec 3 → RademacherVec 3 → (ℝ → ℝ) := fun εw ε ↦
    M (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
      (fhat εw) (ftil εw) (ρ εw ε) ε)
  have hx0 : x 0 = 1 / 3 := by change ((0 + 1 : ℕ) : ℝ) / (3 : ℝ) = 1 / 3; norm_num
  have hx1 : x 1 = 2 / 3 := by change ((1 + 1 : ℕ) : ℝ) / (3 : ℝ) = 2 / 3; norm_num
  have hx2 : x 2 = 1 := by change ((2 + 1 : ℕ) : ℝ) / (3 : ℝ) = 1; norm_num
  have hwMag_ne : wMag ≠ 0 := by
    intro h0
    have h1 : wMag 0 = 0 := congrFun h0 0
    norm_num [wMag] at h1
  have hbias_pos : 0 < empNorm x (fproj - fstar) := by
    have hsq : empNormSq x (fproj - fstar) = 2 / 27 := by
      change ((3 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 3, (fproj (x i) - fstar (x i)) ^ 2 = 2 / 27
      rw [Fin.sum_univ_three]
      dsimp [fproj, M, threePointMeanEst, fstar]
      rw [hx0, hx1, hx2]
      norm_num
    have hemp : empNorm x (fproj - fstar) = Real.sqrt (empNormSq x (fproj - fstar)) := rfl
    rw [hemp, hsq]
    positivity
  have hM_est : ∀ y : Fin 3 → ℝ, IsConstrainedLeastSquaresEst x F y (M y) :=
    isConstrainedLeastSquaresEst_threePointMeanEst
  have hFirm : IsFirmlyNonExpansiveAround x M fstar :=
    isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares fstar
      convex_constRegressionClass hM_est
  have hfproj_mem : fproj ∈ F := (hM_est _).1
  have hfhat_mem : ∀ εw, fhat εw ∈ F := fun _ ↦ (hM_est _).1
  have hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ 3 := fun εw ↦ by
    have hle := empNorm_le_vecEmpNorm_of_isFirmlyNonExpansiveAround hFirm (signedNoise wMag εw)
    have hvec : vecEmpNorm wMag = 3 := by
      have hv : vecEmpNorm wMag = Real.sqrt (((3 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 3, (wMag i) ^ 2) := rfl
      rw [hv, Fin.sum_univ_three]
      norm_num [wMag]
    rw [vecEmpNorm_signedNoise, hvec] at hle
    exact hle
  have hρ_pos : ∀ εw ε, 0 < ρ εw ε := fun εw ε ↦
    div_pos (by norm_num) (abs_pos.mpr (threePointWildSlope_ne_zero εw ε))
  have hwild_est : ∀ εw ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (fhat εw) (ftil εw) (ρ εw ε) ε)
      (fwild εw ε) := fun εw ε ↦ hM_est _
  have hnorm_wild : ∀ εw ε, empNorm x (fwild εw ε - fhat εw) = 2 * (3 : ℝ) := fun εw ε ↦ by
    have hS_ne : threePointWildSlope εw ε ≠ 0 := threePointWildSlope_ne_zero εw ε
    have hc_const : ∀ z : ℝ, fhat εw z = fhat εw 0 := hfhat_mem εw
    have hdiff_pt : ∀ z : ℝ, fwild εw ε z - fhat εw z = ρ εw ε * threePointWildSlope εw ε :=
      fun z ↦ by
        dsimp [fwild, M, threePointMeanEst]
        rw [hc_const z]
        unfold threePointWildSlope
        rw [Fin.sum_univ_three]
        change (fhat εw (x 0) + ρ εw ε * ProbabilityTheory.rademacherSign (ε 0) *
                wildResidual x (fun i ↦ fstar (x i) + signedNoise wMag εw i) (ftil εw) 0 +
              (fhat εw (x 1) + ρ εw ε * ProbabilityTheory.rademacherSign (ε 1) *
                wildResidual x (fun i ↦ fstar (x i) + signedNoise wMag εw i) (ftil εw) 1) +
              (fhat εw (x 2) + ρ εw ε * ProbabilityTheory.rademacherSign (ε 2) *
                wildResidual x (fun i ↦ fstar (x i) + signedNoise wMag εw i) (ftil εw) 2)) / 3 -
            fhat εw 0 = _
        rw [hc_const (x 0), hc_const (x 1), hc_const (x 2)]
        dsimp [x, fstar, wMag, ftil]
        ring
    have hsq : empNormSq x (fwild εw ε - fhat εw) = (6 : ℝ) ^ 2 := by
      change ((3 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 3, (fwild εw ε (x i) - fhat εw (x i)) ^ 2 = (6 : ℝ) ^ 2
      rw [Fin.sum_univ_three, hdiff_pt (x 0), hdiff_pt (x 1), hdiff_pt (x 2)]
      dsimp [ρ]
      have habs_ne : |threePointWildSlope εw ε| ≠ 0 := abs_ne_zero.mpr hS_ne
      calc
        ((3 : ℕ) : ℝ)⁻¹ *
            ((6 / |threePointWildSlope εw ε| * threePointWildSlope εw ε) ^ 2 +
              (6 / |threePointWildSlope εw ε| * threePointWildSlope εw ε) ^ 2 +
              (6 / |threePointWildSlope εw ε| * threePointWildSlope εw ε) ^ 2)
            = (6 / |threePointWildSlope εw ε|) ^ 2 * (threePointWildSlope εw ε) ^ 2 := by ring
        _ = (6 / |threePointWildSlope εw ε|) ^ 2 * |threePointWildSlope εw ε| ^ 2 := by
            rw [sq_abs]
        _ = (6 : ℝ) ^ 2 := by field_simp [habs_ne]
    have hemp : empNorm x (fwild εw ε - fhat εw) =
        Real.sqrt (empNormSq x (fwild εw ε - fhat εw)) := rfl
    rw [hemp, hsq]
    norm_num
  have hnorm_wild_pos : ∀ εw ε, 0 < empNorm x (fwild εw ε - fhat εw) := fun εw ε ↦ by
    rw [hnorm_wild εw ε]; norm_num
  refine ⟨3, x, F, M, fstar, fproj, fhat, ftil, fwild, wMag, ρ, 3, 3,
    rfl, by decide, by norm_num, le_rfl, hwMag_ne, hbias_pos, convex_constRegressionClass,
    hM_est, hFirm, rfl, fun _ ↦ rfl, hshift, hρ_pos, hwild_est, hnorm_wild, hnorm_wild_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro εw ε
    exact wildOptimism_eq_wildComplexity x F _ (fhat εw) (ftil εw) (fwild εw ε) (ρ εw ε) ε
      (hρ_pos εw ε) (hwild_est εw ε)
  · exact measureReal_trueOptimism_le_wildOptimism_add_of_eq x F wMag fstar hfproj_mem
      fhat ftil fwild ρ hfhat_mem hshift hρ_pos hwild_est hnorm_wild (by norm_num)
  · exact measureReal_estError_sq_le_max_wildComplexity (by decide) x F M fstar fproj fhat ftil
      wMag hFirm rfl (fun _ ↦ rfl) hfproj_mem hfhat_mem le_rfl
  · exact measureReal_estError_sq_le_max_wildRefit (by decide) x F M fstar fproj fhat ftil fwild
      wMag ρ convex_constRegressionClass hFirm rfl (fun _ ↦ rfl) hfproj_mem hfhat_mem
      hρ_pos hwild_est le_rfl
  · intro εw ε
    exact max_wildRefit_wildComplexity_two_mul_le_masterBound x F _ (fhat εw) (ftil εw)
      (fwild εw ε) (ρ εw ε) ε convex_constRegressionClass (hfhat_mem εw) (hρ_pos εw ε)
      (hwild_est εw ε) (hnorm_wild_pos εw ε)

/-- Self-recentered two-point non-vacuity witness ($\widetilde{f} = \widehat{f}$, $n = 2$,
$\rho = 1$, $t = 3$) jointly instantiating convexity, constrained least-squares optimality, firm
non-expansiveness, `IsIndepSymmetricNoise`, the wild optimism-complexity identity, and the
general-noise high-probability wild optimism, estimation error, and linear master bounds. -/
theorem nonvacuous_convex_constrained_least_squares_wild_refit :
    ∃ (n : ℕ) (x : Fin n → ℝ) (F : Set (ℝ → ℝ)) (M : (Fin n → ℝ) → (ℝ → ℝ))
      (fstar : ℝ → ℝ) (wMag : Fin n → ℝ) (ρ t : ℝ),
      0 < n ∧
      0 < ρ ∧
      3 ≤ t ∧
      6 * vecInfNorm wMag < t ∧
      wMag ≠ 0 ∧
      Convex ℝ F ∧
      (∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y)) ∧
      IsFirmlyNonExpansiveAround x M fstar ∧
      IsIndepSymmetricNoise (rademacherMeasure n) (signedNoise wMag) ∧
      (∀ εw ε : RademacherVec n,
        let y := fun i ↦ fstar (x i) + signedNoise wMag εw i
        let fhat := M y
        let fwild := M (wildResponse x y fhat fhat ρ ε)
        wildOptimism x y fhat fhat fwild ε =
          wildComplexity x F y fhat fhat ε (empNorm x (fwild - fhat))) ∧
      1 - 4 * Real.exp (-(t ^ 2)) ≤
        ((rademacherMeasure n).prod (rademacherMeasure n)).real
          {ω | let fproj := M (fun i ↦ fstar (x i))
            let fhat := M (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            let fwild := M (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
              fhat fhat ρ ω.2)
            (empNorm x (fhat - fproj) ≤ 1 ∧ 0 < ρ ∧
              IsConstrainedLeastSquaresEst x F
                (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                  fhat fhat ρ ω.2) fwild ∧
              2 * (1 : ℝ) ≤ empNorm x (fwild - fhat)) →
            trueOptimism x (signedNoise wMag ω.1) fstar fhat ≤
              wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                fhat fhat fwild ω.2 +
                (probDeviationTerm x (signedNoise wMag ω.1) fstar fproj 1 t +
                  pilotError x F fstar fhat fhat ω.2 (2 * 1))} ∧
      1 - 2 * Real.exp (-(t ^ 2)) ≤
        ((rademacherMeasure n).prod (rademacherMeasure n)).real
          {ω | let fproj := M (fun i ↦ fstar (x i))
            let fhat := M (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            let rhat := empNorm x (fhat - fproj)
            rhat ^ 2 ≤
              max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                    fhat fhat ω.2 ((2 + 1 / t) * rhat))
                  (t ^ 4 / (n : ℝ)) +
                (6 * vecInfNorm (signedNoise wMag ω.1) / t) * rhat ^ 2 +
                pilotError x F fstar fhat fhat ω.2 ((2 + 1 / t) * rhat)} ∧
      1 - 2 * Real.exp (-(t ^ 2)) ≤
        ((rademacherMeasure n).prod (rademacherMeasure n)).real
          {ω | let fproj := M (fun i ↦ fstar (x i))
            let fhat := M (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            let fwild := M (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
              fhat fhat ρ ω.2)
            let rhat := empNorm x (fhat - fproj)
            let rwild := empNorm x (fwild - fhat)
            rhat ^ 2 ≤
              max (max (rwild ^ 2)
                    (if rwild = 0 then 0 else
                      (rhat / rwild) *
                        wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                          fhat fhat ω.2 ((2 + 1 / t) * rwild)))
                  (t ^ 4 / (n : ℝ)) +
                (6 * vecInfNorm (signedNoise wMag ω.1) / t) * rhat ^ 2 +
                pilotError x F fstar fhat fhat ω.2 ((2 + 1 / t) * rhat)} ∧
      1 - 2 * Real.exp (-(t ^ 2)) ≤
        ((rademacherMeasure n).prod (rademacherMeasure n)).real
          {ω | 6 * vecInfNorm (signedNoise wMag ω.1) < t →
            let y := fun i ↦ fstar (x i) + signedNoise wMag ω.1 i
            let fproj := M (fun i ↦ fstar (x i))
            let fhat := M y
            let fwild := M (wildResponse x y fhat fhat ρ ω.2)
            let rhat := empNorm x (fhat - fproj)
            let α := 1 - 6 * vecInfNorm (signedNoise wMag ω.1) / t
            rhat ≤
              ((1 + 1 / (2 * t)) / α) * masterBoundB x F y fhat fhat fwild ω.2 +
                Real.sqrt ((t ^ 4 / (n : ℝ) +
                  pilotError x F fstar fhat fhat ω.2 ((2 + 1 / t) * rhat)) / α)} := by
  let x : Fin 2 → ℝ := equispacedGrid 2
  let F : Set (ℝ → ℝ) := constRegressionClass
  let M : (Fin 2 → ℝ) → (ℝ → ℝ) := twoPointMeanEst
  let wMag : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hw_sym : IsIndepSymmetricNoise (rademacherMeasure 2) (signedNoise wMag) :=
    isIndepSymmetricNoise_rademacherSign_mul wMag
  have hM_est : ∀ y : Fin 2 → ℝ, IsConstrainedLeastSquaresEst x F y (M y) :=
    isConstrainedLeastSquaresEst_twoPointMeanEst
  have hvec_inf : vecInfNorm wMag = 1 / 4 := by
    apply le_antisymm
    · rw [vecInfNorm_le_iff (by norm_num)]
      intro i
      norm_num [wMag]
    · simpa [wMag] using abs_le_vecInfNorm wMag 0
  have hsmall_noise : 6 * vecInfNorm wMag < (3 : ℝ) := by
    rw [hvec_inf]
    norm_num
  refine ⟨2, x, F, M, id, wMag, 1, 3,
    by decide, zero_lt_one, le_rfl, hsmall_noise, ?_, convex_constRegressionClass, hM_est,
    isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares id
      convex_constRegressionClass hM_est,
    hw_sym,
    fun εw ε ↦ wildOptimism_eq_wildComplexity _ _ _ _ _ _ 1 ε zero_lt_one (hM_est _),
    ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : wMag 0 = 0 := congrFun h0 0
    norm_num [wMag] at h1
  · exact measureReal_trueOptimism_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise
      x F convex_constRegressionClass M hM_est hw_sym id (hM_est _).1
      (fun εw ↦ M (fun i ↦ id (x i) + signedNoise wMag εw i))
      (fun εw ε ↦ M (wildResponse x (fun i ↦ id (x i) + signedNoise wMag εw i)
        (M (fun i ↦ id (x i) + signedNoise wMag εw i))
        (M (fun i ↦ id (x i) + signedNoise wMag εw i)) 1 ε))
      (fun _ _ ↦ 1) zero_le_one (by norm_num)
  · exact measureReal_estError_sq_le_max_wildComplexity_clse_of_isIndepSymmetricNoise
      (by decide) x F convex_constRegressionClass M hM_est hw_sym id
      (fun εw ↦ M (fun i ↦ id (x i) + signedNoise wMag εw i)) le_rfl
  · exact measureReal_estError_sq_le_max_wildRefit_clse_of_isIndepSymmetricNoise
      (by decide) x F convex_constRegressionClass M hM_est hw_sym id
      (fun εw ↦ M (fun i ↦ id (x i) + signedNoise wMag εw i))
      (fun εw ε ↦ M (wildResponse x (fun i ↦ id (x i) + signedNoise wMag εw i)
        (M (fun i ↦ id (x i) + signedNoise wMag εw i))
        (M (fun i ↦ id (x i) + signedNoise wMag εw i)) 1 ε))
      (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ hM_est _) le_rfl
  · exact measureReal_estError_le_masterBound_clse_of_isIndepSymmetricNoise
      (by decide) x F convex_constRegressionClass M hM_est hw_sym id
      (fun εw ↦ M (fun i ↦ id (x i) + signedNoise wMag εw i))
      (fun εw ε ↦ M (wildResponse x (fun i ↦ id (x i) + signedNoise wMag εw i)
        (M (fun i ↦ id (x i) + signedNoise wMag εw i))
        (M (fun i ↦ id (x i) + signedNoise wMag εw i)) 1 ε))
      (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ hM_est _) le_rfl

private def nonConvexLShapeClass : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ |
    (f (equispacedGrid 2 0) ∈ Set.Icc (0 : ℝ) 1 ∧ f (equispacedGrid 2 1) = 0) ∨
    (f (equispacedGrid 2 0) = 0 ∧ f (equispacedGrid 2 1) ∈ Set.Icc (0 : ℝ) 1)}

private noncomputable def nonConvexLShapeMap (y : Fin 2 → ℝ) (z : ℝ) : ℝ :=
  if z = equispacedGrid 2 0 then
    if 0 ≤ y 0 then min 1 (y 0) else 0
  else if z = equispacedGrid 2 1 then
    if y 0 < 0 ∧ 0 ≤ y 1 then min 1 (y 1) else 0
  else 0

/-- Strictly non-convex, non-CLSE intended-domain witness ($n = 2$, compact non-convex L-shaped
function class `F` with `¬ Convex ℝ F`, Borel-measurable `M` strictly not constrained least squares,
strictly positive bias `0 < empNorm x (fproj - fstar)`) jointly instantiating Lemma 3(b), Theorem 1,
and Theorem 2(a) of `GeneralNoiseGuarantees`. -/
theorem nonvacuous_nonconvex_firmlyNonExpansive_wild_refit :
    ∃ (n : ℕ) (x : Fin n → ℝ) (F : Set (ℝ → ℝ)) (M : (Fin n → ℝ) → (ℝ → ℝ))
      (fstar : ℝ → ℝ) (wMag : Fin n → ℝ) (t : ℝ),
      0 < n ∧
      3 ≤ t ∧
      ¬ Convex ℝ F ∧
      IsCompact ((fun (f : ℝ → ℝ) (i : Fin n) ↦ f (x i)) '' F) ∧
      (∀ y : Fin n → ℝ, M y ∈ F) ∧
      (∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i))) ∧
      IsFirmlyNonExpansiveAround x M fstar ∧
      0 < empNorm x (M (fun i ↦ fstar (x i)) - fstar) ∧
      (∃ y : Fin n → ℝ, ¬ IsConstrainedLeastSquaresEst x F y (M y)) ∧
      IsIndepSymmetricNoise (rademacherMeasure n) (signedNoise wMag) ∧
      1 - 4 * Real.exp (-(t ^ 2)) ≤
        ((rademacherMeasure n).prod (rademacherMeasure n)).real
          {ω | let fproj := M (fun i ↦ fstar (x i))
            let fhat := M (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            let fwild := M (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
              fhat fhat 1 ω.2)
            (empNorm x (fhat - fproj) ≤ 1 ∧
              IsConstrainedLeastSquaresEst x F
                (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                  fhat fhat 1 ω.2) fwild ∧
              2 * (1 : ℝ) ≤ empNorm x (fwild - fhat)) →
            trueOptimism x (signedNoise wMag ω.1) fstar fhat ≤
              wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                fhat fhat fwild ω.2 +
                (probDeviationTerm x (signedNoise wMag ω.1) fstar fproj 1 t +
                  pilotError x F fstar fhat fhat ω.2 (2 * 1))} ∧
      1 - 2 * Real.exp (-(t ^ 2)) ≤
        ((rademacherMeasure n).prod (rademacherMeasure n)).real
          {ω | let fproj := M (fun i ↦ fstar (x i))
            let fhat := M (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            let rhat := empNorm x (fhat - fproj)
            rhat ^ 2 ≤
              max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                    fhat fhat ω.2 ((2 + 1 / t) * rhat))
                  (t ^ 4 / (n : ℝ)) +
                (6 * vecInfNorm (signedNoise wMag ω.1) / t) * rhat ^ 2 +
                pilotError x F fstar fhat fhat ω.2 ((2 + 1 / t) * rhat)} := by
  let x : Fin 2 → ℝ := equispacedGrid 2
  let F : Set (ℝ → ℝ) := nonConvexLShapeClass
  let M : (Fin 2 → ℝ) → (ℝ → ℝ) := nonConvexLShapeMap
  let fstar : ℝ → ℝ := fun _ ↦ -1
  let wMag : Fin 2 → ℝ := fun _ ↦ 2
  have hx0 : x 0 = 1 / 2 := by change ((0 + 1 : ℕ) : ℝ) / (2 : ℝ) = 1 / 2; norm_num
  have hx1 : x 1 = 1 := by change ((1 + 1 : ℕ) : ℝ) / (2 : ℝ) = 1; norm_num
  have hx0_ne_x1 : equispacedGrid 2 0 ≠ equispacedGrid 2 1 := by
    change x 0 ≠ x 1
    rw [hx0, hx1]
    norm_num
  have hnot_conv : ¬ Convex ℝ F := by
    intro hconv
    let f₁ : ℝ → ℝ := fun z ↦ if z = equispacedGrid 2 0 then 1 else 0
    let f₂ : ℝ → ℝ := fun z ↦ if z = equispacedGrid 2 1 then 1 else 0
    have hf₁ : f₁ ∈ F := Or.inl ⟨by simp [f₁], by simp [f₁, hx0_ne_x1.symm]⟩
    have hf₂ : f₂ ∈ F := Or.inr ⟨by simp [f₂, hx0_ne_x1], by simp [f₂]⟩
    have hmid := hconv hf₁ hf₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [F, nonConvexLShapeClass, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, f₁, f₂, hx0_ne_x1, hx0_ne_x1.symm, ↓reduceIte] at hmid
    rcases hmid with ⟨_, h0⟩ | ⟨h0, _⟩ <;> norm_num at h0
  have hK : IsCompact ((fun (f : ℝ → ℝ) (i : Fin 2) ↦ f (x i)) '' F) := by
    have himg : (fun (f : ℝ → ℝ) (i : Fin 2) ↦ f (x i)) '' F =
        ((fun t : ℝ ↦ ![t, 0]) '' Set.Icc (0 : ℝ) 1) ∪
          ((fun t : ℝ ↦ ![0, t]) '' Set.Icc (0 : ℝ) 1) := by
      ext v
      simp only [Set.mem_image, F, nonConvexLShapeClass, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨f, ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩, rfl⟩
        · refine Or.inl ⟨f (x 0), hf0, ?_⟩
          ext i; fin_cases i <;> simp [x, hf1]
        · refine Or.inr ⟨f (x 1), hf1, ?_⟩
          ext i; fin_cases i <;> simp [x, hf0]
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · refine ⟨fun z ↦ if z = x 0 then t else 0, Or.inl ⟨by simp [x, ht],
            by simp [x, hx0_ne_x1.symm]⟩, ?_⟩
          ext i; fin_cases i <;> simp [x, hx0_ne_x1.symm]
        · refine ⟨fun z ↦ if z = x 1 then t else 0, Or.inr ⟨by simp [x, hx0_ne_x1],
            by simp [x, ht]⟩, ?_⟩
          ext i; fin_cases i <;> simp [x, hx0_ne_x1]
    rw [himg]
    have hc1 : Continuous (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
    have hc2 : Continuous (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
    exact (isCompact_Icc.image hc1).union (isCompact_Icc.image hc2)
  have hM_mem : ∀ y : Fin 2 → ℝ, M y ∈ F := fun y ↦ by
    dsimp [F, nonConvexLShapeClass, M, nonConvexLShapeMap]
    by_cases hy0 : 0 ≤ y 0
    · refine Or.inl ⟨?_, ?_⟩
      · simp only [↓reduceIte, hy0, Set.mem_Icc, le_min_iff, le_rfl, and_true, min_le_iff,
          true_or]
        norm_num
      · simp only [hx0_ne_x1.symm, ↓reduceIte, not_lt_of_ge hy0, false_and]
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [↓reduceIte, hy0]
      · have hy0_lt : y 0 < 0 := lt_of_not_ge hy0
        simp only [hx0_ne_x1.symm, ↓reduceIte, hy0_lt, true_and]
        split_ifs with hy1
        · exact ⟨le_min zero_le_one hy1, min_le_left _ _⟩
        · exact ⟨le_rfl, zero_le_one⟩
  have hM_meas : ∀ i : Fin 2, Measurable (fun y : Fin 2 → ℝ ↦ M y (x i)) := fun i ↦ by
    fin_cases i
    · change Measurable (fun y : Fin 2 → ℝ ↦ M y (x 0))
      have heq : (fun y : Fin 2 → ℝ ↦ M y (x 0)) =
          fun y ↦ if 0 ≤ y 0 then min 1 (y 0) else 0 := by
        ext y; simp [M, nonConvexLShapeMap, x]
      rw [heq]
      exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
        (measurable_const.min (measurable_pi_apply 0)) measurable_const
    · change Measurable (fun y : Fin 2 → ℝ ↦ M y (x 1))
      have heq : (fun y : Fin 2 → ℝ ↦ M y (x 1)) =
          fun y ↦ if y 0 < 0 ∧ 0 ≤ y 1 then min 1 (y 1) else 0 := by
        ext y; simp [M, nonConvexLShapeMap, x, hx0_ne_x1.symm]
      rw [heq]
      exact Measurable.ite
        ((measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
          (measurableSet_le measurable_const (measurable_pi_apply 1)))
        (measurable_const.min (measurable_pi_apply 1)) measurable_const
  have hproj_zero : ∀ z, M (fun i ↦ fstar (x i)) z = 0 := fun z ↦ by
    dsimp [M, nonConvexLShapeMap, fstar]
    split_ifs <;> linarith
  have hFirm : IsFirmlyNonExpansiveAround x M fstar := fun u ↦ by
    change ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
          (M (fun j ↦ fstar (x j) + u j) (x i) - M (fun j ↦ fstar (x j)) (x i)) ^ 2 ≤
        ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
          u i * (M (fun j ↦ fstar (x j) + u j) (x i) - M (fun j ↦ fstar (x j)) (x i))
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hproj_zero (x 0), hproj_zero (x 1)]
    dsimp [M, nonConvexLShapeMap, x, fstar]
    simp only [sub_zero, hx0_ne_x1.symm, ↓reduceIte]
    have hu0 : (if (0 : ℝ) ≤ -1 + u 0 then min 1 (-1 + u 0) else 0) ^ 2 ≤
        u 0 * (if (0 : ℝ) ≤ -1 + u 0 then min 1 (-1 + u 0) else 0) := by
      split_ifs with h
      · have hm0 : 0 ≤ min (1 : ℝ) (-1 + u 0) := le_min zero_le_one h
        have hm1 : min (1 : ℝ) (-1 + u 0) ≤ u 0 := (min_le_left _ _).trans (by linarith)
        nlinarith
      · norm_num
    have hu1 : (if -1 + u 0 < 0 ∧ (0 : ℝ) ≤ -1 + u 1 then min 1 (-1 + u 1) else 0) ^ 2 ≤
        u 1 * (if -1 + u 0 < 0 ∧ (0 : ℝ) ≤ -1 + u 1 then min 1 (-1 + u 1) else 0) := by
      split_ifs with h
      · have hm0 : 0 ≤ min (1 : ℝ) (-1 + u 1) := le_min zero_le_one h.2
        have hm1 : min (1 : ℝ) (-1 + u 1) ≤ u 1 := (min_le_left _ _).trans (by linarith)
        nlinarith
      · norm_num
    linarith
  have hbias_pos : 0 < empNorm x (M (fun i ↦ fstar (x i)) - fstar) := by
    have hsq : empNormSq x (M (fun i ↦ fstar (x i)) - fstar) = 1 := by
      change ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
        (M (fun j ↦ fstar (x j)) (x i) - fstar (x i)) ^ 2 = 1
      rw [Fin.sum_univ_two, hproj_zero (x 0), hproj_zero (x 1)]
      dsimp [fstar]
      norm_num
    have hemp : empNorm x (M (fun i ↦ fstar (x i)) - fstar) =
        Real.sqrt (empNormSq x (M (fun i ↦ fstar (x i)) - fstar)) := rfl
    rw [hemp, hsq]
    norm_num
  have hnot_clse : ∃ y : Fin 2 → ℝ, ¬ IsConstrainedLeastSquaresEst x F y (M y) := by
    refine ⟨![1 / 10, 10], fun hclse ↦ ?_⟩
    let fcomp : ℝ → ℝ := fun z ↦ if z = equispacedGrid 2 1 then 1 else 0
    have hfcomp : fcomp ∈ F := Or.inr ⟨by simp [fcomp, hx0_ne_x1], by simp [fcomp]⟩
    have hmin := hclse.2 fcomp hfcomp
    change ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, (![1 / 10, 10] i - M ![1 / 10, 10] (x i)) ^ 2 ≤
      ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, (![1 / 10, 10] i - fcomp (x i)) ^ 2 at hmin
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hmin
    have hM0 : M ![1 / 10, 10] (x 0) = 1 / 10 := by
      dsimp [M, nonConvexLShapeMap, x]; simp; norm_num
    have hM1 : M ![1 / 10, 10] (x 1) = 0 := by
      dsimp [M, nonConvexLShapeMap, x]; simp [hx0_ne_x1.symm]
    have hc0 : fcomp (x 0) = 0 := by simp [fcomp, x, hx0_ne_x1]
    have hc1 : fcomp (x 1) = 1 := by simp [fcomp, x]
    rw [hM0, hM1, hc0, hc1] at hmin
    norm_num at hmin
  have hw_sym := isIndepSymmetricNoise_rademacherSign_mul wMag
  refine ⟨2, x, F, M, fstar, wMag, 3, by decide, le_rfl, hnot_conv, hK, hM_mem, hM_meas, hFirm,
    hbias_pos, hnot_clse, hw_sym, ?_, ?_⟩
  · have ht1 := measureReal_trueOptimism_le_wildOptimism_on_event_of_isIndepSymmetricNoise
      x F hK M hM_mem hM_meas hw_sym fstar (fproj := M (fun i ↦ fstar (x i))) (hM_mem _)
      (fun εw ↦ M (fun i ↦ fstar (x i) + signedNoise wMag εw i))
      (fun εw ε ↦ M (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (M (fun i ↦ fstar (x i) + signedNoise wMag εw i))
        (M (fun i ↦ fstar (x i) + signedNoise wMag εw i)) 1 ε))
      (fun _ _ ↦ 1) (r := 1) (t := 3) zero_le_one (by norm_num)
    refine ht1.trans (measureReal_mono ?_)
    intro ω hω ⟨hshift, hwild_ω, hnorm_ω⟩
    exact hω ⟨hshift, zero_lt_one, hwild_ω, hnorm_ω⟩
  · exact measureReal_estError_sq_le_max_wildComplexity_of_isIndepSymmetricNoise
      (by decide) x F hK M fstar hFirm hM_mem hM_meas hw_sym
      (fun εw ↦ M (fun i ↦ fstar (x i) + signedNoise wMag εw i)) le_rfl

/-- Concrete NRSFM non-vacuity witness ($m = 1$ camera frame, $p = 2$ tracked points, nuclear-norm
radius $r = 1 > 0$) with nonzero camera matrix $R$, nonzero observation matrix $Y$, nonzero
recovered shape matrix $\widehat{S}$, global estimator map `SHatMap` inducing a firmly
non-expansive operator on `nrsfmGrid 1 2`, and centered Gaussian observation noise satisfying
`IsIndepSymmetricNoise`. -/
theorem nonvacuous_nrsfm_nuclearNorm_est :
    ∃ (R : Matrix (Fin (2 * 1)) (Fin (3 * 1)) ℝ)
      (Y : Matrix (Fin (2 * 1)) (Fin 2) ℝ)
      (SHat : Matrix (Fin (3 * 1)) (Fin 2) ℝ)
      (SHatMap : Matrix (Fin (2 * 1)) (Fin 2) ℝ → Matrix (Fin (3 * 1)) (Fin 2) ℝ),
      R ≠ 0 ∧
      Y ≠ 0 ∧
      SHat ≠ 0 ∧
      IsNrsfmNuclearNormEst R Y 1 SHat ∧
      IsConstrainedLeastSquaresEst (nrsfmGrid 1 2) (nrsfmPredClass R 1)
        (nrsfmVecOfMatrix 1 2 Y) (fun ij ↦ (R * SHat) ij.1 ij.2) ∧
      (∀ Y', IsNrsfmNuclearNormEst R Y' 1 (SHatMap Y')) ∧
      IsFirmlyNonExpansiveAround (nrsfmGrid 1 2) (nrsfmPredMap R SHatMap)
        (fun ij ↦ Y ij.1 ij.2) ∧
      IsIndepSymmetricNoise (Measure.pi fun _ : Fin (2 * 1 * 2) ↦ gaussianReal 0 1) id := by
  let R : Matrix (Fin (2 * 1)) (Fin (3 * 1)) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let E00 : Matrix (Fin (3 * 1)) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  let c : ℝ := (Matrix.nuclearNorm E00 + 1)⁻¹
  let SHat : Matrix (Fin (3 * 1)) (Fin 2) ℝ := c • E00
  let Y : Matrix (Fin (2 * 1)) (Fin 2) ℝ := R * SHat
  have hc_pos : 0 < c :=
    inv_pos.mpr (add_pos_of_nonneg_of_pos (Matrix.nuclearNorm_nonneg E00) zero_lt_one)
  have hR_ne : R ≠ 0 := by
    intro h0; have h00 : R 0 0 = 0 := by rw [h0]; rfl
    norm_num [R] at h00
  have hSHat_ne : SHat ≠ 0 := by
    intro h0; have h00 : SHat 0 0 = 0 := by rw [h0]; rfl
    have heval : SHat 0 0 = c := by simp [SHat, E00]
    linarith
  have hY_ne : Y ≠ 0 := by
    intro h0; have h00 : Y 0 0 = 0 := by rw [h0]; rfl
    have heval : Y 0 0 = c := by
      dsimp [Y, R, SHat, E00]; rw [Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    linarith
  have hSHat_ball : SHat ∈ nuclearNormBall (Fin (3 * 1)) (Fin 2) 1 := by
    simp only [mem_nuclearNormBall_iff, SHat, Matrix.nuclearNorm_smul, abs_of_pos hc_pos]
    have hdenom : 0 < Matrix.nuclearNorm E00 + 1 :=
      add_pos_of_nonneg_of_pos (Matrix.nuclearNorm_nonneg E00) zero_lt_one
    rw [inv_mul_le_iff₀ hdenom]
    linarith
  have hEst : IsNrsfmNuclearNormEst R Y 1 SHat := by
    rw [isNrsfmNuclearNormEst_def]
    refine ⟨hSHat_ball, fun S _ ↦ ?_⟩
    have hzero : Y - R * SHat = 0 := sub_self (R * SHat)
    rw [hzero]
    simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨SHatMap, hSHatMap⟩ := exists_nrsfmNuclearNormEstMap (p := 2) R zero_le_one
  exact ⟨R, Y, SHat, SHatMap, hR_ne, hY_ne, hSHat_ne, hEst,
    isConstrainedLeastSquaresEst_of_isNrsfmNuclearNormEst zero_lt_one (by decide) hEst,
    hSHatMap,
    isFirmlyNonExpansiveAround_nrsfm zero_lt_one (by decide) R 1 SHatMap hSHatMap
      (fun ij ↦ Y ij.1 ij.2),
    isIndepSymmetricNoise_pi_gaussianReal _⟩

/-- Non-vacuity witness for the equispaced $q$-variation penalty `qVariationPenalty` at $n = 3$,
differentiating $q = 0$ (where constant functions vanish and `id` counts $2$ nonzero jumps),
$q = 1$ (`tvPenalty`), and $q = 2$ (`tikhonovPenalty`). -/
theorem nonvacuous_qVariationPenalty_zero_and_pos :
    qVariationPenalty (n := 3) 0 (fun _ ↦ 5) = 0 ∧
    qVariationPenalty (n := 3) 0 id = 2 ∧
    qVariationPenalty (n := 3) 1 id = tvPenalty (n := 3) id ∧
    qVariationPenalty (n := 3) 2 id = tikhonovPenalty (n := 3) id ∧
    0 < tvPenalty (n := 3) id ∧
    0 < tikhonovPenalty (n := 3) id := by
  refine ⟨qVariationPenalty_zero_const 5, ?_, qVariationPenalty_one id, qVariationPenalty_two id,
    ?_, ?_⟩
  · rw [qVariationPenalty_zero, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, id_eq]
    have h01 : equispacedGrid 3 ⟨1, by decide⟩ ≠ equispacedGrid 3 ⟨0, by decide⟩ := by
      change (((1 + 1 : ℕ) : ℝ) / 3) ≠ (((0 + 1 : ℕ) : ℝ) / 3); norm_num
    have h12 : equispacedGrid 3 ⟨2, by decide⟩ ≠ equispacedGrid 3 ⟨1, by decide⟩ := by
      change (((2 + 1 : ℕ) : ℝ) / 3) ≠ (((1 + 1 : ℕ) : ℝ) / 3); norm_num
    simp only [h01, h12, ↓reduceIte]
    norm_num
  · change (0 : ℝ) < ∑ i : Fin (3 - 1),
      |id (equispacedGrid 3 ⟨i.val + 1, by omega⟩) - id (equispacedGrid 3 ⟨i.val, by omega⟩)|
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, id_eq]
    have hp : (0 : ℝ) < |equispacedGrid 3 ⟨1, by decide⟩ - equispacedGrid 3 ⟨0, by decide⟩| := by
      rw [abs_pos]; change (((1 + 1 : ℕ) : ℝ) / 3) - (((0 + 1 : ℕ) : ℝ) / 3) ≠ 0; norm_num
    linarith [abs_nonneg (equispacedGrid 3 ⟨2, by decide⟩ - equispacedGrid 3 ⟨1, by decide⟩)]
  · change (0 : ℝ) < ∑ i : Fin (3 - 1),
      (id (equispacedGrid 3 ⟨i.val + 1, by omega⟩) - id (equispacedGrid 3 ⟨i.val, by omega⟩)) ^ 2
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, id_eq]
    have hp : (0 : ℝ) <
        (equispacedGrid 3 ⟨1, by decide⟩ - equispacedGrid 3 ⟨0, by decide⟩) ^ 2 := by
      rw [sq_pos_iff]; change (((1 + 1 : ℕ) : ℝ) / 3) - (((0 + 1 : ℕ) : ℝ) / 3) ≠ 0; norm_num
    linarith [sq_nonneg (equispacedGrid 3 ⟨2, by decide⟩ - equispacedGrid 3 ⟨1, by decide⟩)]

end Papers.arxiv_2506_21460
