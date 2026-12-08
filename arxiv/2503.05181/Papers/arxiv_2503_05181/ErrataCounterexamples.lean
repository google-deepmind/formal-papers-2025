module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.LC1Optimality

import Papers.arxiv_2503_05181.Convergence

/-!
# Counterexample for `Theorem 1` Eq. `(20)` and Nonlinear MPCC Witness for `Theorem 3`

1. Compiling counterexample on `EuclideanSpace ℝ (Fin 2)` demonstrating that in
   `arXiv:2503.05181v2`, `Theorem 1` (`root.tex`, eq. `(20)`) and `Appendix A` (`root.tex`,
   eqs. `(44)`–`(45)`) require the constraint curvature term `∑ j, γ^*_j D^2(h_j(x^*); d, d)` to
   vanish (for example, when `h` is affine).

   Specifically, on `E = EuclideanSpace ℝ (Fin 2)` with `m = 1`:
   - `J(x₁, x₂) = 2 x₂ - x₁²` (`C^∞`, hence `LC^2`),
   - `g(x₁, x₂) = 0` (`C^∞`, hence `LC^1` and `LC^2`),
   - `h(x₁, x₂) = (x₁² - x₂)` (`C^∞`, hence `LC^2`).

   At `x* = (0, 0)`:
   1. `x*` is a global (hence local) minimizer of `J(x) + g(x)` on `{x | h(x) = 0}`, since
      `h(x) = 0` gives `x₂ = x₁²` and `J(x) + g(x) = x₁² ≥ 0 = J(x*) + g(x*)`.
   2. `∇ h₀(x*) = (0, -1)` has full row rank (`LinearIndependent ℝ`).
   3. `γ* = (2)` is the unique KKT multiplier (`IsLC1NLPKKT J g h x* γ*`).
   4. `d = (1, 0)` belongs to `criticalCone h x*`.
   5. `D^2(g(x*); d, d) = 0` exists for every direction, yet `D^2(J(x*) + g(x*); d, d) = -1 < 0`,
      violating eq. `(20)`.
   6. By contrast, the Lagrangian second-order directional derivative
      `D^2(J(x*) + g(x*) + ∑ j, γ*_j h_j(x*); d, d) = -1 + 2 * 1 = 1 ≥ 0` holds, confirming
      `lc1_nlp_second_order_necessary_lagrangian`.

2. Concrete nonlinear biactive MPCC witness (`nonlinearMPCC_gapLocalMin_witness`) on
   `MPCCPoint 2 1` (`nx = 2, nLam = 1, nh = 1`) with `J(x₁, x₂, λ, η) = 2 x₂ - x₁² + λ + η`,
   `h(x₁, x₂, λ, η) = (x₁² - x₂)`, `a = 1`, `b = 2`, `μ k = k + 1`, and local minimizers
   `z k = ((0, 0), (-2 / (k + 1)), (-3 / (k + 1))) → z̄ = ((0, 0), 0, 0)`. This certifies
   joint-hypothesis non-vacuity of `limitPoint_isStronglyStationary_of_localMin` and
   `limitPoint_isStronglyStationary_lagrangian` at a non-degenerate biactive point while showing
   that the objective-only second-order condition (`root.tex`, eq. `(39)`) fails at every local
   minimizer `z k` along `d = ((1, 0), 0, 0) ∈ criticalCone P.h (z k)`.

## Main declarations

- `Papers.arxiv_2503_05181.errataTheorem1_counterexample`
- `Papers.arxiv_2503_05181.nonlinearMPCC_gapLocalMin_witness`
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2503_05181

section ErrataCounterexample

private noncomputable def ceJ (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 1 - (x 0) ^ 2

private noncomputable def ceG (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  0

private noncomputable def ceH (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (x 0) ^ 2 - x 1)

private noncomputable def ceGamma : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))

private noncomputable def ceDir : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ)

private theorem ceJ_contDiff3 : ContDiff ℝ 3 ceJ := by
  have h0 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul h1).sub (h0.pow 2)

private theorem ceJ_contDiff : ContDiff ℝ 2 ceJ :=
  ceJ_contDiff3.of_le (by norm_num)

private theorem ceH0_contDiff3 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ceH x 0) := by
  have h0 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (h0.pow 2).sub h1

private theorem ceH0_contDiff : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ceH x 0) :=
  ceH0_contDiff3.of_le (by norm_num)

private theorem hasFDerivAt_coord0_sq (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y * p0 y)
      (p0 x • p0 + p0 x • p0) x := p0.hasFDerivAt.mul p0.hasFDerivAt
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y * p0 y := funext fun y ↦ sq (y 0)
  have hder : p0 x • p0 + p0 x • p0 = (2 * x 0) • p0 := by
    ext v
    simp [p0, smul_eq_mul]
    ring
  rw [heq, ← hder]
  exact hmul

private theorem ceJ_fderiv_zero : fderiv ℝ ceJ 0 = (2 : ℝ) •
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : ceJ = fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * p1 y - (y 0) ^ 2 := rfl
  rw [heq, ((p1.hasFDerivAt.const_mul (2 : ℝ)).fun_sub (hasFDerivAt_coord0_sq 0)).fderiv]
  ext v
  simp [p1]

private theorem ceH0_fderiv_zero : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ceH x 0) 0 =
    -(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ceH x 0) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 - p1 y := rfl
  rw [heq, ((hasFDerivAt_coord0_sq 0).fun_sub p1.hasFDerivAt).fderiv]
  ext v
  simp [p1]

/-- Counterexample to `Theorem 1` eq. `(20)` (`root.tex`, line 355) for nonlinear constraints:
all hypotheses of `Theorem 1` hold at `x* = 0`, `d = (1, 0) ∈ C(0)`, and
`D^2(J(0) + g(0); d, d) = -1 < 0`. -/
theorem errataTheorem1_counterexample :
    ∃ (J g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2))
      (gammaStar : EuclideanSpace ℝ (Fin 1))
      (d : EuclideanSpace ℝ (Fin 2)),
      h xStar = 0 ∧
      IsLocalMinOn (fun y ↦ J y + g y) {y | h y = 0} xStar ∧
      IsLC2 J ∧
      IsLC1 g ∧
      (∀ j : Fin 1, IsLC2 (fun y ↦ h y j)) ∧
      LinearIndependent ℝ (fun j : Fin 1 ↦ fderiv ℝ (fun y ↦ h y j) xStar) ∧
      IsLC1NLPKKT J g h xStar gammaStar ∧
      d ∈ criticalCone h xStar ∧
      HasSecondDirDeriv g xStar d d (secondDirDeriv g xStar d d) ∧
      (∀ d', HasSecondDirDeriv g xStar d' d' (secondDirDeriv g xStar d' d')) ∧
      secondDirDeriv (fun y ↦ J y + g y) xStar d d < 0 ∧
      0 ≤ secondDirDeriv (fun y ↦ J y + g y + ∑ j : Fin 1, gammaStar j * h y j) xStar d d := by
  refine ⟨ceJ, ceG, ceH, 0, ceGamma, ceDir, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; simp [ceH]
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    dsimp only
    have hy0 : (y 0) ^ 2 - y 1 = 0 := congr_fun (congrArg WithLp.ofLp hy) 0
    have hval : ceJ y + ceG y = (y 0) ^ 2 := by
      simp only [ceJ, ceG]; linarith
    have h0val : ceJ 0 + ceG 0 = 0 := by simp [ceJ, ceG]
    rw [hval, h0val]
    exact sq_nonneg (y 0)
  · rw [isLC2_def]
    exact ⟨ceJ_contDiff,
      ((ceJ_contDiff3.fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).locallyLipschitz⟩
  · rw [isLC1_def]
    refine ⟨differentiable_const 0, ?_⟩
    have hf : fderiv ℝ ceG = fun _ ↦ 0 := funext fun _ ↦ fderiv_const_apply 0
    rw [hf]
    exact (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).locallyLipschitz
  · intro j
    fin_cases j
    rw [isLC2_def]
    exact ⟨ceH0_contDiff,
      ((ceH0_contDiff3.fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).locallyLipschitz⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    fin_cases j
    have h0 := congr_arg (fun L ↦ L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) hc
    have hp1 :
        (EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
      simp [EuclideanSpace.single]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ceH0_fderiv_zero, smul_apply, neg_apply, hp1, smul_eq_mul, zero_apply] at h0
    change c 0 = 0
    linarith
  · rw [isLC1NLPKKT_iff]
    refine ⟨by ext j; simp [ceH], ceJ_contDiff.differentiable (by norm_num) 0,
      differentiable_const 0 0, fun j ↦ by
        fin_cases j; exact ceH0_contDiff.differentiable (by norm_num) 0, ?_⟩
    have hg0 : fderiv ℝ ceG 0 = 0 := fderiv_const_apply 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ceJ_fderiv_zero, hg0, ceH0_fderiv_zero, ceGamma, add_zero]
    ext v
    simp
  · rw [mem_criticalCone_iff]
    have hdiff : DifferentiableAt ℝ ceH 0 := by
      let e :=
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have h_eq : ceH = e ∘ (fun y (k : Fin 1) ↦ ceH y k) := by ext y k; rfl
      rw [h_eq]
      exact e.differentiableAt.comp 0
        ((contDiffAt_pi.2 fun _ ↦ ceH0_contDiff.contDiffAt).differentiableAt (by norm_num))
    refine ⟨hdiff, ?_⟩
    ext j
    fin_cases j
    change ((fderiv ℝ ceH 0) ceDir).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hfd : fderiv ℝ (fun y ↦ ceH y 0) 0 = p0.comp (fderiv ℝ ceH 0) :=
      (p0.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
    have happ : (fderiv ℝ ceH 0 ceDir) 0 = (fderiv ℝ (fun y ↦ ceH y 0) 0) ceDir := by
      rw [hfd]; rfl
    rw [happ, ceH0_fderiv_zero]
    simp [ceDir, EuclideanSpace.single]
  · have hg0 := hasSecondDirDeriv_zero (E := EuclideanSpace ℝ (Fin 2)) 0 ceDir ceDir
    exact hg0.secondDirDeriv_eq ▸ hg0
  · intro d'
    have hg0 := hasSecondDirDeriv_zero (E := EuclideanSpace ℝ (Fin 2)) 0 d' d'
    exact hg0.secondDirDeriv_eq ▸ hg0
  · have hsum : (fun y ↦ ceJ y + ceG y) = ceJ := by ext y; simp [ceJ, ceG]
    rw [hsum, secondDirDeriv_of_contDiffAt_two ceJ_contDiff.contDiffAt ceDir ceDir]
    have hcurv : secondDirDeriv ceJ 0 ceDir ceDir = -1 := by
      have h_eq : secondDirDeriv ceJ 0 ceDir ceDir =
          fderiv ℝ ceJ 0 ceDir + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ceJ) 0 ceDir ceDir :=
        secondDirDeriv_of_contDiffAt_two ceJ_contDiff.contDiffAt ceDir ceDir
      have h2nd : fderiv ℝ (fderiv ℝ ceJ) 0 ceDir ceDir = -2 := by
        have hfd_eq : fderiv ℝ ceJ = fun x : EuclideanSpace ℝ (Fin 2) ↦
            (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
              (2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
          funext x
          let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
          let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
          have hd : HasFDerivAt ceJ ((2 : ℝ) • p1 - (2 * x 0) • p0) x :=
            (p1.hasFDerivAt.const_mul (2 : ℝ)).sub (hasFDerivAt_coord0_sq x)
          exact hd.fderiv
        rw [hfd_eq]
        let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hd2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
            (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
              (2 * x 0) • p0)
            (-(((p0.smulRight p0) + (p0.smulRight p0)))) 0 := by
          have hp0_lin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * x 0) • p0)
              (((2 : ℝ) • p0).smulRight p0) 0 :=
            (p0.hasFDerivAt.const_mul (2 : ℝ)).smul_const p0
          convert (hasFDerivAt_const _ (0 : EuclideanSpace ℝ (Fin 2))).sub hp0_lin using 1
          ext u v
          simp [smul_eq_mul]
          ring
        rw [hd2.fderiv]
        simp [p0, ceDir, EuclideanSpace.single]
        ring
      rw [h_eq, ceJ_fderiv_zero, h2nd]
      simp [ceDir, EuclideanSpace.single]
    rw [← secondDirDeriv_of_contDiffAt_two ceJ_contDiff.contDiffAt ceDir ceDir, hcurv]
    norm_num
  · have hlag_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ceJ y + ceG y + ∑ j : Fin 1, ceGamma j * ceH y j) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 := by
      ext y
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        ceJ, ceG, ceGamma, ceH]
      ring
    rw [hlag_eq]
    have hsq_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) 0 :=
      ((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).contDiffAt
    rw [secondDirDeriv_of_contDiffAt_two hsq_c2 ceDir ceDir]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hfd_eq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * y 0) • p0 :=
      funext fun y ↦ (hasFDerivAt_coord0_sq y).fderiv
    have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * y 0) • p0)
        (((2 : ℝ) • p0).smulRight p0) 0 :=
      (p0.hasFDerivAt.const_mul (2 : ℝ)).smul_const p0
    rw [(hasFDerivAt_coord0_sq 0).fderiv, hfd_eq, hd2.fderiv]
    simp [p0, ceDir, EuclideanSpace.single]

end ErrataCounterexample

section NonlinearMPCCWitness

private noncomputable def ceMPCC : MPCCProblem 2 1 1 where
  J := fun z ↦ 2 * z.1 1 - (z.1 0) ^ 2 + z.2.1 0 + z.2.2 0
  h := fun z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (z.1 0) ^ 2 - z.1 1)

private noncomputable def ceMu (k : ℕ) : ℝ := (k : ℝ) + 1

private noncomputable def ceZ (k : ℕ) : MPCCPoint 2 1 :=
  (0,
    WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 / ((k : ℝ) + 1)),
    WithLp.toLp 2 (fun _ : Fin 1 ↦ -3 / ((k : ℝ) + 1)))

private noncomputable def ceU (_ : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))

private noncomputable def ceZBar : MPCCPoint 2 1 := (0, 0, 0)

private noncomputable def ceMPCCDir : MPCCPoint 2 1 :=
  singleX (EuclideanSpace.single 0 (1 : ℝ))

private noncomputable def projX0 : StrongDual ℝ (MPCCPoint 2 1) :=
  (EuclideanSpace.proj (0 : Fin 2)).comp projX

private noncomputable def projX1 : StrongDual ℝ (MPCCPoint 2 1) :=
  (EuclideanSpace.proj (1 : Fin 2)).comp projX

private noncomputable def projLE :
    MPCCPoint 2 1 →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.snd ℝ _ _

private theorem ceMPCC_J_contDiff3 : ContDiff ℝ 3 ceMPCC.J :=
  (((contDiff_const.mul projX1.contDiff).sub (projX0.contDiff.pow 2)).add
    (projLamCoord (nx := 2) (0 : Fin 1)).contDiff).add
    (projEtaCoord (nx := 2) (0 : Fin 1)).contDiff

private theorem ceMPCC_J_contDiff2 : ContDiff ℝ 2 ceMPCC.J :=
  ceMPCC_J_contDiff3.of_le (by norm_num)

private theorem ceMPCC_h0_contDiff3 :
    ContDiff ℝ 3 (fun y : MPCCPoint 2 1 ↦ ceMPCC.h y 0) :=
  (projX0.contDiff.pow 2).sub projX1.contDiff

private theorem ceMPCC_h0_contDiff2 :
    ContDiff ℝ 2 (fun y : MPCCPoint 2 1 ↦ ceMPCC.h y 0) :=
  ceMPCC_h0_contDiff3.of_le (by norm_num)

private theorem hasFDerivAt_projX0_sq (z : MPCCPoint 2 1) :
    HasFDerivAt (fun y : MPCCPoint 2 1 ↦ (y.1 0) ^ 2) ((2 * z.1 0) • projX0) z := by
  have hmul : HasFDerivAt (fun y : MPCCPoint 2 1 ↦ projX0 y * projX0 y)
      (projX0 z • projX0 + projX0 z • projX0) z := projX0.hasFDerivAt.mul projX0.hasFDerivAt
  have heq : (fun y : MPCCPoint 2 1 ↦ (y.1 0) ^ 2) =
      fun y : MPCCPoint 2 1 ↦ projX0 y * projX0 y := funext fun y ↦ sq (y.1 0)
  have hder : projX0 z • projX0 + projX0 z • projX0 = (2 * z.1 0) • projX0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    change z.1 0 * v.1 0 + z.1 0 * v.1 0 = 2 * z.1 0 * v.1 0
    ring
  rw [heq, ← hder]
  exact hmul

private theorem hasFDerivAt_ceMPCC_J (z : MPCCPoint 2 1) :
    HasFDerivAt ceMPCC.J
      ((2 : ℝ) • projX1 - (2 * z.1 0) • projX0 + projLamCoord 0 + projEtaCoord 0) z :=
  (((projX1.hasFDerivAt.const_mul (2 : ℝ)).sub (hasFDerivAt_projX0_sq z)).add
    (projLamCoord (nx := 2) (0 : Fin 1)).hasFDerivAt).add
    (projEtaCoord (nx := 2) (0 : Fin 1)).hasFDerivAt

private theorem hasFDerivAt_ceMPCC_h0 (z : MPCCPoint 2 1) :
    HasFDerivAt (fun y : MPCCPoint 2 1 ↦ ceMPCC.h y 0) ((2 * z.1 0) • projX0 - projX1) z :=
  (hasFDerivAt_projX0_sq z).sub projX1.hasFDerivAt

private theorem ceMPCC_h0_fderiv_of_x0_zero {z : MPCCPoint 2 1} (hz : z.1 0 = 0) :
    fderiv ℝ (fun y : MPCCPoint 2 1 ↦ ceMPCC.h y 0) z = -projX1 := by
  rw [(hasFDerivAt_ceMPCC_h0 z).fderiv, hz]
  simp

private theorem ceMPCC_J_fderiv_of_x0_zero {z : MPCCPoint 2 1} (hz : z.1 0 = 0) :
    fderiv ℝ ceMPCC.J z = (2 : ℝ) • projX1 + projLamCoord 0 + projEtaCoord 0 := by
  rw [(hasFDerivAt_ceMPCC_J z).fderiv, hz]
  simp

private theorem scalarDGap_one_two_wedge4 {x y : ℝ} (h1 : 2 * x < y) (h2 : y < x) :
    scalarDGap 1 2 x y = (1 / 2 : ℝ) * y ^ 2 - x * y + x ^ 2 := by
  rw [scalarDGap_def, max_eq_left (by linarith : y - 1 * x ≤ 0),
    max_eq_right (by linarith : 0 ≤ y - 2 * x)]
  ring

private theorem ceMPCC_gapObj_ceZ (k : ℕ) :
    ceMPCC.J (ceZ k) + ceMu k * dGap 1 2 (ceZ k).2.1 (ceZ k).2.2 =
      -5 / (2 * ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 2 * ((ceZ k).2.1 0) < (ceZ k).2.2 0 := by
    change 2 * (-2 / ((k : ℝ) + 1)) < -3 / ((k : ℝ) + 1)
    rw [show 2 * (-2 / ((k : ℝ) + 1)) = -4 / ((k : ℝ) + 1) by ring]
    exact div_lt_div_of_pos_right (by norm_num) hk_pos
  have h2 : (ceZ k).2.2 0 < (ceZ k).2.1 0 := by
    change -3 / ((k : ℝ) + 1) < -2 / ((k : ℝ) + 1)
    exact div_lt_div_of_pos_right (by norm_num) hk_pos
  rw [dGap_eq_sum_scalarDGap (by norm_num) (by norm_num), Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, scalarDGap_one_two_wedge4 h1 h2]
  change (2 * (0 : ℝ) - (0 : ℝ) ^ 2 + -2 / ((k : ℝ) + 1) + -3 / ((k : ℝ) + 1)) +
    ((k : ℝ) + 1) * ((1 / 2 : ℝ) * (-3 / ((k : ℝ) + 1)) ^ 2 -
      (-2 / ((k : ℝ) + 1)) * (-3 / ((k : ℝ) + 1)) + (-2 / ((k : ℝ) + 1)) ^ 2) =
    -5 / (2 * ((k : ℝ) + 1))
  field_simp [hk_pos.ne']
  ring

private theorem ceMPCC_gap_localMin (k : ℕ) :
    IsLocalMinOn (ceMPCC.gapPenaltyNLP 1 2 (ceMu k)).obj {y | ceMPCC.h y = 0} (ceZ k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let U : Set (MPCCPoint 2 1) := {y | 2 * y.2.1 0 < y.2.2 0 ∧ y.2.2 0 < y.2.1 0}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const.mul (projLamCoord (nx := 2) (0 : Fin 1)).continuous)
      (projEtaCoord (nx := 2) (0 : Fin 1)).continuous).inter
      (isOpen_lt (projEtaCoord (nx := 2) (0 : Fin 1)).continuous
        (projLamCoord (nx := 2) (0 : Fin 1)).continuous)
  have hzU : ceZ k ∈ U := by
    refine ⟨?_, ?_⟩
    · change 2 * (-2 / ((k : ℝ) + 1)) < -3 / ((k : ℝ) + 1)
      rw [show 2 * (-2 / ((k : ℝ) + 1)) = -4 / ((k : ℝ) + 1) by ring]
      exact div_lt_div_of_pos_right (by norm_num) hk_pos
    · change -3 / ((k : ℝ) + 1) < -2 / ((k : ℝ) + 1)
      exact div_lt_div_of_pos_right (by norm_num) hk_pos
  have hmem : ∀ᶠ y in 𝓝[{y | ceMPCC.h y = 0}] (ceZ k), y ∈ U ∧ ceMPCC.h y = 0 :=
    Filter.inter_mem (nhdsWithin_le_nhds (hU_open.mem_nhds hzU)) self_mem_nhdsWithin
  filter_upwards [hmem] with y ⟨⟨hy1, hy2⟩, hyh⟩
  simp only [MPCCProblem.gapPenaltyNLP_obj]
  rw [ceMPCC_gapObj_ceZ k, dGap_eq_sum_scalarDGap (by norm_num) (by norm_num), Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, scalarDGap_one_two_wedge4 hy1 hy2]
  have hy_eq : (y.1 0) ^ 2 - y.1 1 = 0 := congr_fun (congrArg WithLp.ofLp hyh) 0
  have hdiff :
      (ceMPCC.J y + ceMu k * ((1 / 2 : ℝ) * (y.2.2 0) ^ 2 - y.2.1 0 * y.2.2 0 + (y.2.1 0) ^ 2)) -
        (-5 / (2 * ((k : ℝ) + 1))) =
      (y.1 0) ^ 2 +
        (((k : ℝ) + 1) / 2) *
          ((y.2.2 0 + 3 / ((k : ℝ) + 1)) - (y.2.1 0 + 2 / ((k : ℝ) + 1))) ^ 2 +
        (((k : ℝ) + 1) / 2) * (y.2.1 0 + 2 / ((k : ℝ) + 1)) ^ 2 := by
    have hJ_val : ceMPCC.J y = (y.1 0) ^ 2 + y.2.1 0 + y.2.2 0 := by
      change 2 * y.1 1 - (y.1 0) ^ 2 + y.2.1 0 + y.2.2 0 = (y.1 0) ^ 2 + y.2.1 0 + y.2.2 0
      linarith
    rw [hJ_val]
    dsimp only [ceMu]
    field_simp [hk_pos.ne']
    ring
  have hnn : 0 ≤ (y.1 0) ^ 2 +
      (((k : ℝ) + 1) / 2) *
        ((y.2.2 0 + 3 / ((k : ℝ) + 1)) - (y.2.1 0 + 2 / ((k : ℝ) + 1))) ^ 2 +
      (((k : ℝ) + 1) / 2) * (y.2.1 0 + 2 / ((k : ℝ) + 1)) ^ 2 := by
    positivity
  linarith

private theorem ceMPCC_h_diffAt (z : MPCCPoint 2 1) : DifferentiableAt ℝ ceMPCC.h z := by
  let e :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h_eq : ceMPCC.h = e ∘ fun y (_ : Fin 1) ↦ ceMPCC.h y 0 := by ext y j; fin_cases j; rfl
  rw [h_eq]
  exact e.differentiableAt.comp z
    ((contDiffAt_pi.2 fun _ ↦ ceMPCC_h0_contDiff2.contDiffAt).differentiableAt (by norm_num))

private theorem ceMPCC_hasMPCCLICQ : ceMPCC.HasMPCCLICQ ceZBar := by
  rw [MPCCProblem.hasMPCCLICQ_def, Fintype.linearIndependent_iff]
  intro c hc idx
  have hz0 : ceZBar.1 0 = 0 := rfl
  have heval : ∀ v : MPCCPoint 2 1,
      c (Sum.inl 0) * (-projX1 v) +
        (∑ a₁ : {i : Fin 1 // i ∈ activeLambda ceZBar ∪ biactiveSet ceZBar},
          c (Sum.inr (Sum.inl a₁)) * v.2.1 a₁.1) +
        (∑ a₂ : {i : Fin 1 // i ∈ activeEta ceZBar ∪ biactiveSet ceZBar},
          c (Sum.inr (Sum.inr a₂)) * v.2.2 a₂.1) = 0 := by
    intro v
    have h0 := congrArg (fun L : StrongDual ℝ (MPCCPoint 2 1) ↦ L v) hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, ceMPCC_h0_fderiv_of_x0_zero hz0, add_apply, sum_apply, smul_apply,
      neg_apply, zero_apply, projLamCoord_apply, projEtaCoord_apply, smul_eq_mul] at h0
    linarith
  rcases idx with j | i | i
  · fin_cases j
    have h0 := heval (singleX (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hp1 : projX1 (singleX (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = 1 := by
      simp [projX1, EuclideanSpace.single]
    simp only [hp1, singleX_lam, singleX_eta, PiLp.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero] at h0
    change c (Sum.inl 0) = 0
    linarith
  · have hi0 : i.1 = 0 := Fin.eq_zero i.1
    have h0 := heval (singleLam (nx := 2) (0 : Fin 1))
    have hp0 : projX1 (singleLam (nx := 2) (0 : Fin 1)) = 0 := by simp [projX1]
    simp only [hp0, neg_zero, mul_zero, zero_add, singleLam_lam, singleLam_eta, PiLp.zero_apply,
      Finset.sum_const_zero, add_zero] at h0
    have hsum : (∑ a₁ : {i : Fin 1 // i ∈ activeLambda ceZBar ∪ biactiveSet ceZBar},
        c (Sum.inr (Sum.inl a₁)) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) a₁.1) =
        c (Sum.inr (Sum.inl i)) := by
      rw [Finset.sum_eq_single i]
      · rw [hi0]; simp [EuclideanSpace.single]
      · intro b _ hbi; exfalso; exact hbi (Subtype.ext ((Fin.eq_zero b.1).trans hi0.symm))
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h0
    exact h0
  · have hi0 : i.1 = 0 := Fin.eq_zero i.1
    have h0 := heval (singleEta (nx := 2) (0 : Fin 1))
    have hp0 : projX1 (singleEta (nx := 2) (0 : Fin 1)) = 0 := by simp [projX1]
    simp only [hp0, neg_zero, mul_zero, zero_add, singleEta_lam, singleEta_eta, PiLp.zero_apply,
      Finset.sum_const_zero] at h0
    have hsum : (∑ a₂ : {i : Fin 1 // i ∈ activeEta ceZBar ∪ biactiveSet ceZBar},
        c (Sum.inr (Sum.inr a₂)) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) a₂.1) =
        c (Sum.inr (Sum.inr i)) := by
      rw [Finset.sum_eq_single i]
      · rw [hi0]; simp [EuclideanSpace.single]
      · intro b _ hbi; exfalso; exact hbi (Subtype.ext ((Fin.eq_zero b.1).trans hi0.symm))
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h0
    exact h0

private theorem ceMPCC_hasULSC : ceMPCC.HasULSC ceZBar := by
  have hz0 : ceZBar.1 0 = 0 := rfl
  refine ⟨⟨by ext j; simp [ceMPCC, ceZBar], fun i ↦ by simp [ceZBar]⟩,
    ceMPCC_J_contDiff2.differentiable (by norm_num) ceZBar,
    fun j ↦ by
      fin_cases j
      exact ceMPCC_h0_contDiff2.differentiable (by norm_num) ceZBar,
    ceU 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
    ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ceMPCC_J_fderiv_of_x0_zero hz0, ceMPCC_h0_fderiv_of_x0_zero hz0, ceU, sub_apply, add_apply,
      smul_apply, neg_apply, zero_apply, smul_eq_mul]
    change (2 * projX1 v + projLamCoord 0 v + projEtaCoord 0 v) + 2 * -projX1 v -
      1 * projLamCoord 0 v - 1 * projEtaCoord 0 v = 0
    ring
  · intro i hi
    simp only [mem_activeLambda_iff, ceZBar, PiLp.zero_apply, lt_self_iff_false, and_false] at hi
  · intro i hi
    simp only [mem_activeEta_iff, ceZBar, PiLp.zero_apply, lt_self_iff_false, false_and] at hi
  · intro i _
    fin_cases i
    norm_num

private theorem ceMPCC_gap_kkt (k : ℕ) :
    IsLC1NLPKKT ceMPCC.J (fun y ↦ ceMu k * dGap 1 2 y.2.1 y.2.2) ceMPCC.h (ceZ k) (ceU k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 2 * ((ceZ k).2.1 0) ≤ (ceZ k).2.2 0 := by
    change 2 * (-2 / ((k : ℝ) + 1)) ≤ -3 / ((k : ℝ) + 1)
    rw [show 2 * (-2 / ((k : ℝ) + 1)) = -4 / ((k : ℝ) + 1) by ring]
    exact (div_lt_div_of_pos_right (by norm_num) hk_pos).le
  have h2 : (ceZ k).2.2 0 ≤ 1 * ((ceZ k).2.1 0) := by
    change -3 / ((k : ℝ) + 1) ≤ 1 * (-2 / ((k : ℝ) + 1))
    rw [one_mul]
    exact (div_lt_div_of_pos_right (by norm_num) hk_pos).le
  have hdgap_fd := ((hasFDerivAt_dGap (nLam := 1) (a := 1) (b := 2)
    (by norm_num) (by norm_num) (ceZ k).2).comp (ceZ k) projLE.hasFDerivAt).const_mul (ceMu k)
  have hgl : ceMu k * scalarDGapGradLam 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0) = -1 := by
    rw [scalarDGapGradLam_of_ge_of_le h1 h2]
    change ((k : ℝ) + 1) * (2 * (-2 / ((k : ℝ) + 1)) - -3 / ((k : ℝ) + 1)) = -1
    field_simp [hk_pos.ne']
    ring
  have hge : ceMu k * scalarDGapGradEta 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0) = -1 := by
    rw [scalarDGapGradEta_of_ge_of_le (by norm_num) (by norm_num) h1 h2]
    change ((k : ℝ) + 1) * ((-3 / ((k : ℝ) + 1) - 1 * (-2 / ((k : ℝ) + 1))) / 1) = -1
    field_simp [hk_pos.ne']
    ring
  rw [isLC1NLPKKT_iff]
  refine ⟨by ext j; simp [ceMPCC, ceZ],
    ceMPCC_J_contDiff2.differentiable (by norm_num) (ceZ k),
    hdgap_fd.differentiableAt,
    fun j ↦ by
      fin_cases j
      exact ceMPCC_h0_contDiff2.differentiable (by norm_num) (ceZ k), ?_⟩
  have hz0 : (ceZ k).1 0 = 0 := rfl
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hdgap_fderiv :
      fderiv ℝ (fun y : MPCCPoint 2 1 ↦ ceMu k * dGap 1 2 y.2.1 y.2.2) (ceZ k) = _ :=
    hdgap_fd.fderiv
  rw [ceMPCC_J_fderiv_of_x0_zero hz0, hdgap_fderiv]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ceMPCC_h0_fderiv_of_x0_zero hz0, ceU, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    neg_apply, zero_apply, projLE, coordPairCLM_apply, projLamCoord_apply, projEtaCoord_apply,
    smul_eq_mul]
  change (2 * projX1 v + v.2.1 0 + v.2.2 0) +
    ceMu k * (scalarDGapGradLam 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0) * v.2.1 0 +
      scalarDGapGradEta 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0) * v.2.2 0) +
    2 * -projX1 v = 0
  have hmul_sum :
      ceMu k * (scalarDGapGradLam 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0) * v.2.1 0 +
        scalarDGapGradEta 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0) * v.2.2 0) =
      (ceMu k * scalarDGapGradLam 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0)) * v.2.1 0 +
      (ceMu k * scalarDGapGradEta 1 2 ((ceZ k).2.1 0) ((ceZ k).2.2 0)) * v.2.2 0 := by ring
  rw [hmul_sum, hgl, hge]
  ring

private theorem ceMPCC_gap_lagrangian_sonc (k : ℕ) (d' : MPCCPoint 2 1) :
    0 ≤ secondDirDeriv
      (fun y ↦ ceMPCC.J y + ceMu k * dGap 1 2 y.2.1 y.2.2 + ∑ j : Fin 1, ceU k j * ceMPCC.h y j)
      (ceZ k) d' d' := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let L : MPCCPoint 2 1 → ℝ := fun y ↦
    ceMPCC.J y + ceMu k * dGap 1 2 y.2.1 y.2.2 + ∑ j : Fin 1, ceU k j * ceMPCC.h y j
  let Q : MPCCPoint 2 1 → ℝ := fun y ↦
    (y.1 0) ^ 2 + y.2.1 0 + y.2.2 0 +
      ceMu k * ((1 / 2 : ℝ) * (y.2.2 0) ^ 2 - y.2.1 0 * y.2.2 0 + (y.2.1 0) ^ 2)
  let U : Set (MPCCPoint 2 1) := {y | 2 * y.2.1 0 < y.2.2 0 ∧ y.2.2 0 < y.2.1 0}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const.mul (projLamCoord (nx := 2) (0 : Fin 1)).continuous)
      (projEtaCoord (nx := 2) (0 : Fin 1)).continuous).inter
      (isOpen_lt (projEtaCoord (nx := 2) (0 : Fin 1)).continuous
        (projLamCoord (nx := 2) (0 : Fin 1)).continuous)
  have hzU : ceZ k ∈ U := by
    refine ⟨?_, ?_⟩
    · change 2 * (-2 / ((k : ℝ) + 1)) < -3 / ((k : ℝ) + 1)
      rw [show 2 * (-2 / ((k : ℝ) + 1)) = -4 / ((k : ℝ) + 1) by ring]
      exact div_lt_div_of_pos_right (by norm_num) hk_pos
    · change -3 / ((k : ℝ) + 1) < -2 / ((k : ℝ) + 1)
      exact div_lt_div_of_pos_right (by norm_num) hk_pos
  have hLQ : L =ᶠ[𝓝 (ceZ k)] Q := by
    filter_upwards [hU_open.mem_nhds hzU] with y ⟨hy1, hy2⟩
    dsimp only [L, Q]
    rw [dGap_eq_sum_scalarDGap (by norm_num) (by norm_num)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [scalarDGap_one_two_wedge4 hy1 hy2]
    change (2 * y.1 1 - (y.1 0) ^ 2 + y.2.1 0 + y.2.2 0) +
        ceMu k * ((1 / 2 : ℝ) * (y.2.2 0) ^ 2 - y.2.1 0 * y.2.2 0 + (y.2.1 0) ^ 2) +
        2 * ((y.1 0) ^ 2 - y.1 1) =
      (y.1 0) ^ 2 + y.2.1 0 + y.2.2 0 +
        ceMu k * ((1 / 2 : ℝ) * (y.2.2 0) ^ 2 - y.2.1 0 * y.2.2 0 + (y.2.1 0) ^ 2)
    ring
  have hQ_c2 : ContDiff ℝ 2 Q :=
    (((projX0.contDiff.pow 2).add (projLamCoord (nx := 2) (0 : Fin 1)).contDiff).add
      (projEtaCoord (nx := 2) (0 : Fin 1)).contDiff).add
      (contDiff_const.mul
        (((contDiff_const.mul ((projEtaCoord (nx := 2) (0 : Fin 1)).contDiff.pow 2)).sub
          ((projLamCoord (nx := 2) (0 : Fin 1)).contDiff.mul
            (projEtaCoord (nx := 2) (0 : Fin 1)).contDiff)).add
          ((projLamCoord (nx := 2) (0 : Fin 1)).contDiff.pow 2)))
  have hL_c2 : ContDiffAt ℝ 2 L (ceZ k) := hQ_c2.contDiffAt.congr_of_eventuallyEq hLQ
  have hL_min : IsLocalMin L (ceZ k) := by
    filter_upwards [hU_open.mem_nhds hzU, hLQ] with y _ hyLQ
    have hzL : L (ceZ k) = -5 / (2 * ((k : ℝ) + 1)) := by
      dsimp only [L]
      rw [ceMPCC_gapObj_ceZ k, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change -5 / (2 * ((k : ℝ) + 1)) + 2 * ((0 : ℝ) ^ 2 - 0) = -5 / (2 * ((k : ℝ) + 1))
      ring
    rw [hyLQ, hzL]
    have hdiff : Q y - (-5 / (2 * ((k : ℝ) + 1))) =
        (y.1 0) ^ 2 +
          (((k : ℝ) + 1) / 2) *
            ((y.2.2 0 + 3 / ((k : ℝ) + 1)) - (y.2.1 0 + 2 / ((k : ℝ) + 1))) ^ 2 +
          (((k : ℝ) + 1) / 2) * (y.2.1 0 + 2 / ((k : ℝ) + 1)) ^ 2 := by
      dsimp only [Q, ceMu]
      field_simp [hk_pos.ne']
      ring
    have hnn : 0 ≤ (y.1 0) ^ 2 +
        (((k : ℝ) + 1) / 2) *
          ((y.2.2 0 + 3 / ((k : ℝ) + 1)) - (y.2.1 0 + 2 / ((k : ℝ) + 1))) ^ 2 +
        (((k : ℝ) + 1) / 2) * (y.2.1 0 + 2 / ((k : ℝ) + 1)) ^ 2 := by positivity
    linarith
  have hL_d2 := hasSecondDirDeriv_of_contDiffAt_two hL_c2 d' d'
  change 0 ≤ secondDirDeriv L (ceZ k) d' d'
  rw [hL_d2.secondDirDeriv_eq]
  obtain ⟨v, hv_d1, hlim⟩ := hL_d2
  have hv0 : v = 0 := by
    have hfd_d1 := hasFirstDirDeriv_of_differentiableAt (hL_c2.differentiableAt (by norm_num)) d'
    rw [hv_d1.unique hfd_d1, hL_min.fderiv_eq_zero, zero_apply]
  have hpath : Tendsto (fun t : ℝ ↦ ceZ k + t • d' + (t ^ 2) • d') (𝓝[>] 0) (𝓝 (ceZ k)) := by
    have hcont : Continuous (fun t : ℝ ↦ ceZ k + t • d' + (t ^ 2) • d') :=
      (continuous_const.add (continuous_id.smul continuous_const)).add
        ((continuous_id.pow 2).smul continuous_const)
    have h0 : ceZ k + (0 : ℝ) • d' + ((0 : ℝ) ^ 2) • d' = ceZ k := by simp
    exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (L (ceZ k + t • d' + (t ^ 2) • d') - L (ceZ k) - t * v) / t ^ 2 := by
    filter_upwards [hpath.eventually hL_min] with t ht
    rw [hv0, mul_zero, sub_zero]
    exact div_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)
  exact ge_of_tendsto hlim hnonneg

private theorem ceMPCC_gap_obj_neg (k : ℕ) :
    ceMPCCDir ∈ criticalCone ceMPCC.h (ceZ k) ∧
      secondDirDeriv (fun y ↦ ceMPCC.J y + ceMu k * dGap 1 2 y.2.1 y.2.2)
        (ceZ k) ceMPCCDir ceMPCCDir < 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_criticalCone_iff]
    refine ⟨ceMPCC_h_diffAt (ceZ k), ?_⟩
    ext j
    fin_cases j
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hfd : fderiv ℝ (fun y ↦ ceMPCC.h y 0) (ceZ k) =
        p0.comp (fderiv ℝ ceMPCC.h (ceZ k)) :=
      (p0.hasFDerivAt.comp (ceZ k) (ceMPCC_h_diffAt (ceZ k)).hasFDerivAt).fderiv
    have happ : (fderiv ℝ ceMPCC.h (ceZ k) ceMPCCDir) 0 =
        fderiv ℝ (fun y ↦ ceMPCC.h y 0) (ceZ k) ceMPCCDir := by rw [hfd]; rfl
    change (fderiv ℝ ceMPCC.h (ceZ k) ceMPCCDir) 0 = 0
    rw [happ, ceMPCC_h0_fderiv_of_x0_zero (z := ceZ k) rfl]
    simp [projX1, ceMPCCDir, EuclideanSpace.single]
  · have hJ_d2 := hasSecondDirDeriv_of_contDiffAt_two
      (ceMPCC_J_contDiff2.contDiffAt (x := ceZ k)) ceMPCCDir ceMPCCDir
    have hpen_d2 : HasSecondDirDeriv (fun y : MPCCPoint 2 1 ↦ ceMu k * dGap 1 2 y.2.1 y.2.2)
        (ceZ k) ceMPCCDir ceMPCCDir 0 := by
      refine ⟨0, ?_, ?_⟩
      · rw [hasFirstDirDeriv_def]
        have hconst : ∀ t : ℝ,
            (ceMu k * dGap 1 2 (ceZ k + t • ceMPCCDir).2.1 (ceZ k + t • ceMPCCDir).2.2 -
              ceMu k * dGap 1 2 (ceZ k).2.1 (ceZ k).2.2) / t = 0 := fun t ↦ by
          simp [ceMPCCDir]
        exact tendsto_const_nhds.congr fun t ↦ (hconst t).symm
      · have hconst : ∀ t : ℝ,
            (ceMu k * dGap 1 2 (ceZ k + t • ceMPCCDir + (t ^ 2) • ceMPCCDir).2.1
                (ceZ k + t • ceMPCCDir + (t ^ 2) • ceMPCCDir).2.2 -
              ceMu k * dGap 1 2 (ceZ k).2.1 (ceZ k).2.2 - t * 0) / t ^ 2 = 0 := fun t ↦ by
          simp [ceMPCCDir]
        exact tendsto_const_nhds.congr fun t ↦ (hconst t).symm
    rw [secondDirDeriv_add hJ_d2 hpen_d2, hJ_d2.secondDirDeriv_eq, hpen_d2.secondDirDeriv_eq,
      add_zero]
    have hfd1 : fderiv ℝ ceMPCC.J (ceZ k) ceMPCCDir = 0 := by
      rw [ceMPCC_J_fderiv_of_x0_zero (z := ceZ k) rfl]
      simp [projX1, ceMPCCDir, EuclideanSpace.single]
    have hfd2 : fderiv ℝ (fderiv ℝ ceMPCC.J) (ceZ k) ceMPCCDir ceMPCCDir = -2 := by
      have hfd_eq : fderiv ℝ ceMPCC.J = fun y : MPCCPoint 2 1 ↦
          ((2 : ℝ) • projX1 + projLamCoord 0 + projEtaCoord 0) - (2 * y.1 0) • projX0 := by
        funext y
        rw [(hasFDerivAt_ceMPCC_J y).fderiv]
        abel
      rw [hfd_eq]
      have hd_lin : HasFDerivAt (fun y : MPCCPoint 2 1 ↦ (2 * y.1 0) • projX0)
          (((2 : ℝ) • projX0).smulRight projX0) (ceZ k) :=
        (projX0.hasFDerivAt.const_mul (2 : ℝ)).smul_const projX0
      have hd2 := (hasFDerivAt_const
        ((2 : ℝ) • projX1 + projLamCoord (nx := 2) (0 : Fin 1) + projEtaCoord 0) (ceZ k)).fun_sub
        hd_lin
      rw [hd2.fderiv]
      simp [projX0, ceMPCCDir, EuclideanSpace.single]
    rw [hfd1, hfd2]
    norm_num

/-- Concrete nonlinear biactive MPCC witness on `MPCCPoint 2 1` (`nx = 2, nLam = 1, nh = 1`):
`J(x₁, x₂, λ, η) = 2 x₂ - x₁² + λ + η`, `h(x₁, x₂, λ, η) = (x₁² - x₂)`, `a = 1`, `b = 2`,
`μ k = k + 1`, and `z k = ((0, 0), (-2 / (k + 1)), (-3 / (k + 1))) → z̄ = ((0, 0), 0, 0)`.

Simultaneously certifies:
1. Joint-hypothesis non-vacuity of `limitPoint_isStronglyStationary_of_localMin` and
   `limitPoint_isStronglyStationary_lagrangian` at a non-degenerate biactive point
   (`(biactiveSet z̄).Nonempty`) with nonlinear `LC^2` constraint `h`, `HasMPCCLICQ z̄`,
   `HasULSC z̄`, and `IsStronglyStationary z̄`.
2. Separation from the objective-only second-order condition (`root.tex`, eq. `(39)`): at every
   local minimizer `z k` of `P_{gap}(μ k)`, the critical direction `d = ((1, 0), 0, 0)` satisfies
   `D^2(J(z k) + μ k φ^{ab}(z k); d, d) = -1 < 0`, while the Lagrangian second-order necessary
   condition with `u k = (2)` holds on all of `criticalCone P.h (z k)`. -/
theorem nonlinearMPCC_gapLocalMin_witness :
    ∃ (P : MPCCProblem 2 1 1) (a b : ℝ) (μ : ℕ → ℝ)
      (z : ℕ → MPCCPoint 2 1) (u : ℕ → EuclideanSpace ℝ (Fin 1))
      (zBar : MPCCPoint 2 1) (d : MPCCPoint 2 1),
      0 < a ∧ a < b ∧
      (∀ k, 0 < μ k) ∧
      Tendsto μ atTop atTop ∧
      (∀ k, P.h (z k) = 0) ∧
      (∀ k, IsLocalMinOn (P.gapPenaltyNLP a b (μ k)).obj {y | P.h y = 0} (z k)) ∧
      (∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M) ∧
      Tendsto z atTop (𝓝 zBar) ∧
      IsLC2 P.J ∧
      (∀ j : Fin 1, IsLC2 (fun y ↦ P.h y j)) ∧
      P.HasMPCCLICQ zBar ∧
      P.HasULSC zBar ∧
      (biactiveSet zBar).Nonempty ∧
      P.IsStronglyStationary zBar ∧
      (∀ k, IsLC1NLPKKT P.J (fun y ↦ μ k * dGap a b y.2.1 y.2.2) P.h (z k) (u k)) ∧
      (∀ k, ∀ d' ∈ criticalCone P.h (z k),
        0 ≤ secondDirDeriv
          (fun y ↦ P.J y + μ k * dGap a b y.2.1 y.2.2 + ∑ j : Fin 1, u k j * P.h y j)
          (z k) d' d') ∧
      (∀ k, d ∈ criticalCone P.h (z k) ∧
        secondDirDeriv (fun y ↦ P.J y + μ k * dGap a b y.2.1 y.2.2) (z k) d d < 0) := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hab : (1 : ℝ) < 2 := by norm_num
  have hμ_pos : ∀ k : ℕ, 0 < ceMu k := fun k ↦ by dsimp only [ceMu]; positivity
  have hμ_tend : Tendsto ceMu atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hfeas_gap : ∀ k : ℕ, ceMPCC.h (ceZ k) = 0 := fun k ↦ by ext j; simp [ceMPCC, ceZ]
  have hbdd : ∃ M : ℝ, ∀ k, |ceMPCC.J (ceZ k) + ceMu k * dGap 1 2 (ceZ k).2.1 (ceZ k).2.2| ≤ M := by
    refine ⟨5 / 2, fun k ↦ ?_⟩
    rw [ceMPCC_gapObj_ceZ k]
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hneg : -5 / (2 * ((k : ℝ) + 1)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    rw [abs_of_neg hneg, show -(-5 / (2 * ((k : ℝ) + 1))) = 5 / (2 * ((k : ℝ) + 1)) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hz_tend : Tendsto ceZ atTop (𝓝 ceZBar) := by
    let e :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have he0 : e 0 = (0 : EuclideanSpace ℝ (Fin 1)) := map_zero e
    have hlam : Tendsto (fun k : ℕ ↦ (ceZ k).2.1) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
      have hcoord : Tendsto (fun k : ℕ ↦ fun _ : Fin 1 ↦ -2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_pi_nhds.mpr fun _ ↦ tendsto_const_nhds.div_atTop hμ_tend
      have hcomp := (e.continuous.continuousAt.tendsto.comp hcoord)
      rw [he0] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    have heta : Tendsto (fun k : ℕ ↦ (ceZ k).2.2) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
      have hcoord : Tendsto (fun k : ℕ ↦ fun _ : Fin 1 ↦ -3 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_pi_nhds.mpr fun _ ↦ tendsto_const_nhds.div_atTop hμ_tend
      have hcomp := (e.continuous.continuousAt.tendsto.comp hcoord)
      rw [he0] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    exact tendsto_const_nhds.prodMk_nhds (hlam.prodMk_nhds heta)
  have hJ_lc2 : IsLC2 ceMPCC.J :=
    ⟨ceMPCC_J_contDiff2,
      ((ceMPCC_J_contDiff3.fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).locallyLipschitz⟩
  have hh_lc2 : ∀ j : Fin 1, IsLC2 (fun y ↦ ceMPCC.h y j) := fun j ↦ by
    fin_cases j
    exact ⟨ceMPCC_h0_contDiff2,
      ((ceMPCC_h0_contDiff3.fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).locallyLipschitz⟩
  have hstrong : ceMPCC.IsStronglyStationary ceZBar :=
    limitPoint_isStronglyStationary_of_localMin ha hab hμ_pos hμ_tend hfeas_gap ceMPCC_gap_localMin
      hbdd strictMono_id hz_tend hJ_lc2.1 (fun j ↦ (hh_lc2 j).1) ceMPCC_hasMPCCLICQ ceMPCC_hasULSC
  exact ⟨ceMPCC, 1, 2, ceMu, ceZ, ceU, ceZBar, ceMPCCDir, ha, hab, hμ_pos, hμ_tend, hfeas_gap,
    ceMPCC_gap_localMin, hbdd, hz_tend, hJ_lc2, hh_lc2, ceMPCC_hasMPCCLICQ, ceMPCC_hasULSC,
    ⟨0, by simp [ceZBar]⟩, hstrong, ceMPCC_gap_kkt,
    fun k d' _ ↦ ceMPCC_gap_lagrangian_sonc k d', ceMPCC_gap_obj_neg⟩

end NonlinearMPCCWitness

end Papers.arxiv_2503_05181
