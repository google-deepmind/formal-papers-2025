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

/-!
# Errata Counterexample for `Theorem 1` Eq. `(23)` with Nonlinear Constraints

Compiling counterexample on `EuclideanSpace ℝ (Fin 2)` demonstrating that in `arXiv:2503.05181v2`,
`Theorem 1` (`root.tex`, eq. `(23)`) and `Appendix A` (`root.tex`, eqs. `(43)`–`(48)`) require the
constraint curvature term `∑ j, γ^*_j D^2(h_j(x^*); d, d)` to vanish (for example, when `h` is
affine).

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
5. `D^2(g(x*); d, d) = 0` exists, yet `D^2(J(x*) + g(x*); d, d) = -1 < 0`, violating eq. `(23)`.
6. By contrast, the Lagrangian second-order directional derivative
   `D^2(J(x*) + g(x*) + ∑ j, γ*_j h_j(x*); d, d) = -1 + 2 * 1 = 1 ≥ 0` holds, confirming
   `lc1_nlp_second_order_necessary_lagrangian`.

## Main declarations

- `Papers.«arxiv-2503.05181».errataTheorem1_counterexample`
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

/-- Counterexample to `Theorem 1` eq. `(23)` (`root.tex`, line 355) for nonlinear constraints:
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
      secondDirDeriv (fun y ↦ J y + g y) xStar d d < 0 ∧
      0 ≤ secondDirDeriv (fun y ↦ J y + g y + ∑ j : Fin 1, gammaStar j * h y j) xStar d d := by
  refine ⟨ceJ, ceG, ceH, 0, ceGamma, ceDir, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    refine ⟨by ext j; simp [ceH], ?_⟩
    have hg0 : fderiv ℝ ceG 0 = 0 := fderiv_const_apply 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ceJ_fderiv_zero, hg0, ceH0_fderiv_zero, ceGamma, add_zero]
    ext v
    simp
  · rw [mem_criticalCone_iff]
    ext j
    fin_cases j
    change ((fderiv ℝ ceH 0) ceDir).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hfd : fderiv ℝ (fun y ↦ ceH y 0) 0 = p0.comp (fderiv ℝ ceH 0) := by
      have hdiff : DifferentiableAt ℝ ceH 0 := by
        let e :=
          (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
        have h_eq : ceH = e ∘ (fun y (k : Fin 1) ↦ ceH y k) := by ext y k; rfl
        rw [h_eq]
        exact e.differentiableAt.comp 0
          ((contDiffAt_pi.2 fun _ ↦ ceH0_contDiff.contDiffAt).differentiableAt (by norm_num))
      exact (p0.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
    have happ : (fderiv ℝ ceH 0 ceDir) 0 = (fderiv ℝ (fun y ↦ ceH y 0) 0) ceDir := by
      rw [hfd]; rfl
    rw [happ, ceH0_fderiv_zero]
    simp [ceDir, EuclideanSpace.single]
  · have hg0 := hasSecondDirDeriv_zero (E := EuclideanSpace ℝ (Fin 2)) 0 ceDir ceDir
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

end Papers.arxiv_2503_05181
