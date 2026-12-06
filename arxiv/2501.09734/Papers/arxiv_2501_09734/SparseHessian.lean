module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09734.AlternativeSketches
public import Papers.arxiv_2501_09734.GenericFramework
public import Papers.arxiv_2501_09734.ModelCalculus

/-!
# Sparse-Hessian First-Order Convergence of R-ARC (`arXiv:2501.09734v1`, Appendix B)

This module formalizes Appendix B of `arXiv:2501.09734v1`, proving the sparse-Hessian
model-decrease lemma, the `O(ε^{-3/2})` first-order convergence theorem for exact-subproblem
R-ARC (`κ_T = 0`), and the positive-probability zero-sketching property of scaled row-sampling
matrices for row-sparse Hessians (Remark B.1), under standard Lean axioms.

## Main declarations

* Assumptions 2.2–2.3 and Theorem B.1 (`\label{tmp-2022-1-14-10}`, `main.tex:1796-1902`):
  `IsRARCExecution.satisfiesSuccessBelowThreshold_sparseHessian`, `sparseHessianDecreaseFn_le_sub`,
  `IsRARCExecution.satisfiesModelDecrease_sparseHessian`,
  `measureReal_rarc_sparseHessian_convergence`.
* Ekeland vacuity of unconditional all-iteration `IsSparseHessianTrueIter` and non-vacuous
  pre-criticality repair:
  `not_satisfiesTrueProbAssumption_sparseHessian`,
  `IsRARCExecution.satisfiesModelDecrease_sparseHessianBeforeCrit`,
  `measureReal_rarc_sparseHessianBeforeCrit_convergence`,
  `exists_nontrivial_sparseHessianBeforeCrit_witness`.
* Remark B.1 (`main.tex:1904-1906`):
  `measureReal_scaledSampling_mul_eq_zero_pos`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`, Appendix B, lines 1767–1906):
  `\label{def:true:CBGN:SparseHess}`, and the
  unlabelled convergence theorem and Remark B.1.

## Formalization Notes

* Requiring the unconditional gradient lower bound `(1 - ε_S) ε² ≤ ‖S_k ∇f(x_k)‖₂²` in
  `\label{def:true:CBGN:SparseHess}` to satisfy Assumption 2.1 for all `k ∈ ℕ` is jointly
  unsatisfiable when `f` is bounded below and `g(δ_S, δ₁) > 0`
  (`not_satisfiesTrueProbAssumption_sparseHessian`), because every true successful step decreases
  `f` by at least `h(ε, α_k) > 0` regardless of whether criticality has been reached. Restricting
  the gradient lower bound to pre-critical iterates (`IsSparseHessianTrueIterBeforeCrit` with
  `ε < ‖∇f(x₀)‖`) yields the non-vacuous repair
  `measureReal_rarc_sparseHessianBeforeCrit_convergence`, witnessed by
  `exists_nontrivial_sparseHessianBeforeCrit_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Pointwise sparse-Hessian decrease -/

/-- Pointwise sparse-Hessian model decrease (`\label{tmp-2022-1-14-10}`, `main.tex:1857-1885`):
when `κ_T = 0`, `0 < α ≤ α_max`, and the step is sparse-Hessian `(ε_S, S_max)`-true and
successful, `sparseHessianDecreaseFn θ αMax εS sMax ε α ≤ f x - f (x + Sᵀ ŝ)`. -/
theorem sparseHessianDecreaseFn_le_sub {l d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {θ α αMax ε εS sMax : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)}
    (hf : ContDiffAt ℝ 2 f x) (hθ : 0 < θ) (hε : 0 < ε) (hεS_lt : εS < 1)
    (hsMax : 0 < sMax) (hα_pos : 0 < α) (hα_le : α ≤ αMax)
    (hstep : IsRARCFirstOrderStep f x S α 0 sHat)
    (hsucc : IsRARCSuccessful f θ x S sHat)
    (htrue : IsSparseHessianTrueIter f x S αMax ε εS sMax) :
    sparseHessianDecreaseFn θ αMax εS sMax ε α ≤
      f x - f (x + Sᵀ.toEuclideanLin sHat) := by
  have h1m : 0 < 1 - εS := sub_pos.mpr hεS_lt
  have hαMax : 0 < αMax := lt_of_lt_of_le hα_pos hα_le
  have hstep_lb := norm_prolonged_step_ge_of_sparseHessian hf hε hεS_lt hsMax hα_pos hα_le hstep
    htrue
  have hdec := rarc_succ_step_decrease hθ.le hstep hsucc
  have hpow := pow_le_pow_left₀ (by positivity) hstep_lb 3
  have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ θ / (3 * α) by positivity)
  have halg : sparseHessianDecreaseFn θ αMax εS sMax ε α =
      (θ / (3 * α)) * (α * Real.sqrt (Real.sqrt (1 - εS) * ε / (3 * sMax * αMax))) ^ 3 := by
    rw [sparseHessianDecreaseFn_def]
    set u : ℝ := Real.sqrt (1 - εS) / (3 * sMax * αMax)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hfrac : Real.sqrt (1 - εS) * ε / (3 * sMax * αMax) = ε * u := by dsimp [u]; ring
    have hsqrt_cube : (Real.sqrt (ε * u)) ^ 3 = ε ^ ((3 : ℝ) / 2) * u ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      exact Real.mul_rpow hε.le hu
    rw [hfrac, mul_pow, hsqrt_cube]
    field_simp [hα_pos.ne']
  linarith

/-! ### 2. Assumptions 2.2–2.3 and Theorem B.1 (`main.tex:1796-1902`) -/

section SparseHessianConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
  {P : Measure Ω} {cfg : GenericAlgConfig d} {κT LH fStar ε εS sMax δS δ₁ : ℝ} {N : ℕ}
  {μ : Measure (Matrix (Fin l) (Fin d) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : ℕ → MeasurableSpace Ω} {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
  {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}

/-- **Assumption 2.2 for sparse-Hessian R-ARC (Appendix B, `main.tex:1796`):** when `f` has
`L_H`-Lipschitz continuous Hessian (`L_H > 0`), R-ARC satisfies `SatisfiesSuccessBelowThreshold`
with `α_low = 2 * (1 - θ) / L_H` for `IsSparseHessianTrueIter`. -/
theorem IsRARCExecution.satisfiesSuccessBelowThreshold_sparseHessian
    (hexec : IsRARCExecution P cfg κT μ f ℱ S sHat x α)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) :
    SatisfiesSuccessBelowThreshold (firstOrderCrit f x)
      (fun k ω ↦ IsSparseHessianTrueIter f (x k ω) (S k ω) cfg.αMax ε εS sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      α ε (rarcAlphaLow cfg.θ LH) :=
  hexec.satisfiesSuccessBelowThreshold _ _ hLH hLH_pos

private lemma sparseHessianDecreaseFn_nonneg_mono_pos {θ αMax εS sMax : ℝ}
    (hθ : 0 < θ) (hαMax : 0 < αMax) (hεS1 : εS < 1) (hsMax : 0 < sMax) :
    (∀ z₁ z₂, 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ sparseHessianDecreaseFn θ αMax εS sMax z₁ z₂) ∧
      (∀ z₁ z₁' z₂ z₂', 0 < z₁ → z₁ ≤ z₁' → 0 < z₂ → z₂ ≤ z₂' →
        sparseHessianDecreaseFn θ αMax εS sMax z₁ z₂ ≤
          sparseHessianDecreaseFn θ αMax εS sMax z₁' z₂') ∧
      (∀ z₁ z₂, 0 < z₁ → 0 < z₂ → 0 < sparseHessianDecreaseFn θ αMax εS sMax z₁ z₂) := by
  have h1m : 0 < 1 - εS := sub_pos.mpr hεS1
  have hconst_pos : 0 < (Real.sqrt (1 - εS) / (3 * sMax * αMax)) ^ ((3 : ℝ) / 2) := by positivity
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun z₁ z₁' z₂ z₂' hz₁ hz₁' hz₂ hz₂' ↦ ?_,
    fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · rw [sparseHessianDecreaseFn_def]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hθ.le (sq_nonneg z₂))
      (Real.rpow_nonneg hz₁ _)) (by norm_num)) hconst_pos.le
  · rw [sparseHessianDecreaseFn_def, sparseHessianDecreaseFn_def]
    have hpow2 : z₂ ^ 2 ≤ z₂' ^ 2 := pow_le_pow_left₀ hz₂.le hz₂' 2
    have hrpow : z₁ ^ ((3 : ℝ) / 2) ≤ z₁' ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hz₁.le hz₁' (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hθ.le) hrpow (by positivity)
          (mul_nonneg hθ.le (sq_nonneg z₂')))
        (by norm_num))
      hconst_pos.le
  · rw [sparseHessianDecreaseFn_def]; positivity

/-- **Assumption 2.3 for sparse-Hessian R-ARC (`\label{tmp-2022-1-14-10}`, `main.tex:1857-1885`):**
for exact reduced-model minimization (`κ_T = 0`), R-ARC satisfies `SatisfiesModelDecrease` with
`sparseHessianDecreaseFn`. -/
theorem IsRARCExecution.satisfiesModelDecrease_sparseHessian
    (hexec : IsRARCExecution P cfg 0 μ f ℱ S sHat x α)
    (hf : ContDiff ℝ 2 f) (hε : 0 < ε) (hεS1 : εS < 1) (hsMax : 0 < sMax) :
    SatisfiesModelDecrease f (firstOrderCrit f x)
      (fun k ω ↦ IsSparseHessianTrueIter f (x k ω) (S k ω) cfg.αMax ε εS sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (sparseHessianDecreaseFn cfg.θ cfg.αMax εS sMax) ε := by
  obtain ⟨hnn, hmono, hpos⟩ :=
    sparseHessianDecreaseFn_nonneg_mono_pos cfg.hθ_pos cfg.hαMax_pos hεS1 hsMax
  rw [satisfiesModelDecrease_iff]
  exact ⟨hnn, hmono, hpos, fun k ω htrue hsucc _ ↦
    sparseHessianDecreaseFn_le_sub hf.contDiffAt cfg.hθ_pos hε hεS1 hsMax (hexec.hgen.α_pos k ω)
      (hexec.hgen.α_le_αMax k ω) (hexec.hstep k ω) hsucc htrue⟩

/-- **Sparse-Hessian first-order convergence of R-ARC (Theorem B.1, `main.tex:1889-1902`):**
under `κ_T = 0`, `L_H`-Lipschitz Hessian, and Assumption 2.1 for `IsSparseHessianTrueIter`,
R-ARC reaches `‖∇f(x_{k+1})‖ ≤ ε` within `N` iterations with probability at least
`1 - exp (-(δ₁² / 2) * (1 - δ_S) * N)`. Note that requiring `IsSparseHessianTrueIter` for all
`k ∈ ℕ` is jointly unsatisfiable when `f` is bounded below
(`not_satisfiesTrueProbAssumption_sparseHessian`); see
`measureReal_rarc_sparseHessianBeforeCrit_convergence` for the non-vacuous pre-criticality form. -/
theorem measureReal_rarc_sparseHessian_convergence [IsProbabilityMeasure P]
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hε : 0 < ε) (hεS1 : εS < 1) (hsMax : 0 < sMax)
    (hexec : IsRARCExecution P cfg 0 μ f ℱ S sHat x α)
    (hAA2 : SatisfiesTrueProbAssumption P ℱ
      (fun k ω ↦ IsSparseHessianTrueIter f (x k ω) (S k ω) cfg.αMax ε εS sMax) δS)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c δS δ₁)
    (hN :
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c δS δ₁ *
        ((f cfg.x₀ - fStar) / sparseHessianDecreaseFn cfg.θ cfg.αMax εS sMax ε
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) ε N ω} :=
  measureReal_reachesCriticalityBy_generic hexec.hgen hfStar hε hAA2
    (hexec.satisfiesSuccessBelowThreshold_sparseHessian hLH hLH_pos)
    (hexec.satisfiesModelDecrease_sparseHessian hf hε hεS1 hsMax)
    hexec.satisfiesMonotoneObjective hδ₁ hg_pos hN

/-- **Ekeland vacuity of unconditional `IsSparseHessianTrueIter` (`\label{def:true:CBGN:SparseHess}`
in Theorem B.1):** because `sparseHessianDecreaseFn_le_sub` enforces a fixed positive decrease on
every true successful step without assuming non-criticality, `SatisfiesTrueProbAssumption` for
`IsSparseHessianTrueIter` across all `k ∈ ℕ` is incompatible with `f` being bounded below and
`g(δ_S, δ₁) > 0`. -/
theorem not_satisfiesTrueProbAssumption_sparseHessian [IsProbabilityMeasure P]
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hε : 0 < ε) (hεS1 : εS < 1) (hsMax : 0 < sMax)
    (hexec : IsRARCExecution P cfg 0 μ f ℱ S sHat x α)
    (hAA2 : SatisfiesTrueProbAssumption P ℱ
      (fun k ω ↦ IsSparseHessianTrueIter f (x k ω) (S k ω) cfg.αMax ε εS sMax) δS)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c δS δ₁) : False := by
  let crit' : ℕ → Ω → ℝ := fun _ _ ↦ ε + 1
  obtain ⟨hnn, hmono, hpos⟩ :=
    sparseHessianDecreaseFn_nonneg_mono_pos cfg.hθ_pos cfg.hαMax_pos hεS1 hsMax
  have hAA4' : SatisfiesModelDecrease f crit'
      (fun k ω ↦ IsSparseHessianTrueIter f (x k ω) (S k ω) cfg.αMax ε εS sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (sparseHessianDecreaseFn cfg.θ cfg.αMax εS sMax) ε := by
    rw [satisfiesModelDecrease_iff]
    exact ⟨hnn, hmono, hpos, fun k ω htrue hsucc _ ↦
      sparseHessianDecreaseFn_le_sub hf.contDiffAt cfg.hθ_pos hε hεS1 hsMax (hexec.hgen.α_pos k ω)
        (hexec.hgen.α_le_αMax k ω) (hexec.hstep k ω) hsucc htrue⟩
  let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
  let rhs : ℝ := iterationPrefactor cfg.c δS δ₁ *
    ((f cfg.x₀ - fStar) / sparseHessianDecreaseFn cfg.θ cfg.αMax εS sMax ε
      (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ)))
  let M : ℕ := max 1 (Nat.ceil rhs)
  have hM_ge : rhs ≤ (M : ℝ) :=
    (Nat.le_ceil rhs).trans (by exact_mod_cast le_max_right 1 (Nat.ceil rhs))
  have hbound := measureReal_reachesCriticalityBy_generic hexec.hgen hfStar hε hAA2
    (hexec.satisfiesSuccessBelowThreshold crit' _ hLH hLH_pos)
    hAA4' hexec.satisfiesMonotoneObjective hδ₁ hg_pos hM_ge
  have hempty : {ω | ReachesCriticalityBy crit' ε M ω} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, reachesCriticalityBy_iff, mem_empty_iff_false, iff_false]
    rintro ⟨k, -, hle⟩; dsimp only [crit'] at hle; linarith
  rw [hempty, measureReal_empty] at hbound
  have hδS1 : δS < 1 := (satisfiesTrueProbAssumption_iff.mp hAA2).2.1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have harg_pos : 0 < (δ₁ ^ 2 / 2) * (1 - δS) * (M : ℝ) := by
    have h1m : 0 < 1 - δS := sub_pos.mpr hδS1
    positivity
  have hexp_lt : Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (M : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- **Assumption 2.3 for pre-criticality sparse-Hessian R-ARC:** restricting the gradient lower
bound in `\label{def:true:CBGN:SparseHess}` to non-critical iterates (`ε < ‖∇f(x_k)‖`, with
`ε < ‖∇f(x₀)‖`) preserves `SatisfiesModelDecrease` with `sparseHessianDecreaseFn`. -/
theorem IsRARCExecution.satisfiesModelDecrease_sparseHessianBeforeCrit
    (hexec : IsRARCExecution P cfg 0 μ f ℱ S sHat x α)
    (hf : ContDiff ℝ 2 f) (hε : 0 < ε) (hεS1 : εS < 1) (hsMax : 0 < sMax)
    (hx₀ : ε < ‖gradient f cfg.x₀‖) :
    SatisfiesModelDecrease f (firstOrderCrit f x)
      (fun k ω ↦ IsSparseHessianTrueIterBeforeCrit f (x k ω) (S k ω) cfg.αMax ε εS sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (sparseHessianDecreaseFn cfg.θ cfg.αMax εS sMax) ε := by
  obtain ⟨hnn, hmono, hpos⟩ :=
    sparseHessianDecreaseFn_nonneg_mono_pos cfg.hθ_pos cfg.hαMax_pos hεS1 hsMax
  rw [satisfiesModelDecrease_iff]
  refine ⟨hnn, hmono, hpos, fun k ω htrue hsucc hbef ↦ ?_⟩
  have hgrad_k : ε < ‖gradient f (x k ω)‖ := by
    cases k with
    | zero => rwa [hexec.hgen.hx_zero ω]
    | succ j =>
      have h := beforeCriticality_iff.mp hbef j (Nat.le_succ j)
      rwa [firstOrderCrit_apply] at h
  rw [isSparseHessianTrueIterBeforeCrit_iff] at htrue
  exact sparseHessianDecreaseFn_le_sub hf.contDiffAt cfg.hθ_pos hε hεS1 hsMax
    (hexec.hgen.α_pos k ω) (hexec.hgen.α_le_αMax k ω) (hexec.hstep k ω) hsucc
    (isSparseHessianTrueIter_iff.mpr ⟨htrue.1, htrue.2.1 hgrad_k, htrue.2.2⟩)

/-- **Repaired non-vacuous Theorem B.1 (`IsSparseHessianTrueIterBeforeCrit`):** when
`ε < ‖∇f(x₀)‖` and Assumption 2.1 holds for `IsSparseHessianTrueIterBeforeCrit`, R-ARC with
`κ_T = 0` reaches `‖∇f(x_{k+1})‖ ≤ ε` within `N` iterations with probability at least
`1 - exp (-(δ₁² / 2) * (1 - δ_S) * N)`. -/
theorem measureReal_rarc_sparseHessianBeforeCrit_convergence [IsProbabilityMeasure P]
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hε : 0 < ε) (hεS1 : εS < 1) (hsMax : 0 < sMax) (hx₀ : ε < ‖gradient f cfg.x₀‖)
    (hexec : IsRARCExecution P cfg 0 μ f ℱ S sHat x α)
    (hAA2 : SatisfiesTrueProbAssumption P ℱ
      (fun k ω ↦ IsSparseHessianTrueIterBeforeCrit f (x k ω) (S k ω) cfg.αMax ε εS sMax) δS)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c δS δ₁)
    (hN :
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c δS δ₁ *
        ((f cfg.x₀ - fStar) / sparseHessianDecreaseFn cfg.θ cfg.αMax εS sMax ε
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) ε N ω} :=
  measureReal_reachesCriticalityBy_generic hexec.hgen hfStar hε hAA2
    (hexec.satisfiesSuccessBelowThreshold _ _ hLH hLH_pos)
    (hexec.satisfiesModelDecrease_sparseHessianBeforeCrit hf hε hεS1 hsMax hx₀)
    hexec.satisfiesMonotoneObjective hδ₁ hg_pos hN

end SparseHessianConvergence

/-! ### 3. Joint non-vacuity witness for `measureReal_rarc_sparseHessianBeforeCrit_convergence` -/

private def cubicStep1D (a α : ℝ) : ℝ :=
  (α / 2) * (Real.sqrt ((1 / 4 : ℝ) ^ 2 + a / α) - 1 / 4)

private lemma cubicStep1D_props {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α) :
    0 ≤ cubicStep1D a α ∧ cubicStep1D a α ≤ a ∧
      (1 / α) * (cubicStep1D a α) ^ 2 + (1 / 4 : ℝ) * cubicStep1D a α = (1 / 4 : ℝ) * a := by
  have hrad : (1 / 4 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 + a / α := le_add_of_nonneg_right (by positivity)
  have hsqrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2 + a / α) := by
    calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2 + a / α) := Real.sqrt_le_sqrt hrad
  have hnonneg : 0 ≤ cubicStep1D a α := mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt_ge)
  have hquad :
      (1 / α) * (cubicStep1D a α) ^ 2 + (1 / 4 : ℝ) * cubicStep1D a α = (1 / 4 : ℝ) * a := by
    have hsq : Real.sqrt ((1 / 4 : ℝ) ^ 2 + a / α) ^ 2 = (1 / 4 : ℝ) ^ 2 + a / α :=
      Real.sq_sqrt (by positivity)
    dsimp only [cubicStep1D]
    have hexp :
        (1 / α) * ((α / 2) * (Real.sqrt ((1 / 4 : ℝ) ^ 2 + a / α) - 1 / 4)) ^ 2 +
          (1 / 4 : ℝ) * ((α / 2) * (Real.sqrt ((1 / 4 : ℝ) ^ 2 + a / α) - 1 / 4)) =
        (α / 4) * (Real.sqrt ((1 / 4 : ℝ) ^ 2 + a / α) ^ 2 - (1 / 4 : ℝ) ^ 2) := by
      field_simp [hα.ne']; ring
    rw [hexp, hsq]; field_simp [hα.ne']; ring
  refine ⟨hnonneg, ?_, hquad⟩
  nlinarith [sq_nonneg (cubicStep1D a α), div_pos one_pos hα]

/-- Joint non-vacuity witness for `measureReal_rarc_sparseHessianBeforeCrit_convergence` on a
strictly moving exact-subproblem (`κ_T = 0`) R-ARC trajectory starting outside criticality
(`‖∇f(x₀)‖ = 4 > 1 = ε`) for `f(y) = ‖y‖² / 8`. -/
theorem exists_nontrivial_sparseHessianBeforeCrit_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (cfg : GenericAlgConfig 1) (μ : Measure (Matrix (Fin 1) (Fin 1) ℝ))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (ℱ : ℕ → MeasurableSpace Ω)
      (S : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ)
      (sHat : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (α : ℕ → Ω → ℝ) (N : ℕ),
      ContDiff ℝ 2 f ∧ (∀ y, (0 : ℝ) ≤ f y) ∧ TauCeti.HasLipschitzHessian 1 f ∧
        (1 : ℝ) < ‖gradient f cfg.x₀‖ ∧
        IsRARCExecution P cfg 0 μ f ℱ S sHat x α ∧
        SatisfiesTrueProbAssumption P ℱ
          (fun k ω ↦ IsSparseHessianTrueIterBeforeCrit f (x k ω) (S k ω) cfg.αMax 1 (1 / 2) 1)
          (1 / 16) ∧
        0 < iterationPrefactor cfg.c (1 / 16 : ℝ) (1 / 10) ∧
        1 - Real.exp (-((1 / 10 : ℝ) ^ 2 / 2) * (1 - (1 / 16 : ℝ)) * (N : ℝ)) ≤
          P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) 1 N ω} := by
  let cfg : GenericAlgConfig 1 :=
    { γ₁ := 1 / 2, c := 1, θ := 1 / 2, αMax := 1, p := 1,
      x₀ := WithLp.toLp 2 (fun _ : Fin 1 ↦ (16 : ℝ)),
      hγ₁_pos := by norm_num, hγ₁_lt_one := by norm_num, hc_pos := le_rfl,
      hθ_pos := by norm_num, hθ_lt_one := by norm_num, hαMax_pos := by norm_num, hp_pos := le_rfl }
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 4 : ℝ) * (‖y‖ ^ 2 / 2)
  have hf_cd : ContDiff ℝ 2 f := ((contDiff_norm_sq ℝ).div_const 2).const_smul (1 / 4 : ℝ)
  have hgrad_f : ∀ y, gradient f y = (1 / 4 : ℝ) • y := fun y ↦ by
    have hhalf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)
        (toDual ℝ (EuclideanSpace ℝ (Fin 1)) y) y := by
      have h1 := TauCeti.gradient_half_norm_sq y
      have h2 := ((contDiff_norm_sq ℝ).div_const 2).differentiable two_ne_zero y
      simpa [h1] using hasGradientAt_iff_hasFDerivAt.mp h2.hasGradientAt
    have hmul : HasFDerivAt f (toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((1 / 4 : ℝ) • y)) y := by
      simpa [f, map_smul] using hhalf.const_mul (1 / 4 : ℝ)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hmul).gradient
  have hhess_op : ∀ y, TauCeti.hessianOperator f y =
      (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun y ↦ by
    rw [← TauCeti.fderiv_gradient, show gradient f = fun z ↦ (1 / 4 : ℝ) • z from funext hgrad_f]
    exact (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt).fderiv
  have hhess_mat :
      ∀ y, hessianMatrix f y = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun y ↦ by
    apply (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).injective
    change Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (hessianMatrix f y) =
      Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) ((1 / 4 : ℝ) • 1)
    rw [toEuclideanCLM_hessianMatrix, hhess_op y, map_smul, map_one]
    rfl
  have hf_lh : TauCeti.HasLipschitzHessian 1 f := by
    rw [TauCeti.hasLipschitzHessian_iff]
    refine ⟨zero_le_one, hf_cd.differentiable two_ne_zero, ?_, fun y₁ y₂ ↦ ?_⟩
    · rw [show gradient f = fun z ↦ (1 / 4 : ℝ) • z from funext hgrad_f]
      exact ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).differentiable
    · rw [hhess_op y₁, hhess_op y₂, sub_self, norm_zero]
      positivity
  let αSeq : ℕ → ℝ := fun k ↦ Nat.rec cfg.α₀ (fun _ prev ↦ min cfg.αMax (cfg.γ₂ * prev)) k
  have hα_pos : ∀ k, 0 < αSeq k := fun k ↦ by
    induction k with
    | zero => exact cfg.α₀_pos
    | succ k ih => exact lt_min cfg.hαMax_pos (mul_pos cfg.γ₂_pos ih)
  let aSeq : ℕ → ℝ := fun k ↦ Nat.rec (16 : ℝ) (fun j prev ↦ prev - cubicStep1D prev (αSeq j)) k
  have ha_nn : ∀ k, 0 ≤ aSeq k := fun k ↦ by
    induction k with
    | zero => dsimp [aSeq]; norm_num
    | succ k ih =>
      have h := (cubicStep1D_props ih (hα_pos k)).2.1
      change 0 ≤ aSeq k - cubicStep1D (aSeq k) (αSeq k); linarith
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun k _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ aSeq k)
  let sHat : ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun k _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -cubicStep1D (aSeq k) (αSeq k))
  let S : ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let ℱ : ℕ → MeasurableSpace Unit := fun _ ↦ ⊤
  have h1_lin : ∀ v : EuclideanSpace ℝ (Fin 1),
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have h1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    have hconst := pi_norm_const (ι := Fin 1) (1 : ℝ)
    simp [hconst]
  have hstep_ok : ∀ k (ω : Unit),
      IsRARCFirstOrderStep f (x k ω) (S k ω) (αSeq k) 0 (sHat k ω) ∧
        IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω) := fun k ω ↦ by
    obtain ⟨hs_nn, _, hs_quad⟩ := cubicStep1D_props (ha_nn k) (hα_pos k)
    set t := cubicStep1D (aSeq k) (αSeq k)
    have hnorm_s : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin (sHat k ω)‖ = t := by
      rw [Matrix.transpose_one, h1_lin, EuclideanSpace.norm_eq]
      simp [sHat, t, Real.sqrt_sq hs_nn]
    have hq_eq : cubicTaylorModel f (x k ω) 1 (sHat k ω) = f (x k ω + sHat k ω) := by
      rw [cubicTaylorModel_def, h1_lin, hgrad_f, hhess_mat, Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one, map_smul, LinearMap.smul_apply, h1_lin, PiLp.inner_apply,
        PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [f, x, sHat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.add_apply,
        PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      ring
    have hm_le : cubicRegModel f (x k ω) (1 : Matrix (Fin 1) (Fin 1) ℝ) (αSeq k) (sHat k ω) ≤
        cubicRegModel f (x k ω) (1 : Matrix (Fin 1) (Fin 1) ℝ) (αSeq k) 0 := by
      rw [cubicRegModel_zero, cubicRegModel_def, hq_eq, hnorm_s]
      have hdiff : f (x k ω + sHat k ω) - f (x k ω) =
          -(1 / 4 : ℝ) * aSeq k * t + (1 / 8 : ℝ) * t ^ 2 := by
        simp only [f, x, sHat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.add_apply,
          Real.norm_eq_abs, sq_abs]
        ring
      have hcub : (1 / (3 * αSeq k)) * t ^ 3 = (1 / 3 : ℝ) * ((1 / αSeq k) * t ^ 2) * t := by ring
      nlinarith [sq_nonneg t, mul_nonneg (div_pos one_pos (hα_pos k)).le (pow_nonneg hs_nn 3)]
    have hg0 : gradient (cubicRegModel f (x k ω) 1 (αSeq k)) (sHat k ω) = 0 := by
      rw [gradient_cubicRegModel hf_cd.contDiffAt, cubicRegModelGradVec_def, hnorm_s, h1_lin,
        hgrad_f, hhess_mat, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one,
        map_smul, LinearMap.smul_apply, h1_lin]
      ext i
      simp only [x, sHat, t, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      linarith
    refine ⟨isRARCFirstOrderStep_iff.mpr ⟨hm_le, by rw [hg0, norm_zero, zero_mul]⟩, ?_⟩
    rw [isRARCSuccessful_iff, cubicTaylorModel_zero, Matrix.transpose_one, h1_lin, hq_eq]
    have hnn : 0 ≤ f (x k ω) - f (x k ω + sHat k ω) := by
      rw [cubicRegModel_zero, cubicRegModel_def, hq_eq, hnorm_s] at hm_le
      nlinarith [div_pos one_pos (mul_pos three_pos (hα_pos k)), pow_nonneg hs_nn 3]
    dsimp only [cfg]; linarith
  have hexec : IsRARCExecution (Measure.dirac ()) cfg 0
      (Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ)) f ℱ S sHat x (fun k _ ↦ αSeq k) :=
    { hκT_nonneg := le_rfl
      hS_meas := fun _ ↦ measurable_const, hsHat_meas := fun _ ↦ measurable_const
      hS_law := fun _ ↦ ⟨aemeasurable_const, by simp [S]⟩
      hS_indep := fun k ↦ by
        rw [ProbabilityTheory.Indep_iff]
        rintro s t _ ⟨u, _, rfl⟩
        by_cases h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ u
        · have : S k ⁻¹' u = Set.univ := by ext _; simp [S, h1]
          rw [this, Set.inter_univ, measure_univ, mul_one]
        · have : S k ⁻¹' u = ∅ := by ext _; simp [S, h1]
          rw [this, Set.inter_empty, measure_empty, mul_zero]
      hstep := fun k ω ↦ (hstep_ok k ω).1
      hgen :=
        { hℱ_mono := fun _ ↦ le_rfl, hℱ_le := fun _ ↦ le_rfl
          hx_meas := fun _ ↦ measurable_const, hα_meas := fun _ ↦ measurable_const
          hs_meas := fun k ↦ by
            have hconst : (fun ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) =
                fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -cubicStep1D (aSeq k) (αSeq k)) := by
              funext ω; simp [S, sHat, Matrix.transpose_one]
            rw [hconst]; exact measurable_const
          hsucc_meas := fun _ ↦ trivial
          hx_zero := fun _ ↦ rfl, hα_zero := fun _ ↦ rfl
          hx_succ := fun k ω ↦ ⟨fun _ ↦ by
            ext i; simp [x, sHat, aSeq, S, Matrix.transpose_one, sub_eq_add_neg],
            fun h ↦ (h (hstep_ok k ω).2).elim⟩
          hα_succ := fun k ω ↦ ⟨fun _ ↦ rfl, fun h ↦ (h (hstep_ok k ω).2).elim⟩ } }
  have hAA2 : SatisfiesTrueProbAssumption (Measure.dirac ()) ℱ
      (fun k ω ↦ IsSparseHessianTrueIterBeforeCrit f (x k ω) (S k ω) cfg.αMax 1 (1 / 2) 1)
      (1 / 16) := by
    rw [satisfiesTrueProbAssumption_iff]
    refine ⟨by norm_num, by norm_num, fun _ ↦ trivial, fun k ↦ ?_⟩
    have htrue_all :
        ∀ ω, IsSparseHessianTrueIterBeforeCrit f (x k ω) (S k ω) cfg.αMax 1 (1 / 2) 1 :=
      fun ω ↦ by
        rw [isSparseHessianTrueIterBeforeCrit_iff]
        refine ⟨?_, fun hgt ↦ ?_, by simp [S, h1_norm]⟩
        · rw [show S k ω * hessianMatrix f (x k ω) =
                (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by simp [S, hhess_mat],
            norm_smul, Real.norm_of_nonneg (by norm_num), h1_norm, mul_one, sparseHessianConst_def,
            Real.sqrt_one, mul_one]
          have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 1 / 2) := by
            calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
                  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt (1 - 1 / 2) := Real.sqrt_le_sqrt (by norm_num)
          calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (4 * Real.sqrt (1 - 1 / 2) * 1 / (3 * cfg.αMax)) :=
                Real.sqrt_le_sqrt (by dsimp only [cfg]; linarith)
        · rw [show S k ω = 1 from rfl, h1_lin]
          nlinarith
    have hind : trueIndicator (fun k ω ↦ IsSparseHessianTrueIterBeforeCrit f (x k ω) (S k ω)
        cfg.αMax 1 (1 / 2) 1) k = fun _ ↦ (1 : ℝ) :=
      funext fun ω ↦ trueIndicator_of_true (htrue_all ω)
    rw [hind, condExp_const le_rfl]
    exact Eventually.of_forall fun _ ↦ by norm_num
  have hx₀_gt : (1 : ℝ) < ‖gradient f cfg.x₀‖ := by
    rw [hgrad_f, norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.norm_eq]
    simp [cfg]; norm_num
  have hg_pos : 0 < iterationPrefactor cfg.c (1 / 16 : ℝ) (1 / 10) := by
    rw [iterationPrefactor_pos_iff]; dsimp only [cfg]; norm_num
  let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ 1)
  let N : ℕ := Nat.ceil (iterationPrefactor cfg.c (1 / 16 : ℝ) (1 / 10) *
    ((f cfg.x₀ - 0) / sparseHessianDecreaseFn cfg.θ cfg.αMax (1 / 2) 1 1
      (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))))
  have hconv := measureReal_rarc_sparseHessianBeforeCrit_convergence hf_cd
    (fun y ↦ by dsimp [f]; positivity) hf_lh one_pos one_pos (by norm_num) one_pos hx₀_gt hexec
    hAA2 (by norm_num) hg_pos (Nat.le_ceil _)
  exact ⟨Unit, inferInstance, Measure.dirac (), inferInstance, cfg,
    Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ), f, ℱ, S, sHat, x, fun k _ ↦ αSeq k, N,
    hf_cd, fun y ↦ by dsimp [f]; positivity, hf_lh, hx₀_gt, hexec, hAA2, hg_pos, hconv⟩

/-! ### 4. Positive-probability zero-sketching for row-sparse Hessians (Remark B.1) -/

/-- **Remark B.1 (`main.tex:1904-1906`):** if `S` is an `l × d` scaled row-sampling matrix
(`IsScaledSamplingLaw S P`) and all nonzero rows of `H : Matrix (Fin d) (Fin d) ℝ` are contained
in a proper subset `I : Finset (Fin d)` (`I.card < d`), then `S ω * H = 0` holds with strictly
positive probability at least `((d - I.card) / d) ^ l > 0`. -/
theorem measureReal_scaledSampling_mul_eq_zero_pos {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : IsScaledSamplingLaw S P) {H : Matrix (Fin d) (Fin d) ℝ} {I : Finset (Fin d)}
    (hH : ∀ j : Fin d, j ∉ I → ∀ k : Fin d, H j k = 0) (hI : I.card < d) :
    0 < ((d - I.card : ℝ) / (d : ℝ)) ^ l ∧
      ((d - I.card : ℝ) / (d : ℝ)) ^ l ≤ P.real {ω | S ω * H = 0} := by
  obtain ⟨hl1, hd1, idx, hidx_meas, hidx_indep, hidx_prob, hS_eq⟩ := isScaledSamplingLaw_iff.mp hS
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (d : ℝ) - (I.card : ℝ) := sub_pos.mpr (by exact_mod_cast hI)
  refine ⟨by positivity, ?_⟩
  let T : Set (Fin d) := (I : Set (Fin d))ᶜ
  have hT_meas : MeasurableSet T := MeasurableSet.of_discrete
  have hsub : (⋂ i ∈ (Finset.univ : Finset (Fin l)), idx i ⁻¹' T) ⊆ {ω | S ω * H = 0} := by
    intro ω hω
    ext i k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hS_eq ω i j]
    by_cases hj : j = idx i ω
    · subst hj
      have hni : idx i ω ∉ I := by
        have := mem_iInter₂.mp hω i (Finset.mem_univ i)
        simpa [T] using this
      rw [hH (idx i ω) hni k, mul_zero]
    · simp [hj]
  have hrow_prob : ∀ i : Fin l, P.real (idx i ⁻¹' T) = ((d : ℝ) - (I.card : ℝ)) / (d : ℝ) := by
    intro i
    have hunion : idx i ⁻¹' T = ⋃ j ∈ Iᶜ, {ω | idx i ω = j} := by
      ext ω; simp [T]
    have hdisj : Set.PairwiseDisjoint ((Iᶜ : Finset (Fin d)) : Set (Fin d))
        (fun j ↦ {ω | idx i ω = j}) := by
      intro j₁ _ j₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas_j : ∀ j ∈ Iᶜ, MeasurableSet {ω | idx i ω = j} := fun j _ ↦
      hidx_meas i (MeasurableSet.singleton j)
    rw [hunion, measureReal_biUnion_finset hdisj hmeas_j]
    calc ∑ j ∈ Iᶜ, P.real {ω | idx i ω = j}
        = ∑ _j ∈ Iᶜ, (d : ℝ)⁻¹ := Finset.sum_congr rfl fun j _ ↦ hidx_prob i j
      _ = (Iᶜ.card : ℝ) * (d : ℝ)⁻¹ := by simp
      _ = ((d : ℝ) - (I.card : ℝ)) / (d : ℝ) := by
          rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hI.le, div_eq_mul_inv]
  have hinter_meas : P (⋂ i ∈ (Finset.univ : Finset (Fin l)), idx i ⁻¹' T) =
      ∏ i ∈ (Finset.univ : Finset (Fin l)), P (idx i ⁻¹' T) :=
    hidx_indep.meas_biInter (S := Finset.univ) (fun i _ ↦ ⟨T, hT_meas, rfl⟩)
  have hinter_real : P.real (⋂ i ∈ (Finset.univ : Finset (Fin l)), idx i ⁻¹' T) =
      ((d - I.card : ℝ) / (d : ℝ)) ^ l := by
    rw [measureReal_def, hinter_meas, ENNReal.toReal_prod]
    calc ∏ i : Fin l, (P (idx i ⁻¹' T)).toReal
        = ∏ _i : Fin l, ((d - I.card : ℝ) / (d : ℝ)) :=
          Finset.prod_congr rfl fun i _ ↦ by simpa [measureReal_def] using hrow_prob i
      _ = ((d - I.card : ℝ) / (d : ℝ)) ^ l := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hinter_real]
  exact measureReal_mono hsub

end Papers.arxiv_2501_09734
