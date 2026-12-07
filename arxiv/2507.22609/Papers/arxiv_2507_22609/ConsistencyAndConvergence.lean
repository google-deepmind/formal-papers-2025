module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pezzella, "A Structure-Preserving
   Rational Integrator for the Replicator Dynamics on the Probability Simplex",
   arXiv:2507.22609, https://arxiv.org/abs/2507.22609, DOI:
   https://doi.org/10.1016/j.cnsns.2025.109425. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22609.RationalIntegrator

import PaperLib.Analysis.ODE.RosenbrockLinearization

/-!
# Local Error Analysis, Second-Order Consistency, and Quadratic Convergence

Rigorous error analysis for the two-stage normalized rational integrator on the probability simplex:

1. **Local truncation error and trajectory Taylor expansions**:
   defines `Papers.arxiv_2507_22609.localTruncError`, computes the exact second time derivative
   `Papers.arxiv_2507_22609.replicatorSecondDeriv` along replicator trajectories together with
   its vanishing coordinate sum along `ODE.massSimplex (Fin N) 1`, and establishes uniform first-
   and second-order trajectory Taylor remainders using
   `ODE.norm_sub_taylorSum_le_of_hasDerivAt`.
2. **Second-order consistency**:
   expands the half-stage predictor `Papers.arxiv_2507_22609.rationalHalfStage` to `O(h²)`,
   lifts excess-fitness evaluations via convexity of `ODE.massSimplex (Fin N) 1` and Lipschitz
   continuity of `fderiv ℝ (fun y ↦ replicatorExcess f y i)`, shows the full-step normalization
   factor equals `1 + O(h³)`, and establishes uniform `O(h³)` and `𝓝[>] 0` asymptotic local
   truncation error bounds (clarifying the stage-evaluation point in `eq_tmp_1` of
   `arXiv:2507.22609v1`).
3. **Global quadratic convergence on nonuniform meshes**:
   combines the uniform `O(h³)` local error bound with uniform `(1 + h * Λ)`-Lipschitz stability
   of `Papers.arxiv_2507_22609.rationalStep` and
   `Papers.arxiv_2507_22609.nonuniform_discrete_gronwall_cube` to establish `O(h²)` global
   convergence (`h = max_{i < M} h_i`) uniformly in the mesh and initial simplex state.

## Main declarations

- `Papers.arxiv_2507_22609.localTruncError`, `Papers.arxiv_2507_22609.replicatorSecondDeriv`:
  local truncation error and second-order autonomous vector-field derivative.
- `Papers.arxiv_2507_22609.replicatorSol_taylor_order1`,
  `Papers.arxiv_2507_22609.replicatorSol_taylor_order2`: uniform first- and second-order
  trajectory Taylor estimates.
- `Papers.arxiv_2507_22609.localTruncError_uniform_bound`,
  `Papers.arxiv_2507_22609.localTruncError_isBigO`: second-order consistency (uniform and
  asymptotic).
- `Papers.arxiv_2507_22609.norm_sol_sub_rationalIterate_le`,
  `Papers.arxiv_2507_22609.sup_norm_sol_sub_rationalIterate_le`: global second-order convergence
  on nonuniform meshes.

## Source correspondence

- Paper: `arXiv:2507.22609v1` (Section 4, consistency and convergence).
- Local truncation error `\label{eq:Local_Error}` and half-stage predictor `\label{eq:eta}`:
  `Papers.arxiv_2507_22609.localTruncError`, `Papers.arxiv_2507_22609.rationalHalfStage`.
- Predictor expansion `\label{eq:temp_1}`:
  `Papers.arxiv_2507_22609.norm_rationalHalfStage_sub_taylor1_le`.
- Normalization factor accuracy `\label{eq:Normal_ordine_3}`:
  `Papers.arxiv_2507_22609.norm_rationalStep_sub_taylor2_le`.
- Second-order consistency Theorem `\label{thm:Consistency}`:
  `Papers.arxiv_2507_22609.localTruncError_uniform_bound`,
  `Papers.arxiv_2507_22609.localTruncError_isBigO`.
- Global quadratic convergence Theorem `\label{thm:Convergence}`:
  `Papers.arxiv_2507_22609.norm_sol_sub_rationalIterate_le`,
  `Papers.arxiv_2507_22609.sup_norm_sol_sub_rationalIterate_le`.

## Formalization Notes

In the compiled proof of `thm:Consistency` (`arXiv:2507.22609v1`, `main.tex` line 410, `eq_tmp_1`),
the intermediate display evaluates excess fitness at `x(t_n)` instead of the half-stage predictor
`\eta(x(t_n))`, which introduces an uncanceled `O(h_n²)` derivative term
`-(h_n² / 2) * x_i(t_n) * (DF_i(x(t_n)) · x'(t_n))`. The consistency statement `thm:Consistency`
itself remains true; the formalization evaluates at `rationalHalfStage f h (x t)` as in
`\label{eq:Local_Error}`.
-/

@[expose] public section

namespace Papers.arxiv_2507_22609

open Asymptotics Filter Metric Set Topology
open scoped BigOperators ContDiff NNReal Topology

/-! ## 1. Local Truncation Error and Autonomous Trajectory Taylor Expansions -/

section TaylorAndLocalError

/-- Local truncation error `δ(h; t + h) = x(t + h) - rationalStep f h (x t)` from
`(eq:Local_Error)`. -/
noncomputable def localTruncError {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (t h : ℝ) : EuclideanSpace ℝ (Fin N) :=
  x (t + h) - rationalStep f h (x t)

/-- Defining equality for `Papers.arxiv_2507_22609.localTruncError`. -/
theorem localTruncError_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (t h : ℝ) :
    localTruncError f x t h = x (t + h) - rationalStep f h (x t) := rfl

/-- Coordinatewise formula for `Papers.arxiv_2507_22609.localTruncError`. -/
@[simp, grind =]
theorem localTruncError_apply {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (t h : ℝ) (i : Fin N) :
    localTruncError f x t h i = x (t + h) i - rationalStep f h (x t) i := rfl

/-- Evaluation of `Papers.arxiv_2507_22609.localTruncError` at the mesh transition
`t_n ↦ t_{n+1} = t_n + h_n`. -/
theorem localTruncError_eq_grid {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ) (n : ℕ) :
    localTruncError f x (timeGrid hSeq n) (hSeq n) =
      x (timeGrid hSeq (n + 1)) - rationalStep f (hSeq n) (x (timeGrid hSeq n)) := by
  simp [localTruncError_def, timeGrid_succ]

/-- Vanishing of `Papers.arxiv_2507_22609.localTruncError` at `h = 0` on
`ODE.massSimplex (Fin N) 1`. -/
@[simp]
theorem localTruncError_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (hxt : x t ∈ ODE.massSimplex (Fin N) 1) :
    localTruncError f x t 0 = 0 := by
  simp [localTruncError_def, rationalStep_zero f hxt]

/-- Second autonomous time derivative `D(replicatorField f)(ξ)(replicatorField f ξ)`. -/
noncomputable def replicatorSecondDeriv {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ (replicatorField f) ξ (replicatorField f ξ)

/-- Defining equality for `Papers.arxiv_2507_22609.replicatorSecondDeriv`. -/
theorem replicatorSecondDeriv_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : EuclideanSpace ℝ (Fin N)) :
    replicatorSecondDeriv f ξ = fderiv ℝ (replicatorField f) ξ (replicatorField f ξ) := rfl

/-- Coordinatewise formula for `Papers.arxiv_2507_22609.replicatorSecondDeriv`:
`(D v(ξ)(v(ξ)))_i = ξ_i * F_i(ξ)² + ξ_i * D F_i(ξ)(v(ξ))` when `f` is `C¹` at `ξ`. -/
theorem replicatorSecondDeriv_apply {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ξ : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 1 f ξ) (i : Fin N) :
    replicatorSecondDeriv f ξ i =
      ξ i * replicatorExcess f ξ i ^ 2 +
        ξ i * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ) := by
  let Fᵢ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ replicatorExcess f y i
  have hF_c1 : ContDiffAt ℝ 1 Fᵢ ξ :=
    contDiffAt_pi.mp (contDiffAt_replicatorExcess hf) i
  have hF_diff : DifferentiableAt ℝ Fᵢ ξ := hF_c1.differentiableAt one_ne_zero
  have hF_fd : HasFDerivAt Fᵢ (fderiv ℝ Fᵢ ξ) ξ := hF_diff.hasFDerivAt
  have hproj_fd :
      HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.proj (𝕜 := ℝ) i) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hmul_fd :
      HasFDerivAt (fun y ↦ y i * Fᵢ y)
        (ξ i • fderiv ℝ Fᵢ ξ + Fᵢ ξ • (EuclideanSpace.proj (𝕜 := ℝ) i)) ξ :=
    hproj_fd.mul hF_fd
  have hv_c1 : ContDiffAt ℝ 1 (replicatorField f) ξ := contDiffAt_replicatorField hf
  have hv_fd : HasFDerivAt (replicatorField f) (fderiv ℝ (replicatorField f) ξ) ξ :=
    (hv_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp_fd :
      HasFDerivAt (fun y ↦ replicatorField f y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (replicatorField f) ξ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp ξ hv_fd
  have hfun_eq : (fun y ↦ replicatorField f y i) = (fun y ↦ y i * Fᵢ y) := rfl
  rw [hfun_eq] at hcomp_fd
  have huniq := hcomp_fd.unique hmul_fd
  have happ := ContinuousLinearMap.ext_iff.mp huniq (replicatorField f ξ)
  change replicatorSecondDeriv f ξ i = _
  dsimp [replicatorSecondDeriv]
  rw [show fderiv ℝ (replicatorField f) ξ (replicatorField f ξ) i =
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (replicatorField f) ξ))
        (replicatorField f ξ) from rfl]
  rw [happ, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  change ξ i * fderiv ℝ Fᵢ ξ (replicatorField f ξ) +
      Fᵢ ξ * (EuclideanSpace.proj (𝕜 := ℝ) i) (replicatorField f ξ) =
    ξ i * replicatorExcess f ξ i ^ 2 +
      ξ i * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ)
  have hproj_v :
      (EuclideanSpace.proj (𝕜 := ℝ) i) (replicatorField f ξ) = replicatorField f ξ i := rfl
  rw [hproj_v, replicatorField_apply]
  dsimp [Fᵢ]
  ring

/-- Vanishing coordinate sum `∑ i, replicatorSecondDeriv f ξ i = 0` at any simplex state
`ξ ∈ ODE.massSimplex (Fin N) 1` when `f` is `C¹` at `ξ`. -/
theorem sum_replicatorSecondDeriv_eq_zero {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ ODE.massSimplex (Fin N) 1)
    (hf : ContDiffAt ℝ 1 f ξ) :
    ∑ i : Fin N, replicatorSecondDeriv f ξ i = 0 := by
  let S₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 1 - ∑ j : Fin N, y j
  let S₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ∑ k : Fin N, y k * f y k
  have hS₁_fd :
      HasFDerivAt S₁ (-∑ j : Fin N, EuclideanSpace.proj (𝕜 := ℝ) j) ξ := by
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ j : Fin N, y j)
        (∑ j : Fin N, EuclideanSpace.proj (𝕜 := ℝ) j) ξ :=
      HasFDerivAt.fun_sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    simpa only [S₁, zero_sub] using (hasFDerivAt_const (1 : ℝ) ξ).fun_sub hsum
  have hS₂_c1 : ContDiffAt ℝ 1 S₂ ξ := by
    refine ContDiffAt.sum fun k _ ↦ ?_
    have hpk : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ y k) ξ := by
      change ContDiffAt ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) k) ξ
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
    have hfk : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ f y k) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp ξ hf
    exact hpk.mul hfk
  have hS₂_fd : HasFDerivAt S₂ (fderiv ℝ S₂ ξ) ξ :=
    (hS₂_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hS_prod : HasFDerivAt (fun y ↦ S₁ y * S₂ y)
      (S₁ ξ • fderiv ℝ S₂ ξ + S₂ ξ • (-∑ j : Fin N, EuclideanSpace.proj (𝕜 := ℝ) j)) ξ :=
    hS₁_fd.mul hS₂_fd
  have hsum_v : (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, replicatorField f y i) =
      fun y ↦ S₁ y * S₂ y := by
    ext y
    simp only [S₁, S₂, replicatorField_apply, replicatorExcess_def, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hv_c1 : ContDiffAt ℝ 1 (replicatorField f) ξ := contDiffAt_replicatorField hf
  have hv_fd : HasFDerivAt (replicatorField f) (fderiv ℝ (replicatorField f) ξ) ξ :=
    (hv_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hsum_v_fd : HasFDerivAt (fun y ↦ ∑ i : Fin N, replicatorField f y i)
      (∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (replicatorField f) ξ)) ξ :=
    HasFDerivAt.fun_sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp ξ hv_fd
  rw [hsum_v] at hsum_v_fd
  have huniq := hsum_v_fd.unique hS_prod
  have happ := ContinuousLinearMap.ext_iff.mp huniq (replicatorField f ξ)
  have hS₁_zero : S₁ ξ = 0 := by simp [S₁, hξ.2]
  have hsum_v_zero : ∑ j : Fin N, replicatorField f ξ j = 0 :=
    sum_replicatorField_eq_zero f hξ.2
  have hsum_lhs :
      (∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (replicatorField f) ξ))
        (replicatorField f ξ) =
        ∑ i : Fin N, fderiv ℝ (replicatorField f) ξ (replicatorField f ξ) i := by
    simp only [sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hsum_rhs :
      (S₁ ξ • fderiv ℝ S₂ ξ + S₂ ξ • (-∑ j : Fin N, EuclideanSpace.proj (𝕜 := ℝ) j))
        (replicatorField f ξ) = 0 := by
    rw [add_apply, smul_apply, smul_apply, neg_apply, sum_apply, smul_eq_mul, smul_eq_mul,
      hS₁_zero, zero_mul, zero_add]
    have hsum_proj :
        ∑ j : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) j) (replicatorField f ξ) = 0 := by
      simpa using hsum_v_zero
    rw [hsum_proj, neg_zero, mul_zero]
  dsimp [replicatorSecondDeriv]
  calc ∑ i : Fin N, fderiv ℝ (replicatorField f) ξ (replicatorField f ξ) i
      = (∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (replicatorField f) ξ))
          (replicatorField f ξ) := hsum_lhs.symm
    _ = (S₁ ξ • fderiv ℝ S₂ ξ + S₂ ξ • (-∑ j : Fin N, EuclideanSpace.proj (𝕜 := ℝ) j))
          (replicatorField f ξ) := happ
    _ = 0 := hsum_rhs

/-- **Uniform first-order Taylor expansion** along any continuous-time replicator trajectory on
`[0, ∞)` under `C¹` fitness regularity: `∃ C ≥ 0, ∀ t ≥ 0, ∀ h ≥ 0, ∀ x, ... →`
`‖x (t + h) - (x t + h • replicatorField f (x t))‖ ≤ C * h²`. -/
theorem replicatorSol_taylor_order1 {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) :
    ∃ C ≥ 0, ∀ t ≥ 0, ∀ h ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ‖x (t + h) - (x t + h • replicatorField f (x t))‖ ≤ C * h ^ 2 := by
  obtain ⟨U, hU_open, hΔU, hfU⟩ := exists_open_contDiffOn_of_contDiffAt_massSimplex hf
  have hv₁U : ContDiffOn ℝ 1 (replicatorField f) U := contDiffOn_replicatorField hfU
  have hv₂_cont : ContinuousOn (replicatorSecondDeriv f) U := by
    have hfd : ContDiffOn ℝ 0 (fderiv ℝ (replicatorField f)) U :=
      hv₁U.fderiv_of_isOpen hU_open le_rfl
    have hv₀ : ContDiffOn ℝ 0 (replicatorField f) U := hv₁U.of_le (by simp)
    exact (hfd.clm_apply hv₀).continuousOn
  obtain ⟨M₂, hM₂⟩ := (ODE.isCompact_massSimplex (Fin N) 1).bddAbove_image
    (hv₂_cont.mono hΔU).norm
  let C₂ : ℝ := max M₂ 0 / 2
  refine ⟨C₂, by positivity, fun t ht h hh x hx ↦ ?_⟩
  let γ : ℕ → ℝ → EuclideanSpace ℝ (Fin N)
    | 0 => fun s ↦ x (t + s)
    | 1 => fun s ↦ replicatorField f (x (t + s))
    | _ + 2 => fun s ↦ replicatorSecondDeriv f (x (t + s))
  have hx_shift : ∀ s ∈ uIcc (0 : ℝ) h, t + s ∈ Ici (0 : ℝ) := fun s hs ↦ by
    rw [uIcc_of_le hh] at hs
    exact add_nonneg ht hs.1
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦
    (hx s hs).2.continuousAt.continuousWithinAt
  have hderiv : ∀ j < 2, ∀ s ∈ uIcc (0 : ℝ) h, HasDerivAt (γ j) (γ (j + 1) s) s := by
    intro j hj s hs
    have hts : t + s ∈ Ici (0 : ℝ) := hx_shift s hs
    have hshift : HasDerivAt (fun r : ℝ ↦ t + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t
    have hxs : HasDerivAt (fun r : ℝ ↦ x (t + r)) (replicatorField f (x (t + s))) s :=
      ((hx (t + s) hts).2.scomp s hshift).congr_deriv (one_smul ℝ _)
    match j with
    | 0 => exact hxs
    | 1 =>
      have hv_diff : DifferentiableAt ℝ (replicatorField f) (x (t + s)) :=
        (hv₁U.differentiableOn one_ne_zero (x (t + s)) (hΔU (hx (t + s) hts).1)).differentiableAt
          (hU_open.mem_nhds (hΔU (hx (t + s) hts).1))
      exact hv_diff.hasFDerivAt.comp_hasDerivAt s hxs
  have hcont : ContinuousOn (γ 2) (uIcc (0 : ℝ) h) := by
    refine hv₂_cont.comp (hx_cont.comp (continuous_const.add continuous_id).continuousOn ?_) ?_
    · intro s hs; exact hx_shift s hs
    · intro s hs; exact hΔU (hx (t + s) (hx_shift s hs)).1
  have hbound : ∀ s ∈ uIcc (0 : ℝ) h, ‖γ 2 s‖ ≤ max M₂ 0 := fun s hs ↦
    (hM₂ (mem_image_of_mem _ (hx (t + s) (hx_shift s hs)).1)).trans (le_max_left _ _)
  have hrem := ODE.norm_sub_taylorSum_le_of_hasDerivAt hderiv hcont hbound
  simp only [γ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    add_zero, abs_of_nonneg hh] at hrem
  norm_num [Nat.factorial] at hrem
  simpa only [C₂, div_eq_mul_inv, mul_comm _ (h ^ 2), mul_assoc] using hrem

/-- **Uniform second-order Taylor expansion** along any continuous-time replicator trajectory on
`[0, ∞)` under `C²` fitness regularity: `∃ C ≥ 0, ∀ t ≥ 0, ∀ h ≥ 0, ∀ x, ... →`
`‖x (t + h) - (x t + h • replicatorField f (x t) + (h² / 2) • replicatorSecondDeriv f (x t))‖`
`≤ C * h³`. -/
theorem replicatorSol_taylor_order2 {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) :
    ∃ C ≥ 0, ∀ t ≥ 0, ∀ h ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ‖x (t + h) - (x t + h • replicatorField f (x t) +
          (h ^ 2 / 2) • replicatorSecondDeriv f (x t))‖ ≤ C * h ^ 3 := by
  obtain ⟨U, hU_open, hΔU, hfU⟩ := exists_open_contDiffOn_of_contDiffAt_massSimplex hf
  have hv₁U : ContDiffOn ℝ 2 (replicatorField f) U := contDiffOn_replicatorField hfU
  have hv₂U : ContDiffOn ℝ 1 (replicatorSecondDeriv f) U := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (replicatorField f)) U :=
      hv₁U.fderiv_of_isOpen hU_open (by norm_num)
    have hv₁_1 : ContDiffOn ℝ 1 (replicatorField f) U := hv₁U.of_le (by simp)
    exact hfd.clm_apply hv₁_1
  let v₃ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun ξ ↦ fderiv ℝ (replicatorSecondDeriv f) ξ (replicatorField f ξ)
  have hv₃_cont : ContinuousOn v₃ U := by
    have hfd : ContDiffOn ℝ 0 (fderiv ℝ (replicatorSecondDeriv f)) U :=
      hv₂U.fderiv_of_isOpen hU_open le_rfl
    have hv₀ : ContDiffOn ℝ 0 (replicatorField f) U := hv₁U.of_le (by simp)
    exact (hfd.clm_apply hv₀).continuousOn
  obtain ⟨M₃, hM₃⟩ := (ODE.isCompact_massSimplex (Fin N) 1).bddAbove_image
    (hv₃_cont.mono hΔU).norm
  let C₃ : ℝ := max M₃ 0 / 6
  refine ⟨C₃, by positivity, fun t ht h hh x hx ↦ ?_⟩
  let γ : ℕ → ℝ → EuclideanSpace ℝ (Fin N)
    | 0 => fun s ↦ x (t + s)
    | 1 => fun s ↦ replicatorField f (x (t + s))
    | 2 => fun s ↦ replicatorSecondDeriv f (x (t + s))
    | _ + 3 => fun s ↦ v₃ (x (t + s))
  have hx_shift : ∀ s ∈ uIcc (0 : ℝ) h, t + s ∈ Ici (0 : ℝ) := fun s hs ↦ by
    rw [uIcc_of_le hh] at hs
    exact add_nonneg ht hs.1
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦
    (hx s hs).2.continuousAt.continuousWithinAt
  have hderiv : ∀ j < 3, ∀ s ∈ uIcc (0 : ℝ) h, HasDerivAt (γ j) (γ (j + 1) s) s := by
    intro j hj s hs
    have hts : t + s ∈ Ici (0 : ℝ) := hx_shift s hs
    have hshift : HasDerivAt (fun r : ℝ ↦ t + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t
    have hxs : HasDerivAt (fun r : ℝ ↦ x (t + r)) (replicatorField f (x (t + s))) s :=
      ((hx (t + s) hts).2.scomp s hshift).congr_deriv (one_smul ℝ _)
    match j with
    | 0 => exact hxs
    | 1 =>
      have hv_diff : DifferentiableAt ℝ (replicatorField f) (x (t + s)) :=
        (hv₁U.differentiableOn (by simp) (x (t + s)) (hΔU (hx (t + s) hts).1)).differentiableAt
          (hU_open.mem_nhds (hΔU (hx (t + s) hts).1))
      exact hv_diff.hasFDerivAt.comp_hasDerivAt s hxs
    | 2 =>
      have hv₂_diff : DifferentiableAt ℝ (replicatorSecondDeriv f) (x (t + s)) :=
        (hv₂U.differentiableOn one_ne_zero (x (t + s)) (hΔU (hx (t + s) hts).1)).differentiableAt
          (hU_open.mem_nhds (hΔU (hx (t + s) hts).1))
      exact hv₂_diff.hasFDerivAt.comp_hasDerivAt s hxs
  have hcont : ContinuousOn (γ 3) (uIcc (0 : ℝ) h) := by
    refine hv₃_cont.comp (hx_cont.comp (continuous_const.add continuous_id).continuousOn ?_) ?_
    · intro s hs; exact hx_shift s hs
    · intro s hs; exact hΔU (hx (t + s) (hx_shift s hs)).1
  have hbound : ∀ s ∈ uIcc (0 : ℝ) h, ‖γ 3 s‖ ≤ max M₃ 0 := fun s hs ↦
    (hM₃ (mem_image_of_mem _ (hx (t + s) (hx_shift s hs)).1)).trans (le_max_left _ _)
  have hrem := ODE.norm_sub_taylorSum_le_of_hasDerivAt hderiv hcont hbound
  simp only [γ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    add_zero, abs_of_nonneg hh] at hrem
  norm_num [Nat.factorial] at hrem
  calc ‖x (t + h) - (x t + h • replicatorField f (x t) +
          (h ^ 2 / 2) • replicatorSecondDeriv f (x t))‖
      ≤ max M₃ 0 * h ^ 3 / 6 := by
          simpa only [div_eq_mul_inv, mul_comm _ (h ^ 3), mul_assoc] using hrem
    _ = C₃ * h ^ 3 := by dsimp [C₃]; ring

end TaylorAndLocalError

/-! ## 2. Second-Order Consistency (`thm:Consistency`) -/

section Consistency

private lemma norm_le_nat_mul_coord {N : ℕ} {v : EuclideanSpace ℝ (Fin N)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : Fin N, |v i| ≤ B) : ‖v‖ ≤ (N : ℝ) * B := by
  have hN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    cases N with
    | zero => norm_num
    | succ n => push_cast; nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg N) hB),
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin N, (v i) ^ 2
      ≤ ∑ _ : Fin N, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (v i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = (N : ℝ) * B ^ 2 := by simp
    _ ≤ (N : ℝ) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg B)
    _ = ((N : ℝ) * B) ^ 2 := by ring

/-- Uniform second-order half-stage Taylor expansion `(eq:temp_1)` on
`ODE.massSimplex (Fin N) 1`:
`‖rationalHalfStage f h ξ - (ξ + (h / 2) • replicatorField f ξ)‖ ≤ C * h²` for `h ∈ [0, T]`. -/
theorem norm_rationalHalfStage_sub_taylor1_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContinuousOn f (ODE.massSimplex (Fin N) 1)) (T : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      ‖rationalHalfStage f h ξ - (ξ + (h / 2) • replicatorField f ξ)‖ ≤ C * h ^ 2 := by
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf
  let R : ℝ := max T 0 / 2 * M
  let Cp : ℝ := (6 + R) / 3
  let K : ℝ := 15 * (Cp * (M / 2) ^ 2 * (1 + (N : ℝ) * (1 + max T 0 / 2 * M)))
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨(N : ℝ) * K, by positivity, fun h hh ξ hξ ↦ ?_⟩
  have hT : 0 ≤ T := hh.1.trans hh.2
  have hCp : 0 ≤ Cp := by dsimp [Cp, R]; positivity
  let z : Fin N → ℝ := fun i ↦ (h / 2) * replicatorExcess f ξ i
  let r₂ : Fin N → ℝ := fun i ↦ pade22 (z i) - (1 + z i)
  have hz_le : ∀ i : Fin N, |z i| ≤ R := fun i ↦ by
    dsimp [z, R]
    rw [abs_mul, abs_div, abs_of_nonneg hh.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (hh.2.trans (le_max_left _ _)) (by norm_num))
      (hG ξ hξ i) (abs_nonneg _) (by positivity)
  have hr₂_le : ∀ i : Fin N, |r₂ i| ≤ Cp * (M / 2) ^ 2 * h ^ 2 := fun i ↦ by
    have h1 := abs_pade22_sub_one_add_le (hz_le i)
    have hzi : |z i| ≤ (M / 2) * h := by
      dsimp [z]
      rw [abs_mul, abs_div, abs_of_nonneg hh.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc h / 2 * |replicatorExcess f ξ i| ≤ h / 2 * M :=
            mul_le_mul_of_nonneg_left (hG ξ hξ i) (div_nonneg hh.1 (by norm_num))
        _ = M / 2 * h := by ring
    have hpow : |z i| ^ 2 ≤ ((M / 2) * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hzi 2
    calc |r₂ i|
        ≤ Cp * |z i| ^ 2 := h1
      _ ≤ Cp * ((M / 2) * h) ^ 2 := mul_le_mul_of_nonneg_left hpow hCp
      _ = Cp * (M / 2) ^ 2 * h ^ 2 := by ring
  have hξ_le : ∀ j : Fin N, |ξ j| ≤ 1 := fun j ↦ by
    rw [abs_of_nonneg (hξ.1 j)]
    calc ξ j ≤ ∑ k : Fin N, ξ k := Finset.single_le_sum (fun k _ ↦ hξ.1 k) (Finset.mem_univ j)
      _ = 1 := hξ.2
  let D : ℝ := ∑ j : Fin N, ξ j * pade22 (z j)
  have hD_ge : (1 : ℝ) / 15 ≤ D := sum_mul_pade22_ge_inv_15 hξ z
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) hD_ge
  have hD_eq : D = 1 + ∑ j : Fin N, ξ j * r₂ j := by
    have hfz : ∑ j : Fin N, ξ j * z j = 0 := by
      calc ∑ j : Fin N, ξ j * z j
          = (h / 2) * ∑ j : Fin N, ξ j * replicatorExcess f ξ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp [z]; ring
        _ = 0 := by rw [sum_mul_replicatorExcess_eq_zero f hξ.2, mul_zero]
    calc D = ∑ j : Fin N, ξ j * (1 + z j + r₂ j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [r₂]; ring
      _ = (∑ j : Fin N, ξ j) + (∑ j : Fin N, ξ j * z j) + ∑ j : Fin N, ξ j * r₂ j := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_one]
      _ = 1 + ∑ j : Fin N, ξ j * r₂ j := by rw [hξ.2, hfz, add_zero]
  have hsum_r₂ : |∑ j : Fin N, ξ j * r₂ j| ≤ (N : ℝ) * (Cp * (M / 2) ^ 2 * h ^ 2) := by
    calc |∑ j : Fin N, ξ j * r₂ j|
        ≤ ∑ j : Fin N, |ξ j * r₂ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (Cp * (M / 2) ^ 2 * h ^ 2) := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            simpa only [one_mul] using mul_le_mul (hξ_le j) (hr₂_le j) (abs_nonneg _) zero_le_one
      _ = (N : ℝ) * (Cp * (M / 2) ^ 2 * h ^ 2) := by simp
  refine (norm_le_nat_mul_coord (B := K * h ^ 2) (mul_nonneg hK_nn (sq_nonneg h)) fun i ↦ ?_).trans
    (le_of_eq (by ring))
  rw [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rationalHalfStage_apply]
  have hnum_id :
      ξ i * pade22 (z i) - (ξ i + h / 2 * replicatorField f ξ i) * D =
        ξ i * r₂ i - (ξ i + h / 2 * replicatorField f ξ i) * ∑ j : Fin N, ξ j * r₂ j := by
    have hp : pade22 (z i) = 1 + z i + r₂ i := by dsimp [r₂]; ring
    have hrf := replicatorField_apply f ξ i
    rw [hp, hD_eq, hrf]
    dsimp [z]
    ring
  have hsub_eq :
      (ξ i * pade22 (z i)) / D - (ξ i + h / 2 * replicatorField f ξ i) =
        (ξ i * r₂ i - (ξ i + h / 2 * replicatorField f ξ i) * ∑ j : Fin N, ξ j * r₂ j) / D := by
    rw [← hnum_id]
    field_simp [hD_pos.ne']
  change |(ξ i * pade22 (z i)) / D - (ξ i + h / 2 * replicatorField f ξ i)| ≤ K * h ^ 2
  rw [hsub_eq, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  have hbase_bd : |ξ i + h / 2 * replicatorField f ξ i| ≤ 1 + max T 0 / 2 * M := by
    have h2 : |h / 2 * replicatorField f ξ i| ≤ max T 0 / 2 * M := by
      rw [replicatorField_apply, abs_mul, abs_mul, abs_div, abs_of_nonneg hh.1,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc h / 2 * (|ξ i| * |replicatorExcess f ξ i|)
          ≤ max T 0 / 2 * (1 * M) :=
            mul_le_mul (div_le_div_of_nonneg_right (hh.2.trans (le_max_left _ _)) (by norm_num))
              (mul_le_mul (hξ_le i) (hG ξ hξ i) (abs_nonneg _) zero_le_one)
              (by positivity) (by positivity)
        _ = max T 0 / 2 * M := by ring
    exact (abs_add_le _ _).trans (add_le_add (hξ_le i) h2)
  have hnum_bd :
      |ξ i * r₂ i - (ξ i + h / 2 * replicatorField f ξ i) * ∑ j : Fin N, ξ j * r₂ j| ≤
        Cp * (M / 2) ^ 2 * (1 + (N : ℝ) * (1 + max T 0 / 2 * M)) * h ^ 2 := by
    have htri := abs_sub (ξ i * r₂ i)
      ((ξ i + h / 2 * replicatorField f ξ i) * ∑ j : Fin N, ξ j * r₂ j)
    rw [abs_mul, abs_mul] at htri
    calc |ξ i * r₂ i - (ξ i + h / 2 * replicatorField f ξ i) * ∑ j : Fin N, ξ j * r₂ j|
        ≤ |ξ i| * |r₂ i| +
            |ξ i + h / 2 * replicatorField f ξ i| * |∑ j : Fin N, ξ j * r₂ j| := htri
      _ ≤ 1 * (Cp * (M / 2) ^ 2 * h ^ 2) +
            (1 + max T 0 / 2 * M) * ((N : ℝ) * (Cp * (M / 2) ^ 2 * h ^ 2)) :=
          add_le_add
            (mul_le_mul (hξ_le i) (hr₂_le i) (abs_nonneg _) zero_le_one)
            (mul_le_mul hbase_bd hsum_r₂ (abs_nonneg _) (by positivity))
      _ = Cp * (M / 2) ^ 2 * (1 + (N : ℝ) * (1 + max T 0 / 2 * M)) * h ^ 2 := by ring
  calc |ξ i * r₂ i - (ξ i + h / 2 * replicatorField f ξ i) * ∑ j : Fin N, ξ j * r₂ j|
      ≤ Cp * (M / 2) ^ 2 * (1 + (N : ℝ) * (1 + max T 0 / 2 * M)) * h ^ 2 := hnum_bd
    _ = K * h ^ 2 * ((1 : ℝ) / 15) := by dsimp [K]; ring
    _ ≤ K * h ^ 2 * D := mul_le_mul_of_nonneg_left hD_ge (mul_nonneg hK_nn (sq_nonneg h))

private lemma abs_excess_halfStage_expansion_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) (i : Fin N) :
    ∃ C ≥ 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      |replicatorExcess f (rationalHalfStage f h ξ) i -
          (replicatorExcess f ξ i +
            h / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))| ≤
        C * h ^ 2 := by
  let Fᵢ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ replicatorExcess f y i
  obtain ⟨U, hU_open, hΔU, hfU⟩ := exists_open_contDiffOn_of_contDiffAt_massSimplex hf
  have hF_c2 : ContDiffOn ℝ 2 Fᵢ U :=
    contDiffOn_pi.mp (contDiffOn_replicatorExcess hfU) i
  have hDF_c1 : ContDiffOn ℝ 1 (fderiv ℝ Fᵢ) U :=
    hF_c2.fderiv_of_isOpen hU_open (by norm_num)
  obtain ⟨LDF, hLDF⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex
    fun ξ hξ ↦ hDF_c1.contDiffAt (hU_open.mem_nhds (hΔU hξ))
  obtain ⟨MDF, hMDF⟩ := (ODE.isCompact_massSimplex (Fin N) 1).bddAbove_image
    (hDF_c1.continuousOn.mono hΔU).norm
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := hfU.continuousOn.mono hΔU
  obtain ⟨Cη₁, hCη₁, hη_sub⟩ := rationalHalfStage_sub_self_norm_le hf_cont
  obtain ⟨Cη₂, hCη₂, hη_tay⟩ := norm_rationalHalfStage_sub_taylor1_le hf_cont T
  refine ⟨(LDF : ℝ) * Cη₁ ^ 2 + max MDF 0 * Cη₂, by positivity, fun h hh ξ hξ ↦ ?_⟩
  let η := rationalHalfStage f h ξ
  let δ := η - ξ
  have hη_mem : η ∈ ODE.massSimplex (Fin N) 1 := mem_massSimplex_rationalHalfStage f h hξ
  have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, ξ + s • δ ∈ ODE.massSimplex (Fin N) 1 := fun s hs ↦ by
    have hcomb : ξ + s • δ = (1 - s) • ξ + s • η := by dsimp [δ]; module
    rw [hcomb]
    exact ODE.convex_massSimplex (Fin N) 1 hξ hη_mem (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let φ : ℝ → ℝ := fun s ↦ Fᵢ (ξ + s • δ)
  have hφ_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ Fᵢ (ξ + s • δ) δ) s := fun s hs ↦ by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
    have hmem : ξ + s • δ ∈ U := hΔU (hseg_mem s hs)
    have hdiff : DifferentiableAt ℝ Fᵢ (ξ + s • δ) :=
      (hF_c2.differentiableOn (by simp) _ hmem).differentiableAt (hU_open.mem_nhds hmem)
    have hline : HasDerivAt (fun r : ℝ ↦ ξ + r • δ) δ s := by
      simpa using ((hasDerivAt_id s).smul_const δ).const_add ξ
    exact hdiff.hasFDerivAt.comp_hasDerivAt s hline
  have hφ'_cont : ContinuousOn (fun s ↦ fderiv ℝ Fᵢ (ξ + s • δ) δ) (uIcc (0 : ℝ) 1) := by
    have hline_cont : Continuous (fun s : ℝ ↦ ξ + s • δ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hsegU : ∀ s ∈ uIcc (0 : ℝ) 1, ξ + s • δ ∈ U := fun s hs ↦
      hΔU (hseg_mem s (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
    have hDF_seg : ContinuousOn (fun s ↦ fderiv ℝ Fᵢ (ξ + s • δ)) (uIcc (0 : ℝ) 1) :=
      hDF_c1.continuousOn.comp hline_cont.continuousOn hsegU
    exact hDF_seg.clm_apply continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_cont.intervalIntegrable
  have hF_rem_eq :
      Fᵢ η - Fᵢ ξ - fderiv ℝ Fᵢ ξ δ =
        ∫ s in (0 : ℝ)..1, (fderiv ℝ Fᵢ (ξ + s • δ) - fderiv ℝ Fᵢ ξ) δ := by
    have hsub_int : ∫ s in (0 : ℝ)..1, (fderiv ℝ Fᵢ (ξ + s • δ) - fderiv ℝ Fᵢ ξ) δ =
        (∫ s in (0 : ℝ)..1, fderiv ℝ Fᵢ (ξ + s • δ) δ) - ∫ _ in (0 : ℝ)..1, fderiv ℝ Fᵢ ξ δ := by
      simp only [sub_apply]
      exact intervalIntegral.integral_sub hφ'_cont.intervalIntegrable intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, one_smul, hftc] at hsub_int
    have h1_δ : ξ + (1 : ℝ) • δ = η := by dsimp [δ]; module
    simpa only [φ, zero_smul, add_zero, h1_δ] using hsub_int.symm
  have hδ_bd : ‖δ‖ ≤ Cη₁ * h := by
    have := hη_sub h ξ hξ
    rwa [abs_of_nonneg hh.1] at this
  have hrem1 : |Fᵢ η - Fᵢ ξ - fderiv ℝ Fᵢ ξ δ| ≤ (LDF : ℝ) * Cη₁ ^ 2 * h ^ 2 := by
    rw [hF_rem_eq, ← Real.norm_eq_abs]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := (LDF : ℝ) * Cη₁ ^ 2 * h ^ 2) (fun s hs ↦ by
        rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        have hdist := hLDF.dist_le_mul (ξ + s • δ) (hseg_mem s hs01) ξ hξ
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs01.1] at hdist
        calc ‖(fderiv ℝ Fᵢ (ξ + s • δ) - fderiv ℝ Fᵢ ξ) δ‖
            ≤ ‖fderiv ℝ Fᵢ (ξ + s • δ) - fderiv ℝ Fᵢ ξ‖ * ‖δ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((LDF : ℝ) * (s * ‖δ‖)) * ‖δ‖ :=
              mul_le_mul_of_nonneg_right hdist (norm_nonneg δ)
          _ ≤ ((LDF : ℝ) * (1 * (Cη₁ * h))) * (Cη₁ * h) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (mul_le_mul hs01.2 hδ_bd (norm_nonneg _) zero_le_one)
                  (NNReal.coe_nonneg LDF)) hδ_bd (norm_nonneg _)
                (mul_nonneg (NNReal.coe_nonneg LDF)
                  (mul_nonneg zero_le_one (mul_nonneg hCη₁ hh.1)))
          _ = (LDF : ℝ) * Cη₁ ^ 2 * h ^ 2 := by ring)
    simpa only [sub_zero, abs_one, mul_one] using hnorm_le
  have hDFξ_le : ‖fderiv ℝ Fᵢ ξ‖ ≤ max MDF 0 :=
    (hMDF (mem_image_of_mem _ hξ)).trans (le_max_left _ _)
  have hrem2 : |fderiv ℝ Fᵢ ξ (δ - (h / 2) • replicatorField f ξ)| ≤
      max MDF 0 * Cη₂ * h ^ 2 := by
    rw [← Real.norm_eq_abs]
    have hdiff_eq : δ - (h / 2) • replicatorField f ξ =
        η - (ξ + (h / 2) • replicatorField f ξ) := by
      dsimp [δ]; abel
    calc ‖fderiv ℝ Fᵢ ξ (δ - (h / 2) • replicatorField f ξ)‖
        ≤ ‖fderiv ℝ Fᵢ ξ‖ * ‖δ - (h / 2) • replicatorField f ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max MDF 0 * (Cη₂ * h ^ 2) := by
          rw [hdiff_eq]
          exact mul_le_mul hDFξ_le (hη_tay h hh ξ hξ) (norm_nonneg _) (by positivity)
      _ = max MDF 0 * Cη₂ * h ^ 2 := by ring
  have hcomb :
      Fᵢ η - (Fᵢ ξ + h / 2 * fderiv ℝ Fᵢ ξ (replicatorField f ξ)) =
        (Fᵢ η - Fᵢ ξ - fderiv ℝ Fᵢ ξ δ) +
          fderiv ℝ Fᵢ ξ (δ - (h / 2) • replicatorField f ξ) := by
    dsimp only [δ]
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  rw [show replicatorExcess f η i -
      (replicatorExcess f ξ i + h / 2 * fderiv ℝ Fᵢ ξ (replicatorField f ξ)) =
      Fᵢ η - (Fᵢ ξ + h / 2 * fderiv ℝ Fᵢ ξ (replicatorField f ξ)) from rfl, hcomb]
  calc |(Fᵢ η - Fᵢ ξ - fderiv ℝ Fᵢ ξ δ) + fderiv ℝ Fᵢ ξ (δ - (h / 2) • replicatorField f ξ)|
      ≤ |Fᵢ η - Fᵢ ξ - fderiv ℝ Fᵢ ξ δ| +
          |fderiv ℝ Fᵢ ξ (δ - (h / 2) • replicatorField f ξ)| := abs_add_le _ _
    _ ≤ (LDF : ℝ) * Cη₁ ^ 2 * h ^ 2 + max MDF 0 * Cη₂ * h ^ 2 := add_le_add hrem1 hrem2
    _ = ((LDF : ℝ) * Cη₁ ^ 2 + max MDF 0 * Cη₂) * h ^ 2 := by ring

/-- Uniform third-order approximation of the discrete step `rationalStep f h ξ` relative to the
two-term autonomous Taylor jet `ξ + h • replicatorField f ξ + (h² / 2) • replicatorSecondDeriv f ξ`
on `ODE.massSimplex (Fin N) 1` (`h ∈ [0, T]`) under `C²` fitness regularity. -/
theorem norm_rationalStep_sub_taylor2_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      ‖rationalStep f h ξ -
          (ξ + h • replicatorField f ξ + (h ^ 2 / 2) • replicatorSecondDeriv f ξ)‖ ≤
        C * h ^ 3 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  have hf1 : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ := fun ξ hξ ↦
    (hf ξ hξ).of_le (by norm_num)
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex
    fun ξ hξ ↦ contDiffAt_replicatorExcess (hf1 ξ hξ)
  obtain ⟨Cη, hCη, hη_sub⟩ := rationalHalfStage_sub_self_norm_le hf_cont
  have hex_coord : ∀ i : Fin N, ∃ C ≥ 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      |replicatorExcess f (rationalHalfStage f h ξ) i -
          (replicatorExcess f ξ i +
            h / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))| ≤
        C * h ^ 2 := fun i ↦ abs_excess_halfStage_expansion_le hf T i
  choose Cex hCex_nn hCex using hex_coord
  let Mex : ℝ := ∑ i : Fin N, Cex i
  have hMex_nn : 0 ≤ Mex := Finset.sum_nonneg fun i _ ↦ hCex_nn i
  have hCex_le : ∀ i : Fin N, Cex i ≤ Mex := fun i ↦
    Finset.single_le_sum (fun j _ ↦ hCex_nn j) (Finset.mem_univ i)
  let R : ℝ := max T 0 * M
  let Cp : ℝ := (4 + R) / 6
  let K₁ : ℝ := Cp * M ^ 3 + Mex + M * (L : ℝ) * Cη
  let K : ℝ := (1 + (N : ℝ)) * K₁
  have hCp_nn : 0 ≤ (4 + R) / 6 :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg (le_max_right _ _) hM)) (by norm_num)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨(N : ℝ) * K, by positivity, fun h hh ξ hξ ↦ ?_⟩
  let η := rationalHalfStage f h ξ
  have hη_mem : η ∈ ODE.massSimplex (Fin N) 1 := mem_massSimplex_rationalHalfStage f h hξ
  have hξ_le : ∀ j : Fin N, |ξ j| ≤ 1 := fun j ↦ by
    rw [abs_of_nonneg (hξ.1 j)]
    calc ξ j ≤ ∑ k : Fin N, ξ k := Finset.single_le_sum (fun k _ ↦ hξ.1 k) (Finset.mem_univ j)
      _ = 1 := hξ.2
  let z : Fin N → ℝ := fun i ↦ h * replicatorExcess f η i
  have hz_le : ∀ i : Fin N, |z i| ≤ R := fun i ↦ by
    dsimp [z, R]
    rw [abs_mul, abs_of_nonneg hh.1]
    exact mul_le_mul (hh.2.trans (le_max_left _ _)) (hG η hη_mem i) (abs_nonneg _)
      (le_max_right _ _)
  have hη_F_diff : ∀ i : Fin N,
      |replicatorExcess f η i - replicatorExcess f ξ i| ≤ (L : ℝ) * Cη * h := fun i ↦ by
    have hdist := hL.dist_le_mul η hη_mem ξ hξ
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hi : |replicatorExcess f η i - replicatorExcess f ξ i| ≤ (L : ℝ) * ‖η - ξ‖ :=
      (norm_le_pi_norm (replicatorExcess f η - replicatorExcess f ξ) i).trans hdist
    have hη_n : ‖η - ξ‖ ≤ Cη * h := by simpa [abs_of_nonneg hh.1] using hη_sub h ξ hξ
    calc |replicatorExcess f η i - replicatorExcess f ξ i|
        ≤ (L : ℝ) * (Cη * h) := hi.trans (mul_le_mul_of_nonneg_left hη_n (NNReal.coe_nonneg L))
      _ = (L : ℝ) * Cη * h := by ring
  let q : Fin N → ℝ := fun i ↦
    1 + h * replicatorExcess f ξ i +
      h ^ 2 / 2 * (replicatorExcess f ξ i ^ 2 +
        fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))
  have hr_coord : ∀ i : Fin N, |pade22 (z i) - q i| ≤ K₁ * h ^ 3 := fun i ↦ by
    have h1 := abs_pade22_sub_taylor2_le (hz_le i)
    have hzi3 : |z i| ^ 3 ≤ M ^ 3 * h ^ 3 := by
      have hzi : |z i| ≤ M * h := by
        dsimp [z]; rw [abs_mul, abs_of_nonneg hh.1, mul_comm]
        exact mul_le_mul_of_nonneg_right (hG η hη_mem i) hh.1
      calc |z i| ^ 3 ≤ (M * h) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hzi 3
        _ = M ^ 3 * h ^ 3 := by ring
    have hpade_z : |pade22 (z i) - (1 + z i + z i ^ 2 / 2)| ≤ Cp * M ^ 3 * h ^ 3 := by
      calc |pade22 (z i) - (1 + z i + z i ^ 2 / 2)|
          ≤ (4 + R) / 6 * |z i| ^ 3 := h1
        _ ≤ (4 + R) / 6 * (M ^ 3 * h ^ 3) := mul_le_mul_of_nonneg_left hzi3 hCp_nn
        _ = Cp * M ^ 3 * h ^ 3 := by dsimp [Cp]; ring
    have hlin : |z i - (h * replicatorExcess f ξ i +
        h ^ 2 / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))| ≤
        Mex * h ^ 3 := by
      have hid : z i - (h * replicatorExcess f ξ i +
          h ^ 2 / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ)) =
          h * (replicatorExcess f η i - (replicatorExcess f ξ i +
            h / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))) := by
        dsimp [z]; ring
      rw [hid, abs_mul, abs_of_nonneg hh.1]
      calc h * |replicatorExcess f η i - (replicatorExcess f ξ i +
              h / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))|
          ≤ h * (Cex i * h ^ 2) := mul_le_mul_of_nonneg_left (hCex i h hh ξ hξ) hh.1
        _ ≤ h * (Mex * h ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCex_le i) (sq_nonneg h)) hh.1
        _ = Mex * h ^ 3 := by ring
    have hsq : |z i ^ 2 / 2 - h ^ 2 / 2 * replicatorExcess f ξ i ^ 2| ≤ M * (L : ℝ) * Cη * h ^ 3 :=
      by
        have hid : z i ^ 2 / 2 - h ^ 2 / 2 * replicatorExcess f ξ i ^ 2 =
            h ^ 2 / 2 * ((replicatorExcess f η i - replicatorExcess f ξ i) *
              (replicatorExcess f η i + replicatorExcess f ξ i)) := by
          dsimp [z]; ring
        rw [hid, abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg h),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsum_F : |replicatorExcess f η i + replicatorExcess f ξ i| ≤ 2 * M := by
          calc |replicatorExcess f η i + replicatorExcess f ξ i|
              ≤ |replicatorExcess f η i| + |replicatorExcess f ξ i| := abs_add_le _ _
            _ ≤ M + M := add_le_add (hG η hη_mem i) (hG ξ hξ i)
            _ = 2 * M := by ring
        calc h ^ 2 / 2 * (|replicatorExcess f η i - replicatorExcess f ξ i| *
                |replicatorExcess f η i + replicatorExcess f ξ i|)
            ≤ h ^ 2 / 2 * ((L : ℝ) * Cη * h * (2 * M)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hη_F_diff i) hsum_F (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (NNReal.coe_nonneg L) hCη) hh.1))
                (by positivity)
          _ = M * (L : ℝ) * Cη * h ^ 3 := by ring
    have hq_id :
        pade22 (z i) - q i =
          (pade22 (z i) - (1 + z i + z i ^ 2 / 2)) +
            (z i - (h * replicatorExcess f ξ i +
              h ^ 2 / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))) +
            (z i ^ 2 / 2 - h ^ 2 / 2 * replicatorExcess f ξ i ^ 2) := by
      dsimp [q]; ring
    rw [hq_id]
    calc |pade22 (z i) - (1 + z i + z i ^ 2 / 2) +
            (z i - (h * replicatorExcess f ξ i +
              h ^ 2 / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))) +
            (z i ^ 2 / 2 - h ^ 2 / 2 * replicatorExcess f ξ i ^ 2)|
        ≤ |pade22 (z i) - (1 + z i + z i ^ 2 / 2)| +
            |z i - (h * replicatorExcess f ξ i +
              h ^ 2 / 2 * fderiv ℝ (fun y ↦ replicatorExcess f y i) ξ (replicatorField f ξ))| +
            |z i ^ 2 / 2 - h ^ 2 / 2 * replicatorExcess f ξ i ^ 2| := abs_add_three _ _ _
      _ ≤ Cp * M ^ 3 * h ^ 3 + Mex * h ^ 3 + M * (L : ℝ) * Cη * h ^ 3 :=
          add_le_add (add_le_add hpade_z hlin) hsq
      _ = K₁ * h ^ 3 := by dsimp [K₁]; ring
  have hξq_eq : ∀ i : Fin N,
      ξ i * q i =
        ξ i + h * replicatorField f ξ i + h ^ 2 / 2 * replicatorSecondDeriv f ξ i := fun i ↦ by
    have h2 := replicatorSecondDeriv_apply (hf1 ξ hξ) i
    rw [replicatorField_apply, h2]
    dsimp [q]
    ring
  let D : ℝ := ∑ j : Fin N, ξ j * pade22 (z j)
  have hD_ge : (1 : ℝ) / 15 ≤ D := sum_mul_pade22_ge_inv_15 hξ z
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) hD_ge
  have hsum_q : ∑ j : Fin N, ξ j * q j = 1 := by
    calc ∑ j : Fin N, ξ j * q j
        = ∑ j : Fin N, (ξ j + h * replicatorField f ξ j +
            h ^ 2 / 2 * replicatorSecondDeriv f ξ j) := by
            refine Finset.sum_congr rfl fun j _ ↦ hξq_eq j
      _ = (∑ j : Fin N, ξ j) + h * (∑ j : Fin N, replicatorField f ξ j) +
            h ^ 2 / 2 * (∑ j : Fin N, replicatorSecondDeriv f ξ j) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 := by
            rw [hξ.2, sum_replicatorField_eq_zero f hξ.2,
              sum_replicatorSecondDeriv_eq_zero hξ (hf1 ξ hξ)]
            ring
  have hD_sub_one : |D - 1| ≤ (N : ℝ) * K₁ * h ^ 3 := by
    have hid : D - 1 = ∑ j : Fin N, ξ j * (pade22 (z j) - q j) := by
      calc D - 1 = D - ∑ j : Fin N, ξ j * q j := by rw [hsum_q]
        _ = ∑ j : Fin N, (ξ j * pade22 (z j) - ξ j * q j) := by
            rw [Finset.sum_sub_distrib]
        _ = ∑ j : Fin N, ξ j * (pade22 (z j) - q j) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hid]
    calc |∑ j : Fin N, ξ j * (pade22 (z j) - q j)|
        ≤ ∑ j : Fin N, |ξ j * (pade22 (z j) - q j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, K₁ * h ^ 3 := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            simpa only [one_mul] using mul_le_mul (hξ_le j) (hr_coord j) (abs_nonneg _) zero_le_one
      _ = (N : ℝ) * K₁ * h ^ 3 := by simp; ring
  refine (norm_le_nat_mul_coord (B := K * h ^ 3)
      (mul_nonneg hK_nn (pow_nonneg hh.1 3)) fun i ↦ ?_).trans (le_of_eq (by ring))
  rw [PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, rationalStep_apply]
  have hmain_id :
      (ξ i * pade22 (z i)) / D -
          (ξ i + h * replicatorField f ξ i + h ^ 2 / 2 * replicatorSecondDeriv f ξ i) =
        ξ i * (pade22 (z i) - q i) +
          (ξ i * pade22 (z i)) / D * (1 - D) := by
    rw [← hξq_eq i]
    field_simp [hD_pos.ne']
    ring
  have hstep_le : |ξ i * pade22 (z i) / D| ≤ 1 := by
    have hreq : ξ i * pade22 (z i) / D = rationalStep f h ξ i :=
      (rationalStep_apply f h ξ i).symm
    have hrmem : rationalStep f h ξ ∈ ODE.massSimplex (Fin N) 1 :=
      mem_massSimplex_rationalStep f h hξ
    rw [hreq, abs_of_nonneg (hrmem.1 i)]
    calc rationalStep f h ξ i
        ≤ ∑ j : Fin N, rationalStep f h ξ j :=
          Finset.single_le_sum (fun j _ ↦ hrmem.1 j) (Finset.mem_univ i)
      _ = 1 := hrmem.2
  change |(ξ i * pade22 (z i)) / D -
      (ξ i + h * replicatorField f ξ i + h ^ 2 / 2 * replicatorSecondDeriv f ξ i)| ≤ K * h ^ 3
  rw [hmain_id]
  have htri := abs_add_le (ξ i * (pade22 (z i) - q i)) ((ξ i * pade22 (z i)) / D * (1 - D))
  rw [abs_mul, abs_mul] at htri
  have h1D : |1 - D| ≤ (N : ℝ) * K₁ * h ^ 3 := by rw [abs_sub_comm]; exact hD_sub_one
  calc |ξ i * (pade22 (z i) - q i) + (ξ i * pade22 (z i)) / D * (1 - D)|
      ≤ |ξ i| * |pade22 (z i) - q i| + |(ξ i * pade22 (z i)) / D| * |1 - D| := htri
    _ ≤ 1 * (K₁ * h ^ 3) + 1 * ((N : ℝ) * K₁ * h ^ 3) :=
        add_le_add (mul_le_mul (hξ_le i) (hr_coord i) (abs_nonneg _) zero_le_one)
          (mul_le_mul hstep_le h1D (abs_nonneg _) zero_le_one)
    _ = K * h ^ 3 := by dsimp [K]; ring

/-- **Second-order consistency, uniform bound** (`thm:Consistency`): if `f` is twice continuously
differentiable on `ODE.massSimplex (Fin N) 1`, then for any `T : ℝ` there exists `C > 0` such
that along every simplex-valued continuous-time replicator trajectory `x` on `[0, ∞)`,
`‖localTruncError f x t h‖ ≤ C * h³` for all `t ≥ 0` and `h ∈ [0, T]`. -/
theorem localTruncError_uniform_bound {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ∈ Icc 0 T, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ‖localTruncError f x t h‖ ≤ C * h ^ 3 := by
  obtain ⟨C_sol, hC_sol, htay⟩ := replicatorSol_taylor_order2 hf
  obtain ⟨C_num, hC_num, hstep⟩ := norm_rationalStep_sub_taylor2_le hf T
  refine ⟨max 1 (C_sol + C_num), by positivity, fun t ht h hh x hx ↦ ?_⟩
  have hsub : localTruncError f x t h =
      (x (t + h) - (x t + h • replicatorField f (x t) +
        (h ^ 2 / 2) • replicatorSecondDeriv f (x t))) -
        (rationalStep f h (x t) - (x t + h • replicatorField f (x t) +
          (h ^ 2 / 2) • replicatorSecondDeriv f (x t))) := by
    rw [localTruncError_def]
    abel
  rw [hsub]
  calc ‖(x (t + h) - (x t + h • replicatorField f (x t) +
            (h ^ 2 / 2) • replicatorSecondDeriv f (x t))) -
          (rationalStep f h (x t) - (x t + h • replicatorField f (x t) +
            (h ^ 2 / 2) • replicatorSecondDeriv f (x t)))‖
      ≤ ‖x (t + h) - (x t + h • replicatorField f (x t) +
            (h ^ 2 / 2) • replicatorSecondDeriv f (x t))‖ +
          ‖rationalStep f h (x t) - (x t + h • replicatorField f (x t) +
            (h ^ 2 / 2) • replicatorSecondDeriv f (x t))‖ := norm_sub_le _ _
    _ ≤ C_sol * h ^ 3 + C_num * h ^ 3 :=
        add_le_add (htay t ht h hh.1 x hx) (hstep h hh (x t) (hx t ht).1)
    _ ≤ max 1 (C_sol + C_num) * h ^ 3 := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.1 3)

/-- **Second-order consistency, asymptotic form** (`thm:Consistency`):
`localTruncError f x t h = O(h³)` as `h → 0⁺` for every coordinate and in `EuclideanSpace` norm. -/
theorem localTruncError_isBigO {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ)
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ s ∈ Ici (0 : ℝ),
      x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s)
    {t : ℝ} (ht : t ≥ 0) :
    (fun h ↦ localTruncError f x t h) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  obtain ⟨C, hC, hbound⟩ := localTruncError_uniform_bound hf 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ ?_⟩
  have h1 := hbound t ht h ⟨hh.1.le, hh.2.le⟩ x hx
  rwa [Real.norm_eq_abs, abs_pow, abs_of_pos hh.1]

/-- Coordinatewise second-order consistency `(fun h ↦ localTruncError f x t h i) =O[𝓝[>] 0] h³`. -/
theorem localTruncError_coord_isBigO {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ)
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ s ∈ Ici (0 : ℝ),
      x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s)
    {t : ℝ} (ht : t ≥ 0) (i : Fin N) :
    (fun h ↦ localTruncError f x t h i) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have h1 : (fun h ↦ localTruncError f x t h i) =O[𝓝[>] 0] (fun h ↦ localTruncError f x t h) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun h ↦ ?_⟩
    rw [one_mul, Real.norm_eq_abs]
    simpa using PiLp.norm_apply_le (localTruncError f x t h) i
  exact h1.trans (localTruncError_isBigO hf hx ht)

end Consistency

/-! ## 3. Global Quadratic Convergence on Nonuniform Meshes (`thm:Convergence`) -/

section Convergence

/-- **Global quadratic convergence** (`thm:Convergence`): assuming `f` is `C²` on
`ODE.massSimplex (Fin N) 1`, for every finite horizon `T : ℝ` there exists a uniform constant
`C > 0` such that for every nonuniform discretization `{h_n}_{n < M}` with `h_n > 0` and
`t_M ≤ T`, every `x₀ ∈ ODE.massSimplex (Fin N) 1`, and any continuous exact replicator trajectory
`x` on `[0, T]` with `x 0 = x₀`,
`‖x(t_n) - x^n‖ ≤ C * (max_{i < M} h_i)²` for all `n ≤ M`. -/
theorem norm_sol_sub_rationalIterate_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
      (x : ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ n < M, 0 < hSeq n) → timeGrid hSeq M ≤ T →
      x₀ ∈ ODE.massSimplex (Fin N) 1 → ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField f (x t)) t) →
      ∀ n ≤ M,
        ‖x (timeGrid hSeq n) - rationalIterate f hSeq x₀ n‖ ≤ C * maxStepsize hSeq M ^ 2 := by
  have hf1 : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ := fun ξ hξ ↦
    (hf ξ hξ).of_le (by norm_num)
  obtain ⟨Λ, hΛ, hstep_lip⟩ := exists_step_lipschitz_rationalStep hf1 T
  obtain ⟨C_loc, hC_loc, hloc⟩ := localTruncError_uniform_bound hf T
  refine ⟨max 1 (C_loc * max T 0 * Real.exp (Λ * max T 0)), by positivity,
    fun M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv ↦ ?_⟩
  obtain ⟨xCan, hxCan0, hxCan_sol, huniq⟩ := existsUnique_replicatorSol_on_Icc hf1 hx₀ (T := T)
  have heq_x : EqOn x xCan (Icc 0 T) := huniq x hx_cont hx0 hx_deriv
  have hh_nn : ∀ n < M, 0 ≤ hSeq n := fun n hn ↦ (hh n hn).le
  have hT_nn : 0 ≤ T := (timeGrid_nonneg hh_nn M le_rfl).trans hT
  let e : ℕ → ℝ := fun n ↦ ‖xCan (timeGrid hSeq n) - rationalIterate f hSeq x₀ n‖
  have he_step : ∀ n < M, e (n + 1) ≤ (1 + hSeq n * Λ) * e n + C_loc * hSeq n ^ 3 := by
    intro n hn
    have hhn_nonneg : 0 ≤ hSeq n := (hh n hn).le
    have ht_n_nonneg : 0 ≤ timeGrid hSeq n := timeGrid_nonneg hh_nn n hn.le
    have htn1_le : timeGrid hSeq (n + 1) ≤ T := (timeGrid_mono hh_nn hn le_rfl).trans hT
    have hhn_Icc : hSeq n ∈ Icc 0 T :=
      ⟨hhn_nonneg, (by rw [timeGrid_succ] at htn1_le; linarith)⟩
    have hx_can_mem : xCan (timeGrid hSeq n) ∈ ODE.massSimplex (Fin N) 1 :=
      (hxCan_sol (timeGrid hSeq n) ht_n_nonneg).1
    have hxn_mem : rationalIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 :=
      mem_massSimplex_rationalIterate f hSeq hx₀ n
    have htri :
        e (n + 1) ≤
          ‖localTruncError f xCan (timeGrid hSeq n) (hSeq n)‖ +
            ‖rationalStep f (hSeq n) (xCan (timeGrid hSeq n)) -
              rationalStep f (hSeq n) (rationalIterate f hSeq x₀ n)‖ := by
      change ‖xCan (timeGrid hSeq n + hSeq n) -
          rationalStep f (hSeq n) (rationalIterate f hSeq x₀ n)‖ ≤ _
      calc ‖xCan (timeGrid hSeq n + hSeq n) -
              rationalStep f (hSeq n) (rationalIterate f hSeq x₀ n)‖
          = ‖localTruncError f xCan (timeGrid hSeq n) (hSeq n) +
              (rationalStep f (hSeq n) (xCan (timeGrid hSeq n)) -
                rationalStep f (hSeq n) (rationalIterate f hSeq x₀ n))‖ := by
              rw [localTruncError_def]; congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hloc_n := hloc (timeGrid hSeq n) ht_n_nonneg (hSeq n) hhn_Icc xCan hxCan_sol
    have hlip_n := hstep_lip (hSeq n) hhn_Icc (xCan (timeGrid hSeq n)) hx_can_mem
      (rationalIterate f hSeq x₀ n) hxn_mem
    linarith
  have hgr := nonuniform_discrete_gronwall_cube
    (by simp [e, hxCan0]) hh_nn hT hΛ hC_loc.le he_step
  intro n hn
  have htn_Icc : timeGrid hSeq n ∈ Icc 0 T :=
    ⟨timeGrid_nonneg hh_nn n hn, (timeGrid_mono hh_nn hn le_rfl).trans hT⟩
  rw [heq_x htn_Icc]
  have hgrn := hgr n hn
  have hTmax : max T 0 = T := max_eq_left hT_nn
  calc ‖xCan (timeGrid hSeq n) - rationalIterate f hSeq x₀ n‖
      = e n := rfl
    _ ≤ C_loc * T * Real.exp (Λ * T) * maxStepsize hSeq M ^ 2 := hgrn
    _ ≤ max 1 (C_loc * max T 0 * Real.exp (Λ * max T 0)) * maxStepsize hSeq M ^ 2 := by
        rw [hTmax]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- **Maximum-norm global quadratic convergence** (`thm:Convergence`): under the hypotheses of
`Papers.arxiv_2507_22609.norm_sol_sub_rationalIterate_le`,
`(Finset.range (M + 1)).sup' ... (fun n ↦ ‖x(t_n) - x^n‖) ≤ C * (max_{i < M} h_i)²`. -/
theorem sup_norm_sol_sub_rationalIterate_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
      (x : ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ n < M, 0 < hSeq n) → timeGrid hSeq M ≤ T →
      x₀ ∈ ODE.massSimplex (Fin N) 1 → ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField f (x t)) t) →
      (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
          (fun n ↦ ‖x (timeGrid hSeq n) - rationalIterate f hSeq x₀ n‖) ≤
        C * maxStepsize hSeq M ^ 2 := by
  obtain ⟨C, hC, hpt⟩ := norm_sol_sub_rationalIterate_le hf T
  refine ⟨C, hC, fun M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv ↦ ?_⟩
  exact Finset.sup'_le _ _ fun n hn ↦
    hpt M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

end Convergence

end Papers.arxiv_2507_22609
