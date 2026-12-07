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

public import Papers.arxiv_2507_22609.ConsistencyAndConvergence

/-!
# Auxiliary First-Order Scheme and Adaptive PI Stepsize Control

Formalization of the embedded auxiliary error estimator and adaptive PI stepsize controller for
the normalized rational integrator on `ODE.massSimplex (Fin N) 1`:

1. **Auxiliary scheme and local error reproduction (`thm:local_Estimate_Controller`)**:
   defines `Papers.arxiv_2507_22609.auxFactor`, `Papers.arxiv_2507_22609.auxStep`,
   `Papers.arxiv_2507_22609.auxIterate`, and `Papers.arxiv_2507_22609.auxLocalTruncError`,
   establishes the exact identification `auxStep f h x = rationalHalfStage f (2 * h) x`, inherits
   unconditional simplex/face/positivity/corner/equilibrium invariance and uniform
   `(1 + h * Λ)`-Lipschitz regularity, proves the first-order Taylor expansion (clarifying the
   scalar factor `1 / 2` in `arXiv:2507.22609v1`), proves global linear convergence under `C¹`
   fitness regularity via `Papers.arxiv_2507_22609.nonuniform_discrete_gronwall_sq`, and proves
   asymptotic reproduction of `Papers.arxiv_2507_22609.localTruncError`.
2. **Adaptive tolerances and PI stepsize controller**:
   defines componentwise mixed tolerances `Papers.arxiv_2507_22609.adaptiveThreshold`, normalized
   `l²` error estimate `Papers.arxiv_2507_22609.normalizedErrorEstimate`, acceptance condition
   `Papers.arxiv_2507_22609.IsAdaptiveStepAccepted`, minimum threshold
   `Papers.arxiv_2507_22609.piControllerMinThreshold`, PI update
   `Papers.arxiv_2507_22609.piStepUpdate`, paper parameter constants (`piOrder`, `piAlpha`,
   `piBeta`, `piGamma`, `piGammaMin`, `piGammaMax`), clamping/positivity guarantees, and `O(h²)`
   scaling of the embedded estimator.

## Main declarations

- `Papers.arxiv_2507_22609.auxFactor`, `Papers.arxiv_2507_22609.auxStep`,
  `Papers.arxiv_2507_22609.auxIterate`, `Papers.arxiv_2507_22609.auxLocalTruncError`:
  auxiliary first-order scheme and iterates.
- `Papers.arxiv_2507_22609.norm_auxStep_sub_taylor1_le`,
  `Papers.arxiv_2507_22609.norm_sol_sub_auxIterate_le`,
  `Papers.arxiv_2507_22609.sup_norm_sol_sub_auxIterate_le`,
  `Papers.arxiv_2507_22609.norm_auxStep_sub_rationalStep_sub_localTruncError_le`: linear
  convergence and local truncation error reproduction.
- `Papers.arxiv_2507_22609.adaptiveThreshold`,
  `Papers.arxiv_2507_22609.normalizedErrorEstimate`,
  `Papers.arxiv_2507_22609.IsAdaptiveStepAccepted`,
  `Papers.arxiv_2507_22609.piControllerMinThreshold`, `Papers.arxiv_2507_22609.piStepUpdate`,
  `Papers.arxiv_2507_22609.adaptive_errorEstimate_uniform_bound`: adaptive mixed-tolerance and PI
  controller API.

## Source correspondence

- Paper: `arXiv:2507.22609v1` (Section 4.2).
- Auxiliary scheme `\label{eq:auxiliary_scheme}`: `Papers.arxiv_2507_22609.auxFactor`,
  `Papers.arxiv_2507_22609.auxStep`, `Papers.arxiv_2507_22609.auxIterate`.
- Auxiliary linear convergence and local error reproduction Theorem
  `\label{thm:local_Estimate_Controller}`:
  `Papers.arxiv_2507_22609.norm_auxStep_sub_taylor1_le`,
  `Papers.arxiv_2507_22609.norm_sol_sub_auxIterate_le`,
  `Papers.arxiv_2507_22609.sup_norm_sol_sub_auxIterate_le`,
  `Papers.arxiv_2507_22609.norm_auxStep_sub_rationalStep_sub_localTruncError_le`,
  `Papers.arxiv_2507_22609.auxStep_sub_rationalStep_sub_localTruncError_isBigO`.
- Adaptive tolerance and PI controller `\label{eq:PI_Controller}`:
  `Papers.arxiv_2507_22609.adaptiveThreshold`,
  `Papers.arxiv_2507_22609.normalizedErrorEstimate`,
  `Papers.arxiv_2507_22609.IsAdaptiveStepAccepted`,
  `Papers.arxiv_2507_22609.piControllerMinThreshold`, `Papers.arxiv_2507_22609.piStepUpdate`,
  `Papers.arxiv_2507_22609.piAlpha`, `Papers.arxiv_2507_22609.piBeta`,
  `Papers.arxiv_2507_22609.piGamma`, `Papers.arxiv_2507_22609.piGammaMin`,
  `Papers.arxiv_2507_22609.piGammaMax`.

## Formalization Notes

In the compiled proof of `thm:local_Estimate_Controller` (`arXiv:2507.22609v1`,
`main.tex` line 505), the first-order expansion of `\bm{\chi}(\bm{x}(t_n))` is written with
`\frac{h_n}{2} \frac{d\bm{x}}{dt}(t_n)`, whereas `\chi_i` evaluates `\rho(h_n F_i)` with
weight `1` and satisfies
`\bm{\chi}(\bm{\xi}) = \bm{\xi} + h_n \bm{v}(\bm{\xi}) + \mathcal{O}(h_n^2)`.
The local error-estimate theorem (`thm:local_Estimate_Controller`) itself remains true and is proved
directly from `Papers.arxiv_2507_22609.norm_auxStep_sub_taylor1_le`.
-/

@[expose] public section

namespace Papers.arxiv_2507_22609

open Asymptotics Filter Metric Set Topology
open scoped BigOperators ContDiff NNReal Topology

section AuxiliaryScheme

/-- Auxiliary rational weight factor `((2z + 3)² + 3) / ((2z - 3)² + 3)` from
`(eq:auxiliary_scheme)`. -/
noncomputable def auxFactor (z : ℝ) : ℝ :=
  ((2 * z + 3) ^ 2 + 3) / ((2 * z - 3) ^ 2 + 3)

/-- Defining equality for `Papers.arxiv_2507_22609.auxFactor`. -/
theorem auxFactor_def (z : ℝ) : auxFactor z = ((2 * z + 3) ^ 2 + 3) / ((2 * z - 3) ^ 2 + 3) :=
  rfl

/-- Algebraic identification `auxFactor z = pade22 (2 * z)`. -/
theorem auxFactor_eq_pade22 (z : ℝ) : auxFactor z = pade22 (2 * z) := by
  rw [auxFactor_def, pade22_def]
  ring

/-- Value at zero: `auxFactor 0 = 1`. -/
@[simp, grind =]
theorem auxFactor_zero : auxFactor 0 = 1 := by simp [auxFactor_eq_pade22]

/-- Strict positivity of `Papers.arxiv_2507_22609.auxFactor` on `ℝ`. -/
theorem auxFactor_pos (z : ℝ) : 0 < auxFactor z := by
  rw [auxFactor_eq_pade22]; exact pade22_pos (2 * z)

/-- Auxiliary first-order step map `x ↦ χ` from `(eq:auxiliary_scheme)`:
`χ_i = (x_i * auxFactor ((h / 2) * F_i(x))) / ∑ j, x_j * auxFactor ((h / 2) * F_j(x))`. -/
noncomputable def auxStep {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  simplexNormalize (WithLp.toLp 2 fun i ↦ x i * auxFactor ((h / 2) * replicatorExcess f x i))

/-- Defining equality for `Papers.arxiv_2507_22609.auxStep`. -/
theorem auxStep_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    auxStep f h x =
      simplexNormalize (WithLp.toLp 2 fun i ↦ x i * auxFactor ((h / 2) * replicatorExcess f x i)) :=
  rfl

/-- Coordinatewise formula for `Papers.arxiv_2507_22609.auxStep`. -/
@[simp, grind =]
theorem auxStep_apply {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    auxStep f h x i =
      (x i * auxFactor ((h / 2) * replicatorExcess f x i)) /
        ∑ j : Fin N, x j * auxFactor ((h / 2) * replicatorExcess f x j) := by
  simp [auxStep_def]

/-- Exact identification `auxStep f h x = rationalHalfStage f (2 * h) x`. -/
theorem auxStep_eq_rationalHalfStage {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    auxStep f h x = rationalHalfStage f (2 * h) x := by
  ext i
  simp only [auxStep_apply, rationalHalfStage_apply, auxFactor_eq_pade22]
  congr 1 <;> [congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_]
  · congr 1; ring
  · congr 2; ring

/-- At zero stepsize `h = 0`, `auxStep f 0` fixes every `x ∈ ODE.massSimplex (Fin N) 1`. -/
@[simp]
theorem auxStep_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) :
    auxStep f 0 x = x := by
  rw [auxStep_eq_rationalHalfStage, mul_zero]
  exact rationalHalfStage_zero f hx

/-- Standalone trajectory generated by iterating `Papers.arxiv_2507_22609.auxStep`. -/
noncomputable def auxIterate {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x₀
  | n + 1 => auxStep f (hSeq n) (auxIterate f hSeq x₀ n)

/-- Defining equality for `Papers.arxiv_2507_22609.auxIterate`. -/
theorem auxIterate_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    auxIterate f hSeq x₀ = Nat.rec x₀ (fun n acc ↦ auxStep f (hSeq n) acc) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => change auxStep f (hSeq n) (auxIterate f hSeq x₀ n) = _; rw [ih]

/-- Initial value `auxIterate f hSeq x₀ 0 = x₀`. -/
@[simp, grind =]
theorem auxIterate_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    auxIterate f hSeq x₀ 0 = x₀ := rfl

/-- Step recurrence `χ^{n+1} = auxStep f (hSeq n) χ^n`. -/
@[simp, grind =]
theorem auxIterate_succ {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    auxIterate f hSeq x₀ (n + 1) = auxStep f (hSeq n) (auxIterate f hSeq x₀ n) := rfl

/-- Simplex invariance of `Papers.arxiv_2507_22609.auxStep`. -/
theorem mem_massSimplex_auxStep {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) :
    auxStep f h x ∈ ODE.massSimplex (Fin N) 1 := by
  rw [auxStep_eq_rationalHalfStage]
  exact mem_massSimplex_rationalHalfStage f (2 * h) hx

/-- Simplex invariance along `Papers.arxiv_2507_22609.auxIterate`. -/
theorem mem_massSimplex_auxIterate {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1) (n : ℕ) :
    auxIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 := by
  induction n with
  | zero => exact hx₀
  | succ n ih => exact mem_massSimplex_auxStep f (hSeq n) ih

/-- Face invariance of `Papers.arxiv_2507_22609.auxStep`. -/
theorem mem_faceSimplex_auxStep {N : ℕ} {I : Set (Fin N)}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ faceSimplex I) :
    auxStep f h x ∈ faceSimplex I := by
  rw [auxStep_eq_rationalHalfStage]
  exact mem_faceSimplex_rationalHalfStage f (2 * h) hx

/-- Face invariance along `Papers.arxiv_2507_22609.auxIterate`. -/
theorem mem_faceSimplex_auxIterate {N : ℕ} {I : Set (Fin N)}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ faceSimplex I) (n : ℕ) :
    auxIterate f hSeq x₀ n ∈ faceSimplex I := by
  induction n with
  | zero => exact hx₀
  | succ n ih => exact mem_faceSimplex_auxStep f (hSeq n) ih

/-- Strict positivity preservation under `Papers.arxiv_2507_22609.auxStep`. -/
theorem auxStep_pos {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ j : Fin N, 0 ≤ x j) (hsum : 0 < ∑ j : Fin N, x j)
    {i : Fin N} (hxi : 0 < x i) : 0 < auxStep f h x i := by
  rw [auxStep_eq_rationalHalfStage]
  exact rationalHalfStage_pos f (2 * h) hx hsum hxi

/-- Strict positivity preservation along `Papers.arxiv_2507_22609.auxIterate`. -/
theorem auxIterate_pos {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1)
    {i : Fin N} (hxi : 0 < x₀ i) (n : ℕ) : 0 < auxIterate f hSeq x₀ n i := by
  induction n with
  | zero => exact hxi
  | succ n ih =>
    have hn := mem_massSimplex_auxIterate f hSeq hx₀ n
    exact auxStep_pos f (hSeq n) hn.1 (by simp [hn.2]) ih

/-- Exact corner equilibrium preservation for `Papers.arxiv_2507_22609.auxStep`. -/
theorem auxStep_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ) (k : Fin N) :
    auxStep f h (cornerVec k) = cornerVec k := by
  rw [auxStep_eq_rationalHalfStage]
  exact rationalHalfStage_cornerVec f (2 * h) k

/-- Exact corner equilibrium preservation along `Papers.arxiv_2507_22609.auxIterate`. -/
theorem auxIterate_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ) (k : Fin N)
    (n : ℕ) : auxIterate f hSeq (cornerVec k) n = cornerVec k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [auxIterate_succ, ih, auxStep_cornerVec]

/-- Exact internal equilibrium preservation for `Papers.arxiv_2507_22609.auxStep`. -/
theorem auxStep_eq_self_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar) (h : ℝ) :
    auxStep f h xStar = xStar := by
  rw [auxStep_eq_rationalHalfStage]
  exact rationalHalfStage_eq_self_of_isInternalEquilibrium hx (2 * h)

/-- Exact internal equilibrium preservation along `Papers.arxiv_2507_22609.auxIterate`. -/
theorem auxIterate_eq_self_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar)
    (hSeq : ℕ → ℝ) (n : ℕ) : auxIterate f hSeq xStar n = xStar := by
  induction n with
  | zero => rfl
  | succ n ih => rw [auxIterate_succ, ih, auxStep_eq_self_of_isInternalEquilibrium hx]

/-- Uniform `(1 + h * Λ)`-Lipschitz regularity of `Papers.arxiv_2507_22609.auxStep` on
`ODE.massSimplex (Fin N) 1` for `h ∈ [0, T]` under `C¹` fitness regularity. -/
theorem exists_step_lipschitz_auxStep {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ Λ ≥ 0, ∀ h ∈ Icc 0 T, ∀ x ∈ ODE.massSimplex (Fin N) 1,
      ∀ y ∈ ODE.massSimplex (Fin N) 1,
        ‖auxStep f h x - auxStep f h y‖ ≤ (1 + h * Λ) * ‖x - y‖ := by
  obtain ⟨Λ, hΛ, hstep⟩ := exists_step_lipschitz_rationalHalfStage hf (2 * T)
  refine ⟨2 * Λ, by positivity, fun h hh x hx y hy ↦ ?_⟩
  rw [auxStep_eq_rationalHalfStage, auxStep_eq_rationalHalfStage]
  have h1 := hstep (2 * h) ⟨by linarith [hh.1], by linarith [hh.2]⟩ x hx y hy
  simpa only [show (2 * h) * Λ = h * (2 * Λ) by ring] using h1

/-- Uniform first-order Taylor expansion of `Papers.arxiv_2507_22609.auxStep` on
`ODE.massSimplex (Fin N) 1`: `‖auxStep f h ξ - (ξ + h • replicatorField f ξ)‖ ≤ C * h²` for
`h ∈ [0, T]`. (Corrects the scalar factor `1 / 2` in `arXiv:2507.22609v1`, line 505.) -/
theorem norm_auxStep_sub_taylor1_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContinuousOn f (ODE.massSimplex (Fin N) 1)) (T : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      ‖auxStep f h ξ - (ξ + h • replicatorField f ξ)‖ ≤ C * h ^ 2 := by
  obtain ⟨C, hC, hhalf⟩ := norm_rationalHalfStage_sub_taylor1_le hf (2 * T)
  refine ⟨4 * C, by positivity, fun h hh ξ hξ ↦ ?_⟩
  rw [auxStep_eq_rationalHalfStage]
  have h1 := hhalf (2 * h) ⟨by linarith [hh.1], by linarith [hh.2]⟩ ξ hξ
  simpa only [show (2 * h) / 2 = h by ring, show C * (2 * h) ^ 2 = (4 * C) * h ^ 2 by ring]
    using h1

/-- Local truncation error `x(t + h) - auxStep f h (x t)` of the auxiliary scheme. -/
noncomputable def auxLocalTruncError {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (t h : ℝ) : EuclideanSpace ℝ (Fin N) :=
  x (t + h) - auxStep f h (x t)

/-- Defining equality for `Papers.arxiv_2507_22609.auxLocalTruncError`. -/
theorem auxLocalTruncError_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (t h : ℝ) :
    auxLocalTruncError f x t h = x (t + h) - auxStep f h (x t) := rfl

/-- Coordinatewise formula for `Papers.arxiv_2507_22609.auxLocalTruncError`. -/
@[simp, grind =]
theorem auxLocalTruncError_apply {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (t h : ℝ) (i : Fin N) :
    auxLocalTruncError f x t h i = x (t + h) i - auxStep f h (x t) i := rfl

/-- Vanishing of `Papers.arxiv_2507_22609.auxLocalTruncError` at `h = 0` on
`ODE.massSimplex (Fin N) 1`. -/
@[simp]
theorem auxLocalTruncError_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (hxt : x t ∈ ODE.massSimplex (Fin N) 1) :
    auxLocalTruncError f x t 0 = 0 := by
  simp [auxLocalTruncError_def, auxStep_zero f hxt]

/-- **First-order consistency, uniform bound** (`thm:local_Estimate_Controller`): if `f` is `C¹`
on `ODE.massSimplex (Fin N) 1`, then `‖auxLocalTruncError f x t h‖ ≤ C * h²` uniformly for
`t ≥ 0` and `h ∈ [0, T]` along every continuous-time replicator trajectory `x`. -/
theorem auxLocalTruncError_uniform_bound {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ∈ Icc 0 T, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ‖auxLocalTruncError f x t h‖ ≤ C * h ^ 2 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨C_sol, hC_sol, htay⟩ := replicatorSol_taylor_order1 hf
  obtain ⟨C_num, hC_num, hstep⟩ := norm_auxStep_sub_taylor1_le hf_cont T
  refine ⟨max 1 (C_sol + C_num), by positivity, fun t ht h hh x hx ↦ ?_⟩
  have hsub : auxLocalTruncError f x t h =
      (x (t + h) - (x t + h • replicatorField f (x t))) -
        (auxStep f h (x t) - (x t + h • replicatorField f (x t))) := by
    rw [auxLocalTruncError_def]
    abel
  rw [hsub]
  calc ‖(x (t + h) - (x t + h • replicatorField f (x t))) -
          (auxStep f h (x t) - (x t + h • replicatorField f (x t)))‖
      ≤ ‖x (t + h) - (x t + h • replicatorField f (x t))‖ +
          ‖auxStep f h (x t) - (x t + h • replicatorField f (x t))‖ := norm_sub_le _ _
    _ ≤ C_sol * h ^ 2 + C_num * h ^ 2 :=
        add_le_add (htay t ht h hh.1 x hx) (hstep h hh (x t) (hx t ht).1)
    _ ≤ max 1 (C_sol + C_num) * h ^ 2 := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)

/-- **First-order consistency, asymptotic form**: `auxLocalTruncError f x t h = O(h²)` as
`h → 0⁺` under `C¹` fitness regularity. -/
theorem auxLocalTruncError_isBigO {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ s ∈ Ici (0 : ℝ),
      x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s)
    {t : ℝ} (ht : t ≥ 0) :
    (fun h ↦ auxLocalTruncError f x t h) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨C, _, hbound⟩ := auxLocalTruncError_uniform_bound hf 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ ?_⟩
  have h1 := hbound t ht h ⟨hh.1.le, hh.2.le⟩ x hx
  rwa [Real.norm_eq_abs, abs_pow, abs_of_pos hh.1]

/-- **Global linear convergence of the auxiliary scheme** (`thm:local_Estimate_Controller`): if `f`
is `C¹` on `ODE.massSimplex (Fin N) 1`, then for any horizon `T : ℝ` there exists `C > 0` such
that along any nonuniform mesh `{h_n}_{n < M}` with `0 < h_n` and `t_M ≤ T`,
`‖x(t_n) - χ^n‖ ≤ C * max_{i < M} h_i` for all `n ≤ M`. -/
theorem norm_sol_sub_auxIterate_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
      (x : ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ n < M, 0 < hSeq n) → timeGrid hSeq M ≤ T →
      x₀ ∈ ODE.massSimplex (Fin N) 1 → ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField f (x t)) t) →
      ∀ n ≤ M,
        ‖x (timeGrid hSeq n) - auxIterate f hSeq x₀ n‖ ≤ C * maxStepsize hSeq M := by
  obtain ⟨Λ, hΛ, hstep_lip⟩ := exists_step_lipschitz_auxStep hf T
  obtain ⟨C_loc, hC_loc, hloc⟩ := auxLocalTruncError_uniform_bound hf T
  refine ⟨max 1 (C_loc * max T 0 * Real.exp (Λ * max T 0)), by positivity,
    fun M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv ↦ ?_⟩
  obtain ⟨xCan, hxCan0, hxCan_sol, huniq⟩ := existsUnique_replicatorSol_on_Icc hf hx₀ (T := T)
  have heq_x : EqOn x xCan (Icc 0 T) := huniq x hx_cont hx0 hx_deriv
  have hh_nn : ∀ n < M, 0 ≤ hSeq n := fun n hn ↦ (hh n hn).le
  have hT_nn : 0 ≤ T := (timeGrid_nonneg hh_nn M le_rfl).trans hT
  let e : ℕ → ℝ := fun n ↦ ‖xCan (timeGrid hSeq n) - auxIterate f hSeq x₀ n‖
  have he_step : ∀ n < M, e (n + 1) ≤ (1 + hSeq n * Λ) * e n + C_loc * hSeq n ^ 2 := by
    intro n hn
    have hhn_nn : 0 ≤ hSeq n := (hh n hn).le
    have htn_nn : 0 ≤ timeGrid hSeq n := timeGrid_nonneg hh_nn n hn.le
    have htn1_le : timeGrid hSeq (n + 1) ≤ T := (timeGrid_mono hh_nn hn le_rfl).trans hT
    have hhn_Icc : hSeq n ∈ Icc 0 T :=
      ⟨hhn_nn, (by rw [timeGrid_succ] at htn1_le; linarith)⟩
    have hx_can_mem : xCan (timeGrid hSeq n) ∈ ODE.massSimplex (Fin N) 1 :=
      (hxCan_sol (timeGrid hSeq n) htn_nn).1
    have hxn_mem : auxIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 :=
      mem_massSimplex_auxIterate f hSeq hx₀ n
    have htri :
        e (n + 1) ≤
          ‖auxLocalTruncError f xCan (timeGrid hSeq n) (hSeq n)‖ +
            ‖auxStep f (hSeq n) (xCan (timeGrid hSeq n)) -
              auxStep f (hSeq n) (auxIterate f hSeq x₀ n)‖ := by
      change ‖xCan (timeGrid hSeq n + hSeq n) -
          auxStep f (hSeq n) (auxIterate f hSeq x₀ n)‖ ≤ _
      calc ‖xCan (timeGrid hSeq n + hSeq n) -
              auxStep f (hSeq n) (auxIterate f hSeq x₀ n)‖
          = ‖auxLocalTruncError f xCan (timeGrid hSeq n) (hSeq n) +
              (auxStep f (hSeq n) (xCan (timeGrid hSeq n)) -
                auxStep f (hSeq n) (auxIterate f hSeq x₀ n))‖ := by
              rw [auxLocalTruncError_def]; congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hloc_n := hloc (timeGrid hSeq n) htn_nn (hSeq n) hhn_Icc xCan hxCan_sol
    have hlip_n := hstep_lip (hSeq n) hhn_Icc (xCan (timeGrid hSeq n)) hx_can_mem
      (auxIterate f hSeq x₀ n) hxn_mem
    linarith
  have hgr := nonuniform_discrete_gronwall_sq
    (by simp [e, hxCan0]) hh_nn hT hΛ hC_loc.le he_step
  intro n hn
  have htn_Icc : timeGrid hSeq n ∈ Icc 0 T :=
    ⟨timeGrid_nonneg hh_nn n hn, (timeGrid_mono hh_nn hn le_rfl).trans hT⟩
  rw [heq_x htn_Icc]
  have hgrn := hgr n hn
  have hTmax : max T 0 = T := max_eq_left hT_nn
  calc ‖xCan (timeGrid hSeq n) - auxIterate f hSeq x₀ n‖
      = e n := rfl
    _ ≤ C_loc * T * Real.exp (Λ * T) * maxStepsize hSeq M := hgrn
    _ ≤ max 1 (C_loc * max T 0 * Real.exp (Λ * max T 0)) * maxStepsize hSeq M := by
        rw [hTmax]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (maxStepsize_nonneg hh_nn)

/-- **Maximum-norm global linear convergence of the auxiliary scheme**
(`thm:local_Estimate_Controller`): `sup_{0 ≤ n ≤ M} ‖x(t_n) - χ^n‖ ≤ C * max_{i < M} h_i`. -/
theorem sup_norm_sol_sub_auxIterate_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
      (x : ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ n < M, 0 < hSeq n) → timeGrid hSeq M ≤ T →
      x₀ ∈ ODE.massSimplex (Fin N) 1 → ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField f (x t)) t) →
      (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
          (fun n ↦ ‖x (timeGrid hSeq n) - auxIterate f hSeq x₀ n‖) ≤
        C * maxStepsize hSeq M := by
  obtain ⟨C, hC, hpt⟩ := norm_sol_sub_auxIterate_le hf T
  refine ⟨C, hC, fun M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv ↦ ?_⟩
  exact Finset.sup'_le _ _ fun n hn ↦
    hpt M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

/-- Uniform first-order Taylor expansion of the two-stage step `rationalStep f h ξ` under only
`C¹` fitness regularity: `‖rationalStep f h ξ - (ξ + h • replicatorField f ξ)‖ ≤ C * h²`. -/
theorem norm_rationalStep_sub_taylor1_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      ‖rationalStep f h ξ - (ξ + h • replicatorField f ξ)‖ ≤ C * h ^ 2 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex
    (fun ξ hξ ↦ contDiffAt_replicatorExcess (hf ξ hξ))
  obtain ⟨Cη, hCη, hη_sub⟩ := rationalHalfStage_sub_self_norm_le hf_cont
  let R : ℝ := max T 0 * M
  let Cp : ℝ := (6 + R) / 3
  let K₀ : ℝ := Cp * M ^ 2 + (L : ℝ) * Cη
  let K : ℝ := (1 + (N : ℝ)) * K₀
  have hCp : 0 ≤ Cp := by dsimp [Cp, R]; positivity
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨(N : ℝ) * K, by positivity, fun h hh ξ hξ ↦ ?_⟩
  let η := rationalHalfStage f h ξ
  have hη_mem : η ∈ ODE.massSimplex (Fin N) 1 := mem_massSimplex_rationalHalfStage f h hξ
  let z : Fin N → ℝ := fun i ↦ h * replicatorExcess f η i
  let r : Fin N → ℝ := fun i ↦ pade22 (z i) - (1 + h * replicatorExcess f ξ i)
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
  have hr_le : ∀ i : Fin N, |r i| ≤ K₀ * h ^ 2 := fun i ↦ by
    have hid :
        r i = (pade22 (z i) - (1 + z i)) +
          h * (replicatorExcess f η i - replicatorExcess f ξ i) := by
      dsimp [r, z]; ring
    have h1 := abs_pade22_sub_one_add_le (hz_le i)
    have hzi : |z i| ≤ M * h := by
      dsimp [z]; rw [abs_mul, abs_of_nonneg hh.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG η hη_mem i) hh.1
    have hp_bd : |pade22 (z i) - (1 + z i)| ≤ Cp * M ^ 2 * h ^ 2 := by
      calc |pade22 (z i) - (1 + z i)|
          ≤ Cp * |z i| ^ 2 := h1
        _ ≤ Cp * (M * h) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzi 2)
            hCp
        _ = Cp * M ^ 2 * h ^ 2 := by ring
    have hlin_bd : |h * (replicatorExcess f η i - replicatorExcess f ξ i)| ≤ (L : ℝ) * Cη * h ^ 2 :=
      by
        rw [abs_mul, abs_of_nonneg hh.1]
        calc h * |replicatorExcess f η i - replicatorExcess f ξ i|
            ≤ h * ((L : ℝ) * Cη * h) := mul_le_mul_of_nonneg_left (hη_F_diff i) hh.1
          _ = (L : ℝ) * Cη * h ^ 2 := by ring
    rw [hid]
    calc |(pade22 (z i) - (1 + z i)) + h * (replicatorExcess f η i - replicatorExcess f ξ i)|
        ≤ |pade22 (z i) - (1 + z i)| + |h * (replicatorExcess f η i - replicatorExcess f ξ i)| :=
          abs_add_le _ _
      _ ≤ Cp * M ^ 2 * h ^ 2 + (L : ℝ) * Cη * h ^ 2 := add_le_add hp_bd hlin_bd
      _ = K₀ * h ^ 2 := by dsimp [K₀]; ring
  have hξ_le : ∀ j : Fin N, |ξ j| ≤ 1 := fun j ↦ by
    rw [abs_of_nonneg (hξ.1 j)]
    calc ξ j ≤ ∑ k : Fin N, ξ k := Finset.single_le_sum (fun k _ ↦ hξ.1 k) (Finset.mem_univ j)
      _ = 1 := hξ.2
  let D : ℝ := ∑ j : Fin N, ξ j * pade22 (z j)
  have h1_sub_D : |1 - D| ≤ (N : ℝ) * K₀ * h ^ 2 := by
    have hsum1 : ∑ j : Fin N, ξ j * (1 + h * replicatorExcess f ξ j) = 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hξ.2]
      have h0 : ∑ j : Fin N, ξ j * (h * replicatorExcess f ξ j) = 0 := by
        calc ∑ j : Fin N, ξ j * (h * replicatorExcess f ξ j)
            = h * ∑ j : Fin N, ξ j * replicatorExcess f ξ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [sum_mul_replicatorExcess_eq_zero f hξ.2, mul_zero]
      rw [h0, add_zero]
    have hid : 1 - D = -(∑ j : Fin N, ξ j * r j) := by
      dsimp [D]
      rw [← hsum1, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [r]; ring
    rw [hid, abs_neg]
    calc |∑ j : Fin N, ξ j * r j|
        ≤ ∑ j : Fin N, |ξ j * r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, K₀ * h ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            simpa only [one_mul] using mul_le_mul (hξ_le j) (hr_le j) (abs_nonneg _) zero_le_one
      _ = (N : ℝ) * K₀ * h ^ 2 := by simp; ring
  have hN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    cases N with
    | zero => norm_num
    | succ n => push_cast; nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hK) (sq_nonneg h)),
    EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : Fin N, |rationalStep f h ξ i - (ξ + h • replicatorField f ξ) i| ≤ K * h ^ 2 :=
    fun i ↦ by
      have hD_pos : 0 < D := sum_mul_pade22_pos hξ z
      have hstep_mem : rationalStep f h ξ ∈ ODE.massSimplex (Fin N) 1 :=
        mem_massSimplex_rationalStep f h hξ
      have hstep_le : |rationalStep f h ξ i| ≤ 1 := by
        rw [abs_of_nonneg (hstep_mem.1 i)]
        calc rationalStep f h ξ i
            ≤ ∑ j : Fin N, rationalStep f h ξ j :=
              Finset.single_le_sum (fun j _ ↦ hstep_mem.1 j) (Finset.mem_univ i)
          _ = 1 := hstep_mem.2
      have hmulD : rationalStep f h ξ i * D =
          ξ i + h * replicatorField f ξ i + ξ i * r i := by
        rw [rationalStep_apply, replicatorField_apply]
        change (ξ i * pade22 (z i)) / D * D = _
        rw [div_mul_cancel₀ _ hD_pos.ne']
        dsimp [r]; ring
      have hid : rationalStep f h ξ i - (ξ + h • replicatorField f ξ) i =
          ξ i * r i + rationalStep f h ξ i * (1 - D) := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
      rw [hid]
      have htri := abs_add_le (ξ i * r i) (rationalStep f h ξ i * (1 - D))
      rw [abs_mul, abs_mul] at htri
      calc |ξ i * r i + rationalStep f h ξ i * (1 - D)|
          ≤ |ξ i| * |r i| + |rationalStep f h ξ i| * |1 - D| := htri
        _ ≤ 1 * (K₀ * h ^ 2) + 1 * ((N : ℝ) * K₀ * h ^ 2) :=
            add_le_add
              (mul_le_mul (hξ_le i) (hr_le i) (abs_nonneg _) zero_le_one)
              (mul_le_mul hstep_le h1_sub_D (abs_nonneg _) zero_le_one)
        _ = K * h ^ 2 := by dsimp [K]; ring
  calc ∑ i : Fin N, ((rationalStep f h ξ - (ξ + h • replicatorField f ξ)) i) ^ 2
      ≤ ∑ _ : Fin N, (K * h ^ 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = (N : ℝ) * (K * h ^ 2) ^ 2 := by simp
    _ ≤ (N : ℝ) ^ 2 * (K * h ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ = ((N : ℝ) * K * h ^ 2) ^ 2 := by ring

/-- Quadratic closeness `‖auxStep f h ξ - rationalStep f h ξ‖ ≤ C * h²` uniformly for
`h ∈ [0, T]` and `ξ ∈ ODE.massSimplex (Fin N) 1` under `C¹` fitness regularity. -/
theorem norm_auxStep_sub_rationalStep_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      ‖auxStep f h ξ - rationalStep f h ξ‖ ≤ C * h ^ 2 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨C₁, hC₁, haux⟩ := norm_auxStep_sub_taylor1_le hf_cont T
  obtain ⟨C₂, hC₂, hrat⟩ := norm_rationalStep_sub_taylor1_le hf T
  refine ⟨max 1 (C₁ + C₂), by positivity, fun h hh ξ hξ ↦ ?_⟩
  have hid : auxStep f h ξ - rationalStep f h ξ =
      (auxStep f h ξ - (ξ + h • replicatorField f ξ)) -
        (rationalStep f h ξ - (ξ + h • replicatorField f ξ)) := by abel
  rw [hid]
  calc ‖(auxStep f h ξ - (ξ + h • replicatorField f ξ)) -
          (rationalStep f h ξ - (ξ + h • replicatorField f ξ))‖
      ≤ ‖auxStep f h ξ - (ξ + h • replicatorField f ξ)‖ +
          ‖rationalStep f h ξ - (ξ + h • replicatorField f ξ)‖ := norm_sub_le _ _
    _ ≤ C₁ * h ^ 2 + C₂ * h ^ 2 := add_le_add (haux h hh ξ hξ) (hrat h hh ξ hξ)
    _ ≤ max 1 (C₁ + C₂) * h ^ 2 := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)

/-- **Local truncation error reproduction, uniform bound** (`thm:local_Estimate_Controller`): along
any continuous-time replicator trajectory `x` under `C¹` fitness regularity, the embedded difference
`auxStep f h (x t) - rationalStep f h (x t)` reproduces `localTruncError f x t h` to `O(h²)`. -/
theorem norm_auxStep_sub_rationalStep_sub_localTruncError_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ∈ Icc 0 T, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ‖(auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h‖ ≤ C * h ^ 2 := by
  obtain ⟨C, hC, haux⟩ := auxLocalTruncError_uniform_bound hf T
  refine ⟨C, hC, fun t ht h hh x hx ↦ ?_⟩
  have hid :
      (auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h =
        -(auxLocalTruncError f x t h) := by
    rw [localTruncError_def, auxLocalTruncError_def]
    abel
  rw [hid, norm_neg]
  exact haux t ht h hh x hx

/-- Coordinatewise form of
`Papers.arxiv_2507_22609.norm_auxStep_sub_rationalStep_sub_localTruncError_le`
(`thm:local_Estimate_Controller`). -/
theorem abs_auxStep_sub_rationalStep_sub_localTruncError_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ∈ Icc 0 T, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ∀ i : Fin N,
        |(auxStep f h (x t) i - rationalStep f h (x t) i) - localTruncError f x t h i| ≤
          C * h ^ 2 := by
  obtain ⟨C, hC, hnorm⟩ := norm_auxStep_sub_rationalStep_sub_localTruncError_le hf T
  refine ⟨C, hC, fun t ht h hh x hx i ↦ ?_⟩
  have hi : |((auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h) i| ≤
      ‖(auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le ((auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h) i
  have hpi : ((auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h) i =
      (auxStep f h (x t) i - rationalStep f h (x t) i) - localTruncError f x t h i := by
    simp only [PiLp.sub_apply]
  rw [← hpi]
  exact hi.trans (hnorm t ht h hh x hx)

/-- **Local truncation error reproduction, asymptotic form** (`thm:local_Estimate_Controller`):
`(auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h = O(h²)` as `h → 0⁺`. -/
theorem auxStep_sub_rationalStep_sub_localTruncError_isBigO {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ s ∈ Ici (0 : ℝ),
      x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s)
    {t : ℝ} (ht : t ≥ 0) :
    (fun h ↦ (auxStep f h (x t) - rationalStep f h (x t)) - localTruncError f x t h)
      =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨C, _, hbound⟩ := norm_auxStep_sub_rationalStep_sub_localTruncError_le hf 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ ?_⟩
  have h1 := hbound t ht h ⟨hh.1.le, hh.2.le⟩ x hx
  rwa [Real.norm_eq_abs, abs_pow, abs_of_pos hh.1]

end AuxiliaryScheme

/-! ## 3. Adaptive Admissibility Tolerances and PI Stepsize Controller -/

section AdaptivePIController

/-- Componentwise mixed tolerance threshold `τ_i = τ_i^{abs} + τ_i^{rel} * max (x_i) (ξ_i)`
from Section 4.2. -/
def adaptiveThreshold {N : ℕ} (τAbs τRel x ξ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ τAbs i + τRel i * max (x i) (ξ i)

/-- Defining equality for `Papers.arxiv_2507_22609.adaptiveThreshold`. -/
theorem adaptiveThreshold_def {N : ℕ} (τAbs τRel x ξ : EuclideanSpace ℝ (Fin N)) :
    adaptiveThreshold τAbs τRel x ξ =
      WithLp.toLp 2 fun i ↦ τAbs i + τRel i * max (x i) (ξ i) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2507_22609.adaptiveThreshold`. -/
@[simp, grind =]
theorem adaptiveThreshold_apply {N : ℕ} (τAbs τRel x ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    adaptiveThreshold τAbs τRel x ξ i = τAbs i + τRel i * max (x i) (ξ i) := rfl

/-- Positivity of `Papers.arxiv_2507_22609.adaptiveThreshold` whenever `0 < τAbs i`, `0 ≤ τRel i`,
and at least one of `x i, ξ i` is nonnegative (for example on `ODE.massSimplex (Fin N) 1`). -/
theorem adaptiveThreshold_pos {N : ℕ} {τAbs τRel x ξ : EuclideanSpace ℝ (Fin N)} {i : Fin N}
    (hAbs : 0 < τAbs i) (hRel : 0 ≤ τRel i) (hx : 0 ≤ x i) :
    0 < adaptiveThreshold τAbs τRel x ξ i := by
  rw [adaptiveThreshold_apply]
  have hmax : 0 ≤ max (x i) (ξ i) := le_trans hx (le_max_left _ _)
  exact add_pos_of_pos_of_nonneg hAbs (mul_nonneg hRel hmax)

/-- Normalized root-mean-square error estimate
`ε = √((1 / N) * ∑ i, ((x_i - ξ_i) / τ_i)²)` from Section 4.2. -/
noncomputable def normalizedErrorEstimate {N : ℕ}
    (x ξ τ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, ((x i - ξ i) / τ i) ^ 2)

/-- Defining equality for `Papers.arxiv_2507_22609.normalizedErrorEstimate`. -/
theorem normalizedErrorEstimate_def {N : ℕ} (x ξ τ : EuclideanSpace ℝ (Fin N)) :
    normalizedErrorEstimate x ξ τ =
      Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, ((x i - ξ i) / τ i) ^ 2) := rfl

/-- Nonnegativity of `Papers.arxiv_2507_22609.normalizedErrorEstimate`. -/
theorem normalizedErrorEstimate_nonneg {N : ℕ} (x ξ τ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ normalizedErrorEstimate x ξ τ :=
  Real.sqrt_nonneg _

/-- Zero value of `Papers.arxiv_2507_22609.normalizedErrorEstimate` when `x = ξ`. -/
@[simp]
theorem normalizedErrorEstimate_self {N : ℕ} (x τ : EuclideanSpace ℝ (Fin N)) :
    normalizedErrorEstimate x x τ = 0 := by
  simp [normalizedErrorEstimate_def]

/-- Characterization `normalizedErrorEstimate x ξ τ = 0 ↔ x = ξ` for `0 < N` and nonzero
thresholds `τ i ≠ 0`. -/
theorem normalizedErrorEstimate_eq_zero_iff {N : ℕ} (hN : 0 < N)
    {x ξ τ : EuclideanSpace ℝ (Fin N)} (hτ : ∀ i : Fin N, τ i ≠ 0) :
    normalizedErrorEstimate x ξ τ = 0 ↔ x = ξ := by
  rw [normalizedErrorEstimate_def, Real.sqrt_eq_zero (by positivity)]
  have hNi : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [mul_eq_zero, or_iff_right hNi, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, div_eq_zero_iff, or_iff_left (hτ i), sub_eq_zero] at hi
    exact hi
  · rintro rfl i _
    simp

/-- Scaling bound on `Papers.arxiv_2507_22609.normalizedErrorEstimate` when all thresholds satisfy
`τMin ≤ τ i` (`0 < τMin`): `normalizedErrorEstimate x ξ τ ≤ ‖x - ξ‖ / (√N * τMin)`. -/
theorem normalizedErrorEstimate_le_norm_div {N : ℕ}
    {x ξ τ : EuclideanSpace ℝ (Fin N)} {τMin : ℝ} (hτMin : 0 < τMin)
    (hτ : ∀ i : Fin N, τMin ≤ τ i) :
    normalizedErrorEstimate x ξ τ ≤ ‖x - ξ‖ / (Real.sqrt N * τMin) := by
  by_cases hN : N = 0
  · subst hN; simp [normalizedErrorEstimate_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hden_pos : 0 < Real.sqrt N * τMin := mul_pos (Real.sqrt_pos.mpr hN_pos) hτMin
  rw [normalizedErrorEstimate_def, ← Real.sqrt_sq (div_nonneg (norm_nonneg _) hden_pos.le)]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ i : Fin N, ((x i - ξ i) / τ i) ^ 2 ≤ ‖x - ξ‖ ^ 2 / τMin ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq (x - ξ), Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hτMin)
      (pow_le_pow_left₀ hτMin.le (hτ i) 2)
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, ((x i - ξ i) / τ i) ^ 2
      ≤ (N : ℝ)⁻¹ * (‖x - ξ‖ ^ 2 / τMin ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (‖x - ξ‖ / (Real.sqrt N * τMin)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le]
        field_simp [hN_pos.ne', hτMin.ne']

/-- Adaptive step acceptance predicate `ε ≤ 1` from Section 4.2. -/
def IsAdaptiveStepAccepted (ε : ℝ) : Prop := ε ≤ 1

/-- Equivalence characterization for `Papers.arxiv_2507_22609.IsAdaptiveStepAccepted`. -/
@[simp, grind =]
theorem isAdaptiveStepAccepted_iff (ε : ℝ) : IsAdaptiveStepAccepted ε ↔ ε ≤ 1 := Iff.rfl

/-- Minimum component threshold `min_i τ_i` (`0` when `N = 0`) appearing in `(eq:PI_Controller)`. -/
def piControllerMinThreshold {N : ℕ} (τ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if hN : 0 < N then (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ τ i)
  else 0

/-- Defining equality for `Papers.arxiv_2507_22609.piControllerMinThreshold`. -/
theorem piControllerMinThreshold_def {N : ℕ} (τ : EuclideanSpace ℝ (Fin N)) :
    piControllerMinThreshold τ =
      if hN : 0 < N then
        (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ τ i)
      else 0 := rfl

/-- Coordinate lower bound `piControllerMinThreshold τ ≤ τ i` for every `i : Fin N`. -/
theorem piControllerMinThreshold_le {N : ℕ} (τ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    piControllerMinThreshold τ ≤ τ i := by
  have hN : 0 < N := Fin.pos i
  rw [piControllerMinThreshold_def]
  split_ifs
  exact Finset.inf'_le (fun j ↦ τ j) (Finset.mem_univ i)

/-- Strict positivity of `Papers.arxiv_2507_22609.piControllerMinThreshold` when `0 < N` and all
component thresholds are positive. -/
theorem piControllerMinThreshold_pos {N : ℕ} (hN : 0 < N) {τ : EuclideanSpace ℝ (Fin N)}
    (hτ : ∀ i : Fin N, 0 < τ i) :
    0 < piControllerMinThreshold τ := by
  rw [piControllerMinThreshold_def]
  split_ifs
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hτ i

/-- PI stepsize update formula `(eq:PI_Controller)`:
`h_{n+1} = h_n * min γMax (max γMin (γ * (τMin / ε_n) ^ (α - β) * (ε_{n-1} / ε_n) ^ β))`. -/
noncomputable def piStepUpdate (h τMin ε εPrev α β γ γMin γMax : ℝ) : ℝ :=
  h * min γMax (max γMin (γ * (τMin / ε) ^ (α - β) * (εPrev / ε) ^ β))

/-- Defining equality for `Papers.arxiv_2507_22609.piStepUpdate`. -/
theorem piStepUpdate_def (h τMin ε εPrev α β γ γMin γMax : ℝ) :
    piStepUpdate h τMin ε εPrev α β γ γMin γMax =
      h * min γMax (max γMin (γ * (τMin / ε) ^ (α - β) * (εPrev / ε) ^ β)) := rfl

/-- Unconditional upper bound `piStepUpdate ... ≤ γMax * h` for `0 ≤ h`. -/
theorem piStepUpdate_le_mul {h : ℝ} (hh : 0 ≤ h) (τMin ε εPrev α β γ γMin γMax : ℝ) :
    piStepUpdate h τMin ε εPrev α β γ γMin γMax ≤ γMax * h := by
  rw [piStepUpdate_def, mul_comm γMax h]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hh

/-- Unconditional lower bound `γMin * h ≤ piStepUpdate ...` when `γMin ≤ γMax` and `0 ≤ h`. -/
theorem piStepUpdate_ge_mul {h γMin γMax : ℝ} (hh : 0 ≤ h) (hγ : γMin ≤ γMax)
    (τMin ε εPrev α β γ : ℝ) :
    γMin * h ≤ piStepUpdate h τMin ε εPrev α β γ γMin γMax := by
  rw [piStepUpdate_def, mul_comm γMin h]
  exact mul_le_mul_of_nonneg_left (le_min hγ (le_max_left _ _)) hh

/-- Strict positivity of `Papers.arxiv_2507_22609.piStepUpdate` when `0 < h` and
`0 < γMin ≤ γMax`. -/
theorem piStepUpdate_pos {h γMin γMax : ℝ} (hh : 0 < h) (hMin : 0 < γMin) (hγ : γMin ≤ γMax)
    (τMin ε εPrev α β γ : ℝ) :
    0 < piStepUpdate h τMin ε εPrev α β γ γMin γMax :=
  lt_of_lt_of_le (mul_pos hMin hh) (piStepUpdate_ge_mul hh.le hγ τMin ε εPrev α β γ)

/-- Stepsize non-increase guarantee following a rejected step (`γMax = 1`):
`piStepUpdate h τMin ε εPrev α β γ γMin 1 ≤ h` for `0 ≤ h`. -/
theorem piStepUpdate_rejected_le {h : ℝ} (hh : 0 ≤ h) (τMin ε εPrev α β γ γMin : ℝ) :
    piStepUpdate h τMin ε εPrev α β γ γMin 1 ≤ h := by
  simpa only [one_mul] using piStepUpdate_le_mul hh τMin ε εPrev α β γ γMin 1

/-- Order `r = 2` used in the Section 4.2 PI controller constants. -/
def piOrder : ℕ := 2

/-- Proportional-integral gain `α = 0.7 / 2` from Section 4.2. -/
noncomputable def piAlpha : ℝ := (0.7 : ℝ) / (piOrder : ℝ)

/-- Integral gain `β = 0.4 / 2` from Section 4.2. -/
noncomputable def piBeta : ℝ := (0.4 : ℝ) / (piOrder : ℝ)

/-- Safety factor `γ = (0.25) ^ (1 / 2)` from Section 4.2. -/
noncomputable def piGamma : ℝ := (0.25 : ℝ) ^ ((1 : ℝ) / (piOrder : ℝ))

/-- Lower stepsize ratio clamp `γ_min = 0.1` from Section 4.2. -/
def piGammaMin : ℝ := 0.1

/-- Upper stepsize ratio clamp `γ_max = 5` from Section 4.2. -/
def piGammaMax : ℝ := 5

/-- Exact evaluation `Papers.arxiv_2507_22609.piGamma = 1 / 2`. -/
theorem piGamma_eq : piGamma = 1 / 2 := by
  rw [piGamma, piOrder]
  norm_num

/-- Verification that the Section 4.2 controller clamps satisfy `0 < piGammaMin`, `piGammaMin ≤ 1`,
`1 ≤ piGammaMax`, and `piGammaMin ≤ piGammaMax`. -/
theorem piGamma_bounds :
    0 < piGammaMin ∧ piGammaMin ≤ 1 ∧ 1 ≤ piGammaMax ∧ piGammaMin ≤ piGammaMax := by
  simp only [piGammaMin, piGammaMax]
  norm_num

/-- Exact evaluation `Papers.arxiv_2507_22609.piAlpha = 7 / 20`. -/
theorem piAlpha_eq : piAlpha = 7 / 20 := by
  rw [piAlpha, piOrder]
  norm_num

/-- Exact evaluation `Papers.arxiv_2507_22609.piBeta = 1 / 5`. -/
theorem piBeta_eq : piBeta = 1 / 5 := by
  rw [piBeta, piOrder]
  norm_num

/-- Positivity and clamping bounds for `Papers.arxiv_2507_22609.piStepUpdate` instantiated with
the Section 4.2 PI controller parameters `piAlpha`, `piBeta`, `piGamma`, `piGammaMin`, and
`piGammaMax`. -/
theorem piStepUpdate_paper_params_bounds {h : ℝ} (hh : 0 < h) (τMin ε εPrev : ℝ) :
    0 < piStepUpdate h τMin ε εPrev piAlpha piBeta piGamma piGammaMin piGammaMax ∧
      piGammaMin * h ≤
        piStepUpdate h τMin ε εPrev piAlpha piBeta piGamma piGammaMin piGammaMax ∧
      piStepUpdate h τMin ε εPrev piAlpha piBeta piGamma piGammaMin piGammaMax ≤
        piGammaMax * h :=
  ⟨piStepUpdate_pos hh piGamma_bounds.1 piGamma_bounds.2.2.2 τMin ε εPrev piAlpha piBeta piGamma,
    piStepUpdate_ge_mul hh.le piGamma_bounds.2.2.2 τMin ε εPrev piAlpha piBeta piGamma,
    piStepUpdate_le_mul hh.le τMin ε εPrev piAlpha piBeta piGamma piGammaMin piGammaMax⟩

/-- Quadratic scaling `normalizedErrorEstimate (rationalStep f h ξ) (auxStep f h ξ) τ ≤ C * h²`
of the Section 4.2 embedded error estimator on `ODE.massSimplex (Fin N) 1` (`0 < N`, `0 < τAbs`,
`0 ≤ τRel`, `h ∈ [0, T]`) under `C¹` fitness regularity. -/
theorem adaptive_errorEstimate_uniform_bound {N : ℕ} (hN : 0 < N)
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    {τAbs τRel : EuclideanSpace ℝ (Fin N)} (hAbs : ∀ i : Fin N, 0 < τAbs i)
    (hRel : ∀ i : Fin N, 0 ≤ τRel i) (T : ℝ) :
    ∃ C > 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      let xNext := rationalStep f h ξ
      let χNext := auxStep f h ξ
      normalizedErrorEstimate xNext χNext
        (adaptiveThreshold τAbs τRel xNext χNext) ≤ C * h ^ 2 := by
  obtain ⟨Cdiff, hCdiff, hdiff⟩ := norm_auxStep_sub_rationalStep_le hf T
  let τMin : ℝ := piControllerMinThreshold τAbs
  have hτMin : 0 < τMin := piControllerMinThreshold_pos hN hAbs
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨Cdiff / (Real.sqrt N * τMin), by positivity, fun h hh ξ hξ ↦ ?_⟩
  dsimp only
  let xNext := rationalStep f h ξ
  let χNext := auxStep f h ξ
  let τ := adaptiveThreshold τAbs τRel xNext χNext
  have hxNext_mem : xNext ∈ ODE.massSimplex (Fin N) 1 := mem_massSimplex_rationalStep f h hξ
  have hτ_ge : ∀ i : Fin N, τMin ≤ τ i := fun i ↦ by
    have h1 : τMin ≤ τAbs i := piControllerMinThreshold_le τAbs i
    have h2 : 0 ≤ τRel i * max (xNext i) (χNext i) :=
      mul_nonneg (hRel i) ((hxNext_mem.1 i).trans (le_max_left _ _))
    exact h1.trans (by rw [adaptiveThreshold_apply]; linarith)
  have hnd := normalizedErrorEstimate_le_norm_div (x := xNext) (ξ := χNext) hτMin hτ_ge
  have hnorm_symm : ‖xNext - χNext‖ = ‖auxStep f h ξ - rationalStep f h ξ‖ := norm_sub_rev _ _
  calc normalizedErrorEstimate xNext χNext τ
      ≤ ‖xNext - χNext‖ / (Real.sqrt N * τMin) := hnd
    _ ≤ (Cdiff * h ^ 2) / (Real.sqrt N * τMin) := by
        rw [hnorm_symm]
        exact div_le_div_of_nonneg_right (hdiff h hh ξ hξ) (by positivity)
    _ = Cdiff / (Real.sqrt N * τMin) * h ^ 2 := by ring

end AdaptivePIController

end Papers.arxiv_2507_22609
