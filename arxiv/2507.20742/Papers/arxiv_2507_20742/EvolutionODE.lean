module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yildiz, D. Kayki, E. Gudekli,
   "Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742,
   https://arxiv.org/abs/2507.20742v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Yıldız, D. Kaykı, and E. Güdekli,
"Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742 (v1),
https://arxiv.org/abs/2507.20742v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20742.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity Norm Framework: Matrix Evolution ODEs, Well-Posedness, and Bounds

This module formalizes the existence, uniqueness, nonsingularity preservation, trace-integral
growth envelopes, and continuity norm bounds for the linear matrix evolution systems in
Sections 1.4, 1.5, 3.5, and Appendix A of `arXiv:2507.20742v1`
(*Continuity Norm Framework for the Evolution of Nonsingular Matrices*,
L. Yıldız, D. Kaykı, and E. Güdekli):

1. **Propagator solutions (`Papers.arxiv_2507_20742.leftEvolutionSol`,
   `Papers.arxiv_2507_20742.twoSidedPropagatorSol`)**:
   explicit time-ordered Dyson propagator solutions for both the one-sided evolution equation
   $\frac{dM}{dt} = A(t) M(t)$ (Section 1.4, Eq. (4))
   and the two-sided system $\frac{dM}{dt} = A(t) M(t) + M(t) B(t)$ (Section 1.5, Theorem 1,
   and Appendix A) on $[t_0, t_f]$, with initial value verification,
   `HasDerivAt` / `HasDerivWithinAt` differentiation, and global $C^1$ regularity.
2. **Compact-interval uniqueness
   (`Papers.arxiv_2507_20742.eqOn_twoSidedPropagatorSol_of_hasDerivWithinAt`,
   `Papers.arxiv_2507_20742.eqOn_leftEvolutionSol_of_hasDerivWithinAt`,
   `Papers.arxiv_2507_20742.existsUnique_twoSidedPropagatorSol`)**:
   uniqueness of solutions to the initial value problem on $[t_0, t_f]$ via adjoint-propagator
   conjugation and mean-value constancy (Appendix A, Steps 1–2).
3. **Determinant evolution, strict nonsingularity, and boundedness
   (`Papers.arxiv_2507_20742.det_twoSidedPropagatorSol`,
   `Papers.arxiv_2507_20742.exists_pos_abs_det_twoSidedPropagatorSol`,
   `Papers.arxiv_2507_20742.exists_bound_abs_integral_trace`,
   `Papers.arxiv_2507_20742.exists_bound_continuityFunctional_twoSidedPropagatorSol`,
   `Papers.arxiv_2507_20742.exists_bound_continuityNormOp_twoSidedPropagatorSol`,
   `Papers.arxiv_2507_20742.exists_bound_continuityNormFrob_twoSidedPropagatorSol`,
   `Papers.arxiv_2507_20742.theorem_1_existence_and_uniqueness`)**:
   exact Liouville–Abel–Jacobi determinant evolution
   $\det M(t) = \det M_0 \exp(\int_{t_0}^t \mathrm{Tr}[A(\tau) + B(\tau)]\,d\tau)$, uniform
   strictly positive determinant lower bound $\exists \delta' > 0,\, |\det M(t)| > \delta'$,
   compact-interval trace-integral bound (Section 3.5, Eq. (14)), and
   automatic boundedness of both `continuityFunctional` and the operator/Frobenius continuity norms
   on $[t_0, t_f]$ (Appendix A, Steps 3–4, and Theorem 1).

## Main declarations

* `Papers.arxiv_2507_20742.leftEvolutionSol`
* `Papers.arxiv_2507_20742.twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.hasDerivAt_leftEvolutionSol`
* `Papers.arxiv_2507_20742.hasDerivAt_twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.eqOn_twoSidedPropagatorSol_of_hasDerivWithinAt`
* `Papers.arxiv_2507_20742.existsUnique_twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.det_twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.exists_pos_abs_det_twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.exists_bound_abs_integral_trace`
* `Papers.arxiv_2507_20742.exists_bound_continuityFunctional_twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.exists_bound_continuityNormOp_twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.exists_bound_continuityNormFrob_twoSidedPropagatorSol`
* `Papers.arxiv_2507_20742.theorem_1_existence_and_uniqueness`
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped Topology ContDiff

namespace Papers.arxiv_2507_20742

section EvolutionOperatorNorm

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Propagator solution `M(t) = U_A(t, t₀) * M₀` to the left matrix evolution equation
`dM/dt = A(t) * M(t)` on `[t₀, t_f]` with initial value `M(t₀) = M₀`. -/
noncomputable def leftEvolutionSol (A : ℝ → Matrix n n ℝ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (M₀ : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t t₀ * M₀

/-- Defining formula for `Papers.arxiv_2507_20742.leftEvolutionSol`. -/
theorem leftEvolutionSol_def (A : ℝ → Matrix n n ℝ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (M₀ : Matrix n n ℝ) (t : ℝ) :
    leftEvolutionSol A t₀ t_f h_tf M₀ t =
      TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t t₀ * M₀ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.leftEvolutionSol`. -/
@[simp, grind =]
theorem leftEvolutionSol_apply (A : ℝ → Matrix n n ℝ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (M₀ : Matrix n n ℝ) (t : ℝ) :
    leftEvolutionSol A t₀ t_f h_tf M₀ t =
      TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t t₀ * M₀ := rfl

/-- At the initial time `t₀`, `leftEvolutionSol A t₀ t_f h_tf M₀ t₀ = M₀` whenever `A` is
continuous on `[t₀, t_f]`. -/
theorem leftEvolutionSol_at_left {A : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (M₀ : Matrix n n ℝ) :
    leftEvolutionSol A t₀ t_f h_tf M₀ t₀ = M₀ := by
  rw [leftEvolutionSol_apply,
    TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn h_tf hA),
    one_mul]

/-- At every `t ∈ [t₀, t_f]`, `leftEvolutionSol A t₀ t_f h_tf M₀` has derivative
`A t * leftEvolutionSol A t₀ t_f h_tf M₀ t` when `A` is continuous on `[t₀, t_f]`. -/
theorem hasDerivAt_leftEvolutionSol {A : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (M₀ : Matrix n n ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    HasDerivAt (leftEvolutionSol A t₀ t_f h_tf M₀)
      (A t * leftEvolutionSol A t₀ t_f h_tf M₀ t) t := by
  refine ((TauCeti.hasDerivAt_linearPropagator_extendIcc_left h_tf hA ht t₀).mul_const
    M₀).congr_deriv ?_
  simp only [leftEvolutionSol_apply, Matrix.mul_assoc]

/-- Two-sided propagator solution `M(t) = U_A(t, t₀) * M₀ * U_{-B}(t₀, t)` to the linear
matrix evolution equation `dM/dt = A(t) * M(t) + M(t) * B(t)` on `[t₀, t_f]` with initial value
`M(t₀) = M₀`. -/
noncomputable def twoSidedPropagatorSol (A B : ℝ → Matrix n n ℝ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (M₀ : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t t₀ * M₀ *
    TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (-B)) t₀ t

/-- Defining formula for `Papers.arxiv_2507_20742.twoSidedPropagatorSol`. -/
theorem twoSidedPropagatorSol_def (A B : ℝ → Matrix n n ℝ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (M₀ : Matrix n n ℝ) (t : ℝ) :
    twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t =
      TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t t₀ * M₀ *
        TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (-B)) t₀ t := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.twoSidedPropagatorSol`. -/
@[simp, grind =]
theorem twoSidedPropagatorSol_apply (A B : ℝ → Matrix n n ℝ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (M₀ : Matrix n n ℝ) (t : ℝ) :
    twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t =
      TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t t₀ * M₀ *
        TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (-B)) t₀ t := rfl

/-- When `B = 0`, `twoSidedPropagatorSol` coincides with `leftEvolutionSol` for continuous `A`
on `[t₀, t_f]`. -/
theorem twoSidedPropagatorSol_zero_right {A : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (M₀ : Matrix n n ℝ) (t : ℝ) :
    twoSidedPropagatorSol A (fun _ ↦ 0) t₀ t_f h_tf M₀ t =
      leftEvolutionSol A t₀ t_f h_tf M₀ t := by
  have hext : TauCeti.extendIcc t₀ t_f h_tf (-(fun _ : ℝ ↦ (0 : Matrix n n ℝ))) =
      fun _ ↦ (0 : Matrix n n ℝ) := by
    ext s i j
    simp [TauCeti.extendIcc_apply]
  rw [twoSidedPropagatorSol_apply, hext, TauCeti.linearPropagator_const, smul_zero,
    NormedSpace.exp_zero, Matrix.mul_one, leftEvolutionSol_apply]

/-- At the initial time `t₀`, `twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t₀ = M₀` whenever `A` and
`B` are continuous on `[t₀, t_f]`. -/
theorem twoSidedPropagatorSol_at_left {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (M₀ : Matrix n n ℝ) :
    twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t₀ = M₀ := by
  rw [twoSidedPropagatorSol_apply,
    TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn h_tf hA),
    TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn h_tf hB.neg),
    one_mul, mul_one]

/-- At every `t ∈ [t₀, t_f]`, `twoSidedPropagatorSol A B t₀ t_f h_tf M₀` satisfies the two-sided
matrix ODE `M'(t) = A(t) * M(t) + M(t) * B(t)`. -/
theorem hasDerivAt_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (M₀ : Matrix n n ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    HasDerivAt (twoSidedPropagatorSol A B t₀ t_f h_tf M₀)
      (A t * twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t +
        twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t * B t) t := by
  have hUL := (TauCeti.hasDerivAt_linearPropagator_extendIcc_left h_tf hA ht t₀).mul_const M₀
  have hUR := TauCeti.hasDerivAt_linearPropagator_extendIcc_right h_tf hB.neg t₀ ht
  refine (hUL.mul hUR).congr_deriv ?_
  simp only [twoSidedPropagatorSol_apply, Pi.neg_apply, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Within `[t₀, t_f]`, `twoSidedPropagatorSol A B t₀ t_f h_tf M₀` satisfies
`HasDerivWithinAt M (A t * M t + M t * B t) (Icc t₀ t_f) t` at every `t ∈ [t₀, t_f]`. -/
theorem hasDerivWithinAt_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (M₀ : Matrix n n ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    HasDerivWithinAt (twoSidedPropagatorSol A B t₀ t_f h_tf M₀)
      (A t * twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t +
        twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t * B t) (Icc t₀ t_f) t :=
  (hasDerivAt_twoSidedPropagatorSol h_tf hA hB M₀ ht).hasDerivWithinAt

/-- When `A` and `B` are continuous on `[t₀, t_f]`, `twoSidedPropagatorSol A B t₀ t_f h_tf M₀` is
globally `C^1` on `ℝ` (and hence `ContDiffOn ℝ 1` on `[t₀, t_f]`). -/
theorem contDiff_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (M₀ : Matrix n n ℝ) :
    ContDiff ℝ 1 (twoSidedPropagatorSol A B t₀ t_f h_tf M₀) := by
  let Aext := TauCeti.extendIcc t₀ t_f h_tf A
  let Bext := TauCeti.extendIcc t₀ t_f h_tf (-B)
  have hAext : Continuous Aext := TauCeti.continuous_extendIcc_of_continuousOn h_tf hA
  have hBext : Continuous Bext := TauCeti.continuous_extendIcc_of_continuousOn h_tf hB.neg
  have hderiv : ∀ t : ℝ, HasDerivAt (twoSidedPropagatorSol A B t₀ t_f h_tf M₀)
      (Aext t * twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t -
        twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t * Bext t) t := by
    intro t
    have h1 := (TauCeti.hasDerivAt_linearPropagator_left hAext t t₀).mul_const M₀
    have h2 := TauCeti.hasDerivAt_linearPropagator_right hBext t₀ t
    refine (h1.mul h2).congr_deriv ?_
    simp only [twoSidedPropagatorSol_apply, Aext, Bext, Matrix.mul_neg, ← sub_eq_add_neg,
      Matrix.mul_assoc]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have hcont_sol : Continuous (twoSidedPropagatorSol A B t₀ t_f h_tf M₀) := by
    refine ((TauCeti.continuous_linearPropagator hAext).comp
      (continuous_id.prodMk continuous_const)).mul_const M₀ |>.mul ?_
    exact (TauCeti.continuous_linearPropagator hBext).comp (continuous_const.prodMk continuous_id)
  have hderiv_eq : (fun t ↦ deriv (twoSidedPropagatorSol A B t₀ t_f h_tf M₀) t) =
      fun t ↦ Aext t * twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t -
        twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t * Bext t :=
    funext fun t ↦ (hderiv t).deriv
  change Continuous (fun t ↦ deriv (twoSidedPropagatorSol A B t₀ t_f h_tf M₀) t)
  rw [hderiv_eq]
  exact (hAext.mul hcont_sol).sub (hcont_sol.mul hBext)

private lemma twoSidedPropagatorSol_entry_hasDerivAt {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (M₀ : Matrix n n ℝ) :
    let M := twoSidedPropagatorSol A B t₀ t_f h_tf M₀
    let M' : ℝ → Matrix n n ℝ := fun t ↦
      TauCeti.extendIcc t₀ t_f h_tf A t * M t - M t * TauCeti.extendIcc t₀ t_f h_tf (-B) t
    (∀ t i j, HasDerivAt (fun s ↦ M s i j) (M' t i j) t) ∧
      (∀ i j, Continuous (fun t ↦ M' t i j)) := by
  intro M M'
  let Aext := TauCeti.extendIcc t₀ t_f h_tf A
  let Bext := TauCeti.extendIcc t₀ t_f h_tf (-B)
  have hAext : Continuous Aext := TauCeti.continuous_extendIcc_of_continuousOn h_tf hA
  have hBext : Continuous Bext := TauCeti.continuous_extendIcc_of_continuousOn h_tf hB.neg
  have hderiv : ∀ t : ℝ, HasDerivAt M (M' t) t := by
    intro t
    have h1 := (TauCeti.hasDerivAt_linearPropagator_left hAext t t₀).mul_const M₀
    have h2 := TauCeti.hasDerivAt_linearPropagator_right hBext t₀ t
    refine (h1.mul h2).congr_deriv ?_
    simp only [M, M', twoSidedPropagatorSol_apply, Aext, Bext, Matrix.mul_neg, ← sub_eq_add_neg,
      Matrix.mul_assoc]
  have hcont_sol : Continuous M := (contDiff_twoSidedPropagatorSol h_tf hA hB M₀).continuous
  have hcont_M' : Continuous M' := (hAext.mul hcont_sol).sub (hcont_sol.mul hBext)
  let e : n → n → Matrix n n ℝ →L[ℝ] ℝ := fun i j ↦
    LinearMap.mkContinuous
      { toFun := fun X ↦ X i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun X ↦ by
        change ‖X i j‖ ≤ 1 * ‖X‖
        rw [one_mul]
        exact Matrix.norm_apply_le_linfty_opNorm X i j
  exact ⟨fun t i j ↦ (e i j).hasFDerivAt.comp_hasDerivAt t (hderiv t),
    fun i j ↦ (e i j).continuous.comp hcont_M'⟩

/-- **Uniqueness on `[t₀, t_f]` for two-sided linear matrix ODEs**: any trajectory `N` solving
`HasDerivWithinAt N (A t * N t + N t * B t) (Icc t₀ t_f) t` on `[t₀, t_f]` with `N t₀ = M₀`
agrees with `twoSidedPropagatorSol A B t₀ t_f h_tf M₀` everywhere on `[t₀, t_f]`. -/
theorem eqOn_twoSidedPropagatorSol_of_hasDerivWithinAt {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    {M₀ : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ} (hN0 : N t₀ = M₀)
    (hN : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt N (A t * N t + N t * B t) (Icc t₀ t_f) t) :
    EqOn N (twoSidedPropagatorSol A B t₀ t_f h_tf M₀) (Icc t₀ t_f) := by
  intro t ht
  have hAext : Continuous (TauCeti.extendIcc t₀ t_f h_tf A) :=
    TauCeti.continuous_extendIcc_of_continuousOn h_tf hA
  have hBext : Continuous (TauCeti.extendIcc t₀ t_f h_tf (-B)) :=
    TauCeti.continuous_extendIcc_of_continuousOn h_tf hB.neg
  let VL : ℝ → Matrix n n ℝ :=
    fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t₀ s
  let VR : ℝ → Matrix n n ℝ :=
    fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (-B)) s t₀
  let W : ℝ → Matrix n n ℝ := fun s ↦ VL s * N s * VR s
  have hW_deriv : ∀ s ∈ Icc t₀ t_f, HasDerivWithinAt W (0 : Matrix n n ℝ) (Icc t₀ t_f) s := by
    intro s hs
    have hVL := TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_right h_tf hA t₀ hs
    have hVR := TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_left h_tf hB.neg hs t₀
    refine ((hVL.mul (hN s hs)).mul hVR).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hW_const : W t = W t₀ := by
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hW_deriv
      (fun _ _ ↦ norm_zero.le) (convex_Icc t₀ t_f) (left_mem_Icc.mpr h_tf) ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hWt0 : W t₀ = M₀ := by
    simp only [W, VL, VR, TauCeti.linearPropagator_self hAext t₀,
      TauCeti.linearPropagator_self hBext t₀, one_mul, mul_one, hN0]
  rw [hWt0] at hW_const
  let UL := TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf A) t t₀
  let UR := TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (-B)) t₀ t
  calc
    N t = (UL * VL t) * N t * (VR t * UR) := by
          rw [TauCeti.linearPropagator_mul_swap hAext t t₀,
            TauCeti.linearPropagator_mul_swap hBext t t₀, one_mul, mul_one]
    _ = UL * W t * UR := by simp only [W, Matrix.mul_assoc]
    _ = UL * M₀ * UR := by rw [hW_const]
    _ = twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t := rfl

/-- Uniqueness on `[t₀, t_f]` for the one-sided linear matrix ODE `dM/dt = A(t) * M(t)`. -/
theorem eqOn_leftEvolutionSol_of_hasDerivWithinAt {A : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) {M₀ : Matrix n n ℝ}
    {N : ℝ → Matrix n n ℝ} (hN0 : N t₀ = M₀)
    (hN : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt N (A t * N t) (Icc t₀ t_f) t) :
    EqOn N (leftEvolutionSol A t₀ t_f h_tf M₀) (Icc t₀ t_f) := by
  have hN2 : ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt N (A t * N t + N t * (0 : Matrix n n ℝ)) (Icc t₀ t_f) t := by
    intro t ht
    simpa only [Matrix.mul_zero, add_zero] using hN t ht
  have heq := eqOn_twoSidedPropagatorSol_of_hasDerivWithinAt h_tf hA continuousOn_const hN0 hN2
  intro t ht
  simpa only [twoSidedPropagatorSol_zero_right] using heq ht

omit [DecidableEq n] in
/-- Existence and uniqueness on `[t₀, t_f]` for the linear matrix initial value problem
`M'(t) = A(t) * M(t) + M(t) * B(t)`, `M(t₀) = M₀`. -/
theorem existsUnique_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (M₀ : Matrix n n ℝ) :
    ∃ M : ℝ → Matrix n n ℝ,
      M t₀ = M₀ ∧
      (∀ t ∈ Icc t₀ t_f, HasDerivWithinAt M (A t * M t + M t * B t) (Icc t₀ t_f) t) ∧
      (∀ N : ℝ → Matrix n n ℝ, N t₀ = M₀ →
        (∀ t ∈ Icc t₀ t_f, HasDerivWithinAt N (A t * N t + N t * B t) (Icc t₀ t_f) t) →
        EqOn N M (Icc t₀ t_f)) := by
  classical
  exact ⟨twoSidedPropagatorSol A B t₀ t_f h_tf M₀,
    twoSidedPropagatorSol_at_left h_tf hA hB M₀,
    fun _ ht ↦ hasDerivWithinAt_twoSidedPropagatorSol h_tf hA hB M₀ ht,
    fun _ hN0 hN ↦ eqOn_twoSidedPropagatorSol_of_hasDerivWithinAt h_tf hA hB hN0 hN⟩

/-- Exact Liouville–Abel–Jacobi determinant formula for `leftEvolutionSol`:
`(leftEvolutionSol A t₀ t_f h_tf M₀ t).det = exp (∫ τ in t₀..t, (A τ).trace) * M₀.det`
for every `t ∈ [t₀, t_f]`. -/
theorem det_leftEvolutionSol {A : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (M₀ : Matrix n n ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (leftEvolutionSol A t₀ t_f h_tf M₀ t).det =
      Real.exp (∫ τ in t₀..t, (A τ).trace) * M₀.det := by
  have hAext : Continuous (TauCeti.extendIcc t₀ t_f h_tf A) :=
    TauCeti.continuous_extendIcc_of_continuousOn h_tf hA
  rw [leftEvolutionSol_apply, Matrix.det_mul, TauCeti.det_linearPropagator_matrix hAext t t₀]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [TauCeti.extendIcc_of_mem h_tf A (Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) ht hτ)]

/-- Exact Liouville–Abel–Jacobi determinant formula for `twoSidedPropagatorSol`:
`(twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t).det =
  M₀.det * Real.exp (∫ τ in t₀..t, (A τ + B τ).trace)` for every `t ∈ [t₀, t_f]`. -/
theorem det_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (M₀ : Matrix n n ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t).det =
      M₀.det * Real.exp (∫ τ in t₀..t, (A τ + B τ).trace) := by
  have hAext : Continuous (TauCeti.extendIcc t₀ t_f h_tf A) :=
    TauCeti.continuous_extendIcc_of_continuousOn h_tf hA
  have hBext : Continuous (TauCeti.extendIcc t₀ t_f h_tf (-B)) :=
    TauCeti.continuous_extendIcc_of_continuousOn h_tf hB.neg
  have hsub : uIcc t₀ t ⊆ Icc t₀ t_f := Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) ht
  have hintA : (∫ τ in t₀..t, (TauCeti.extendIcc t₀ t_f h_tf A τ).trace) =
      ∫ τ in t₀..t, (A τ).trace :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [TauCeti.extendIcc_of_mem h_tf A (hsub hτ)]
  have hintB : (∫ τ in t..t₀, (TauCeti.extendIcc t₀ t_f h_tf (-B) τ).trace) =
      ∫ τ in t₀..t, (B τ).trace := by
    rw [intervalIntegral.integral_symm t₀ t, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [TauCeti.extendIcc_of_mem h_tf (-B) (hsub hτ)]
    simp only [Pi.neg_apply, Matrix.trace_neg, neg_neg]
  have hintA_int : IntervalIntegrable (fun τ ↦ (A τ).trace) MeasureTheory.volume t₀ t :=
    (continuous_id.matrix_trace.comp_continuousOn (hA.mono hsub)).intervalIntegrable
  have hintB_int : IntervalIntegrable (fun τ ↦ (B τ).trace) MeasureTheory.volume t₀ t :=
    (continuous_id.matrix_trace.comp_continuousOn (hB.mono hsub)).intervalIntegrable
  rw [twoSidedPropagatorSol_apply, Matrix.det_mul, Matrix.det_mul,
    TauCeti.det_linearPropagator_matrix hAext t t₀,
    TauCeti.det_linearPropagator_matrix hBext t₀ t,
    hintA, hintB]
  calc
    Real.exp (∫ τ in t₀..t, (A τ).trace) * M₀.det * Real.exp (∫ τ in t₀..t, (B τ).trace)
        = M₀.det * (Real.exp (∫ τ in t₀..t, (A τ).trace) *
            Real.exp (∫ τ in t₀..t, (B τ).trace)) := by ring
    _ = M₀.det * Real.exp ((∫ τ in t₀..t, (A τ).trace) + (∫ τ in t₀..t, (B τ).trace)) := by
          rw [Real.exp_add]
    _ = M₀.det * Real.exp (∫ τ in t₀..t, (A τ + B τ).trace) := by
          congr 2
          rw [← intervalIntegral.integral_add hintA_int hintB_int]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [Matrix.trace_add]

/-- When `M₀.det ≠ 0` and `A, B` are continuous on `[t₀, t_f]`, `twoSidedPropagatorSol A B t₀ t_f
h_tf M₀ t` has nonzero determinant at every `t ∈ [t₀, t_f]`. -/
theorem det_ne_zero_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    {M₀ : Matrix n n ℝ} (hM₀ : M₀.det ≠ 0) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t).det ≠ 0 := by
  rw [det_twoSidedPropagatorSol h_tf hA hB M₀ ht]
  exact mul_ne_zero hM₀ (Real.exp_ne_zero _)

/-- When `M₀` is nonsingular (`0 < |M₀.det|`) and `A, B` are continuous on `[t₀, t_f]`,
`twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t` is a unit in `Matrix n n ℝ` for every
`t ∈ [t₀, t_f]`. -/
theorem isUnit_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    {M₀ : Matrix n n ℝ} (hM₀ : 0 < |M₀.det|) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    IsUnit (twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_ne_zero_twoSidedPropagatorSol h_tf hA hB (abs_pos.mp hM₀) ht

/-- **Strict determinant lower bound on `[t₀, t_f]`**: if `A, B` are continuous on `[t₀, t_f]` and
`0 < |M₀.det|`, then there exists `δ' > 0` such that `δ' < |(M t).det|` for every
`t ∈ [t₀, t_f]`. -/
theorem exists_pos_abs_det_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    {M₀ : Matrix n n ℝ} (hM₀ : 0 < |M₀.det|) :
    ∃ δ' > 0, ∀ t ∈ Icc t₀ t_f, δ' < |(twoSidedPropagatorSol A B t₀ t_f h_tf M₀ t).det| := by
  let M := twoSidedPropagatorSol A B t₀ t_f h_tf M₀
  have hMcont : Continuous (fun t ↦ |(M t).det|) :=
    (Matrix.differentiable_det.continuous.comp
      (contDiff_twoSidedPropagatorSol h_tf hA hB M₀).continuous).abs
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr h_tf⟩ hMcont.continuousOn
  have hpos : 0 < |(M t_min).det| :=
    abs_pos.mpr (det_ne_zero_twoSidedPropagatorSol h_tf hA hB (abs_pos.mp hM₀) ht_min_mem)
  refine ⟨|(M t_min).det| / 2, half_pos hpos, fun t ht ↦ ?_⟩
  have hle : |(M t_min).det| ≤ |(M t).det| := ht_min ht
  linarith

omit [DecidableEq n] in
/-- **Trace-integral growth envelope**: if `A` and `B` are continuous on `[t₀, t_f]`, then the
accumulated trace integral `|∫ τ in t₀..t, (A τ + B τ).trace|` is uniformly bounded on
`[t₀, t_f]`. -/
theorem exists_bound_abs_integral_trace {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc t₀ t_f, |∫ τ in t₀..t, (A τ + B τ).trace| ≤ K := by
  let g : ℝ → ℝ := fun τ ↦ |(TauCeti.extendIcc t₀ t_f h_tf (fun s ↦ (A s + B s).trace)) τ|
  have hg_cont : Continuous g :=
    (TauCeti.continuous_extendIcc_of_continuousOn h_tf
      (continuous_id.matrix_trace.comp_continuousOn (hA.add hB))).abs
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, left_mem_Icc.mpr h_tf⟩ hg_cont.continuousOn
  refine ⟨g t_max * (t_f - t₀), mul_nonneg (abs_nonneg _) (sub_nonneg.mpr h_tf), fun t ht ↦ ?_⟩
  have hsub : uIcc t₀ t ⊆ Icc t₀ t_f := Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) ht
  have heq : (∫ τ in t₀..t, (A τ + B τ).trace) =
      ∫ τ in t₀..t, TauCeti.extendIcc t₀ t_f h_tf (fun s ↦ (A s + B s).trace) τ :=
    intervalIntegral.integral_congr fun τ hτ ↦
      (TauCeti.extendIcc_of_mem h_tf (fun s ↦ (A s + B s).trace) (hsub hτ)).symm
  rw [heq, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := g t_max) fun τ hτ ↦ ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact ht_max (hsub (uIoc_subset_uIcc hτ))
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) (abs_nonneg _)

/-- **Automatic finiteness of the continuity functional**: for any `t₀ < t_f`, continuous
`A, B` on `[t₀, t_f]`, `M₀ : Matrix n n ℝ`, and `0 ≤ α`, `continuityFunctional M α t` is
uniformly bounded on `[t₀, t_f]`. -/
theorem exists_bound_continuityFunctional_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ}
    {t₀ t_f : ℝ} (h_tf : t₀ < t_f) (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (M₀ : Matrix n n ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C : ℝ, ∀ t ∈ Icc t₀ t_f,
      continuityFunctional (twoSidedPropagatorSol A B t₀ t_f h_tf.le M₀) α t ≤ C :=
  exists_bound_continuityFunctional h_tf
    (contDiff_twoSidedPropagatorSol h_tf.le hA hB M₀).contDiffOn hα

/-- **Automatic finiteness of the operator continuity norm**: for any `t₀ ≤ t_f`, continuous
`A, B` on `[t₀, t_f]`, and nonsingular `M₀` (`0 < |M₀.det|`), `continuityNormOp M t` is
uniformly bounded on `[t₀, t_f]`. -/
theorem exists_bound_continuityNormOp_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ}
    {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) {M₀ : Matrix n n ℝ} (hM₀ : 0 < |M₀.det|) :
    ∃ C : ℝ, ∀ t ∈ Icc t₀ t_f,
      continuityNormOp (twoSidedPropagatorSol A B t₀ t_f h_tf M₀) t ≤ C := by
  have hcd := contDiff_twoSidedPropagatorSol h_tf hA hB M₀
  exact exists_bound_continuityNormOp h_tf
    (fun t _ ↦ hcd.differentiable (by norm_num) t)
    (hcd.continuous_deriv (by norm_num)).continuousOn
    (fun t ht ↦ isUnit_twoSidedPropagatorSol h_tf hA hB hM₀ ht)

end EvolutionOperatorNorm

section EvolutionFrobeniusBridge

open scoped Matrix.Norms.Operator

private lemma twoSidedPropagatorSol_normFree_deriv {n : Type*} [Fintype n] [DecidableEq n]
    {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f)) (M₀ : Matrix n n ℝ) :
    ∃ M' : ℝ → Matrix n n ℝ,
      (∀ t i j, HasDerivAt (fun s ↦ twoSidedPropagatorSol A B t₀ t_f h_tf M₀ s i j)
        (M' t i j) t) ∧
      (∀ i j, Continuous (fun t ↦ M' t i j)) :=
  ⟨_, twoSidedPropagatorSol_entry_hasDerivAt h_tf hA hB M₀⟩

end EvolutionFrobeniusBridge

section EvolutionFrobeniusNorm

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Automatic finiteness of the Frobenius continuity norm**: for any `t₀ ≤ t_f`, continuous
`A, B` on `[t₀, t_f]`, and nonsingular `M₀` (`0 < |M₀.det|`), `continuityNormFrob M t` is
uniformly bounded on `[t₀, t_f]`. -/
theorem exists_bound_continuityNormFrob_twoSidedPropagatorSol {A B : ℝ → Matrix n n ℝ}
    {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) {M₀ : Matrix n n ℝ} (hM₀ : 0 < |M₀.det|) :
    ∃ C : ℝ, ∀ t ∈ Icc t₀ t_f,
      continuityNormFrob (twoSidedPropagatorSol A B t₀ t_f h_tf M₀) t ≤ C := by
  obtain ⟨M', hentry_deriv, hentry_cont⟩ :=
    twoSidedPropagatorSol_normFree_deriv h_tf hA hB M₀
  let M := twoSidedPropagatorSol A B t₀ t_f h_tf M₀
  let L : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := continuous_id.matrixOf }
  have hderiv_frob : ∀ t : ℝ, HasDerivAt M (M' t) t := by
    intro t
    have hpi : HasDerivAt (fun s i j ↦ M s i j) (fun i j ↦ M' t i j) t :=
      (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
        (hentry_deriv t i j).hasFDerivAt).hasDerivAt.congr_deriv (by ext i j; simp)
    exact (L.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv rfl
  have hunit : ∀ t ∈ Icc t₀ t_f, IsUnit (M t) :=
    fun t ht ↦ isUnit_twoSidedPropagatorSol h_tf hA hB hM₀ ht
  have hdiff_frob : ∀ t ∈ Icc t₀ t_f, DifferentiableAt ℝ M t :=
    fun t _ ↦ (hderiv_frob t).differentiableAt
  have hderiv_frob_eq : deriv M = M' :=
    funext fun t ↦ (hderiv_frob t).deriv
  have hpi_cont : Continuous (fun t i j ↦ M' t i j) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hentry_cont i j
  have hderiv_frob_cont : ContinuousOn (deriv M) (Icc t₀ t_f) := by
    rw [hderiv_frob_eq]
    exact (L.continuous.comp hpi_cont).continuousOn
  exact exists_bound_continuityNormFrob h_tf hdiff_frob hderiv_frob_cont hunit

end EvolutionFrobeniusNorm

section BundledWellPosedness

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Existence, uniqueness, nonsingularity preservation, and continuity-norm boundedness on
`[t₀, t_f]`**: given `t₀ < t_f`, continuous generator matrices `A, B` on `[t₀, t_f]`, a
nonsingular initial condition `M₀` (`0 < |M₀.det|`), and `0 < α`:
1. `M := twoSidedPropagatorSol A B t₀ t_f h_tf.le M₀` satisfies `M t₀ = M₀` and solves
   `M'(t) = A(t) * M(t) + M(t) * B(t)` on `[t₀, t_f]`.
2. Any solution `N` on `[t₀, t_f]` with `N t₀ = M₀` agrees with `M` on `[t₀, t_f]`.
3. `M(t)` remains invertible with a uniform strictly positive determinant lower bound
   `∃ δ' > 0, ∀ t ∈ Icc t₀ t_f, δ' < |(M t).det|`.
4. The trace integral `|∫ τ in t₀..t, (A τ + B τ).trace|`, the continuity functional
   `continuityFunctional M α t`, and the operator and Frobenius continuity norms
   `continuityNormOp M t` and `continuityNormFrob M t` are all uniformly bounded on `[t₀, t_f]`. -/
theorem theorem_1_existence_and_uniqueness {A B : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (h_tf : t₀ < t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    {M₀ : Matrix n n ℝ} (hM₀ : 0 < |M₀.det|) {α : ℝ} (hα : 0 < α) :
    let M := twoSidedPropagatorSol A B t₀ t_f h_tf.le M₀
    M t₀ = M₀ ∧
    (∀ t ∈ Icc t₀ t_f, HasDerivWithinAt M (A t * M t + M t * B t) (Icc t₀ t_f) t) ∧
    (∀ N : ℝ → Matrix n n ℝ, N t₀ = M₀ →
      (∀ t ∈ Icc t₀ t_f, HasDerivWithinAt N (A t * N t + N t * B t) (Icc t₀ t_f) t) →
      EqOn N M (Icc t₀ t_f)) ∧
    (∃ δ' > 0, ∀ t ∈ Icc t₀ t_f, δ' < |(M t).det|) ∧
    (∀ t ∈ Icc t₀ t_f, IsUnit (M t)) ∧
    (∃ K ≥ 0, ∀ t ∈ Icc t₀ t_f, |∫ τ in t₀..t, (A τ + B τ).trace| ≤ K) ∧
    (∃ C : ℝ, ∀ t ∈ Icc t₀ t_f, continuityFunctional M α t ≤ C) ∧
    (∃ C_op : ℝ, ∀ t ∈ Icc t₀ t_f, continuityNormOp M t ≤ C_op) ∧
    (∃ C_frob : ℝ, ∀ t ∈ Icc t₀ t_f, continuityNormFrob M t ≤ C_frob) := by
  refine ⟨twoSidedPropagatorSol_at_left h_tf.le hA hB M₀,
    fun _ ht ↦ hasDerivWithinAt_twoSidedPropagatorSol h_tf.le hA hB M₀ ht,
    fun _ hN0 hN ↦ eqOn_twoSidedPropagatorSol_of_hasDerivWithinAt h_tf.le hA hB hN0 hN,
    exists_pos_abs_det_twoSidedPropagatorSol h_tf.le hA hB hM₀,
    fun _ ht ↦ isUnit_twoSidedPropagatorSol h_tf.le hA hB hM₀ ht,
    exists_bound_abs_integral_trace h_tf.le hA hB,
    exists_bound_continuityFunctional_twoSidedPropagatorSol h_tf hA hB M₀ hα.le,
    exists_bound_continuityNormOp_twoSidedPropagatorSol h_tf.le hA hB hM₀,
    exists_bound_continuityNormFrob_twoSidedPropagatorSol h_tf.le hA hB hM₀⟩

end BundledWellPosedness

end Papers.arxiv_2507_20742

end
