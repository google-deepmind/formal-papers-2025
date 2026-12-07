module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuojin Cheng, Alireza Doostan, Stephen
   Becker, "Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search",
   arXiv:2505.00162 (v2), https://arxiv.org/abs/2505.00162. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2505_00162.SubspaceProjection

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Single-Fidelity Stochastic Subspace Descent Convergence Theory

Formalization under standard Lean axioms of the convergence guarantees for single-fidelity
stochastic subspace descent (SSD) with exact and Armijo backtracking line search on
`EuclideanSpace ℝ (Fin D)` from Section 3 and Appendix B of Nuojin Cheng, Alireza Doostan, and
Stephen Becker, *Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search*
(`arXiv:2505.00162v2`).

## Main declarations

* **Ensembles and trajectories**: `IsSSDRandomEnsemble`,
  `integral_inner_ssdProjOp_eq_integral_norm_sq`, `norm_grad_sq_le_two_mul_sub`,
  `ssdExactTrajectory`, `ssdBacktrackingTrajectory`, `measurable_ssdExactTrajectory`,
  `indepFun_ssdExactTrajectory`, `measurable_ssdBacktrackingTrajectory`,
  `indepFun_ssdBacktrackingTrajectory`, `f_ssdExactTrajectory_antitone`,
  `f_ssdBacktrackingTrajectory_antitone`.
* **Convergence rates and guarantees**: `ae_tendsto_zero_of_antitone_integral_tendsto_zero`,
  `isPolyakLojasiewicz_of_strongConvexOn`, `ssdExactRate`, `ssdBacktrackingRate`,
  `ssdExactRate_mem_Ioo`, `ssdBacktrackingRate_mem_Ioo`, `thm_sf_sc_exact`,
  `thm_sf_sc_backtracking`, `sub_fStar_le_mul_norm_grad_of_convexOn`,
  `sq_integral_le_integral_sq`, `ssd_convex_reciprocal_step_le`, `thm_sf_c_backtracking`,
  `thm_sf_c_backtracking_l1`, `thm_sf_nc_sum_grad_sq_le`, `thm_sf_nc_backtracking`,
  `thm_sf_nc_iter_complexity`.
* **Product-measure cyclic ensemble and witnesses**: `uniformFinMeasure`,
  `instIsProbabilityMeasureUniformFinMeasure`, `integral_uniformFinMeasure`,
  `isSSDRandomEnsemble_infinitePi_cyclicCoordProjMatrix`,
  `exists_counterexample_reciprocal_step_typo`, `exists_singleFidelitySSD_intended_domain_witness`.

## Source correspondence and errata

* `\label{asp:ssd}`, `\label{asp:ssd3}`: `IsSSDRandomEnsemble`,
  `uniformFinMeasure`, `isSSDRandomEnsemble_infinitePi_cyclicCoordProjMatrix`.
* `\label{thm:sf-sc}`, `\label{eq:rec2}`:
  `integral_inner_ssdProjOp_eq_integral_norm_sq`, `thm_sf_sc_exact`, `thm_sf_sc_backtracking`.
* `\label{thm:sf-c}`, `\label{thm:sf-nc}`:
  `ssd_convex_reciprocal_step_le`, `thm_sf_c_backtracking`, `thm_sf_c_backtracking_l1`,
  `exists_counterexample_reciprocal_step_typo`, `thm_sf_nc_backtracking`,
  `thm_sf_nc_iter_complexity` (in `arXiv:2505.00162v2` Eq. (B.20) `\label{eq:cs-j}`, $2R^2$ is
  written in the numerator rather than the denominator used in Eq. (B.21) and `\label{thm:sf-c}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2505_00162

/-! ### 1. Stochastic subspace projection ensembles and unbiased expectation -/

/-- Mutually independent random $D \times \ell$ subspace projection matrix ensemble on `(Ω, μ)`. -/
def IsSSDRandomEnsemble (D ℓ : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) : Prop :=
  ProbabilityTheory.iIndepFun P μ ∧ (∀ k : ℕ, Measurable (P k)) ∧
    (∀ k : ℕ, ∀ ω : Ω, IsScaledOrthogonalProjMatrix D ℓ (P k ω)) ∧
    (∀ k : ℕ, ∀ i j : Fin D,
      ∫ ω, ssdProjMatrix (P k ω) i j ∂μ = (1 : Matrix (Fin D) (Fin D) ℝ) i j)

/-- Defining formula for `IsSSDRandomEnsemble`. -/
theorem isSSDRandomEnsemble_def (D ℓ : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) :
    IsSSDRandomEnsemble D ℓ μ P =
      (ProbabilityTheory.iIndepFun P μ ∧ (∀ k : ℕ, Measurable (P k)) ∧
        (∀ k : ℕ, ∀ ω : Ω, IsScaledOrthogonalProjMatrix D ℓ (P k ω)) ∧
        (∀ k : ℕ, ∀ i j : Fin D,
          ∫ ω, ssdProjMatrix (P k ω) i j ∂μ = (1 : Matrix (Fin D) (Fin D) ℝ) i j)) := rfl

@[simp, grind =] theorem isSSDRandomEnsemble_iff {D ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} :
    IsSSDRandomEnsemble D ℓ μ P ↔
      ProbabilityTheory.iIndepFun P μ ∧ (∀ k : ℕ, Measurable (P k)) ∧
        (∀ k : ℕ, ∀ ω : Ω, IsScaledOrthogonalProjMatrix D ℓ (P k ω)) ∧
        (∀ k : ℕ, ∀ i j : Fin D,
          ∫ ω, ssdProjMatrix (P k ω) i j ∂μ = (1 : Matrix (Fin D) (Fin D) ℝ) i j) := Iff.rfl

private lemma prob_integral_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) : (∫ _ : Ω, c ∂μ) = c := by simp [Measure.real]

/-- Unbiased subspace projection expectation identity
$\int \langle X(\omega), Q(\omega) Q(\omega)^\top X(\omega)\rangle\,d\mu =
\int \|X(\omega)\|^2\,d\mu$ under independence and $\mathbb{E}[Q Q^\top] = I_D$. -/
theorem integral_inner_ssdProjOp_eq_integral_norm_sq {D ℓ : ℕ} {B : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Q : Ω → Matrix (Fin D) (Fin ℓ) ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ ω, ‖X ω‖ ≤ B)
    (hQ_meas : Measurable Q) (hQ_orth : ∀ ω, IsScaledOrthogonalProjMatrix D ℓ (Q ω))
    (hQ_exp : ∀ i j : Fin D,
      ∫ ω, ssdProjMatrix (Q ω) i j ∂μ = (1 : Matrix (Fin D) (Fin D) ℝ) i j)
    (hIndep : ProbabilityTheory.IndepFun X Q μ) :
    ∫ ω, ⟪X ω, ssdProjOp (Q ω) (X ω)⟫ ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  let B₀ : ℝ := max B 0
  let fCoord : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ := fun i j v ↦ v.ofLp i * v.ofLp j
  let gMat : Fin D → Fin D → Matrix (Fin D) (Fin ℓ) ℝ → ℝ := fun i j M ↦ ssdProjMatrix M i j
  have hf_meas : ∀ i j : Fin D, Measurable (fCoord i j) := fun i j ↦
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).measurable
  have hg_meas : ∀ i j : Fin D, Measurable (gMat i j) := fun i j ↦ by
    have heq : gMat i j = fun M : Matrix (Fin D) (Fin ℓ) ℝ ↦ ∑ m : Fin ℓ, M i m * M j m := by
      ext M; simp [gMat, ssdProjMatrix_def, Matrix.mul_apply]
    rw [heq]; exact (by fun_prop : Continuous _).measurable
  have hcoord : ∀ ω (i : Fin D), |(X ω).ofLp i| ≤ B₀ := fun ω i ↦
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (X ω) i).trans (hX_bdd ω)).trans (le_max_left B 0)
  have hf_bdd : ∀ i j ω, |fCoord i j (X ω)| ≤ B₀ ^ 2 := fun i j ω ↦ by
    dsimp [fCoord]; rw [abs_mul, sq]
    exact mul_le_mul (hcoord ω i) (hcoord ω j) (abs_nonneg _) (le_max_right B 0)
  have hfX_int : ∀ i j : Fin D, Integrable (fun ω ↦ fCoord i j (X ω)) μ := fun i j ↦
    Integrable.of_bound ((hf_meas i j).comp hX_meas).aestronglyMeasurable (B₀ ^ 2)
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hf_bdd i j ω)
  have hprod_int : ∀ i j : Fin D, Integrable (fun ω ↦ fCoord i j (X ω) * gMat i j (Q ω)) μ :=
    fun i j ↦ Integrable.of_bound
      (((hf_meas i j).comp hX_meas).mul ((hg_meas i j).comp hQ_meas)).aestronglyMeasurable
      (B₀ ^ 2 * (D : ℝ)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bdd i j ω) (abs_ssdProjMatrix_apply_le (hQ_orth ω) i j)
          (abs_nonneg _) (sq_nonneg B₀))
  have hexpand : ∀ ω, ⟪X ω, ssdProjOp (Q ω) (X ω)⟫ =
      ∑ i : Fin D, ∑ j : Fin D, fCoord i j (X ω) * gMat i j (Q ω) := fun ω ↦ by
    rw [ssdProjOp_def, Optimization.inner_euclideanLin_right]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, fCoord, gMat]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hfactor : ∀ i j : Fin D, ∫ ω, fCoord i j (X ω) * gMat i j (Q ω) ∂μ =
      (∫ ω, fCoord i j (X ω) ∂μ) * (1 : Matrix (Fin D) (Fin D) ℝ) i j := fun i j ↦ by
    simpa only [Function.comp_apply, gMat, hQ_exp i j] using
      (hIndep.comp (hf_meas i j) (hg_meas i j)).integral_fun_mul_eq_mul_integral
        ((hf_meas i j).comp hX_meas).aestronglyMeasurable
        ((hg_meas i j).comp hQ_meas).aestronglyMeasurable
  calc ∫ ω, ⟪X ω, ssdProjOp (Q ω) (X ω)⟫ ∂μ
      = ∫ ω, (∑ i : Fin D, ∑ j : Fin D, fCoord i j (X ω) * gMat i j (Q ω)) ∂μ := by
        simp_rw [hexpand]
    _ = ∑ i : Fin D, ∑ j : Fin D, ∫ ω, fCoord i j (X ω) * gMat i j (Q ω) ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hprod_int i j
    _ = ∑ i : Fin D, ∫ ω, fCoord i i (X ω) ∂μ := by
        simp_rw [hfactor]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · exact fun j _ hji ↦ by rw [Matrix.one_apply_ne' hji, mul_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    _ = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦ hfX_int i i]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ (sq (X ω i)).symm

/-- Smooth gradient self-bounding inequality: $\|g(y)\|^2 \le 2 L (f(y) - f^*)$ for `0 < L`. -/
theorem norm_grad_sq_le_two_mul_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L fStar : ℝ} {f : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hL : 0 < L) (hStar : ∀ y : E, fStar ≤ f y) (y : E) : ‖g y‖ ^ 2 ≤ 2 * L * (f y - fStar) := by
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq y (y - (1 / L) • g y)
  have hlb : fStar ≤ f (y - (1 / L) • g y) := hStar _
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L), mul_pow] at hdesc
  have hL_ne : L ≠ 0 := hL.ne'
  have halg : -(1 / L * ‖g y‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖g y‖ ^ 2) =
      -(‖g y‖ ^ 2 / (2 * L)) := by field_simp; ring
  rw [add_assoc, halg] at hdesc
  exact (div_le_iff₀' (by positivity : 0 < 2 * L)).1 (by linarith)

/-! ### 2. Adapted SSD iterate trajectories, independence, and expected one-step decrease -/

/-- Stochastic iterate trajectory of single-fidelity SSD with exact line search (`ssdExactStep`). -/
def ssdExactTrajectory {D ℓ : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) (x₀ : EuclideanSpace ℝ (Fin D)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin D)
  | 0, _ => x₀
  | k + 1, ω =>
    let xk := ssdExactTrajectory f g P x₀ k ω
    xk - ssdExactStep f g (P k ω) xk • ssdProjOp (P k ω) (g xk)

@[simp, grind =] theorem ssdExactTrajectory_zero {D ℓ : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) (x₀ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    ssdExactTrajectory f g P x₀ 0 ω = x₀ := rfl

@[simp, grind =] theorem ssdExactTrajectory_succ {D ℓ : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) (ω : Ω) :
    ssdExactTrajectory f g P x₀ (k + 1) ω =
      ssdExactTrajectory f g P x₀ k ω -
        ssdExactStep f g (P k ω) (ssdExactTrajectory f g P x₀ k ω) •
          ssdProjOp (P k ω) (g (ssdExactTrajectory f g P x₀ k ω)) := rfl

/-- Stochastic iterate trajectory of single-fidelity SSD with Armijo backtracking
(`ssdBacktrackingStep`). -/
def ssdBacktrackingTrajectory {D ℓ : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) (β c αMax : ℝ) (x₀ : EuclideanSpace ℝ (Fin D)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin D)
  | 0, _ => x₀
  | k + 1, ω =>
    let xk := ssdBacktrackingTrajectory f g P β c αMax x₀ k ω
    xk - ssdBacktrackingStep f g (P k ω) β c αMax xk • ssdProjOp (P k ω) (g xk)

@[simp, grind =] theorem ssdBacktrackingTrajectory_zero {D ℓ : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) (β c αMax : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    ssdBacktrackingTrajectory f g P β c αMax x₀ 0 ω = x₀ := rfl

@[simp, grind =] theorem ssdBacktrackingTrajectory_succ {D ℓ : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ) (β c αMax : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) (ω : Ω) :
    ssdBacktrackingTrajectory f g P β c αMax x₀ (k + 1) ω =
      ssdBacktrackingTrajectory f g P β c αMax x₀ k ω -
        ssdBacktrackingStep f g (P k ω) β c αMax
            (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω) •
          ssdProjOp (P k ω) (g (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω)) := rfl

private lemma measurable_ssdUpdateMap {D : ℕ} (ℓ : ℕ)
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {αStep : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ → ℝ}
    (hg : Continuous g) (hα : Measurable αStep) :
    Measurable (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
      p.1 - αStep p • ssdProjOp p.2 (g p.1)) :=
  Measurable.sub measurable_fst (Measurable.smul hα
    (measurable_ssdProjOp_apply measurable_snd (hg.measurable.comp measurable_fst)))

private lemma prefix_measurable_and_indepFun {D ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {F : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin D)}
    (hF : Measurable F) {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {x₀ : EuclideanSpace ℝ (Fin D)}
    (hx0 : ∀ ω, x 0 ω = x₀) (hstep : ∀ k ω, x (k + 1) ω = F (x k ω, P k ω))
    (hP_meas : ∀ j : ℕ, Measurable (P j)) (k : ℕ) :
    Measurable (x k) ∧
      (ProbabilityTheory.iIndepFun P μ → ProbabilityTheory.IndepFun (x k) (P k) μ) := by
  have hfac : ∃ φ : (Finset.range k → Matrix (Fin D) (Fin ℓ) ℝ) → EuclideanSpace ℝ (Fin D),
      Measurable φ ∧ ∀ ω, x k ω = φ (fun j ↦ P j.1 ω) := by
    induction k with
    | zero => exact ⟨fun _ ↦ x₀, measurable_const, hx0⟩
    | succ n ih =>
      obtain ⟨φn, hφn_meas, hφn_eq⟩ := ih
      let res : (Finset.range (n + 1) → Matrix (Fin D) (Fin ℓ) ℝ) →
          (Finset.range n → Matrix (Fin D) (Fin ℓ) ℝ) :=
        fun u j ↦ u ⟨j.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 j.2))⟩
      have hres_meas : Measurable res := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      refine ⟨fun u ↦ F (φn (res u), u ⟨n, Finset.self_mem_range_succ n⟩),
        hF.comp ((hφn_meas.comp hres_meas).prodMk (measurable_pi_apply _)),
        fun ω ↦ by rw [hstep n ω, hφn_eq ω]⟩
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := hfac; rw [funext hφ_eq]
  refine ⟨hφ_meas.comp (Measurable.of_eval fun j ↦ hP_meas j.1), fun hIndep ↦ ?_⟩
  exact (hIndep.indepFun_finset (Finset.range k) ({k} : Finset ℕ) (by simp) hP_meas).comp
    hφ_meas (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)

/-- Borel measurability of `ssdExactTrajectory f g P x₀ k` when `f` is `L`-smooth and `γ`-strongly
convex (`0 < γ`). -/
theorem measurable_ssdExactTrajectory {D ℓ : ℕ} {γ L : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ) (hP_meas : ∀ j : ℕ, Measurable (P j))
    (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) : Measurable (ssdExactTrajectory f g P x₀ k) :=
  (prefix_measurable_and_indepFun (μ := (0 : Measure Ω))
    (measurable_ssdUpdateMap ℓ hsmooth.continuous_grad
      (measurable_ssdExactStep (ℓ := ℓ) hsmooth hstrong hγ))
    (ssdExactTrajectory_zero f g P x₀) (ssdExactTrajectory_succ f g P x₀) hP_meas k).1

/-- Independence of `ssdExactTrajectory f g P x₀ k` and `P k` under `IsSSDRandomEnsemble`. -/
theorem indepFun_ssdExactTrajectory {D ℓ : ℕ} {γ L : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    ProbabilityTheory.IndepFun (ssdExactTrajectory f g P x₀ k) (P k) μ :=
  (prefix_measurable_and_indepFun (μ := μ)
    (measurable_ssdUpdateMap ℓ hsmooth.continuous_grad
      (measurable_ssdExactStep (ℓ := ℓ) hsmooth hstrong hγ))
    (ssdExactTrajectory_zero f g P x₀) (ssdExactTrajectory_succ f g P x₀) hEns.2.1 k).2 hEns.1

/-- Borel measurability of `ssdBacktrackingTrajectory f g P β c αMax x₀ k` under `L`-smoothness. -/
theorem measurable_ssdBacktrackingTrajectory {D ℓ : ℕ} {L : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hP_meas : ∀ j : ℕ, Measurable (P j)) (β c αMax : ℝ) (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    Measurable (ssdBacktrackingTrajectory f g P β c αMax x₀ k) :=
  (prefix_measurable_and_indepFun (μ := (0 : Measure Ω))
    (measurable_ssdUpdateMap ℓ hsmooth.continuous_grad
      (measurable_ssdBacktrackingStep (ℓ := ℓ) hsmooth.continuous hsmooth.continuous_grad β c αMax))
    (ssdBacktrackingTrajectory_zero f g P β c αMax x₀)
    (ssdBacktrackingTrajectory_succ f g P β c αMax x₀) hP_meas k).1

/-- Independence of `ssdBacktrackingTrajectory f g P β c αMax x₀ k` and `P k` under
`IsSSDRandomEnsemble`. -/
theorem indepFun_ssdBacktrackingTrajectory {D ℓ : ℕ} {L : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (β c αMax : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    ProbabilityTheory.IndepFun (ssdBacktrackingTrajectory f g P β c αMax x₀ k) (P k) μ :=
  (prefix_measurable_and_indepFun (μ := μ)
    (measurable_ssdUpdateMap ℓ hsmooth.continuous_grad
      (measurable_ssdBacktrackingStep (ℓ := ℓ) hsmooth.continuous hsmooth.continuous_grad β c αMax))
    (ssdBacktrackingTrajectory_zero f g P β c αMax x₀)
    (ssdBacktrackingTrajectory_succ f g P β c αMax x₀) hEns.2.1 k).2 hEns.1

private lemma f_trajectory_succ_le_of_step {D ℓ : ℕ} (M : ℝ) {Ω : Type*}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    (hP_orth : ∀ k ω, IsScaledOrthogonalProjMatrix D ℓ (P k ω))
    (hD : 0 < D) (hℓ : 0 < ℓ) (hM : 0 ≤ M)
    (hpt : ∀ k ω, f (x (k + 1) ω) - f (x k ω) ≤ -M * ⟪g (x k ω), ssdProjOp (P k ω) (g (x k ω))⟫)
    (k : ℕ) (ω : Ω) : f (x (k + 1) ω) ≤ f (x k ω) := by
  linarith [hpt k ω, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hM)
    (inner_ssdProjOp_nonneg (hP_orth k ω) hD hℓ (g (x k ω)))]

/-- Pointwise monotone objective descent along `ssdExactTrajectory`. -/
theorem f_ssdExactTrajectory_antitone {D ℓ : ℕ} {γ L : ℝ} {Ω : Type*}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (hP_orth : ∀ k ω, IsScaledOrthogonalProjMatrix D ℓ (P k ω))
    (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ) (x₀ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    Antitone (fun k ↦ f (ssdExactTrajectory f g P x₀ k ω)) :=
  antitone_nat_of_succ_le fun k ↦
    f_trajectory_succ_le_of_step ((ℓ : ℝ) / (2 * (D : ℝ) * L)) g hP_orth hD hℓ (by positivity)
      (fun n ω' ↦ ssdExactTrajectory_succ f g P x₀ n ω' ▸
        ssd_exactStep_sub_le hsmooth hstrong hγ (hP_orth n ω') hL hD hℓ _) k ω

/-- Pointwise monotone objective descent along `ssdBacktrackingTrajectory`. -/
theorem f_ssdBacktrackingTrajectory_antitone {D ℓ : ℕ} {L β c αMax : ℝ} {Ω : Type*}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hP_orth : ∀ k ω, IsScaledOrthogonalProjMatrix D ℓ (P k ω))
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hL : 0 < L) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 ≤ β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (x₀ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    Antitone (fun k ↦ f (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω)) := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le hℓ_pos hℓD
  have hD_cast : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD_pos
  have hℓ_cast : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ_pos
  exact antitone_nat_of_succ_le fun k ↦
    f_trajectory_succ_le_of_step (min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L))) g hP_orth
      hD_pos hℓ_pos (le_min (by positivity) (by positivity))
      (fun n ω' ↦ ssdBacktrackingTrajectory_succ f g P β c αMax x₀ n ω' ▸
        ssd_backtrackingStep_sub_le hsmooth (hP_orth n ω') hℓ hℓD hL hαMax hc0 hc1 hβ0 hβ _) k ω

private lemma ssd_trajectory_regularity_and_expected_step {D ℓ : ℕ} {L M fStar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {x₀ : EuclideanSpace ℝ (Fin D)}
    (hEns : IsSSDRandomEnsemble D ℓ μ P) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ) (hM : 0 ≤ M)
    (hStar : ∀ y, fStar ≤ f y) (hx0 : ∀ ω, x 0 ω = x₀) (hx_meas : ∀ k, Measurable (x k))
    (hx_indep : ∀ k, ProbabilityTheory.IndepFun (x k) (P k) μ)
    (hpt_step : ∀ k ω,
      f (x (k + 1) ω) - f (x k ω) ≤ -M * ⟪g (x k ω), ssdProjOp (P k ω) (g (x k ω))⟫) :
    (∀ k ω, f (x (k + 1) ω) ≤ f (x k ω)) ∧ (∀ k ω, f (x k ω) ≤ f x₀) ∧
      (∀ k, Integrable (fun ω ↦ f (x k ω)) μ) ∧
      (∀ k, Integrable (fun ω ↦ (f (x k ω) - fStar) ^ 2) μ) ∧
      (∀ k, Integrable (fun ω ↦ ‖g (x k ω)‖ ^ 2) μ) ∧
      (∀ k, ∫ ω, (f (x (k + 1) ω) - fStar) ∂μ ≤
        ∫ ω, (f (x k ω) - fStar) ∂μ - M * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ) := by
  have hmono := f_trajectory_succ_le_of_step M g hEns.2.2.1 hD hℓ hM hpt_step
  have hle_x0 : ∀ k ω, f (x k ω) ≤ f x₀ := fun k ω ↦ by
    induction k with | zero => rw [hx0 ω] | succ n ih => exact (hmono n ω).trans ih
  let gap0 : ℝ := f x₀ - fStar
  have hsub_bdd : ∀ k ω, 0 ≤ f (x k ω) - fStar ∧ f (x k ω) - fStar ≤ gap0 := fun k ω ↦
    ⟨sub_nonneg.2 (hStar (x k ω)), sub_le_sub_right (hle_x0 k ω) fStar⟩
  have hgrad_sq_bdd : ∀ k ω, ‖g (x k ω)‖ ^ 2 ≤ 2 * L * gap0 := fun k ω ↦
    (norm_grad_sq_le_two_mul_sub hsmooth hL hStar (x k ω)).trans
      (mul_le_mul_of_nonneg_left (hsub_bdd k ω).2 (by positivity))
  have hint_f : ∀ k, Integrable (fun ω ↦ f (x k ω)) μ := fun k ↦
    Integrable.of_bound (hsmooth.continuous.measurable.comp (hx_meas k)).aestronglyMeasurable
      (|fStar| + gap0) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; have hb := hsub_bdd k ω
        exact abs_le.2 ⟨by linarith [neg_abs_le fStar], by linarith [le_abs_self fStar]⟩)
  have hint_sq : ∀ k, Integrable (fun ω ↦ (f (x k ω) - fStar) ^ 2) μ := fun k ↦
    Integrable.of_bound
      (((hsmooth.continuous.measurable.comp (hx_meas k)).sub measurable_const).pow_const
        2).aestronglyMeasurable (gap0 ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hsub_bdd k ω).1 (hsub_bdd k ω).2 2)
  have hint_grad : ∀ k, Integrable (fun ω ↦ ‖g (x k ω)‖ ^ 2) μ := fun k ↦
    Integrable.of_bound
      ((hsmooth.continuous_grad.norm.pow 2).measurable.comp (hx_meas k)).aestronglyMeasurable
      (2 * L * gap0) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgrad_sq_bdd k ω)
  refine ⟨hmono, hle_x0, hint_f, hint_sq, hint_grad, fun k ↦ ?_⟩
  have hgrad_bdd : ∀ ω, ‖g (x k ω)‖ ≤ Real.sqrt (2 * L * gap0) := fun ω ↦
    Real.sqrt_sq (norm_nonneg (g (x k ω))) ▸ Real.sqrt_le_sqrt (hgrad_sq_bdd k ω)
  have hg_meas : Measurable (fun ω ↦ g (x k ω)) :=
    hsmooth.continuous_grad.measurable.comp (hx_meas k)
  have hint_proj : Integrable (fun ω ↦ ⟪g (x k ω), ssdProjOp (P k ω) (g (x k ω))⟫) μ :=
    Integrable.of_bound (continuous_inner.measurable.comp
      (hg_meas.prodMk (measurable_ssdProjOp_apply (hEns.2.1 k) hg_meas))).aestronglyMeasurable
      (((D : ℝ) / (ℓ : ℝ)) * (2 * L * gap0)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (inner_ssdProjOp_nonneg (hEns.2.2.1 k ω) hD hℓ (g (x k ω)))]
        exact (inner_ssdProjOp_le_mul_norm_sq (hEns.2.2.1 k ω) hD hℓ (g (x k ω))).trans
          (mul_le_mul_of_nonneg_left (hgrad_sq_bdd k ω) (by positivity)))
  have hunb : ∫ ω, ⟪g (x k ω), ssdProjOp (P k ω) (g (x k ω))⟫ ∂μ = ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ :=
    integral_inner_ssdProjOp_eq_integral_norm_sq μ hg_meas hgrad_bdd
      (hEns.2.1 k) (hEns.2.2.1 k) (hEns.2.2.2 k)
      ((hx_indep k).comp hsmooth.continuous_grad.measurable measurable_id)
  have hint_sub : ∀ n, Integrable (fun ω ↦ f (x n ω) - fStar) μ :=
    fun n ↦ (hint_f n).sub (integrable_const fStar)
  have hint_rhs :
      Integrable (fun ω ↦ (f (x k ω) - fStar) - M * ⟪g (x k ω), ssdProjOp (P k ω) (g (x k ω))⟫)
        μ := Integrable.sub (hint_sub k) (hint_proj.const_mul M)
  have hint_le := integral_mono (hint_sub (k + 1)) hint_rhs fun ω ↦ by linarith [hpt_step k ω]
  rwa [integral_sub (hint_sub k) (hint_proj.const_mul M), integral_const_mul, hunb] at hint_le

private lemma ssdBacktrackingTrajectory_regularity {D ℓ : ℕ} {L β c αMax fStar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} {x₀ : EuclideanSpace ℝ (Fin D)}
    (hEns : IsSSDRandomEnsemble D ℓ μ P) (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hStar : ∀ y, fStar ≤ f y) (hL : 0 < L)
    (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) :
    let x := ssdBacktrackingTrajectory f g P β c αMax x₀
    let M := min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L))
    (∀ k ω, f (x (k + 1) ω) ≤ f (x k ω)) ∧ (∀ k ω, f (x k ω) ≤ f x₀) ∧
      (∀ k, Integrable (fun ω ↦ f (x k ω)) μ) ∧
      (∀ k, Integrable (fun ω ↦ (f (x k ω) - fStar) ^ 2) μ) ∧
      (∀ k, Integrable (fun ω ↦ ‖g (x k ω)‖ ^ 2) μ) ∧
      (∀ k, ∫ ω, (f (x (k + 1) ω) - fStar) ∂μ ≤
        ∫ ω, (f (x k ω) - fStar) ∂μ - M * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ) := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le hℓ_pos hℓD
  have hD_cast : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD_pos
  have hℓ_cast : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ_pos
  exact ssd_trajectory_regularity_and_expected_step μ hEns hsmooth hL hD_pos hℓ_pos
    (le_min (by positivity) (by positivity)) hStar
    (ssdBacktrackingTrajectory_zero f g P β c αMax x₀)
    (measurable_ssdBacktrackingTrajectory hsmooth hEns.2.1 β c αMax x₀)
    (indepFun_ssdBacktrackingTrajectory hEns hsmooth β c αMax x₀)
    (fun k ω ↦ ssdBacktrackingTrajectory_succ f g P β c αMax x₀ k ω ▸
      ssd_backtrackingStep_sub_le hsmooth (hEns.2.2.1 k ω) hℓ hℓD hL hαMax hc0 hc1 hβ0.le hβ _)

/-! ### 3. Strongly convex single-fidelity SSD convergence -/

/-- Pointwise nonincreasing nonnegative integrable sequences with $\mathbb{E}[e_k] \to 0$ converge
almost surely to `0`. -/
theorem ae_tendsto_zero_of_antitone_integral_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {e : ℕ → Ω → ℝ}
    (h_nonneg : ∀ k ω, 0 ≤ e k ω) (h_anti : ∀ k ω, e (k + 1) ω ≤ e k ω)
    (h_int : ∀ k, Integrable (e k) μ) (h_lim : Tendsto (fun k ↦ ∫ ω, e k ω ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ e k ω) atTop (𝓝 0) := by
  let eInf : Ω → ℝ := fun ω ↦ ⨅ k, e k ω
  have h_bdd : ∀ ω, BddBelow (range fun k ↦ e k ω) :=
    fun ω ↦ ⟨0, by rintro _ ⟨k, rfl⟩; exact h_nonneg k ω⟩
  have h_pt_lim : ∀ ω, Tendsto (fun k ↦ e k ω) atTop (𝓝 (eInf ω)) :=
    fun ω ↦ tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun k ↦ h_anti k ω)) (h_bdd ω)
  have h_eInf_nonneg : ∀ ω, 0 ≤ eInf ω := fun ω ↦ Real.iInf_nonneg (fun k ↦ h_nonneg k ω)
  have h_eInf_le : ∀ k ω, eInf ω ≤ e k ω := fun k ω ↦ ciInf_le (h_bdd ω) k
  have h_aesm : AEStronglyMeasurable eInf μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (h_int k).aestronglyMeasurable)
      (Eventually.of_forall h_pt_lim)
  have h_eInf_int : Integrable eInf μ := (h_int 0).mono' h_aesm (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (h_eInf_nonneg ω)]; exact h_eInf_le 0 ω)
  have h_int_zero : ∫ ω, eInf ω ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' h_lim fun k ↦ integral_mono h_eInf_int (h_int k) (h_eInf_le k))
      (integral_nonneg h_eInf_nonneg)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall h_eInf_nonneg)
    h_eInf_int).1 h_int_zero] with ω hω
  simpa [hω] using h_pt_lim ω

/-- Differentiable $\gamma$-strongly convex functions ($\gamma > 0$) attaining their minimum $f^*$
satisfy `TauCeti.IsPolyakLojasiewicz γ fStar f g`: $2\gamma(f(x) - f^*) \le \|g(x)\|^2$. -/
theorem isPolyakLojasiewicz_of_strongConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ fStar : ℝ} {f : E → ℝ} {g : E → E}
    {xStar : E} (hf : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hStar : ∀ x : E, fStar ≤ f x) (hxStar : f xStar = fStar) :
    TauCeti.IsPolyakLojasiewicz γ fStar f g := by
  refine ⟨hγ, fun x ↦ ⟨hStar x, ?_⟩⟩
  have hpar := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) xStar; rw [hxStar] at hpar
  have hsq_nonneg : 0 ≤ ‖(xStar - x) + (1 / γ) • g x‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / γ),
    mul_pow, real_inner_smul_right, real_inner_comm (g x) (xStar - x)] at hsq_nonneg
  have hmul := mul_le_mul_of_nonneg_left hsq_nonneg (by positivity : 0 ≤ γ / 2)
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have halg :
      (γ / 2) * (‖xStar - x‖ ^ 2 + 2 * (1 / γ * ⟪g x, xStar - x⟫) + (1 / γ) ^ 2 * ‖g x‖ ^ 2) =
        ⟪g x, xStar - x⟫ + γ / 2 * ‖xStar - x‖ ^ 2 + ‖g x‖ ^ 2 / (2 * γ) := by field_simp; ring
  rw [mul_zero, halg] at hmul; exact (le_div_iff₀' (by positivity : 0 < 2 * γ)).1 (by linarith)

/-- Contraction rate $\omega = 1 - \gamma\ell / (D L)$ for strongly convex exact-step SSD. -/
def ssdExactRate (γ L : ℝ) (D ℓ : ℕ) : ℝ := 1 - γ * (ℓ : ℝ) / ((D : ℝ) * L)

/-- Defining formula for `ssdExactRate`. -/
theorem ssdExactRate_def (γ L : ℝ) (D ℓ : ℕ) :
    ssdExactRate γ L D ℓ = 1 - γ * (ℓ : ℝ) / ((D : ℝ) * L) := rfl

/-- Contraction rate $\omega = 1 - \min\{2\gamma\beta\alpha_{\max}, 2\ell c\gamma\beta / (D L)\}$
for strongly convex backtracking SSD. -/
def ssdBacktrackingRate (γ L β c αMax : ℝ) (D ℓ : ℕ) : ℝ :=
  1 - min (2 * γ * β * αMax) (2 * (ℓ : ℝ) * c * γ * β / ((D : ℝ) * L))

/-- Defining formula for `ssdBacktrackingRate`. -/
theorem ssdBacktrackingRate_def (γ L β c αMax : ℝ) (D ℓ : ℕ) :
    ssdBacktrackingRate γ L β c αMax D ℓ =
      1 - min (2 * γ * β * αMax) (2 * (ℓ : ℝ) * c * γ * β / ((D : ℝ) * L)) := rfl

/-- Under `0 < γ`, `γ ≤ L`, `1 ≤ ℓ`, and `ℓ < D`, `ssdExactRate γ L D ℓ ∈ Ioo 0 1`. -/
theorem ssdExactRate_mem_Ioo {γ L : ℝ} {D ℓ : ℕ}
    (hγ : 0 < γ) (hγL : γ ≤ L) (hℓ : 1 ≤ ℓ) (hℓD : ℓ < D) : ssdExactRate γ L D ℓ ∈ Ioo 0 1 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hℓD_lt : (ℓ : ℝ) < (D : ℝ) := Nat.cast_lt.2 hℓD
  have hL_pos : 0 < L := lt_of_lt_of_le hγ hγL
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_trans hℓ_pos hℓD_lt
  have hnum_lt : γ * (ℓ : ℝ) < (D : ℝ) * L :=
    (mul_le_mul_of_nonneg_right hγL hℓ_pos.le).trans_lt
      ((mul_lt_mul_of_pos_left hℓD_lt hL_pos).trans_eq (mul_comm _ _))
  have hdiv_pos : 0 < γ * (ℓ : ℝ) / ((D : ℝ) * L) := by positivity
  have hdiv_lt : γ * (ℓ : ℝ) / ((D : ℝ) * L) < 1 := (div_lt_one (mul_pos hD_pos hL_pos)).2 hnum_lt
  rw [ssdExactRate_def, mem_Ioo]; constructor <;> linarith

/-- Under `0 < γ`, `γ ≤ L`, `1 ≤ ℓ`, `ℓ ≤ D`, `0 < αMax`, `0 < c < 1`, and
`0 < β ≤ ℓ / (2 D)`, `ssdBacktrackingRate γ L β c αMax D ℓ ∈ Ioo 0 1`. -/
theorem ssdBacktrackingRate_mem_Ioo {γ L β c αMax : ℝ} {D ℓ : ℕ}
    (hγ : 0 < γ) (hγL : γ ≤ L) (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hαMax : 0 < αMax)
    (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) :
    ssdBacktrackingRate γ L β c αMax D ℓ ∈ Ioo 0 1 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hℓD_le : (ℓ : ℝ) ≤ (D : ℝ) := Nat.cast_le.2 hℓD
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le hℓ_pos hℓD_le
  have hL_pos : 0 < L := lt_of_lt_of_le hγ hγL
  have hmin_pos : 0 < min (2 * γ * β * αMax) (2 * (ℓ : ℝ) * c * γ * β / ((D : ℝ) * L)) :=
    lt_min (by positivity) (by positivity)
  have hβ_half : 2 * β ≤ 1 := by
    have h2 : 2 * (D : ℝ) * β ≤ (ℓ : ℝ) := (le_div_iff₀' (by positivity)).1 hβ
    exact ((le_div_iff₀' hD_pos).2 (by linarith)).trans ((div_le_one hD_pos).2 hℓD_le)
  have hsecond_le_c : 2 * (ℓ : ℝ) * c * γ * β / ((D : ℝ) * L) ≤ c := by
    rw [div_le_iff₀ (mul_pos hD_pos hL_pos)]
    have h1 : (ℓ : ℝ) * γ ≤ (D : ℝ) * L := mul_le_mul hℓD_le hγL hγ.le hD_pos.le
    have h2 : (2 * β) * ((ℓ : ℝ) * γ) ≤ 1 * ((D : ℝ) * L) :=
      mul_le_mul hβ_half h1 (by positivity) zero_le_one
    nlinarith
  have hmin_lt_one := lt_of_le_of_lt (min_le_right (2 * γ * β * αMax) _)
    (lt_of_le_of_lt hsecond_le_c hc1)
  rw [ssdBacktrackingRate_def, mem_Ioo]; constructor <;> linarith

private lemma stronglyConvex_convergence_of_expected_step {D : ℕ} {γ M rate : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {x₀ xStar : EuclideanSpace ℝ (Fin D)}
    (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (hd : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y) (hmin : IsMinOn f univ xStar)
    (hM : 0 ≤ M) (hrate_eq : 1 - M * (2 * γ) = rate) (hrate_mem : rate ∈ Ioo 0 1)
    (hx0 : ∀ ω, x 0 ω = x₀) (hmono : ∀ k ω, f (x (k + 1) ω) ≤ f (x k ω))
    (hint_f : ∀ k, Integrable (fun ω ↦ f (x k ω)) μ)
    (hint_grad : ∀ k, Integrable (fun ω ↦ ‖g (x k ω)‖ ^ 2) μ)
    (hexp_step : ∀ k, ∫ ω, (f (x (k + 1) ω) - f xStar) ∂μ ≤
      ∫ ω, (f (x k ω) - f xStar) ∂μ - M * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ) :
    (∀ k : ℕ, ∫ ω, f (x (k + 1) ω) ∂μ - f xStar ≤ rate ^ (k + 1) * (f x₀ - f xStar)) ∧
      Tendsto (fun k ↦ ∫ ω, |f (x k ω) - f xStar| ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (x k ω)) atTop (𝓝 (f xStar))) := by
  have hStar : ∀ y, f xStar ≤ f y := fun y ↦ hmin (mem_univ y)
  have hpl := isPolyakLojasiewicz_of_strongConvexOn hstrong hγ hd hStar rfl
  have hint_sub : ∀ n, Integrable (fun ω ↦ f (x n ω) - f xStar) μ :=
    fun n ↦ (hint_f n).sub (integrable_const (f xStar))
  have hsub_eq : ∀ n, ∫ ω, f (x n ω) ∂μ - f xStar = ∫ ω, (f (x n ω) - f xStar) ∂μ := fun n ↦ by
    rw [integral_sub (hint_f n) (integrable_const (f xStar)), prob_integral_const]
  have hrate_all : ∀ k : ℕ, ∫ ω, f (x k ω) ∂μ - f xStar ≤ rate ^ k * (f x₀ - f xStar) := by
    intro k; rw [hsub_eq k]
    induction k with
    | zero => simp [hx0]
    | succ n ih =>
      have hpl_int : 2 * γ * ∫ ω, (f (x n ω) - f xStar) ∂μ ≤ ∫ ω, ‖g (x n ω)‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        exact integral_mono ((hint_sub n).const_mul (2 * γ)) (hint_grad n)
          (fun ω ↦ hpl.two_mul_sub_le_norm_sq (x n ω))
      have halg : ∫ ω, (f (x n ω) - f xStar) ∂μ -
          M * (2 * γ * ∫ ω, (f (x n ω) - f xStar) ∂μ) =
            rate * ∫ ω, (f (x n ω) - f xStar) ∂μ := by rw [← hrate_eq]; ring
      have hone : ∫ ω, (f (x (n + 1) ω) - f xStar) ∂μ ≤
          rate * ∫ ω, (f (x n ω) - f xStar) ∂μ := by
        linarith [hexp_step n, mul_le_mul_of_nonneg_left hpl_int hM]
      exact hone.trans ((mul_le_mul_of_nonneg_left ih hrate_mem.1.le).trans_eq
        (by rw [pow_succ', mul_assoc]))
  have hl1 : Tendsto (fun k ↦ ∫ ω, |f (x k ω) - f xStar| ∂μ) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun k : ℕ ↦ rate ^ k * (f x₀ - f xStar)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_mem.1.le hrate_mem.2).mul_const
        (f x₀ - f xStar)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun k ↦ integral_nonneg fun ω ↦ abs_nonneg _) fun k ↦ ?_
    rw [funext fun ω ↦ abs_of_nonneg (sub_nonneg.2 (hStar (x k ω))), ← hsub_eq k]
    exact hrate_all k
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (x k ω)) atTop (𝓝 (f xStar)) := by
    have h_lim : Tendsto (fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) :=
      hl1.congr fun k ↦ by congr 1; ext ω; exact abs_of_nonneg (sub_nonneg.2 (hStar (x k ω)))
    filter_upwards [ae_tendsto_zero_of_antitone_integral_tendsto_zero μ
      (fun k ω ↦ sub_nonneg.2 (hStar (x k ω)))
      (fun k ω ↦ sub_le_sub_right (hmono k ω) (f xStar)) hint_sub h_lim] with ω hω
    simpa using hω.add_const (f xStar)
  exact ⟨fun k ↦ hrate_all (k + 1), hl1, hae⟩

/-- Linear expected contraction, $L^1$ convergence, and almost sure convergence for strongly convex
single-fidelity SSD with exact line search (`ssdExactTrajectory`), together with the strict
contraction bound `ssdExactRate γ L D ℓ ∈ Set.Ioo 0 1`. -/
theorem thm_sf_sc_exact {D ℓ : ℕ} {γ L : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    {xStar : EuclideanSpace ℝ (Fin D)} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ < D) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ) :
    ssdExactRate γ L D ℓ ∈ Ioo 0 1 ∧
      (∀ k : ℕ, ∫ ω, f (ssdExactTrajectory f g P x₀ (k + 1) ω) ∂μ - f xStar ≤
          (ssdExactRate γ L D ℓ) ^ (k + 1) * (f x₀ - f xStar)) ∧
      Tendsto (fun k ↦ ∫ ω, |f (ssdExactTrajectory f g P x₀ k ω) - f xStar| ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (ssdExactTrajectory f g P x₀ k ω)) atTop (𝓝 (f xStar))) := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := lt_trans hℓ_pos hℓD
  have : Nonempty (Fin D) := ⟨⟨0, hD_pos⟩⟩
  have hγL : γ ≤ L := hstrong.le_of_hasLipschitzGrad hsmooth
  have hL_pos : 0 < L := lt_of_lt_of_le hγ hγL
  let M : ℝ := (ℓ : ℝ) / (2 * (D : ℝ) * L)
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hreg := ssd_trajectory_regularity_and_expected_step μ hEns hsmooth hL_pos hD_pos hℓ_pos
    hM_nonneg (fun y ↦ hmin (mem_univ y)) (ssdExactTrajectory_zero f g P x₀)
    (measurable_ssdExactTrajectory hsmooth hstrong hγ hEns.2.1 x₀)
    (indepFun_ssdExactTrajectory hEns hsmooth hstrong hγ x₀)
    (fun k ω ↦ ssdExactTrajectory_succ f g P x₀ k ω ▸
      ssd_exactStep_sub_le hsmooth hstrong hγ (hEns.2.2.1 k ω) hL_pos hD_pos hℓ_pos _)
  have hrate_eq : 1 - M * (2 * γ) = ssdExactRate γ L D ℓ := by
    dsimp [M]; rw [ssdExactRate_def]; ring
  have hrate_mem := ssdExactRate_mem_Ioo hγ hγL hℓ hℓD
  exact ⟨hrate_mem, stronglyConvex_convergence_of_expected_step μ hstrong hγ hsmooth.hasFDerivAt
    hmin hM_nonneg hrate_eq hrate_mem (ssdExactTrajectory_zero f g P x₀)
    hreg.1 hreg.2.2.1 hreg.2.2.2.2.1 hreg.2.2.2.2.2⟩

/-- Linear expected contraction, $L^1$ convergence, and almost sure convergence for strongly convex
single-fidelity SSD with Armijo backtracking line search (`ssdBacktrackingTrajectory`), together
with the strict contraction bound `ssdBacktrackingRate γ L β c αMax D ℓ ∈ Set.Ioo 0 1`. -/
theorem thm_sf_sc_backtracking {D ℓ : ℕ} {γ L β c αMax : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    {xStar : EuclideanSpace ℝ (Fin D)} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) :
    ssdBacktrackingRate γ L β c αMax D ℓ ∈ Ioo 0 1 ∧
      (∀ k : ℕ, ∫ ω, f (ssdBacktrackingTrajectory f g P β c αMax x₀ (k + 1) ω) ∂μ - f xStar ≤
          (ssdBacktrackingRate γ L β c αMax D ℓ) ^ (k + 1) * (f x₀ - f xStar)) ∧
      Tendsto
        (fun k ↦ ∫ ω, |f (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω) - f xStar| ∂μ)
        atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω))
        atTop (𝓝 (f xStar))) := by
  have hℓ_pos_nat : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos_nat : 0 < D := lt_of_lt_of_le hℓ_pos_nat hℓD
  have : Nonempty (Fin D) := ⟨⟨0, hD_pos_nat⟩⟩
  have hγL : γ ≤ L := hstrong.le_of_hasLipschitzGrad hsmooth
  have hL_pos : 0 < L := lt_of_lt_of_le hγ hγL
  let M : ℝ := min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L))
  have hM_nonneg : 0 ≤ M := le_min (by positivity) (by positivity)
  have hreg := ssdBacktrackingTrajectory_regularity μ hEns hℓ hℓD hsmooth
    (fun y ↦ hmin (mem_univ y)) hL_pos hαMax hc0 hc1 hβ0 hβ (x₀ := x₀)
  have hrate_eq : 1 - M * (2 * γ) = ssdBacktrackingRate γ L β c αMax D ℓ := by
    dsimp [M]
    rw [ssdBacktrackingRate_def, mul_comm _ (2 * γ), mul_min_of_nonneg _ _ (by positivity)]
    congr 2 <;> ring
  have hrate_mem := ssdBacktrackingRate_mem_Ioo hγ hγL hℓ hℓD hαMax hc0 hc1 hβ0 hβ
  exact ⟨hrate_mem, stronglyConvex_convergence_of_expected_step μ hstrong hγ hsmooth.hasFDerivAt
    hmin hM_nonneg hrate_eq hrate_mem (ssdBacktrackingTrajectory_zero f g P β c αMax x₀)
    hreg.1 hreg.2.2.1 hreg.2.2.2.2.1 hreg.2.2.2.2.2⟩

/-! ### 4. Convex single-fidelity SSD convergence -/

/-- Convex Cauchy–Schwarz bound: $f(x) - f^* \le \|x - x^*\| \|g(x)\|$. -/
theorem sub_fStar_le_mul_norm_grad_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {x xStar : E}
    {fStar : ℝ} (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hxStar : f xStar = fStar) : f x - fStar ≤ ‖x - xStar‖ * ‖g x‖ := by
  have hsupp := hf.add_inner_le_of_hasFDerivAt hd xStar
  rw [hxStar, show xStar - x = -(x - xStar) by abel, inner_neg_right] at hsupp
  linarith [real_inner_le_norm (g x) (x - xStar), mul_comm ‖g x‖ ‖x - xStar‖]

/-- Squared-expectation second-moment bound $(\int \varphi\,d\mu)^2 \le \int \varphi^2\,d\mu$. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ : Integrable φ μ)
    (hφ2 : Integrable (fun ω ↦ (φ ω) ^ 2) μ) : (∫ ω, φ ω ∂μ) ^ 2 ≤ ∫ ω, (φ ω) ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, φ ω ∂μ
  have h_nonneg : 0 ≤ ∫ ω, (φ ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (φ ω - m)
  have h1 : Integrable (fun ω ↦ (φ ω) ^ 2 - 2 * m * φ ω) μ := hφ2.sub (hφ.const_mul (2 * m))
  have h2 : (∫ ω, (φ ω - m) ^ 2 ∂μ) =
      (∫ ω, ((φ ω) ^ 2 - 2 * m * φ ω) ∂μ) + ∫ _ : Ω, m ^ 2 ∂μ := by
    rw [← integral_add h1 (integrable_const (m ^ 2))]; congr 1; ext ω; ring
  have h3 : (∫ ω, ((φ ω) ^ 2 - 2 * m * φ ω) ∂μ) = (∫ ω, (φ ω) ^ 2 ∂μ) - 2 * m * m := by
    rw [integral_sub hφ2 (hφ.const_mul (2 * m)), integral_const_mul]
  rw [h2, h3, prob_integral_const] at h_nonneg; linarith

/-- Reciprocal step inequality: if $0 < E_{k+1} \le E_k$ and
$E_{k+1} - E_k \le -M E_k^2 / (2 R^2)$ with $M, R > 0$, then
$1 / E_k + M / (2 R^2) \le 1 / E_{k+1}$. -/
theorem ssd_convex_reciprocal_step_le {E_k E_next M R : ℝ} (hR : 0 < R) (hM : 0 < M)
    (h_pos : 0 < E_next) (h_mono : E_next ≤ E_k)
    (h_step : E_next - E_k ≤ -M * E_k ^ 2 / (2 * R ^ 2)) :
    1 / E_k + M / (2 * R ^ 2) ≤ 1 / E_next := by
  have hEk_pos : 0 < E_k := lt_of_lt_of_le h_pos h_mono
  have h_prod_pos : 0 < E_k * E_next := mul_pos hEk_pos h_pos
  have h_prod_le : E_k * E_next ≤ E_k ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h_mono hEk_pos.le
  have h_step' : E_next - E_k ≤ -(M / (2 * R ^ 2)) * (E_k * E_next) := by
    have hM_div : 0 ≤ M / (2 * R ^ 2) := by positivity
    have h2 : -M * E_k ^ 2 / (2 * R ^ 2) = -(M / (2 * R ^ 2)) * E_k ^ 2 := by ring
    nlinarith
  have h_div : (E_next - E_k) / (E_k * E_next) ≤ -(M / (2 * R ^ 2)) :=
    (div_le_iff₀ h_prod_pos).2 h_step'
  have h_frac : (E_next - E_k) / (E_k * E_next) = 1 / E_k - 1 / E_next := by
    have h1 : E_k ≠ 0 := hEk_pos.ne'; have h2 : E_next ≠ 0 := h_pos.ne'; field_simp
  linarith

private lemma div_mul_min_backtracking_eq_max {A B D_real ℓ_real L c β αMax : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 < D_real) (hℓ : 0 < ℓ_real)
    (hL : 0 < L) (hc : 0 < c) (hβ : 0 < β) (hαMax : 0 < αMax) :
    A / (B * min (β * αMax) (ℓ_real * c * β / (D_real * L))) =
      max (A / (B * β * αMax)) (D_real * L * A / (B * ℓ_real * c * β)) := by
  have hD_ne := hD.ne'; have hℓ_ne := hℓ.ne'; have hL_ne := hL.ne'; have hB_ne := hB.ne'
  have h2 : A / (B * (ℓ_real * c * β / (D_real * L))) =
      D_real * L * A / (B * ℓ_real * c * β) := by field_simp
  have h3 : A / (B * (β * αMax)) = A / (B * β * αMax) := by ring
  rcases min_cases (β * αMax) (ℓ_real * c * β / (D_real * L)) with ⟨hmin, hle⟩ | ⟨hmin, hlt⟩
  · rw [hmin, max_eq_left]; · exact h3
    have h1 := div_le_div_of_nonneg_left hA (by positivity) (mul_le_mul_of_nonneg_left hle hB.le)
    linarith
  · rw [hmin, max_eq_right]; · exact h2
    have h1 := div_le_div_of_nonneg_left hA (by positivity) (mul_le_mul_of_nonneg_left hlt.le hB.le)
    linarith

/-- Sublinear $O(1/k)$ expected suboptimality bound for convex single-fidelity SSD with Armijo
backtracking (`ssdBacktrackingTrajectory`) under bounded initial sublevel radius. -/
theorem thm_sf_c_backtracking {D ℓ : ℕ} {L β c αMax R : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    {xStar : EuclideanSpace ℝ (Fin D)} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) (hL : 0 < L)
    (hR_sublevel : ∀ y : EuclideanSpace ℝ (Fin D), f y ≤ f x₀ → ‖y - xStar‖ ≤ R)
    (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, f (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω) ∂μ - f xStar ≤
      max (2 * R ^ 2 / ((k : ℝ) * β * αMax))
        (2 * (D : ℝ) * L * R ^ 2 / ((k : ℝ) * (ℓ : ℝ) * c * β)) := by
  let x := ssdBacktrackingTrajectory f g P β c αMax x₀
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le hℓ_pos (Nat.cast_le.2 hℓD)
  have hStar : ∀ y, f xStar ≤ f y := fun y ↦ hmin (mem_univ y)
  let M : ℝ := min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L))
  have hM_pos : 0 < M := lt_min (by positivity) (by positivity)
  obtain ⟨_, hle_x0, hint_f, hint_sq, hint_grad, hexp_step⟩ :=
    ssdBacktrackingTrajectory_regularity μ hEns hℓ hℓD hsmooth hStar hL hαMax hc0 hc1 hβ0 hβ
      (x₀ := x₀)
  have hdist : ∀ n ω, ‖x n ω - xStar‖ ≤ R := fun n ω ↦ hR_sublevel (x n ω) (hle_x0 n ω)
  let E : ℕ → ℝ := fun n ↦ ∫ ω, (f (x n ω) - f xStar) ∂μ
  have hint_sub : ∀ n, Integrable (fun ω ↦ f (x n ω) - f xStar) μ :=
    fun n ↦ (hint_f n).sub (integrable_const (f xStar))
  have hE_eq : ∫ ω, f (x k ω) ∂μ - f xStar = E k := by
    dsimp [E]; rw [integral_sub (hint_f k) (integrable_const (f xStar)), prob_integral_const]
  rw [hE_eq]
  have hR_nonneg : 0 ≤ R := (norm_nonneg (x₀ - xStar)).trans (hR_sublevel x₀ le_rfl)
  rcases hR_nonneg.eq_or_lt with rfl | hR
  · have hx0_eq : x₀ = xStar := sub_eq_zero.1 (norm_le_zero_iff.1 (hR_sublevel x₀ le_rfl))
    have hE_zero : E k = 0 := by
      dsimp [E]
      simp_rw [fun ω ↦ sub_eq_zero.2 (le_antisymm (hx0_eq ▸ hle_x0 k ω) (hStar (x k ω))),
        integral_zero]
    rw [hE_zero]; positivity
  have hE_nonneg : ∀ n, 0 ≤ E n := fun n ↦ integral_nonneg fun ω ↦ sub_nonneg.2 (hStar (x n ω))
  have hE_step : ∀ n, E (n + 1) - E n ≤ -M * (E n) ^ 2 / (2 * R ^ 2) := fun n ↦ by
    have hexp := hexp_step n
    have hpt_grad : ∀ ω, (f (x n ω) - f xStar) ^ 2 / (2 * R ^ 2) ≤ ‖g (x n ω)‖ ^ 2 := fun ω ↦ by
      have hcs := (sub_fStar_le_mul_norm_grad_of_convexOn hconv (hsmooth.hasFDerivAt (x n ω))
        rfl).trans (mul_le_mul_of_nonneg_right (hdist n ω) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (sub_nonneg.2 (hStar (x n ω))) hcs 2
      have hR2 : (R * ‖g (x n ω)‖) ^ 2 ≤ 2 * R ^ 2 * ‖g (x n ω)‖ ^ 2 := by
        linarith [show 0 ≤ R ^ 2 * ‖g (x n ω)‖ ^ 2 by positivity]
      exact (div_le_iff₀' (by positivity : 0 < 2 * R ^ 2)).2 (hsq.trans hR2)
    have hint_div :
        (∫ ω, (f (x n ω) - f xStar) ^ 2 ∂μ) / (2 * R ^ 2) ≤ ∫ ω, ‖g (x n ω)‖ ^ 2 ∂μ := by
      rw [div_eq_inv_mul, ← integral_const_mul]
      exact integral_mono ((hint_sq n).const_mul _) (hint_grad n) fun ω ↦ by
        simpa [div_eq_inv_mul] using hpt_grad ω
    have hjensen : (E n) ^ 2 / (2 * R ^ 2) ≤ (∫ ω, (f (x n ω) - f xStar) ^ 2 ∂μ) / (2 * R ^ 2) :=
      div_le_div_of_nonneg_right (sq_integral_le_integral_sq μ (hint_sub n) (hint_sq n))
        (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (hjensen.trans hint_div) hM_pos.le
    change E (n + 1) ≤ E n - M * ∫ ω, ‖g (x n ω)‖ ^ 2 ∂μ at hexp
    have halg : M * ((E n) ^ 2 / (2 * R ^ 2)) = -(-M * (E n) ^ 2 / (2 * R ^ 2)) := by ring
    linarith
  have hE_mono : ∀ n, E (n + 1) ≤ E n := fun n ↦ by
    linarith [hE_step n, div_nonpos_of_nonpos_of_nonneg
      (show -M * (E n) ^ 2 ≤ 0 by nlinarith [sq_nonneg (E n)]) (by positivity : 0 ≤ 2 * R ^ 2)]
  have hrec_ind : ∀ n, 0 < E n → 1 / E 0 + (n : ℝ) * (M / (2 * R ^ 2)) ≤ 1 / E n := by
    intro n; induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hEm1
      have hstep_m := ssd_convex_reciprocal_step_le hR hM_pos hEm1 (hE_mono m) (hE_step m)
      have hih := ih (lt_of_lt_of_le hEm1 (hE_mono m)); push_cast; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hbound : E k ≤ 2 * R ^ 2 / ((k : ℝ) * M) := by
    rcases (hE_nonneg k).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have hE0_pos := lt_of_lt_of_le hpos ((antitone_nat_of_succ_le hE_mono) (Nat.zero_le k))
      have hkm_le : ((k : ℝ) * M) / (2 * R ^ 2) ≤ 1 / E k := by
        linarith [hrec_ind k hpos, one_div_pos.2 hE0_pos,
          show ((k : ℝ) * M) / (2 * R ^ 2) = (k : ℝ) * (M / (2 * R ^ 2)) by ring]
      have hcross := (div_le_div_iff₀ (by positivity : 0 < 2 * R ^ 2) hpos).1 hkm_le
      exact (le_div_iff₀' (mul_pos hk_pos hM_pos)).2 (by linarith)
  have hmax := div_mul_min_backtracking_eq_max (by positivity : 0 ≤ 2 * R ^ 2)
    hk_pos hD_pos hℓ_pos hL hc0 hβ0 hαMax
  have hrew : (D : ℝ) * L * (2 * R ^ 2) / ((k : ℝ) * (ℓ : ℝ) * c * β) =
      2 * (D : ℝ) * L * R ^ 2 / ((k : ℝ) * (ℓ : ℝ) * c * β) := by ring
  rw [hrew] at hmax; exact hbound.trans_eq hmax

/-- $L^1$-convergence of expected objective suboptimality for convex single-fidelity SSD with
Armijo backtracking (`ssdBacktrackingTrajectory`) under bounded initial sublevel radius. -/
theorem thm_sf_c_backtracking_l1 {D ℓ : ℕ} {L β c αMax R : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    {xStar : EuclideanSpace ℝ (Fin D)} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) (hL : 0 < L)
    (hR_sublevel : ∀ y : EuclideanSpace ℝ (Fin D), f y ≤ f x₀ → ‖y - xStar‖ ≤ R)
    (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) :
    Tendsto
      (fun k ↦ ∫ ω, |f (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω) - f xStar| ∂μ)
      atTop (𝓝 0) := by
  let x := ssdBacktrackingTrajectory f g P β c αMax x₀
  have hStar : ∀ y, f xStar ≤ f y := fun y ↦ hmin (mem_univ y)
  obtain ⟨_, _, hint_f, _, _, _⟩ :=
    ssdBacktrackingTrajectory_regularity μ hEns hℓ hℓD hsmooth hStar hL hαMax hc0 hc1 hβ0 hβ
      (x₀ := x₀)
  let C : ℝ := max (2 * R ^ 2 / (β * αMax)) (2 * (D : ℝ) * L * R ^ 2 / ((ℓ : ℝ) * c * β))
  have hupper : ∀ᶠ k in atTop,
      ∫ ω, |f (x k ω) - f xStar| ∂μ ≤ C / (k : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    have habs : ∫ ω, |f (x k ω) - f xStar| ∂μ = ∫ ω, f (x k ω) ∂μ - f xStar := by
      simp_rw [fun ω ↦ abs_of_nonneg (sub_nonneg.2 (hStar (x k ω)))]
      rw [integral_sub (hint_f k) (integrable_const (f xStar)), prob_integral_const]
    have hbd := thm_sf_c_backtracking μ x₀ hEns hℓ hℓD hsmooth hconv hmin hL hR_sublevel
      hαMax hc0 hc1 hβ0 hβ hk
    have h1 : 2 * R ^ 2 / ((k : ℝ) * β * αMax) ≤ C / (k : ℝ) := by
      rw [show 2 * R ^ 2 / ((k : ℝ) * β * αMax) = (2 * R ^ 2 / (β * αMax)) / (k : ℝ) by
        rw [div_div, show β * αMax * (k : ℝ) = (k : ℝ) * β * αMax by ring]]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k)
    have h2 : 2 * (D : ℝ) * L * R ^ 2 / ((k : ℝ) * (ℓ : ℝ) * c * β) ≤ C / (k : ℝ) := by
      rw [show 2 * (D : ℝ) * L * R ^ 2 / ((k : ℝ) * (ℓ : ℝ) * c * β) =
          (2 * (D : ℝ) * L * R ^ 2 / ((ℓ : ℝ) * c * β)) / (k : ℝ) by
        rw [div_div, show (ℓ : ℝ) * c * β * (k : ℝ) = (k : ℝ) * (ℓ : ℝ) * c * β by ring]]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)
    exact habs.trans_le (hbd.trans (max_le h1 h2))
  exact squeeze_zero' (Filter.Eventually.of_forall fun k ↦ integral_nonneg fun ω ↦ abs_nonneg _)
    hupper (tendsto_const_div_atTop_nhds_zero_nat C)

/-! ### 5. Non-convex single-fidelity SSD convergence -/

/-- Telescoping cumulative expected squared-gradient bound for non-convex single-fidelity SSD with
Armijo backtracking (`ssdBacktrackingTrajectory`). -/
theorem thm_sf_nc_sum_grad_sq_le {D ℓ : ℕ} {L β c αMax : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    {xStar : EuclideanSpace ℝ (Fin D)} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) (hL : 0 < L) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (K : ℕ) :
    min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) *
        ∑ k ∈ Finset.Iic K,
          ∫ ω, ‖g (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω)‖ ^ 2 ∂μ ≤
      f x₀ - f xStar := by
  let x := ssdBacktrackingTrajectory f g P β c αMax x₀
  have hStar : ∀ y, f xStar ≤ f y := fun y ↦ hmin (mem_univ y)
  let M : ℝ := min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L))
  obtain ⟨_, _, _, _, _, hexp_step⟩ :=
    ssdBacktrackingTrajectory_regularity μ hEns hℓ hℓD hsmooth hStar hL hαMax hc0 hc1 hβ0 hβ
      (x₀ := x₀)
  let E : ℕ → ℝ := fun n ↦ ∫ ω, (f (x n ω) - f xStar) ∂μ
  have hstep_le : ∀ k, M * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ ≤ E k - E (k + 1) := fun k ↦ by
    have hexp := hexp_step k; change E (k + 1) ≤ E k - M * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ at hexp; linarith
  have htel : ∀ N, M * ∑ k ∈ Finset.Iic N, ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ ≤ E 0 - E (N + 1) := by
    intro N; induction N with
    | zero => rw [show Finset.Iic 0 = {0} from rfl, Finset.sum_singleton]; exact hstep_le 0
    | succ n ih =>
      have hIic : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
        ext m; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hIic, Finset.sum_insert (by simp), mul_add]; linarith [hstep_le (n + 1)]
  have hE0 : E 0 = f x₀ - f xStar := by simp [E, x]
  have hEK1 : 0 ≤ E (K + 1) := integral_nonneg fun ω ↦ sub_nonneg.2 (hStar (x (K + 1) ω))
  linarith [htel K]

/-- Minimum expected squared gradient norm bound for non-convex single-fidelity SSD with Armijo
backtracking (`ssdBacktrackingTrajectory`). -/
theorem thm_sf_nc_backtracking {D ℓ : ℕ} {L β c αMax : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    {xStar : EuclideanSpace ℝ (Fin D)} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) (hL : 0 < L) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (K : ℕ) :
    ((Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦
        ∫ ω, ‖g (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω)‖ ^ 2 ∂μ) ≤
      max ((f x₀ - f xStar) / (((K : ℝ) + 1) * β * αMax))
        ((D : ℝ) * L * (f x₀ - f xStar) / (((K : ℝ) + 1) * (ℓ : ℝ) * c * β)) := by
  let x := ssdBacktrackingTrajectory f g P β c αMax x₀
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le hℓ_pos (Nat.cast_le.2 hℓD)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let M : ℝ := min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L))
  have hM_pos : 0 < M := lt_min (by positivity) (by positivity)
  let mmin : ℝ := (Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦ ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ
  have hsum_lb : ((K : ℝ) + 1) * mmin ≤ ∑ k ∈ Finset.Iic K, ∫ ω, ‖g (x k ω)‖ ^ 2 ∂μ := by
    have hcard : ((Finset.Iic K).card : ℝ) = (K : ℝ) + 1 := by rw [Nat.card_Iic]; push_cast; ring
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
  have htel := thm_sf_nc_sum_grad_sq_le μ x₀ hEns hℓ hℓD hsmooth hmin hL hαMax hc0 hc1 hβ0 hβ K
  have hprod : (((K : ℝ) + 1) * M) * mmin ≤ f x₀ - f xStar :=
    (show (((K : ℝ) + 1) * M) * mmin = M * (((K : ℝ) + 1) * mmin) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hsum_lb hM_pos.le).trans htel)
  exact ((le_div_iff₀' (mul_pos hK1_pos hM_pos)).2 hprod).trans_eq
    (div_mul_min_backtracking_eq_max (sub_nonneg.2 (hmin (mem_univ x₀)))
      hK1_pos hD_pos hℓ_pos hL hc0 hβ0 hαMax)

/-- Iteration complexity threshold for non-convex single-fidelity SSD with Armijo backtracking. -/
theorem thm_sf_nc_iter_complexity {D ℓ : ℕ} {L β c αMax ε : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {P : ℕ → Ω → Matrix (Fin D) (Fin ℓ) ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    {xStar : EuclideanSpace ℝ (Fin D)} (hEns : IsSSDRandomEnsemble D ℓ μ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) (hL : 0 < L) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 < β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (hε : 0 < ε) {K : ℕ}
    (hK : max ((f x₀ - f xStar) / (ε * β * αMax))
      ((D : ℝ) * L * (f x₀ - f xStar) / (ε * (ℓ : ℝ) * c * β)) ≤ (K : ℝ) + 1) :
    ((Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦
        ∫ ω, ‖g (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω)‖ ^ 2 ∂μ) ≤ ε := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hmin_bd := thm_sf_nc_backtracking μ x₀ hEns hℓ hℓD hsmooth hmin hL hαMax hc0 hc1 hβ0 hβ K
  have h1 : (f x₀ - f xStar) / (((K : ℝ) + 1) * β * αMax) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity : 0 < ε * β * αMax)).1 ((le_max_left _ _).trans hK)]
  have h2 : (D : ℝ) * L * (f x₀ - f xStar) / (((K : ℝ) + 1) * (ℓ : ℝ) * c * β) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity : 0 < ε * (ℓ : ℝ) * c * β)).1
      ((le_max_right _ _).trans hK)]
  exact hmin_bd.trans (max_le h1 h2)

/-! ### 6. Infinite-product i.i.d. cyclic ensemble, counterexample, and non-vacuity witness -/

/-- Uniform probability measure $(D : \mathbb{R}_{\ge 0}^\infty)^{-1} \sum_{i \in \mathrm{Fin}\,D}
\delta_i$ on `Fin D`. -/
def uniformFinMeasure (D : ℕ) : Measure (Fin D) := (D : ℝ≥0∞)⁻¹ • ∑ i : Fin D, Measure.dirac i

/-- Defining formula for `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (D : ℕ) :
    uniformFinMeasure D = (D : ℝ≥0∞)⁻¹ • ∑ i : Fin D, Measure.dirac i := rfl

/-- When `D ≠ 0`, `uniformFinMeasure D` is a probability measure on `Fin D`. -/
instance instIsProbabilityMeasureUniformFinMeasure (D : ℕ) [NeZero D] :
    IsProbabilityMeasure (uniformFinMeasure D) where
  measure_univ := by
    rw [uniformFinMeasure_def, smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne D)) (ENNReal.natCast_ne_top D)

/-- Integration against `uniformFinMeasure D` equals the arithmetic mean over `Fin D`. -/
theorem integral_uniformFinMeasure {D : ℕ} (φ : Fin D → ℝ) :
    ∫ a : Fin D, φ a ∂uniformFinMeasure D = (D : ℝ)⁻¹ * ∑ a : Fin D, φ a := by
  rw [uniformFinMeasure_def, integral_smul_measure,
    integral_finsetSum_measure fun _ _ ↦ Integrable.of_finite]; simp [smul_eq_mul]

private lemma integral_infinitePi_eval_uniformFinMeasure {D : ℕ} [NeZero D]
    (k : ℕ) (φ : Fin D → ℝ) :
    ∫ ω : ℕ → Fin D, φ (ω k) ∂(Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure D) =
      ∫ a : Fin D, φ a ∂uniformFinMeasure D := by
  have h := integral_map_of_stronglyMeasurable
    (μ := Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure D)
    (measurable_pi_apply k) (measurable_of_countable φ).stronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h; exact h.symm

/-- On `Ω = ℕ → Fin D` with `Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure D)`, the cyclic
projection matrices `fun k ω ↦ cyclicCoordProjMatrix D ℓ (ω k)` satisfy `IsSSDRandomEnsemble` for
all `1 ≤ ℓ` and `ℓ ≤ D`. -/
theorem isSSDRandomEnsemble_infinitePi_cyclicCoordProjMatrix {D ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) :
    IsSSDRandomEnsemble D ℓ (Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure D)
      (fun k (ω : ℕ → Fin D) ↦ cyclicCoordProjMatrix D ℓ (ω k)) := by
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ) hℓD
  have : NeZero D := ⟨hD_pos.ne'⟩
  rw [isSSDRandomEnsemble_iff]
  refine ⟨ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ uniformFinMeasure D) (X := fun _ : ℕ ↦ cyclicCoordProjMatrix D ℓ)
      (fun _ ↦ measurable_cyclicCoordProjMatrix D ℓ),
    fun k ↦ (measurable_cyclicCoordProjMatrix D ℓ).comp (measurable_pi_apply k),
    fun k ω ↦ isScaledOrthogonalProjMatrix_cyclicCoordProjMatrix hℓ hℓD (ω k), fun k i j ↦ ?_⟩
  let entry : Fin D → ℝ := fun a ↦ ssdProjMatrix (cyclicCoordProjMatrix D ℓ a) i j
  change ∫ ω : ℕ → Fin D, entry (ω k) ∂(Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure D) =
    (1 : Matrix (Fin D) (Fin D) ℝ) i j
  rw [integral_infinitePi_eval_uniformFinMeasure k entry, integral_uniformFinMeasure entry]
  have havg := congr_fun (congr_fun (avg_ssdProjMatrix_cyclicCoordProjMatrix hℓ hℓD) i) j
  simpa [entry, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using havg

private def quadTestObj (y : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖y‖ ^ 2 / 2
private def quadTestInit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma quadTestObj_props :
    StrongConvexOn univ (1 : ℝ) quadTestObj ∧ ConvexOn ℝ univ quadTestObj ∧
      IsMinOn quadTestObj univ 0 ∧ quadTestObj quadTestInit = 1 / 2 ∧ quadTestObj 0 = 0 ∧
      (∀ y, quadTestObj y ≤ quadTestObj quadTestInit → ‖y - 0‖ ≤ 1) := by
  have hsc : StrongConvexOn univ (1 : ℝ) quadTestObj := by
    rw [strongConvexOn_iff_convex]
    simpa [quadTestObj, div_eq_mul_inv, mul_comm] using convexOn_const (0 : ℝ) convex_univ
  have hfx0 : quadTestObj quadTestInit = 1 / 2 := by simp [quadTestObj, quadTestInit]
  have hfxStar : quadTestObj 0 = 0 := by simp [quadTestObj]
  refine ⟨hsc, hsc.convexOn fun r ↦ by positivity, fun y _ ↦ ?_, hfx0, hfxStar, fun y hy ↦ ?_⟩
  · rw [hfxStar]; dsimp [quadTestObj]; positivity
  · rw [hfx0] at hy; dsimp [quadTestObj] at hy; rw [sub_zero]
    nlinarith [norm_nonneg y, show ‖y‖ ^ 2 ≤ 1 ^ 2 by linarith]

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` ($D = 2$, $\ell = 1$) satisfying all standing
assumptions of the convex single-fidelity SSD setting on which $E_1 > 0$ and
$1 / E_1 < 1 / E_0 + 2 R^2 \min\{\beta\alpha_{\max}, \ell c \beta / (D L)\}$. -/
theorem exists_counterexample_reciprocal_step_typo :
    ∃ (D ℓ : ℕ) (L β c αMax R : ℝ) (μ : Measure (ℕ → Fin D)) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ (Fin D) → ℝ) (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (P : ℕ → (ℕ → Fin D) → Matrix (Fin D) (Fin ℓ) ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin D)),
      IsSSDRandomEnsemble D ℓ μ P ∧ 1 ≤ ℓ ∧ ℓ < D ∧
        TauCeti.HasLipschitzGrad L f g ∧ ConvexOn ℝ univ f ∧ IsMinOn f univ xStar ∧
        0 < L ∧ 0 < R ∧ (∀ y : EuclideanSpace ℝ (Fin D), f y ≤ f x₀ → ‖y - xStar‖ ≤ R) ∧
        0 < αMax ∧ 0 < c ∧ c < 1 ∧ 0 < β ∧ β < (ℓ : ℝ) / (2 * (D : ℝ)) ∧
        0 < ∫ ω, (f (ssdBacktrackingTrajectory f g P β c αMax x₀ 1 ω) - f xStar) ∂μ ∧
        1 / (∫ ω, (f (ssdBacktrackingTrajectory f g P β c αMax x₀ 1 ω) - f xStar) ∂μ) <
          1 / (∫ ω, (f (ssdBacktrackingTrajectory f g P β c αMax x₀ 0 ω) - f xStar) ∂μ) +
            2 * R ^ 2 * min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) := by
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure 2
  let P : ℕ → (ℕ → Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun k ω ↦ cyclicCoordProjMatrix 2 1 (ω k)
  obtain ⟨_, hconv, hmin, hfx0, hfxStar, hsub1⟩ := quadTestObj_props
  let E : ℕ → ℝ := fun k ↦ ∫ ω, (quadTestObj
    (ssdBacktrackingTrajectory quadTestObj id P (1 / 5) (1 / 2) 1 quadTestInit k ω) -
    quadTestObj 0) ∂μ
  let step1 : Fin 2 → ℝ := fun a ↦
    quadTestObj (quadTestInit -
      ssdBacktrackingStep quadTestObj id (cyclicCoordProjMatrix 2 1 a) (1 / 5) (1 / 2) 1
        quadTestInit • ssdProjOp (cyclicCoordProjMatrix 2 1 a) quadTestInit) - quadTestObj 0
  have hE1_eq : E 1 = ∫ a : Fin 2, step1 a ∂uniformFinMeasure 2 := by
    have htraj : (fun ω : ℕ → Fin 2 ↦ quadTestObj (ssdBacktrackingTrajectory quadTestObj id P
        (1 / 5) (1 / 2) 1 quadTestInit 1 ω) - quadTestObj 0) = fun ω ↦ step1 (ω 0) := by
      ext ω; simp [step1, P]
    dsimp only [E]; rw [htraj]; exact integral_infinitePi_eval_uniformFinMeasure 0 step1
  have hproj1 : ssdProjOp (cyclicCoordProjMatrix 2 1 (1 : Fin 2)) quadTestInit = 0 := by
    ext i; fin_cases i <;> simp [ssdProjOp_def, ssdProjMatrix_def, cyclicCoordProjMatrix_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, quadTestInit]
  have hstep1_one : step1 1 = 1 / 2 := by
    dsimp only [step1]; rw [hproj1, smul_zero, sub_zero, hfx0, hfxStar, sub_zero]
  have hstep1_zero : 0 ≤ step1 0 := by
    dsimp only [step1]; rw [hfxStar, sub_zero, quadTestObj]; positivity
  have hE1_lb : 1 / 4 ≤ E 1 := by
    rw [hE1_eq, integral_uniformFinMeasure step1, Fin.sum_univ_two, hstep1_one]; linarith
  have hE1_pos : 0 < E 1 := by linarith
  refine ⟨2, 1, 1, 1 / 5, 1 / 2, 1, 10, μ, inferInstance, quadTestObj, id, P, quadTestInit, 0,
    isSSDRandomEnsemble_infinitePi_cyclicCoordProjMatrix le_rfl (by decide),
    le_rfl, by decide, TauCeti.hasLipschitzGrad_half_norm_sq, hconv, hmin,
    zero_lt_one, by norm_num, fun y hy ↦ (hsub1 y hy).trans (by norm_num),
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, hE1_pos, ?_⟩
  have hE0_eq : E 0 = 1 / 2 := by dsimp only [E]; simp [hfx0, hfxStar]
  have hinv_le : 1 / E 1 ≤ 4 := (div_le_iff₀ hE1_pos).2 (by linarith)
  change 1 / E 1 < 1 / E 0 + _
  rw [hE0_eq]; push_cast
  linarith [show (1 : ℝ) / (1 / 2) + 2 * (10 : ℝ) ^ 2 *
      min ((1 / 5 : ℝ) * 1) ((1 : ℝ) * (1 / 2) * (1 / 5) / (2 * 1)) = 12 by norm_num]

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` ($D = 2$, $\ell = 1$,
$\Omega = \mathbb{N} \to \mathrm{Fin}\,2$, $x_0 = e_0$) inhabiting `IsSSDRandomEnsemble` and all
four single-fidelity SSD convergence theorems simultaneously. -/
theorem exists_singleFidelitySSD_intended_domain_witness :
    ∃ (D ℓ : ℕ) (γ L β c αMax R : ℝ) (μ : Measure (ℕ → Fin D)) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ (Fin D) → ℝ) (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (P : ℕ → (ℕ → Fin D) → Matrix (Fin D) (Fin ℓ) ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin D)),
      IsSSDRandomEnsemble D ℓ μ P ∧ 1 ≤ ℓ ∧ ℓ < D ∧ 0 < γ ∧ γ ≤ L ∧ 0 < R ∧ f xStar < f x₀ ∧
        0 < αMax ∧ 0 < c ∧ c < 1 ∧ 0 < β ∧ β ≤ (ℓ : ℝ) / (2 * (D : ℝ)) ∧
        TauCeti.HasLipschitzGrad L f g ∧ StrongConvexOn univ γ f ∧ ConvexOn ℝ univ f ∧
        IsMinOn f univ xStar ∧ (∀ y : EuclideanSpace ℝ (Fin D), f y ≤ f x₀ → ‖y - xStar‖ ≤ R) ∧
        (∀ k : ℕ, ∫ ω, f (ssdExactTrajectory f g P x₀ (k + 1) ω) ∂μ - f xStar ≤
            (ssdExactRate γ L D ℓ) ^ (k + 1) * (f x₀ - f xStar)) ∧
        (∀ k : ℕ, ∫ ω, f (ssdBacktrackingTrajectory f g P β c αMax x₀ (k + 1) ω) ∂μ - f xStar ≤
            (ssdBacktrackingRate γ L β c αMax D ℓ) ^ (k + 1) * (f x₀ - f xStar)) ∧
        (∀ k : ℕ, 1 ≤ k →
          ∫ ω, f (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω) ∂μ - f xStar ≤
            max (2 * R ^ 2 / ((k : ℝ) * β * αMax))
              (2 * (D : ℝ) * L * R ^ 2 / ((k : ℝ) * (ℓ : ℝ) * c * β))) ∧
        (∀ K : ℕ,
          ((Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦
              ∫ ω, ‖g (ssdBacktrackingTrajectory f g P β c αMax x₀ k ω)‖ ^ 2 ∂μ) ≤
            max ((f x₀ - f xStar) / (((K : ℝ) + 1) * β * αMax))
              ((D : ℝ) * L * (f x₀ - f xStar) / (((K : ℝ) + 1) * (ℓ : ℝ) * c * β))) := by
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure 2
  let P : ℕ → (ℕ → Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun k ω ↦ cyclicCoordProjMatrix 2 1 (ω k)
  have hEns := isSSDRandomEnsemble_infinitePi_cyclicCoordProjMatrix (D := 2) (ℓ := 1)
    le_rfl (by decide)
  have hsmooth : TauCeti.HasLipschitzGrad 1 quadTestObj id := TauCeti.hasLipschitzGrad_half_norm_sq
  obtain ⟨hsc, hconv, hmin, hfx0, hfxStar, hsub1⟩ := quadTestObj_props
  refine ⟨2, 1, 1, 1, 1 / 4, 1 / 2, 1, 1, μ, inferInstance, quadTestObj, id, P, quadTestInit, 0,
    hEns, le_rfl, by decide, zero_lt_one, le_rfl, zero_lt_one, by linarith,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, hsmooth, hsc, hconv, hmin,
    hsub1,
    (thm_sf_sc_exact μ quadTestInit hEns le_rfl (by decide) hsmooth hmin hsc zero_lt_one).2.1,
    (thm_sf_sc_backtracking μ quadTestInit hEns le_rfl (by decide) hsmooth hmin hsc zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1,
    fun k hk ↦ thm_sf_c_backtracking μ quadTestInit hEns le_rfl (by decide) hsmooth hconv hmin
      zero_lt_one hsub1 zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hk,
    fun K ↦ thm_sf_nc_backtracking μ quadTestInit hEns le_rfl (by decide) hsmooth hmin zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) K⟩

end Papers.arxiv_2505_00162

end
