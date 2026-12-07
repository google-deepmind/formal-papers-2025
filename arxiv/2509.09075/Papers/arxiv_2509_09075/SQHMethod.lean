module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09075.OptimalControl
public import Papers.arxiv_2509_09075.CostateEstimate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Pontryagin Optimality System and Sequential Quadratic Hamiltonian Convergence

Pontryagin Minimum Principle optimality system (`\eqref{eq:stateDyn}`–`\eqref{eq:OptCondition}`),
Bolza-cost connection, pointwise minimization of `\mathcal{H}_\varepsilon`
(`\eqref{eq:newControls}`), sufficient decrease (Theorem 4.2, `\label{thm:theoremSQH1}`),
Algorithm 1 (`\label{alg:SQHmethod}`) with guaranteed backtracking and termination, and convergence
(Theorem 4.3, `\label{thm:themremSQH2}`) for Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`).

## Main declarations

* `costFunctional_eq_bolzaCost`, `IsBehavioralPMPSystem`,
  `costFunctional_le_of_behavioralPMP_of_piecewise`: Bolza equivalence and Pontryagin system.
* `IsPointwiseAuxHMinimizer`, `exists_minimizer_auxHamiltonian`: pointwise `\mathcal{H}_\varepsilon`
  minimization on `admissibleControlBox`.
* `sqh_sufficient_decrease_of_minimizer`, `sqh_sufficient_decrease_of_ge`: Theorem 4.2.
* `sqhBacktrackIndex`, `sqhControlSeq`, `sqhAcceptedEps`, `IsSQHSequence`, `exists_isSQHSequence`,
  `sqhStopIter`, `runSQHAlgorithm`, `runSQHAlgorithm_terminates`: Algorithm 1.
* `sqhSequence_antitone_cost`, `sqhSequence_tendsto_cost`,
  `sqhSequence_min_admissibleControls_le_of_mem`, `sqhSequence_tendsto_L2_control_diff`,
  `sqhSequence_tendsto_L2_state_diff`, `exists_kMax_runSQHAlgorithm_stops_by_tol`: Theorem 4.3.

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Sections 3–4 (lines 375–477).
* Theorem 4.3(a) (`\label{thm:themremSQH2}`, line 468): Algorithm 1 minimizes
  `\mathcal{H}_\varepsilon` pointwise over $U_{\mathrm{ad}}$ without enforcing `TV(u_i) \le M`.
  `sqhSequence_tendsto_cost` proves the unconditional lower bound over measurable admissible
  controls; `sqhSequence_min_admissibleControls_le_of_mem` proves the literal bound over
  `admissibleControls` whenever all iterates remain in `admissibleControls`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2509_09075

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-! ### 1. Pontryagin Optimality System and Mangasarian–Pontryagin Sufficiency -/

/-- Exact identification of `costFunctional` with `Dynamics.bolzaCost` having zero terminal cost,
matching the free-endpoint transversality condition $p(T) = 0$. -/
theorem costFunctional_eq_bolzaCost (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (T : ℝ)
    (x : ℝ → E₆) (u : ℝ → E₄) :
    costFunctional r ℓ T x u =
      Dynamics.bolzaCost (fun _ x' u' ↦ r x' + ℓ u') (fun _ ↦ 0) 0 T x u := by
  simp [costFunctional_def, Dynamics.bolzaCost_apply]

/-- Necessary Pontryagin Minimum Principle optimality system (`\eqref{eq:stateDyn}`–
`\eqref{eq:OptCondition}`) on `[0, T]`. -/
def IsBehavioralPMPSystem (b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ)
    (x₀ : E₆) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (gradR : E₆ → E₆)
    (u : ℝ → E₄) (x p : ℝ → E₆) : Prop :=
  IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u ∧
    IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x ∧
    IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p ∧
    ∀ t ∈ Icc 0 T, ∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
      behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) ≤
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) w

theorem isBehavioralPMPSystem_def (b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ)
    (x₀ : E₆) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (gradR : E₆ → E₆) (u : ℝ → E₄) (x p : ℝ → E₆) :
    IsBehavioralPMPSystem b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR u x p =
      (IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u ∧
        IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x ∧
        IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p ∧
        ∀ t ∈ Icc 0 T, ∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
          behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) ≤
            behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) w) := by rfl

@[grind =] theorem isBehavioralPMPSystem_iff {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : E₆} {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {gradR : E₆ → E₆} {u : ℝ → E₄} {x p : ℝ → E₆} :
    IsBehavioralPMPSystem b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR u x p ↔
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u ∧
        IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x ∧
        IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p ∧
        ∀ t ∈ Icc 0 T, ∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
          behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) ≤
            behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) w := by rfl

/-- Mangasarian–Pontryagin global sufficiency via
`Dynamics.bolzaCost_le_of_pontryagin_free_endpoint` for a piecewise-$C^1$ Pontryagin triple. -/
theorem costFunctional_le_of_behavioralPMP_of_piecewise
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : E₆} {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {gradR : E₆ → E₆} {uStar : ℝ → E₄} {xStar p : ℝ → E₆}
    (hpmp : IsBehavioralPMPSystem b δ β γ ξ μStar αMax ηMax μMax νMax T
      x₀ r ℓ gradR uStar xStar p)
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess
      (fun _ x' u' ↦ behavioralSIRDrift b δ β γ ξ μStar x' u')
      (fun _ x' u' ↦ r x' + ℓ u') (admissibleControlBox αMax ηMax μMax νMax) 0 T x₀ xStar uStar)
    {F_p : Finset ℝ}
    (hp'_int : IntervalIntegrable (fun t ↦ -behavioralHamiltonianGradX b δ β γ ξ μStar gradR
      (xStar t) (p t) (uStar t)) volume 0 T)
    (hp_deriv : ∀ t ∈ Ioo 0 T \ (F_p : Set ℝ), HasDerivAt p
      (-behavioralHamiltonianGradX b δ β γ ξ μStar gradR (xStar t) (p t) (uStar t)) t)
    (hadj : ∀ t ∈ Ioo 0 T, ∀ y : E₆, ∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
      inner ℝ (behavioralHamiltonianGradX b δ β γ ξ μStar gradR (xStar t) (p t) (uStar t))
        (y - xStar t) ≤
        behavioralHamiltonian b δ β γ ξ μStar r ℓ y (p t) w -
          behavioralHamiltonian b δ β γ ξ μStar r ℓ (xStar t) (p t) w)
    {x : ℝ → E₆} {u : ℝ → E₄}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess
      (fun _ x' u' ↦ behavioralSIRDrift b δ β γ ξ μStar x' u')
      (fun _ x' u' ↦ r x' + ℓ u') (admissibleControlBox αMax ηMax μMax νMax) 0 T x₀ x u) :
    costFunctional r ℓ T xStar uStar ≤ costFunctional r ℓ T x u := by
  rw [costFunctional_eq_bolzaCost, costFunctional_eq_bolzaCost]
  refine Dynamics.bolzaCost_le_of_pontryagin_free_endpoint hpmp.2.1.nonneg_horizon hadm_star
    hpmp.2.2.1.continuousOn hp'_int hp_deriv ?_ ?_ (fun _ ↦ by simp [hpmp.2.2.1.terminal]) hadm
  · intro t ht w hw
    simpa only [Dynamics.pontryaginHamiltonian_apply, behavioralHamiltonian_apply, add_comm,
      add_left_comm, add_assoc] using hpmp.2.2.2 t (Ioo_subset_Icc_self ht) w hw
  · intro t ht y w hw
    simpa only [inner_neg_left, neg_neg, behavioralHamiltonian_apply,
      Dynamics.pontryaginHamiltonian_apply, add_comm, add_left_comm, add_assoc] using
      hadj t ht y w hw

/-! ### 2. Pointwise Minimization of the Auxiliary Hamiltonian -/

/-- Pointwise optimality predicate for `\mathcal{H}_\varepsilon` on `[0, T]`. -/
def IsPointwiseAuxHMinimizer (b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ)
    (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (ε : ℝ) (x p : ℝ → E₆) (u uNext : ℝ → E₄) : Prop :=
  ∀ t ∈ Icc 0 T,
    uNext t ∈ admissibleControlBox αMax ηMax μMax νMax ∧
      ∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
        auxHamiltonian b δ β γ ξ μStar r ℓ ε (x t) (p t) (u t) (uNext t) ≤
          auxHamiltonian b δ β γ ξ μStar r ℓ ε (x t) (p t) (u t) w

theorem isPointwiseAuxHMinimizer_def (b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ)
    (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (ε : ℝ) (x p : ℝ → E₆) (u uNext : ℝ → E₄) :
    IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ ε x p u uNext =
      (∀ t ∈ Icc 0 T,
        uNext t ∈ admissibleControlBox αMax ηMax μMax νMax ∧
          ∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
            auxHamiltonian b δ β γ ξ μStar r ℓ ε (x t) (p t) (u t) (uNext t) ≤
              auxHamiltonian b δ β γ ξ μStar r ℓ ε (x t) (p t) (u t) w) := by rfl

@[grind =] theorem isPointwiseAuxHMinimizer_iff
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {ε : ℝ} {x p : ℝ → E₆} {u uNext : ℝ → E₄} :
    IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ ε x p u uNext ↔
      ∀ t ∈ Icc 0 T,
        uNext t ∈ admissibleControlBox αMax ηMax μMax νMax ∧
          ∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
            auxHamiltonian b δ β γ ξ μStar r ℓ ε (x t) (p t) (u t) (uNext t) ≤
              auxHamiltonian b δ β γ ξ μStar r ℓ ε (x t) (p t) (u t) w := by rfl

theorem IsPointwiseAuxHMinimizer.behavioralHamiltonian_sub_le
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {ε : ℝ} {x p : ℝ → E₆} {u uNext : ℝ → E₄}
    (hmin : IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ ε x p u uNext)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hu : u t ∈ admissibleControlBox αMax ηMax μMax νMax) :
    behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (uNext t) -
      behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) ≤
        -ε * ‖uNext t - u t‖ ^ 2 :=
  behavioralHamiltonian_sub_le_of_auxHamiltonian_le ((hmin t ht).2 (u t) hu)

/-- Pointwise existence of a minimizer of `w ↦ auxHamiltonian ... x p u w` over
`admissibleControlBox` whenever `ℓ` is lower semicontinuous on `admissibleControlBox`. -/
theorem exists_minimizer_auxHamiltonian {b δ β γ ξ μStar αMax ηMax μMax νMax : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax) {r : E₆ → ℝ} {ℓ : E₄ → ℝ}
    (hℓ : LowerSemicontinuousOn ℓ (admissibleControlBox αMax ηMax μMax νMax))
    (ε : ℝ) (x p : E₆) (u : E₄) :
    ∃ w ∈ admissibleControlBox αMax ηMax μMax νMax,
      ∀ w' ∈ admissibleControlBox αMax ηMax μMax νMax,
        auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u w ≤
          auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u w' := by
  let g : E₄ → ℝ := fun w ↦
    inner ℝ p (behavioralSIRDrift b δ β γ ξ μStar x w) + r x + ε * ‖u - w‖ ^ 2
  have hg_cont : Continuous g :=
    ((continuous_const.inner ((continuous_behavioralSIRDrift b δ β γ ξ μStar).comp
      (continuous_const.prodMk continuous_id))).add continuous_const).add
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))
  have hlsc : LowerSemicontinuousOn (fun w ↦ auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u w)
      (admissibleControlBox αMax ηMax μMax νMax) := by
    rw [show (fun w ↦ auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u w) = fun w ↦ g w + ℓ w from
      funext fun w ↦ by simp only [auxHamiltonian_apply, g]; ring]
    exact hg_cont.continuousOn.lowerSemicontinuousOn.add hℓ
  obtain ⟨w, hw_mem, hw_min⟩ := hlsc.exists_isMinOn
    ⟨0, zero_mem_admissibleControlBox hα hη hμ hν⟩
    (isCompact_admissibleControlBox αMax ηMax μMax νMax)
  exact ⟨w, hw_mem, fun w' hw' ↦ hw_min hw'⟩

/-! ### 3. Sufficient Decrease Estimate (Theorem 4.2) and SQH Sequence Specification -/

private theorem intervalIntegrable_behavioralHamiltonian
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ} {r : E₆ → ℝ} {gradR : E₆ → E₆} {ℓ : E₄ → ℝ}
    (hr : ∀ z, HasGradientAt r (gradR z) z) {x p : ℝ → E₆} {v : ℝ → E₄}
    (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hv : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v)
    (hℓv : IntegrableOn (fun t ↦ ℓ (v t)) (Icc 0 T)) :
    IntervalIntegrable
      (fun t ↦ behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t)) volume 0 T := by
  have hfv_int : IntegrableOn (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (v t))
      (Icc 0 T) := by
    obtain ⟨R₀, hR₀⟩ := isCompact_Icc.bddAbove_image hx.norm
    obtain ⟨_, M, hM, _⟩ := exists_lipschitz_bound_behavioralSIRDrift
      b δ β γ ξ μStar αMax ηMax μMax νMax (max 0 R₀)
    have hconst : IntegrableOn (fun _ : ℝ ↦ (M : ℝ)) (Icc 0 T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.mono' (aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar
      (hx.aestronglyMeasurable measurableSet_Icc) hv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv.ae_mem] with t ht hvt
    exact hM (x t) (fun i ↦ abs_le.mp <| (PiLp.norm_apply_le (x t) i).trans <|
      (hR₀ ⟨t, ht, rfl⟩).trans (le_max_right 0 R₀)) (v t) hvt
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun z ↦ (hr z).continuousAt
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hpf_int : IntegrableOn
      (fun t ↦ inner ℝ (p t) (behavioralSIRDrift b δ β γ ξ μStar (x t) (v t))) (Icc 0 T) := by
    refine (hfv_int.norm.const_mul (max 0 Mp)).mono' (continuous_inner.comp_aestronglyMeasurable₂
      (hp.aestronglyMeasurable measurableSet_Icc) hfv_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((hMp t ht).trans (le_max_right 0 Mp))
      le_rfl (norm_nonneg _) (le_max_left 0 Mp))
  simp_rw [behavioralHamiltonian_apply]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((hpf_int.add (hr_cont.comp_continuousOn hx).integrableOn_Icc).add hℓv)

/-- Specification of an infinite SQH sequence `(u_seq, x_seq, p_seq, ε_seq)` generated by
Algorithm 1 (`\label{alg:SQHmethod}`). -/
def IsSQHSequence (b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ)
    (x₀ : E₆) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (gradR : E₆ → E₆) (ρ : ℝ)
    (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ) : Prop :=
  0 < ρ ∧ ∀ k : ℕ,
    0 < ε_seq k ∧ IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k) ∧
    x_seq k = controlToState b δ β γ ξ μStar T x₀ (u_seq k) ∧
    p_seq k = costateSol b δ β γ ξ μStar T gradR (x_seq k) (u_seq k) ∧
    IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ
      (ε_seq k) (x_seq k) (p_seq k) (u_seq k) (u_seq (k + 1)) ∧
    reducedCost b δ β γ ξ μStar r ℓ T x₀ (u_seq (k + 1)) -
      reducedCost b δ β γ ξ μStar r ℓ T x₀ (u_seq k) ≤
        -ρ * ∫ t in 0..T, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2

theorem isSQHSequence_def (b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ)
    (x₀ : E₆) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (gradR : E₆ → E₆) (ρ : ℝ)
    (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ) :
    IsSQHSequence b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR ρ
        u_seq x_seq p_seq ε_seq =
      (0 < ρ ∧ ∀ k : ℕ,
        0 < ε_seq k ∧ IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k) ∧
        x_seq k = controlToState b δ β γ ξ μStar T x₀ (u_seq k) ∧
        p_seq k = costateSol b δ β γ ξ μStar T gradR (x_seq k) (u_seq k) ∧
        IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ
          (ε_seq k) (x_seq k) (p_seq k) (u_seq k) (u_seq (k + 1)) ∧
        reducedCost b δ β γ ξ μStar r ℓ T x₀ (u_seq (k + 1)) -
          reducedCost b δ β γ ξ μStar r ℓ T x₀ (u_seq k) ≤
            -ρ * ∫ t in 0..T, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2) := by rfl

@[grind =] theorem isSQHSequence_iff {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : E₆} {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {gradR : E₆ → E₆} {ρ : ℝ}
    {u_seq : ℕ → ℝ → E₄} {x_seq p_seq : ℕ → ℝ → E₆} {ε_seq : ℕ → ℝ} :
    IsSQHSequence b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR ρ
        u_seq x_seq p_seq ε_seq ↔
      0 < ρ ∧ ∀ k : ℕ,
        0 < ε_seq k ∧ IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k) ∧
        x_seq k = controlToState b δ β γ ξ μStar T x₀ (u_seq k) ∧
        p_seq k = costateSol b δ β γ ξ μStar T gradR (x_seq k) (u_seq k) ∧
        IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ
          (ε_seq k) (x_seq k) (p_seq k) (u_seq k) (u_seq (k + 1)) ∧
        reducedCost b δ β γ ξ μStar r ℓ T x₀ (u_seq (k + 1)) -
          reducedCost b δ β γ ξ μStar r ℓ T x₀ (u_seq k) ≤
            -ρ * ∫ t in 0..T, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2 := by rfl

/-- Monotonicity in `k` of the objective values $J(x^{(k)}, u^{(k)})$ along any `IsSQHSequence`. -/
theorem sqhSequence_antitone_cost {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ} (hT : 0 ≤ T)
    {x₀ : E₆} {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {gradR : E₆ → E₆} {ρ : ℝ}
    {u_seq : ℕ → ℝ → E₄} {x_seq p_seq : ℕ → ℝ → E₆} {ε_seq : ℕ → ℝ}
    (hsqh : IsSQHSequence b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR ρ
      u_seq x_seq p_seq ε_seq) :
    Antitone (fun k ↦ costFunctional r ℓ T (x_seq k) (u_seq k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hI_nn : 0 ≤ ∫ t in 0..T, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  rw [(hsqh.2 k).2.2.1, (hsqh.2 (k + 1)).2.2.1, ← reducedCost_def, ← reducedCost_def]
  nlinarith [hsqh.1, (hsqh.2 k).2.2.2.2.2]

section SQHCore

variable {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
  (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
  (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
  (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T)
  {x₀ : E₆} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))

include hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀

/-- **Theorem 4.2 (`\label{thm:theoremSQH1}`, `\eqref{eq:decreaseJ}`)**: there exists `c > 0`
(uniform over `ℓ`, `ε`, `u`, `uNext`) such that any pointwise minimizer `uNext` of
`auxHamiltonian` satisfies $J(x_{\mathrm{next}}, u_{\mathrm{next}}) - J(x, u) \le
-(\varepsilon - c) \|u_{\mathrm{next}} - u\|_{L^2}^2$. -/
theorem sqh_sufficient_decrease_of_minimizer
    {r : E₆ → ℝ} {gradR : E₆ → E₆} {K_r : ℝ≥0}
    (hr : ∀ z, HasGradientAt r (gradR z) z) (hLipR : LipschitzWith K_r gradR) :
    ∃ c > 0, ∀ (ℓ : E₄ → ℝ) (ε : ℝ) {u uNext : ℝ → E₄},
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T uNext →
      IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T) →
      IntegrableOn (fun t ↦ ℓ (uNext t)) (Icc 0 T) →
      let x := controlToState b δ β γ ξ μStar T x₀ u
      let xNext := controlToState b δ β γ ξ μStar T x₀ uNext
      let p := costateSol b δ β γ ξ μStar T gradR x u
      IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ ε x p u uNext →
      costFunctional r ℓ T xNext uNext - costFunctional r ℓ T x u ≤
        -(ε - c) * ∫ t in 0..T, ‖uNext t - u t‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := exists_costFunctional_sub_rev_le_hamiltonian_add_sq
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr hLipR
  refine ⟨c, hc, fun ℓ ε u uNext hu huNext hℓu hℓuNext ↦ ?_⟩
  dsimp only; intro hmin
  set x := controlToState b δ β γ ξ μStar T x₀ u
  set p := costateSol b δ β γ ξ μStar T gradR x u
  have hx_sol := (isBehavioralCaratheodorySol_controlToState
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu).1
  have hp_sol := isBehavioralCostateSol_costateSol
    b δ β γ ξ μStar hT hLipR.continuous hx_sol.continuousOn hu
  have hdiff_iv : IntervalIntegrable (fun t ↦
      behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (uNext t) -
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t)) volume 0 T :=
    (intervalIntegrable_behavioralHamiltonian hr hT hx_sol.continuousOn hp_sol.continuousOn
      huNext hℓuNext).sub (intervalIntegrable_behavioralHamiltonian hr hT hx_sol.continuousOn
        hp_sol.continuousOn hu hℓu)
  have hnorm_iv : IntervalIntegrable (fun t ↦ ‖uNext t - u t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((huNext.memLp 2).sub (hu.memLp 2)).integrable_norm_pow two_ne_zero)
  have hae : (fun t ↦ behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (uNext t) -
      behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t))
      ≤ᵐ[volume.restrict (Icc 0 T)] fun t ↦ -ε * ‖uNext t - u t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu.ae_mem] with t ht hut
    exact hmin.behavioralHamiltonian_sub_le ht hut
  have hint_H : (∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (uNext t) -
      behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t))) ≤
      -ε * ∫ t in 0..T, ‖uNext t - u t‖ ^ 2 :=
    (intervalIntegral.integral_mono_ae_restrict hT hdiff_iv (hnorm_iv.const_mul (-ε))
      hae).trans_eq (intervalIntegral.integral_const_mul _ _)
  have hlem := hbound ℓ hu huNext hℓu hℓuNext; dsimp only at hlem
  have hnorm_eq : (∫ t in 0..T, ‖u t - uNext t‖ ^ 2) = ∫ t in 0..T, ‖uNext t - u t‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [norm_sub_rev]
  rw [hnorm_eq] at hlem; linarith

/-- **SQH sufficient decrease (`\eqref{eq:decreaseJ2}`)**: when $\rho + c \le \varepsilon$, every
pointwise auxiliary Hamiltonian minimizer yields sufficient decrease with rate $\rho$. -/
theorem sqh_sufficient_decrease_of_ge
    {r : E₆ → ℝ} {gradR : E₆ → E₆} {K_r : ℝ≥0}
    (hr : ∀ z, HasGradientAt r (gradR z) z) (hLipR : LipschitzWith K_r gradR) :
    ∃ c > 0, ∀ (ℓ : E₄ → ℝ) (ε ρ : ℝ) {u uNext : ℝ → E₄},
      ρ + c ≤ ε →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T uNext →
      IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T) →
      IntegrableOn (fun t ↦ ℓ (uNext t)) (Icc 0 T) →
      let x := controlToState b δ β γ ξ μStar T x₀ u
      let xNext := controlToState b δ β γ ξ μStar T x₀ uNext
      let p := costateSol b δ β γ ξ μStar T gradR x u
      IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ ε x p u uNext →
      costFunctional r ℓ T xNext uNext - costFunctional r ℓ T x u ≤
        -ρ * ∫ t in 0..T, ‖uNext t - u t‖ ^ 2 := by
  obtain ⟨c, hc, hdec⟩ := sqh_sufficient_decrease_of_minimizer
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr hLipR
  refine ⟨c, hc, fun ℓ ε ρ u uNext hε hu huNext hℓu hℓuNext ↦ ?_⟩
  dsimp only; intro hmin
  exact (hdec ℓ ε hu huNext hℓu hℓuNext hmin).trans <| mul_le_mul_of_nonneg_right
    (by linarith) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

/-! ### 4. Convergence of the SQH Algorithm (Theorem 4.3) -/

section SQHConvergence

variable {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {gradR : E₆ → E₆} {ρ : ℝ}
  (hr_conv : ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) r)
  (hr_lsc : LowerSemicontinuousOn r (ODE.nonnegOrthant (Fin 6)))
  (hℓ_conv : ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) ℓ)
  (hℓ_lsc : LowerSemicontinuousOn ℓ (admissibleControlBox αMax ηMax μMax νMax))
  {u_seq : ℕ → ℝ → E₄} {x_seq p_seq : ℕ → ℝ → E₆} {ε_seq : ℕ → ℝ}
  (hsqh : IsSQHSequence b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR ρ
    u_seq x_seq p_seq ε_seq)

include hr_conv hr_lsc hℓ_conv hℓ_lsc hsqh

/-- **Theorem 4.3(a) (objective convergence)**: along any `IsSQHSequence`,
$J(x^{(k)}, u^{(k)})$ decreases monotonically to some $J^* \ge
\inf_{u \in L^\infty([0, T]; U_{\mathrm{ad}})} J(\mathcal{S}(u), u)$. -/
theorem sqhSequence_tendsto_cost :
    ∃ JStar : ℝ,
      Tendsto (fun k ↦ costFunctional r ℓ T (x_seq k) (u_seq k)) atTop (𝓝 JStar) ∧
      (∀ k, JStar ≤ costFunctional r ℓ T (x_seq k) (u_seq k)) ∧
      sInf (reducedCost b δ β γ ξ μStar r ℓ T x₀ ''
        {u | IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u}) ≤ JStar := by
  have hbdd_adm := (integrable_and_bdd_reducedCost_measurableAdmissible
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr_conv hr_lsc hℓ_conv hℓ_lsc).2
  have hbdd_seq : BddBelow (range fun k ↦ costFunctional r ℓ T (x_seq k) (u_seq k)) := by
    obtain ⟨m, hm⟩ := hbdd_adm
    refine ⟨m, ?_⟩
    rintro _ ⟨k, rfl⟩; dsimp only; rw [(hsqh.2 k).2.2.1, ← reducedCost_def]
    exact hm ⟨u_seq k, (hsqh.2 k).2.1, rfl⟩
  let JStar := ⨅ k, costFunctional r ℓ T (x_seq k) (u_seq k)
  refine ⟨JStar, tendsto_atTop_ciInf (sqhSequence_antitone_cost hT hsqh) hbdd_seq,
    fun k ↦ ciInf_le hbdd_seq k, le_ciInf fun k ↦ ?_⟩
  rw [(hsqh.2 k).2.2.1, ← reducedCost_def]
  exact csInf_le hbdd_adm ⟨u_seq k, (hsqh.2 k).2.1, rfl⟩

/-- Conditional BV lower bound for Theorem 4.3(a) when all SQH iterates remain in
`admissibleControls`. -/
theorem sqhSequence_min_admissibleControls_le_of_mem {M JStar : ℝ}
    (hmem : ∀ k, u_seq k ∈ admissibleControls αMax ηMax μMax νMax M T)
    (hJ : Tendsto (fun k ↦ costFunctional r ℓ T (x_seq k) (u_seq k)) atTop (𝓝 JStar))
    {uOpt : ℝ → E₄} (huOpt_mem : uOpt ∈ admissibleControls αMax ηMax μMax νMax M T)
    (huOpt : IsMinOn (reducedCost b δ β γ ξ μStar r ℓ T x₀)
      (admissibleControls αMax ηMax μMax νMax M T) uOpt) :
    reducedCost b δ β γ ξ μStar r ℓ T x₀ uOpt ≤ JStar ∧
      sInf (reducedCost b δ β γ ξ μStar r ℓ T x₀ ''
        admissibleControls αMax ηMax μMax νMax M T) ≤ JStar := by
  have hbdd := bddBelow_reducedCost_admissibleControls (M := M)
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr_conv hr_lsc hℓ_conv hℓ_lsc
  have hle : reducedCost b δ β γ ξ μStar r ℓ T x₀ uOpt ≤ JStar :=
    ge_of_tendsto hJ (Eventually.of_forall fun k ↦ by
      rw [(hsqh.2 k).2.2.1, ← reducedCost_def]; exact huOpt (hmem k))
  exact ⟨hle, (csInf_le hbdd ⟨uOpt, huOpt_mem, rfl⟩).trans hle⟩

/-- **Theorem 4.3(b) ($L^2$ control increment convergence)**:
$\|u^{(k+1)} - u^{(k)}\|_{L^2([0, T])}^2 \to 0$. -/
theorem sqhSequence_tendsto_L2_control_diff :
    Tendsto (fun k ↦ ∫ t in 0..T, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨JStar, _, hJ_le, _⟩ := sqhSequence_tendsto_cost
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr_conv hr_lsc hℓ_conv hℓ_lsc hsqh
  let a : ℕ → ℝ := fun k ↦ ∫ t in 0..T, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2
  let J : ℕ → ℝ := fun k ↦ costFunctional r ℓ T (x_seq k) (u_seq k)
  have hstep : ∀ k, ρ * a k ≤ J k - J (k + 1) := fun k ↦ by
    dsimp only [J, a]
    rw [(hsqh.2 k).2.2.1, (hsqh.2 (k + 1)).2.2.1, ← reducedCost_def, ← reducedCost_def]
    linarith [(hsqh.2 k).2.2.2.2.2]
  have hsum_bdd : ∀ K : ℕ, ∑ k ∈ Finset.range K, a k ≤ (J 0 - JStar) / ρ := fun K ↦ by
    have h1 : ρ * ∑ k ∈ Finset.range K, a k ≤ J 0 - J K := by
      calc ρ * ∑ k ∈ Finset.range K, a k
          = ∑ k ∈ Finset.range K, ρ * a k := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range K, (J k - J (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
        _ = J 0 - J K := Finset.sum_range_sub' J K
    exact (le_div_iff₀ hsqh.1).mpr (by linarith [h1.trans (sub_le_sub_left (hJ_le K) _)])
  exact (summable_of_sum_range_le
    (fun k ↦ intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _) hsum_bdd).tendsto_atTop_zero

/-- **Theorem 4.3(b) ($L^2$ state increment convergence)**:
$\|x^{(k+1)} - x^{(k)}\|_{L^2([0, T])}^2 \to 0$ as $k \to \infty$ by Lemma 3.2. -/
theorem sqhSequence_tendsto_L2_state_diff :
    Tendsto (fun k ↦ ∫ t in 0..T, ‖x_seq (k + 1) t - x_seq k t‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨L, _, hL2⟩ := exists_lipschitz_L2_controlToState
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
  have hctrl := sqhSequence_tendsto_L2_control_diff
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr_conv hr_lsc hℓ_conv hℓ_lsc hsqh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hctrl.const_mul (((L : ℝ) * T * Real.exp ((L : ℝ) * T)) ^ 2))
    (fun k ↦ intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _) (fun k ↦ ?_)
  rw [(hsqh.2 (k + 1)).2.2.1, (hsqh.2 k).2.2.1]
  exact hL2 (u_seq (k + 1)) (u_seq k) (hsqh.2 (k + 1)).2.1 (hsqh.2 k).2.1

end SQHConvergence

/-! ### 5. Constructive Algorithm 1 Backtracking and Finite Termination -/

section SQHAlgorithm

variable {r : E₆ → ℝ} {gradR : E₆ → E₆} {K_r : ℝ≥0}
  (hr : ∀ z, HasGradientAt r (gradR z) z) (hLipR : LipschitzWith K_r gradR)
  {ℓ : E₄ → ℝ}
  (hℓ_int : ∀ u' : ℝ → E₄, IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u' →
    IntegrableOn (fun t ↦ ℓ (u' t)) (Icc 0 T))
  {sel : ℝ → (ℝ → E₆) → (ℝ → E₆) → (ℝ → E₄) → (ℝ → E₄)}
  (hsel : ∀ ε > 0, ∀ x p : ℝ → E₆, ∀ u : ℝ → E₄,
    AEStronglyMeasurable x (volume.restrict (Icc 0 T)) →
    AEStronglyMeasurable p (volume.restrict (Icc 0 T)) →
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (sel ε x p u) ∧
      IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T r ℓ ε x p u
        (sel ε x p u))

include hr hLipR hℓ_int hsel

/-- Backtracking termination: after finitely many `λ`-amplifications `λ ^ m * ε`, the Algorithm 1
sufficient-decrease acceptance criterion holds with rate `ρ`. -/
theorem exists_nat_backtrack_accepts {lam ε : ℝ} (hlam : 1 < lam) (hε : 0 < ε) (ρ : ℝ)
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    ∃ m : ℕ,
      let x := controlToState b δ β γ ξ μStar T x₀ u
      let p := costateSol b δ β γ ξ μStar T gradR x u
      let uNext := sel (lam ^ m * ε) x p u
      reducedCost b δ β γ ξ μStar r ℓ T x₀ uNext -
        reducedCost b δ β γ ξ μStar r ℓ T x₀ u ≤
          -ρ * ∫ t in 0..T, ‖uNext t - u t‖ ^ 2 := by
  obtain ⟨c, _, hdec⟩ := sqh_sufficient_decrease_of_ge
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr hLipR
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hε
    |>.eventually_ge_atTop (ρ + c)).exists
  refine ⟨m, ?_⟩
  dsimp only
  set x := controlToState b δ β γ ξ μStar T x₀ u
  set p := costateSol b δ β γ ξ μStar T gradR x u
  have hx_sol := (isBehavioralCaratheodorySol_controlToState
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu).1
  have hp_sol := isBehavioralCostateSol_costateSol
    b δ β γ ξ μStar hT hLipR.continuous hx_sol.continuousOn hu
  obtain ⟨huNext, hmin⟩ := hsel (lam ^ m * ε) (mul_pos (pow_pos (by linarith) m) hε) x p u
    (hx_sol.continuousOn.aestronglyMeasurable measurableSet_Icc)
    (hp_sol.continuousOn.aestronglyMeasurable measurableSet_Icc) hu
  simpa only [reducedCost_def] using
    hdec ℓ (lam ^ m * ε) ρ hm hu huNext (hℓ_int u hu) (hℓ_int _ huNext) hmin

/-- Least backtracking step count `m : ℕ` at which `λ ^ m * ε` satisfies the Algorithm 1
sufficient-decrease check. -/
noncomputable def sqhBacktrackIndex {lam ε : ℝ} (hlam : 1 < lam) (hε : 0 < ε) (ρ : ℝ)
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) : ℕ :=
  @Nat.find (fun m ↦
    let x := controlToState b δ β γ ξ μStar T x₀ u
    let p := costateSol b δ β γ ξ μStar T gradR x u
    let uNext := sel (lam ^ m * ε) x p u
    reducedCost b δ β γ ξ μStar r ℓ T x₀ uNext -
      reducedCost b δ β γ ξ μStar r ℓ T x₀ u ≤
        -ρ * ∫ t in 0..T, ‖uNext t - u t‖ ^ 2)
    (Classical.decPred _)
    (exists_nat_backtrack_accepts hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hε ρ hu)

theorem sqhBacktrackIndex_spec {lam ε : ℝ} (hlam : 1 < lam) (hε : 0 < ε) (ρ : ℝ)
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    let m := sqhBacktrackIndex hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hε ρ hu
    let x := controlToState b δ β γ ξ μStar T x₀ u
    let p := costateSol b δ β γ ξ μStar T gradR x u
    let uNext := sel (lam ^ m * ε) x p u
    reducedCost b δ β γ ξ μStar r ℓ T x₀ uNext -
      reducedCost b δ β γ ξ μStar r ℓ T x₀ u ≤
        -ρ * ∫ t in 0..T, ‖uNext t - u t‖ ^ 2 :=
  @Nat.find_spec _ (Classical.decPred _) (exists_nat_backtrack_accepts
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr hLipR hℓ_int hsel hlam hε ρ hu)

theorem sqhBacktrackIndex_min {lam ε : ℝ} (hlam : 1 < lam) (hε : 0 < ε) (ρ : ℝ)
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    {j : ℕ} (hj : j < sqhBacktrackIndex hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hε ρ hu) :
    let x := controlToState b δ β γ ξ μStar T x₀ u
    let p := costateSol b δ β γ ξ μStar T gradR x u
    let uTry := sel (lam ^ j * ε) x p u
    (-ρ * ∫ t in 0..T, ‖uTry t - u t‖ ^ 2) <
      reducedCost b δ β γ ξ μStar r ℓ T x₀ uTry -
        reducedCost b δ β γ ξ μStar r ℓ T x₀ u :=
  lt_of_not_ge (@Nat.find_min _ (Classical.decPred _) _ j hj)

private noncomputable def sqhSeqSubtype
    {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1) (hε₀ : 0 < ε₀)
    {u₀ : ℝ → E₄} (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀) :
    ℕ → { q : (ℝ → E₄) × ℝ // IsMeasurableAdmissibleControl αMax ηMax μMax νMax T q.1 ∧ 0 < q.2 }
  | 0 => ⟨(u₀, ε₀), hu₀, hε₀⟩
  | k + 1 =>
      let prev := sqhSeqSubtype (ρ := ρ) hlam hζ hε₀ hu₀ k
      let m := sqhBacktrackIndex hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
        hr hLipR hℓ_int hsel hlam prev.2.2 ρ prev.2.1
      let εAcc := lam ^ m * prev.1.2
      let x := controlToState b δ β γ ξ μStar T x₀ prev.1.1
      let p := costateSol b δ β γ ξ μStar T gradR x prev.1.1
      have hx_sol := (isBehavioralCaratheodorySol_controlToState
        hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ prev.2.1).1
      have hp_sol := isBehavioralCostateSol_costateSol
        b δ β γ ξ μStar hT hLipR.continuous hx_sol.continuousOn prev.2.1
      have hεAcc : 0 < εAcc := mul_pos (pow_pos (by linarith) m) prev.2.2
      have huNext := (hsel εAcc hεAcc x p prev.1.1
        (hx_sol.continuousOn.aestronglyMeasurable measurableSet_Icc)
        (hp_sol.continuousOn.aestronglyMeasurable measurableSet_Icc) prev.2.1).1
      ⟨(sel εAcc x p prev.1.1, ζ * εAcc), huNext, mul_pos hζ.1 hεAcc⟩

/-- Constructive control iterate $u^{(k)}$ generated by Algorithm 1. -/
noncomputable def sqhControlSeq {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1)
    (hε₀ : 0 < ε₀) {u₀ : ℝ → E₄} (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀)
    (k : ℕ) : ℝ → E₄ :=
  (sqhSeqSubtype hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ k).1.1

/-- Accepted proximal parameter $\varepsilon_{\mathrm{acc}}^{(k)}$ at step $k \to k + 1$ of
Algorithm 1 after backtracking. -/
noncomputable def sqhAcceptedEps {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1)
    (hε₀ : 0 < ε₀) {u₀ : ℝ → E₄} (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀)
    (k : ℕ) : ℝ :=
  let prev := sqhSeqSubtype hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ k
  lam ^ (sqhBacktrackIndex hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam prev.2.2 ρ prev.2.1) * prev.1.2

/-- Constructive verification that `sqhControlSeq` and `sqhAcceptedEps` form an `IsSQHSequence`
obeying the exact `λ`/`ζ` update rule of Algorithm 1. -/
theorem isSQHSequence_sqhControlSeq {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1)
    (hρ : 0 < ρ) (hε₀ : 0 < ε₀) {u₀ : ℝ → E₄}
    (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀) :
    let u_seq := sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀
    let x_seq := fun k ↦ controlToState b δ β γ ξ μStar T x₀ (u_seq k)
    let p_seq := fun k ↦ costateSol b δ β γ ξ μStar T gradR (x_seq k) (u_seq k)
    let ε_seq := sqhAcceptedEps hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀
    IsSQHSequence b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR ρ
        u_seq x_seq p_seq ε_seq ∧ u_seq 0 = u₀ ∧
      (∃ m₀ : ℕ, ε_seq 0 = lam ^ m₀ * ε₀) ∧
      ∀ k : ℕ, ∃ m : ℕ, ε_seq (k + 1) = lam ^ m * (ζ * ε_seq k) := by
  intro u_seq x_seq p_seq ε_seq
  refine ⟨⟨hρ, fun k ↦ ?_⟩, rfl, ⟨_, rfl⟩, fun k ↦ ?_⟩
  · let prev := sqhSeqSubtype hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ k
    have hεk : 0 < ε_seq k := mul_pos (pow_pos (by linarith) _) prev.2.2
    have hx_sol := (isBehavioralCaratheodorySol_controlToState
      hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ prev.2.1).1
    have hp_sol := isBehavioralCostateSol_costateSol
      b δ β γ ξ μStar hT hLipR.continuous hx_sol.continuousOn prev.2.1
    have hmin := (hsel (ε_seq k) hεk (x_seq k) (p_seq k) (u_seq k)
      (hx_sol.continuousOn.aestronglyMeasurable measurableSet_Icc)
      (hp_sol.continuousOn.aestronglyMeasurable measurableSet_Icc) prev.2.1).2
    exact ⟨hεk, prev.2.1, rfl, rfl, hmin, sqhBacktrackIndex_spec hb hδ hβ hγ hξ hα0 hα1 hη0
      hμ0 hμS hν0 hT hx₀ hr hLipR hℓ_int hsel hlam prev.2.2 ρ prev.2.1⟩
  · let next := sqhSeqSubtype hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ (k + 1)
    exact ⟨sqhBacktrackIndex hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam next.2.2 ρ next.2.1,
      by dsimp only [ε_seq, sqhAcceptedEps, next, sqhSeqSubtype]⟩

/-- Existence of an infinite SQH sequence from any measurable admissible `u₀` and measurable
selector `sel`. -/
theorem exists_isSQHSequence {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1)
    (hρ : 0 < ρ) (hε₀ : 0 < ε₀) {u₀ : ℝ → E₄}
    (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀) :
    ∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ),
      IsSQHSequence b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r ℓ gradR ρ
        u_seq x_seq p_seq ε_seq ∧ u_seq 0 = u₀ ∧
      (∃ m₀ : ℕ, ε_seq 0 = lam ^ m₀ * ε₀) ∧
      ∀ k : ℕ, ∃ m : ℕ, ε_seq (k + 1) = lam ^ m * (ζ * ε_seq k) :=
  ⟨_, _, _, _, isSQHSequence_sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT
    hx₀ hr hLipR hℓ_int hsel hlam hζ hρ hε₀ hu₀⟩

/-- Stopping iteration index `k ≤ kMax` of Algorithm 1 under maximum iteration count `kMax`
and tolerance `κ > 0`. -/
noncomputable def sqhStopIter {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1)
    (hε₀ : 0 < ε₀) {u₀ : ℝ → E₄} (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀)
    (kMax : ℕ) (κ : ℝ) : ℕ :=
  let u_seq := sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀
  @Nat.find (fun k ↦ k = kMax ∨ (0 < k ∧ ∫ t in 0..T, ‖u_seq k t - u_seq (k - 1) t‖ ^ 2 < κ))
    (Classical.decPred _) ⟨kMax, Or.inl rfl⟩

/-- Finite terminating Algorithm 1 returning `(x*, u*)` at `sqhStopIter`. -/
noncomputable def runSQHAlgorithm {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1)
    (hε₀ : 0 < ε₀) {u₀ : ℝ → E₄} (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀)
    (kMax : ℕ) (κ : ℝ) : (ℝ → E₆) × (ℝ → E₄) :=
  let uOut := sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀
    (sqhStopIter hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ kMax κ)
  (controlToState b δ β γ ξ μStar T x₀ uOut, uOut)

/-- Termination and cost-descent guarantee for `runSQHAlgorithm`. -/
theorem runSQHAlgorithm_terminates {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1)
    (hρ : 0 < ρ) (hε₀ : 0 < ε₀) {u₀ : ℝ → E₄}
    (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀) (kMax : ℕ) (κ : ℝ) :
    let u_seq := sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀
    let k := sqhStopIter hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ kMax κ
    let out := runSQHAlgorithm hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ kMax κ
    k ≤ kMax ∧ (0 < kMax → 1 ≤ k) ∧
      (k = kMax ∨ (0 < k ∧ ∫ t in 0..T, ‖u_seq k t - u_seq (k - 1) t‖ ^ 2 < κ)) ∧
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T out.2 ∧
      out.1 = controlToState b δ β γ ξ μStar T x₀ out.2 ∧
      costFunctional r ℓ T out.1 out.2 ≤
        costFunctional r ℓ T (controlToState b δ β γ ξ μStar T x₀ u₀) u₀ := by
  classical
  intro u_seq k out
  have hsqh := isSQHSequence_sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ hρ hε₀ hu₀
  have hle : k ≤ kMax := @Nat.find_min' _ (Classical.decPred _) _ kMax (Or.inl rfl)
  have hspec := @Nat.find_spec _ (Classical.decPred _)
    (⟨kMax, Or.inl rfl⟩ : ∃ m, m = kMax ∨
      (0 < m ∧ ∫ t in 0..T, ‖u_seq m t - u_seq (m - 1) t‖ ^ 2 < κ))
  have h1 : 0 < kMax → 1 ≤ k := fun hkMax ↦ by
    rcases hspec with heq | ⟨hkpos, _⟩
    · rw [show k = kMax from heq]; exact hkMax
    · exact hkpos
  have hanti : Antitone (fun m ↦ reducedCost b δ β γ ξ μStar r ℓ T x₀ (u_seq m)) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    have hI_nn : 0 ≤ ∫ t in 0..T, ‖u_seq (m + 1) t - u_seq m t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    nlinarith [(hsqh.1.2 m).2.2.2.2.2]
  have hcost : costFunctional r ℓ T out.1 out.2 ≤
      costFunctional r ℓ T (controlToState b δ β γ ξ μStar T x₀ u₀) u₀ := by
    dsimp only [out, runSQHAlgorithm, u_seq, k]
    rw [← reducedCost_def, ← reducedCost_def]
    exact hanti (Nat.zero_le k)
  exact ⟨hle, h1, hspec, (hsqh.1.2 k).2.1, rfl, hcost⟩

/-- For any tolerance `κ > 0`, choosing `kMax` sufficiently large guarantees that Algorithm 1
terminates via the step-increment criterion $\tau < \kappa$. -/
theorem exists_kMax_runSQHAlgorithm_stops_by_tol
    (hr_conv : ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) r)
    (hr_lsc : LowerSemicontinuousOn r (ODE.nonnegOrthant (Fin 6)))
    (hℓ_conv : ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) ℓ)
    (hℓ_lsc : LowerSemicontinuousOn ℓ (admissibleControlBox αMax ηMax μMax νMax))
    {lam ζ ρ ε₀ κ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1) (hρ : 0 < ρ) (hε₀ : 0 < ε₀)
    (hκ : 0 < κ) {u₀ : ℝ → E₄} (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀) :
    ∃ kMax : ℕ, 0 < kMax ∧
      let u_seq := sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
        hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀
      let k := sqhStopIter hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
        hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ kMax κ
      0 < k ∧ k < kMax ∧ ∫ t in 0..T, ‖u_seq k t - u_seq (k - 1) t‖ ^ 2 < κ := by
  classical
  have hsqh := isSQHSequence_sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ hρ hε₀ hu₀
  obtain ⟨m, hm⟩ := ((sqhSequence_tendsto_L2_control_diff hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0
    hT hx₀ hr_conv hr_lsc hℓ_conv hℓ_lsc hsqh.1).eventually_lt_const hκ).exists
  refine ⟨m + 2, Nat.succ_pos _, ?_⟩
  dsimp only
  set u_seq := sqhControlSeq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀
  set k := sqhStopIter hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    hr hLipR hℓ_int hsel hlam hζ (ρ := ρ) hε₀ hu₀ (m + 2) κ
  have hk_lt : k < m + 2 := Nat.lt_succ_of_le
    (@Nat.find_min' _ (Classical.decPred _) _ (m + 1) (Or.inr ⟨Nat.succ_pos m, by simpa using hm⟩))
  rcases @Nat.find_spec _ (Classical.decPred _)
      (⟨m + 2, Or.inl rfl⟩ : ∃ n, n = m + 2 ∨
        (0 < n ∧ ∫ t in 0..T, ‖u_seq n t - u_seq (n - 1) t‖ ^ 2 < κ)) with heq | ⟨hkpos, htol⟩
  · exact absurd heq hk_lt.ne
  · exact ⟨hkpos, hk_lt, htol⟩

end SQHAlgorithm

end SQHCore

end Papers.arxiv_2509_09075
