module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser,
   Francesco Belardinelli, Dario Paccagnan, "Convergence and Connectivity: Dynamics of
   Multi-Agent Q-Learning in Random Networks", arXiv:2503.10186 (v2),
   https://arxiv.org/abs/2503.10186. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2503_10186.VariationalQRE

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Continuous-Time Q-Learning Dynamics and Global Asymptotic Stability

This module formalizes the continuous-time Q-Learning Dynamics (QLD) on the relative interior of
the joint probability simplex, proves global forward-invariant ODE trajectory existence and
uniqueness on $[0, \infty)$ starting from any interior mixed strategy via Picard–Lindelöf in
smooth Boltzmann log-coordinates, characterizes interior rest points as logit Quantal Response
Equilibria (QRE), constructs the Kullback–Leibler divergence Lyapunov function, and proves global
asymptotic stability (both Lyapunov stability and unconditional global attractivity from every
`x₀ ∈ interiorSimplex V Act`) whenever the entropy-regularized pseudo-gradient is strongly
monotone—and in particular for every monotone network polymatrix game with positive exploration
rates.

## Main declarations

- `Papers.arxiv_2503_10186.qldField`: vector field of the continuous-time Q-Learning Dynamics
  $\dot{x}_{ki} = x_{ki}\bigl(r_{ki}(x_{-k}) - \langle x_k, r_k(x)\rangle +
  T_k \sum_j x_{kj} \ln(x_{kj}/x_{ki})\bigr)$.
- `Papers.arxiv_2503_10186.sum_qldField_eq_zero`: mass conservation along each agent's simplex.
- `Papers.arxiv_2503_10186.qldField_eq_zero_iff_isQRE`: exact equivalence between interior rest
  points of `qldField` and logit QRE.
- `Papers.arxiv_2503_10186.qldTrajectory`,
  `Papers.arxiv_2503_10186.qldTrajectory_zero`,
  `Papers.arxiv_2503_10186.qldTrajectory_mem_interiorSimplex`,
  `Papers.arxiv_2503_10186.hasDerivAt_qldTrajectory`,
  `Papers.arxiv_2503_10186.qld_exists_global_trajectory`,
  `Papers.arxiv_2503_10186.qld_trajectory_unique_on_Ici`: global forward-invariant ODE trajectory
  existence and uniqueness on `interiorSimplex V Act`.
- `Papers.arxiv_2503_10186.klLyapunov`,
  `Papers.arxiv_2503_10186.norm_sub_sq_le_two_mul_klLyapunov`,
  `Papers.arxiv_2503_10186.klLyapunov_nonneg`,
  `Papers.arxiv_2503_10186.klLyapunov_coord_lower_bound`: Kullback–Leibler Lyapunov function,
  quadratic coercivity, nonnegativity, and boundary-repulsion coordinate lower bounds.
- `Papers.arxiv_2503_10186.hasDerivAt_klLyapunov_comp`: exact Lyapunov dissipation identity
  $\frac{d}{dt} D_{\mathrm{KL}}(x^* \Vert x(t)) = -\langle F^H(x(t)) - F^H(x^*), x(t) - x^*\rangle$.
- `Papers.arxiv_2503_10186.qld_lyapunovStable_of_stronglyMonotone_reg`,
  `Papers.arxiv_2503_10186.qld_tendsto_isQRE_of_stronglyMonotone_reg`,
  `Papers.arxiv_2503_10186.qld_tendsto_isQRE_of_isMonotoneGame`,
  `Papers.arxiv_2503_10186.qldTrajectory_lyapunovStable_of_stronglyMonotone_reg`,
  `Papers.arxiv_2503_10186.qldTrajectory_tendsto_isQRE_of_stronglyMonotone_reg`,
  `Papers.arxiv_2503_10186.qld_exists_tendsto_isQRE_of_stronglyMonotone_reg`,
  `Papers.arxiv_2503_10186.qld_global_convergence_of_isMonotoneGame`: Lyapunov stability and
  unconditional global attractivity of the unique QRE from every `x₀ ∈ interiorSimplex V Act`.

## Source correspondence

Corresponds to `tex_files/background.tex` and `appendix.tex`:
- `background.tex`, `\label{eqn::QLD}`: `qldField`, `sum_qldField_eq_zero`,
  `qldField_eq_zero_iff_isQRE`, `qldTrajectory`, `qld_exists_global_trajectory`,
  `qld_trajectory_unique_on_Ici`.
- `appendix.tex`, `\label{lem::ql-conv}`: `klLyapunov`, `hasDerivAt_klLyapunov_comp`,
  `qld_lyapunovStable_of_stronglyMonotone_reg`, `qld_tendsto_isQRE_of_stronglyMonotone_reg`,
  `qld_tendsto_isQRE_of_isMonotoneGame`, `qld_global_convergence_of_isMonotoneGame`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2503_10186

/-! ### 1. Continuous-Time Q-Learning Dynamics Vector Field -/

section QLDVectorField

/-- Vector field of the continuous-time Q-Learning Dynamics:
$(\text{qldField } G\; T\; x)_{ki} = x_{ki}\bigl(r_{ki}(x_{-k}) - \langle x_k, r_k(x)\rangle +
T_k \sum_{j \in \mathcal{A}_k} x_{kj} (\ln x_{kj} - \ln x_{ki})\bigr)$. -/
noncomputable def qldField {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) : JointSpace V Act :=
  WithLp.toLp 2 fun a : Σ k : V, Act k ↦
    x a * (actionReward G x a.1 a.2 -
      (∑ j : Act a.1, x ⟨a.1, j⟩ * actionReward G x a.1 j) +
      T a.1 * ∑ j : Act a.1, x ⟨a.1, j⟩ * (Real.log (x ⟨a.1, j⟩) - Real.log (x a)))

/-- Definitional unfolding of `qldField`. -/
theorem qldField_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) :
    qldField G T x = WithLp.toLp 2 fun a : Σ k : V, Act k ↦
      x a * (actionReward G x a.1 a.2 -
        (∑ j : Act a.1, x ⟨a.1, j⟩ * actionReward G x a.1 j) +
        T a.1 * ∑ j : Act a.1, x ⟨a.1, j⟩ * (Real.log (x ⟨a.1, j⟩) - Real.log (x a))) := by rfl

/-- Coordinate evaluation of `qldField`. -/
@[simp, grind =]
theorem qldField_apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) (k : V) (i : Act k) :
    qldField G T x ⟨k, i⟩ =
      x ⟨k, i⟩ * (actionReward G x k i -
        (∑ j : Act k, x ⟨k, j⟩ * actionReward G x k j) +
        T k * ∑ j : Act k, x ⟨k, j⟩ * (Real.log (x ⟨k, j⟩) - Real.log (x ⟨k, i⟩))) := by rfl

/-- On `interiorSimplex V Act`, `qldField` takes the exact logarithmic-ratio form
$\dot{x}_{ki} = x_{ki}\bigl(r_{ki}(x_{-k}) - \langle x_k, r_k(x)\rangle +
T_k \sum_{j \in \mathcal{A}_k} x_{kj} \ln(x_{kj}/x_{ki})\bigr)$ of `\label{eqn::QLD}`. -/
theorem qldField_apply_of_mem_interiorSimplex {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    {x : JointSpace V Act} (hx : x ∈ interiorSimplex V Act) (k : V) (i : Act k) :
    qldField G T x ⟨k, i⟩ =
      x ⟨k, i⟩ * (actionReward G x k i -
        (∑ j : Act k, x ⟨k, j⟩ * actionReward G x k j) +
        T k * ∑ j : Act k, x ⟨k, j⟩ * Real.log (x ⟨k, j⟩ / x ⟨k, i⟩)) := by
  rw [qldField_apply]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_div (hx.1 k j).ne' (hx.1 k i).ne']

/-- Mass conservation: for every joint strategy `x` with unit agent sums (`∀ k, ∑ i, x ⟨k, i⟩ = 1`),
the components of `qldField G T x` sum to `0` for every agent `k`. -/
theorem sum_qldField_eq_zero {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) {x : JointSpace V Act}
    (hx : ∀ k : V, ∑ i : Act k, x ⟨k, i⟩ = 1) (k : V) :
    ∑ i : Act k, qldField G T x ⟨k, i⟩ = 0 := by
  simp only [qldField_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hx k, one_mul, sub_self, zero_add]
  have hcomm : ∀ i : Act k,
      x ⟨k, i⟩ * (T k * Real.log (x ⟨k, i⟩)) = T k * (x ⟨k, i⟩ * Real.log (x ⟨k, i⟩)) :=
    fun i ↦ mul_left_comm _ _ _
  simp_rw [hcomm]
  simp only [← Finset.mul_sum, sub_self]

/-- On `interiorSimplex V Act` with strictly positive exploration rates `∀ k, 0 < T k`, the rest
points of `qldField G T` coincide with the logit Quantal Response Equilibria of `G`. -/
theorem qldField_eq_zero_iff_isQRE {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} (hT : ∀ k, 0 < T k)
    {x : JointSpace V Act} (hx : x ∈ interiorSimplex V Act) :
    qldField G T x = 0 ↔ IsQRE G T x := by
  constructor
  · intro h0
    refine ⟨interiorSimplex_subset_jointSimplex V Act hx, fun k i ↦ ?_⟩
    let C : ℝ :=
      (T k * ∑ j : Act k, x ⟨k, j⟩ * Real.log (x ⟨k, j⟩)) -
        ∑ j : Act k, x ⟨k, j⟩ * actionReward G x k j
    have hcoord : ∀ a : Act k,
        x ⟨k, a⟩ = Real.exp (actionReward G x k a / T k) * Real.exp (C / T k) := by
      intro a
      have ha0 : qldField G T x ⟨k, a⟩ = 0 := by
        simpa only [PiLp.zero_apply] using congrFun (congrArg WithLp.ofLp h0) ⟨k, a⟩
      rw [qldField_apply] at ha0
      have hfac := (mul_eq_zero.mp ha0).resolve_left (hx.1 k a).ne'
      have hlog : Real.log (x ⟨k, a⟩) = actionReward G x k a / T k + C / T k := by
        have hsum_a :
            ∑ j : Act k, x ⟨k, j⟩ * (Real.log (x ⟨k, j⟩) - Real.log (x ⟨k, a⟩)) =
              (∑ j : Act k, x ⟨k, j⟩ * Real.log (x ⟨k, j⟩)) - Real.log (x ⟨k, a⟩) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2 k, one_mul]
        rw [hsum_a] at hfac
        have hTk : T k ≠ 0 := (hT k).ne'
        dsimp only [C]
        field_simp [hTk]
        linarith
      calc x ⟨k, a⟩ = Real.exp (Real.log (x ⟨k, a⟩)) := (Real.exp_log (hx.1 k a)).symm
        _ = Real.exp (actionReward G x k a / T k + C / T k) := by rw [hlog]
        _ = Real.exp (actionReward G x k a / T k) * Real.exp (C / T k) := Real.exp_add _ _
    have hsum1 :
        (∑ j : Act k, Real.exp (actionReward G x k j / T k)) * Real.exp (C / T k) = 1 := by
      rw [Finset.sum_mul]
      simpa only [hcoord] using hx.2 k
    have hC_exp :
        Real.exp (C / T k) = (∑ j : Act k, Real.exp (actionReward G x k j / T k))⁻¹ :=
      eq_inv_of_mul_eq_one_right hsum1
    rw [hcoord i, hC_exp, boltzmannStrategy_apply]
    exact (div_eq_mul_inv _ _).symm
  · intro hqre
    ext ⟨k, i⟩
    rw [qldField_apply, PiLp.zero_apply]
    let Z : ℝ := ∑ j : Act k, Real.exp (actionReward G x k j / T k)
    have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hlog_eq : ∀ a : Act k,
        T k * Real.log (x ⟨k, a⟩) = actionReward G x k a - T k * Real.log Z := by
      intro a
      rw [hqre.2 k a, boltzmannStrategy_apply, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne',
        Real.log_exp]
      have hTk : T k ≠ 0 := (hT k).ne'
      field_simp [hTk]
    have hinner :
        actionReward G x k i - (∑ j : Act k, x ⟨k, j⟩ * actionReward G x k j) +
          T k * ∑ j : Act k, x ⟨k, j⟩ * (Real.log (x ⟨k, j⟩) - Real.log (x ⟨k, i⟩)) = 0 := by
      have hsum_ent :
          T k * ∑ j : Act k, x ⟨k, j⟩ * (Real.log (x ⟨k, j⟩) - Real.log (x ⟨k, i⟩)) =
            (∑ j : Act k, x ⟨k, j⟩ * (T k * Real.log (x ⟨k, j⟩))) - T k * Real.log (x ⟨k, i⟩) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2 k, one_mul,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_ent]
      simp_rw [hlog_eq]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2 k, one_mul]
      ring
    rw [hinner, mul_zero]

end QLDVectorField

/-! ### 2. Kullback–Leibler Lyapunov Function and Coercivity -/

section KLLyapunov

/-- Kullback–Leibler divergence Lyapunov function
$V(x) = D_{\mathrm{KL}}(x^* \Vert x) = \sum_{k \in V} \sum_{i \in \mathcal{A}_k}
x^*_{ki} \ln(x^*_{ki} / x_{ki})$ centered at a reference interior strategy `xStar`. -/
noncomputable def klLyapunov {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (xStar x : JointSpace V Act) : ℝ :=
  ∑ k : V, ∑ i : Act k, xStar ⟨k, i⟩ * Real.log (xStar ⟨k, i⟩ / x ⟨k, i⟩)

/-- Definitional unfolding of `klLyapunov`. -/
theorem klLyapunov_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (xStar x : JointSpace V Act) :
    klLyapunov xStar x =
      ∑ k : V, ∑ i : Act k, xStar ⟨k, i⟩ * Real.log (xStar ⟨k, i⟩ / x ⟨k, i⟩) := by rfl

/-- `klLyapunov xStar xStar = 0` for any `xStar ∈ interiorSimplex V Act`. -/
theorem klLyapunov_self {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {xStar : JointSpace V Act} (hx : xStar ∈ interiorSimplex V Act) :
    klLyapunov xStar xStar = 0 := by
  unfold klLyapunov
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [div_self (hx.1 k i).ne', Real.log_one, mul_zero]

private lemma scalar_kl_quad_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (1 / 2 : ℝ) * (p - q) ^ 2 ≤ p * Real.log (p / q) + (q - p) := by
  let ψ : ℝ → ℝ := fun t ↦ p * Real.log p - p * Real.log t + (t - p) - (1 / 2 : ℝ) * (t - p) ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ (t - p) * (1 - t) / t
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hlog : HasDerivAt (fun s : ℝ ↦ p * Real.log s) (p * t⁻¹) t :=
      (Real.hasDerivAt_log ht.ne').const_mul p
    have hsub : HasDerivAt (fun s : ℝ ↦ s - p) 1 t := by
      simpa using (hasDerivAt_id t).sub_const p
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - p) ^ 2) (t - p) t := by
      convert (hsub.pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    convert (((hasDerivAt_const t (p * Real.log p)).sub hlog).add hsub).sub hsq using 1
    dsimp only [ψ']
    field_simp [ht.ne']
    ring
  have hcont : ∀ {a b : ℝ}, 0 < a → ContinuousOn ψ (Set.Icc a b) := by
    intro a b ha
    refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.add ?_ (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.sub continuousOn_const ?_
    exact ContinuousOn.mul continuousOn_const
      (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le ha ht.1))
  have hψ_nonneg : 0 ≤ ψ q := by
    rcases le_total p q with hpq | hqp
    · have hmono : MonotoneOn ψ (Set.Icc p 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ψ') (convex_Icc p 1) (hcont hp0)
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Icc] at ht
          exact (hderiv t (lt_trans hp0 ht.1)).hasDerivWithinAt
        · rw [interior_Icc] at ht
          dsimp only [ψ']
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le))
            (lt_trans hp0 ht.1).le
      have hle := hmono ⟨le_rfl, hpq.trans hq1⟩ ⟨hpq, hq1⟩ hpq
      have hψp : ψ p = 0 := by
        dsimp only [ψ]
        ring
      linarith
    · have hanti : AntitoneOn ψ (Set.Icc q p) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := ψ') (convex_Icc q p) (hcont hq0)
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Icc] at ht
          exact (hderiv t (lt_trans hq0 ht.1)).hasDerivWithinAt
        · rw [interior_Icc] at ht
          dsimp only [ψ']
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le)
              (sub_nonneg.mpr (ht.2.le.trans hp1)))
            (lt_trans hq0 ht.1).le
      have hle := hanti ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
      have hψp : ψ p = 0 := by
        dsimp only [ψ]
        ring
      linarith
  dsimp only [ψ] at hψ_nonneg
  rw [Real.log_div hp0.ne' hq0.ne']
  linarith [show (p - q) ^ 2 = (q - p) ^ 2 by ring]

/-- Quadratic Pinsker/KL coercivity on `interiorSimplex V Act`:
$\|x^* - x\|^2 \le 2 \, D_{\mathrm{KL}}(x^* \Vert x)$. -/
theorem norm_sub_sq_le_two_mul_klLyapunov {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {xStar x : JointSpace V Act}
    (hxStar : xStar ∈ interiorSimplex V Act) (hx : x ∈ interiorSimplex V Act) :
    ‖xStar - x‖ ^ 2 ≤ 2 * klLyapunov xStar x := by
  rw [norm_sq_jointSpace, klLyapunov_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hxStar_mem : (fun i : Act k ↦ xStar ⟨k, i⟩) ∈ agentSimplex (Act k) :=
    ⟨fun i ↦ (hxStar.1 k i).le, hxStar.2 k⟩
  have hx_mem : (fun i : Act k ↦ x ⟨k, i⟩) ∈ agentSimplex (Act k) :=
    ⟨fun i ↦ (hx.1 k i).le, hx.2 k⟩
  have hsum_k :
      ∑ i : Act k, (1 / 2 : ℝ) * (xStar ⟨k, i⟩ - x ⟨k, i⟩) ^ 2 ≤
        ∑ i : Act k, (xStar ⟨k, i⟩ * Real.log (xStar ⟨k, i⟩ / x ⟨k, i⟩) +
          (x ⟨k, i⟩ - xStar ⟨k, i⟩)) :=
    Finset.sum_le_sum fun i _ ↦
      scalar_kl_quad_bound (hxStar.1 k i) (agentSimplex.le_one hxStar_mem i)
        (hx.1 k i) (agentSimplex.le_one hx_mem i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.2 k, hxStar.2 k, sub_self, add_zero,
    ← Finset.mul_sum] at hsum_k
  simp only [PiLp.sub_apply]
  linarith

/-- Nonnegativity of `klLyapunov xStar x` for interior strategies. -/
theorem klLyapunov_nonneg {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {xStar x : JointSpace V Act}
    (hxStar : xStar ∈ interiorSimplex V Act) (hx : x ∈ interiorSimplex V Act) :
    0 ≤ klLyapunov xStar x := by
  have h := norm_sub_sq_le_two_mul_klLyapunov hxStar hx
  have hsq : 0 ≤ ‖xStar - x‖ ^ 2 := sq_nonneg _
  linarith

/-- Definiteness of `klLyapunov`: for `xStar, x ∈ interiorSimplex V Act`,
`klLyapunov xStar x = 0 ↔ x = xStar`. -/
theorem klLyapunov_eq_zero_iff {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {xStar x : JointSpace V Act}
    (hxStar : xStar ∈ interiorSimplex V Act) (hx : x ∈ interiorSimplex V Act) :
    klLyapunov xStar x = 0 ↔ x = xStar := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
  · have hle := norm_sub_sq_le_two_mul_klLyapunov hxStar hx
    rw [h0, mul_zero] at hle
    have hnorm0 : ‖xStar - x‖ = 0 := by nlinarith [norm_nonneg (xStar - x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · rw [h]
    exact klLyapunov_self hxStar

/-- Boundary-repulsion coordinate lower bound: for any `xStar, x ∈ interiorSimplex V Act` and
any `(k, i)`,
$x^*_{ki} \ln(x^*_{ki} / x_{ki}) \le D_{\mathrm{KL}}(x^* \Vert x) + |\mathcal{A}_k|$,
and consequently $x_{ki} \ge x^*_{ki} \exp\bigl(-(D_{\mathrm{KL}}(x^* \Vert x) + |\mathcal{A}_k|)
/ x^*_{ki}\bigr) > 0$. -/
theorem klLyapunov_coord_lower_bound {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {xStar x : JointSpace V Act}
    (hxStar : xStar ∈ interiorSimplex V Act) (hx : x ∈ interiorSimplex V Act)
    (k : V) (i : Act k) :
    xStar ⟨k, i⟩ * Real.exp (-(klLyapunov xStar x + (Fintype.card (Act k) : ℝ)) /
      xStar ⟨k, i⟩) ≤ x ⟨k, i⟩ := by
  classical
  have hx_mem : (fun j : Act k ↦ x ⟨k, j⟩) ∈ agentSimplex (Act k) :=
    ⟨fun j ↦ (hx.1 k j).le, hx.2 k⟩
  have hterm_ge : ∀ j : Act k,
      -1 ≤ xStar ⟨k, j⟩ * Real.log (xStar ⟨k, j⟩ / x ⟨k, j⟩) := fun j ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hx.1 k j) (hxStar.1 k j))
    have hinv : Real.log (xStar ⟨k, j⟩ / x ⟨k, j⟩) = -Real.log (x ⟨k, j⟩ / xStar ⟨k, j⟩) := by
      rw [← Real.log_inv, inv_div]
    have hmul : xStar ⟨k, j⟩ * (1 - x ⟨k, j⟩ / xStar ⟨k, j⟩) = xStar ⟨k, j⟩ - x ⟨k, j⟩ := by
      have hp : xStar ⟨k, j⟩ ≠ 0 := (hxStar.1 k j).ne'
      field_simp [hp]
    have hsub1 : -1 ≤ xStar ⟨k, j⟩ - x ⟨k, j⟩ := by
      have hle1 : x ⟨k, j⟩ ≤ 1 := agentSimplex.le_one hx_mem j
      linarith [(hxStar.1 k j).le]
    nlinarith [hxStar.1 k j]
  have hk_nonneg : ∀ l : V,
      0 ≤ ∑ j : Act l, xStar ⟨l, j⟩ * Real.log (xStar ⟨l, j⟩ / x ⟨l, j⟩) := fun l ↦ by
    have hxStar_l : (fun j : Act l ↦ xStar ⟨l, j⟩) ∈ agentSimplex (Act l) :=
      ⟨fun j ↦ (hxStar.1 l j).le, hxStar.2 l⟩
    have hxl : (fun j : Act l ↦ x ⟨l, j⟩) ∈ agentSimplex (Act l) :=
      ⟨fun j ↦ (hx.1 l j).le, hx.2 l⟩
    have hsum_l :
        ∑ j : Act l, (1 / 2 : ℝ) * (xStar ⟨l, j⟩ - x ⟨l, j⟩) ^ 2 ≤
          ∑ j : Act l, (xStar ⟨l, j⟩ * Real.log (xStar ⟨l, j⟩ / x ⟨l, j⟩) +
            (x ⟨l, j⟩ - xStar ⟨l, j⟩)) :=
      Finset.sum_le_sum fun j _ ↦
        scalar_kl_quad_bound (hxStar.1 l j) (agentSimplex.le_one hxStar_l j)
          (hx.1 l j) (agentSimplex.le_one hxl j)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.2 l, hxStar.2 l, sub_self,
      add_zero] at hsum_l
    exact (Finset.sum_nonneg fun j _ ↦ by positivity).trans hsum_l
  have hk_le : ∑ j : Act k, xStar ⟨k, j⟩ * Real.log (xStar ⟨k, j⟩ / x ⟨k, j⟩) ≤
      klLyapunov xStar x :=
    Finset.single_le_sum (fun l _ ↦ hk_nonneg l) (Finset.mem_univ k)
  have herase_ge : -((Fintype.card (Act k) : ℝ) - 1) ≤
      ∑ j ∈ Finset.univ.erase i, xStar ⟨k, j⟩ * Real.log (xStar ⟨k, j⟩ / x ⟨k, j⟩) := by
    have : Nonempty (Act k) := ⟨i⟩
    calc -((Fintype.card (Act k) : ℝ) - 1)
        = ∑ _j ∈ Finset.univ.erase i, (-1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero),
            Nat.cast_one]
          ring
      _ ≤ ∑ j ∈ Finset.univ.erase i, xStar ⟨k, j⟩ * Real.log (xStar ⟨k, j⟩ / x ⟨k, j⟩) :=
          Finset.sum_le_sum fun j _ ↦ hterm_ge j
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Act k ↦ xStar ⟨k, j⟩ * Real.log (xStar ⟨k, j⟩ / x ⟨k, j⟩)) (Finset.mem_univ i)
  have hlog_le : Real.log (xStar ⟨k, i⟩ / x ⟨k, i⟩) ≤
      (klLyapunov xStar x + (Fintype.card (Act k) : ℝ)) / xStar ⟨k, i⟩ := by
    rw [le_div_iff₀' (hxStar.1 k i)]
    linarith
  have hexp_le : xStar ⟨k, i⟩ / x ⟨k, i⟩ ≤
      Real.exp ((klLyapunov xStar x + (Fintype.card (Act k) : ℝ)) / xStar ⟨k, i⟩) := by
    calc xStar ⟨k, i⟩ / x ⟨k, i⟩
        = Real.exp (Real.log (xStar ⟨k, i⟩ / x ⟨k, i⟩)) :=
          (Real.exp_log (div_pos (hxStar.1 k i) (hx.1 k i))).symm
      _ ≤ Real.exp ((klLyapunov xStar x + (Fintype.card (Act k) : ℝ)) / xStar ⟨k, i⟩) :=
          Real.exp_le_exp.mpr hlog_le
  rw [div_le_iff₀ (hx.1 k i)] at hexp_le
  rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  linarith

end KLLyapunov

/-! ### 3. Lyapunov Dissipation Identity and Global Asymptotic Stability -/

section LyapunovConvergence

private lemma continuousAt_finset_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β} {x : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_log_comp {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (hf : ContinuousAt f x) (hfx : f x ≠ 0) :
    ContinuousAt (fun y ↦ Real.log (f y)) x :=
  (Real.continuousAt_log hfx).comp (f := f) hf

private def coordCLM {V : Type*} {Act : V → Type*} (a : Σ k : V, Act k) :
    JointSpace V Act →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Σ k : V, Act k ↦ ℝ) a).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Σ k : V, Act k ↦ ℝ)).toContinuousLinearMap

private lemma hasDerivAt_coord {V : Type*} [Finite V] {Act : V → Type*} [∀ k, Finite (Act k)]
    [ContinuousSMul ℝ (JointSpace V Act)]
    {f : ℝ → JointSpace V Act} {f' : JointSpace V Act} {t : ℝ} (hf : HasDerivAt f f' t)
    (a : Σ k : V, Act k) : HasDerivAt (fun s ↦ f s a) (f' a) t := by
  have := Fintype.ofFinite V
  have := fun k ↦ Fintype.ofFinite (Act k)
  exact (coordCLM a).hasFDerivAt.comp_hasDerivAt t hf

private lemma abs_coord_le_norm {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (v : JointSpace V Act) (a : Σ k : V, Act k) : |v a| ≤ ‖v‖ := by
  have hsq : |v a| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, norm_sq_jointSpace]
    exact (Finset.single_le_sum (f := fun i : Act a.1 ↦ v ⟨a.1, i⟩ ^ 2)
      (fun i _ ↦ sq_nonneg (v ⟨a.1, i⟩)) (Finset.mem_univ a.2)).trans
      (Finset.single_le_sum (f := fun k : V ↦ ∑ i : Act k, v ⟨k, i⟩ ^ 2)
        (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (v ⟨k, i⟩))
        (Finset.mem_univ a.1))
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_le_sum_abs {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (v : JointSpace V Act) : ‖v‖ ≤ ∑ a : Σ k : V, Act k, |v a| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ a : Σ k : V, Act k, |v a|) ^ 2 := by
    calc ‖v‖ ^ 2 = ∑ k : V, ∑ i : Act k, v ⟨k, i⟩ ^ 2 := norm_sq_jointSpace v
      _ = ∑ a : Σ k : V, Act k, |v a| ^ 2 := by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      _ ≤ (∑ a : Σ k : V, Act k, |v a|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg (v a)
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)).mp hsq

/-- Exact time-derivative identity for `klLyapunov xStar (x t)` along any interior solution of
continuous-time Q-Learning Dynamics centered at a logit QRE `xStar`:
$\frac{d}{dt} D_{\mathrm{KL}}(x^* \Vert x(t)) =
-\langle F^H(x(t)) - F^H(x^*),\, x(t) - x^* \rangle$. -/
theorem hasDerivAt_klLyapunov_comp {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} (hT : ∀ k, 0 < T k)
    {xStar : JointSpace V Act} (hxStar : IsQRE G T xStar)
    {x : ℝ → JointSpace V Act} {t : ℝ}
    (hxt : x t ∈ interiorSimplex V Act)
    (hderiv : HasDerivAt x (qldField G T (x t)) t) :
    HasDerivAt (fun s ↦ klLyapunov xStar (x s))
      (-inner ℝ (regPseudoGrad G T (x t) - regPseudoGrad G T xStar) (x t - xStar)) t := by
  have hxStar_int : xStar ∈ interiorSimplex V Act := hxStar.mem_interiorSimplex
  have hcoord_deriv : ∀ (k : V) (i : Act k),
      HasDerivAt (fun s ↦ xStar ⟨k, i⟩ * Real.log (xStar ⟨k, i⟩ / x s ⟨k, i⟩))
        (-xStar ⟨k, i⟩ * (qldField G T (x t) ⟨k, i⟩ / x t ⟨k, i⟩)) t := by
    intro k i
    have hcomp := hasDerivAt_coord hderiv ⟨k, i⟩
    have hlog : HasDerivAt (fun s ↦ Real.log (x s ⟨k, i⟩))
        (qldField G T (x t) ⟨k, i⟩ / x t ⟨k, i⟩) t :=
      hcomp.log (hxt.1 k i).ne'
    have hraw :
        HasDerivAt (fun s ↦ xStar ⟨k, i⟩ * (Real.log (xStar ⟨k, i⟩) - Real.log (x s ⟨k, i⟩)))
          (-xStar ⟨k, i⟩ * (qldField G T (x t) ⟨k, i⟩ / x t ⟨k, i⟩)) t := by
      convert ((hasDerivAt_const t (Real.log (xStar ⟨k, i⟩))).sub hlog).const_mul (xStar ⟨k, i⟩)
        using 1
      ring
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [hcomp.continuousAt.eventually (Ioi_mem_nhds (hxt.1 k i))] with s hs
    rw [Real.log_div (hxStar_int.1 k i).ne' hs.ne']
  have hsum_deriv :
      HasDerivAt (fun s ↦ klLyapunov xStar (x s))
        (∑ k : V, ∑ i : Act k, -xStar ⟨k, i⟩ * (qldField G T (x t) ⟨k, i⟩ / x t ⟨k, i⟩)) t := by
    simpa only [klLyapunov] using
      HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun i _ ↦ hcoord_deriv k i
  let Z : V → ℝ := fun k ↦ ∑ j : Act k, Real.exp (actionReward G xStar k j / T k)
  have hZ_pos : ∀ k : V, 0 < Z k := fun k ↦
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog_star : ∀ (k : V) (i : Act k),
      T k * Real.log (xStar ⟨k, i⟩) = actionReward G xStar k i - T k * Real.log (Z k) := by
    intro k i
    rw [hxStar.2 k i, boltzmannStrategy_apply, Real.log_div (Real.exp_pos _).ne' (hZ_pos k).ne',
      Real.log_exp]
    field_simp [(hT k).ne']
  have hval_eq :
      (∑ k : V, ∑ i : Act k, -xStar ⟨k, i⟩ * (qldField G T (x t) ⟨k, i⟩ / x t ⟨k, i⟩)) =
        -inner ℝ (regPseudoGrad G T (x t) - regPseudoGrad G T xStar) (x t - xStar) := by
    rw [inner_sub_jointSpace, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm_k : ∀ i : Act k,
        -xStar ⟨k, i⟩ * (qldField G T (x t) ⟨k, i⟩ / x t ⟨k, i⟩) =
          -xStar ⟨k, i⟩ * (actionReward G (x t) k i -
            (∑ j : Act k, x t ⟨k, j⟩ * actionReward G (x t) k j) +
            T k * ∑ j : Act k, x t ⟨k, j⟩ *
              (Real.log (x t ⟨k, j⟩) - Real.log (x t ⟨k, i⟩))) :=
      fun i ↦ by rw [qldField_apply, mul_div_cancel_left₀ _ (hxt.1 k i).ne']
    simp_rw [hterm_k]
    have hlhs :
        (∑ i : Act k, -xStar ⟨k, i⟩ * (actionReward G (x t) k i -
          (∑ j : Act k, x t ⟨k, j⟩ * actionReward G (x t) k j) +
          T k * ∑ j : Act k, x t ⟨k, j⟩ *
            (Real.log (x t ⟨k, j⟩) - Real.log (x t ⟨k, i⟩)))) =
        (∑ i : Act k, (x t ⟨k, i⟩ - xStar ⟨k, i⟩) * actionReward G (x t) k i) +
          T k * ∑ i : Act k, (xStar ⟨k, i⟩ - x t ⟨k, i⟩) * Real.log (x t ⟨k, i⟩) := by
      simp only [neg_mul, Finset.sum_neg_distrib, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hxStar_int.2 k, hxt.2 k, one_mul, sub_mul]
      have hfac : (∑ i : Act k, xStar ⟨k, i⟩ * (T k * Real.log (x t ⟨k, i⟩))) =
          T k * ∑ i : Act k, xStar ⟨k, i⟩ * Real.log (x t ⟨k, i⟩) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac]
      ring
    have hrhs :
        -(∑ i : Act k,
          (regPseudoGrad G T (x t) ⟨k, i⟩ - regPseudoGrad G T xStar ⟨k, i⟩) *
            (x t ⟨k, i⟩ - xStar ⟨k, i⟩)) =
        (∑ i : Act k, (x t ⟨k, i⟩ - xStar ⟨k, i⟩) * actionReward G (x t) k i) +
          T k * ∑ i : Act k, (xStar ⟨k, i⟩ - x t ⟨k, i⟩) * Real.log (x t ⟨k, i⟩) := by
      simp only [regPseudoGrad_apply]
      have hstar_cancel :
          ∑ i : Act k, (T k * (Real.log (xStar ⟨k, i⟩) + 1) - actionReward G xStar k i) *
            (x t ⟨k, i⟩ - xStar ⟨k, i⟩) = 0 := by
        have hterm0 : ∀ i : Act k,
            (T k * (Real.log (xStar ⟨k, i⟩) + 1) - actionReward G xStar k i) *
              (x t ⟨k, i⟩ - xStar ⟨k, i⟩) =
            (T k * (1 - Real.log (Z k))) * (x t ⟨k, i⟩ - xStar ⟨k, i⟩) := fun i ↦ by
          rw [show T k * (Real.log (xStar ⟨k, i⟩) + 1) - actionReward G xStar k i =
            T k * (1 - Real.log (Z k)) by linarith [hlog_star k i]]
        simp_rw [hterm0, ← Finset.mul_sum, Finset.sum_sub_distrib, hxt.2 k, hxStar_int.2 k,
          sub_self, mul_zero]
      have hdiff :
          (∑ i : Act k,
            ((T k * (Real.log (x t ⟨k, i⟩) + 1) - actionReward G (x t) k i) -
              (T k * (Real.log (xStar ⟨k, i⟩) + 1) - actionReward G xStar k i)) *
              (x t ⟨k, i⟩ - xStar ⟨k, i⟩)) =
          (∑ i : Act k,
            (T k * (Real.log (x t ⟨k, i⟩) + 1) - actionReward G (x t) k i) *
              (x t ⟨k, i⟩ - xStar ⟨k, i⟩)) -
          (∑ i : Act k,
            (T k * (Real.log (xStar ⟨k, i⟩) + 1) - actionReward G xStar k i) *
              (x t ⟨k, i⟩ - xStar ⟨k, i⟩)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdiff, hstar_cancel, sub_zero, ← Finset.sum_neg_distrib, Finset.mul_sum]
      calc ∑ i : Act k,
            -((T k * (Real.log (x t ⟨k, i⟩) + 1) - actionReward G (x t) k i) *
              (x t ⟨k, i⟩ - xStar ⟨k, i⟩))
          = (∑ i : Act k,
              ((x t ⟨k, i⟩ - xStar ⟨k, i⟩) * actionReward G (x t) k i +
                T k * ((xStar ⟨k, i⟩ - x t ⟨k, i⟩) * Real.log (x t ⟨k, i⟩)))) +
            T k * ∑ i : Act k, (xStar ⟨k, i⟩ - x t ⟨k, i⟩) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Act k, (x t ⟨k, i⟩ - xStar ⟨k, i⟩) * actionReward G (x t) k i) +
            ∑ i : Act k, T k * ((xStar ⟨k, i⟩ - x t ⟨k, i⟩) * Real.log (x t ⟨k, i⟩)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hxStar_int.2 k, hxt.2 k,
              sub_self, mul_zero, add_zero]
    rw [hlhs, hrhs]
  exact hval_eq ▸ hsum_deriv

private lemma klLyapunov_antitone_along_qld {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {α : ℝ}
    (hT : ∀ k, 0 < T k) (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act) α
      (regPseudoGrad G T))
    {xStar : JointSpace V Act} (hxStar : IsQRE G T xStar)
    {x : ℝ → JointSpace V Act}
    (hx_int : ∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) :
    AntitoneOn (fun t ↦ klLyapunov xStar (x t)) (Ici (0 : ℝ)) := by
  have hxStar_int : xStar ∈ interiorSimplex V Act := hxStar.mem_interiorSimplex
  have hV_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ klLyapunov xStar (x s))
        (-inner ℝ (regPseudoGrad G T (x t) - regPseudoGrad G T xStar) (x t - xStar)) t :=
    fun t ht ↦ hasDerivAt_klLyapunov_comp hT hxStar (hx_int t ht) (hx_deriv t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hV_deriv t ht.le).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ici] at ht
  have ht0 : 0 ≤ t := ht.le
  rw [(hV_deriv t ht0).deriv]
  have hmono := hstrong (x t) (hx_int t ht0) xStar hxStar_int
  have hnn : 0 ≤ α * ‖x t - xStar‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  linarith

/-- **Lyapunov stability** of the unique logit QRE `xStar` under continuous-time Q-Learning
Dynamics whenever `regPseudoGrad G T` is strongly monotone on `interiorSimplex V Act`. -/
theorem qld_lyapunovStable_of_stronglyMonotone_reg {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {α : ℝ}
    (hT : ∀ k, 0 < T k) (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act) α
      (regPseudoGrad G T))
    {xStar : JointSpace V Act} (hxStar : IsQRE G T xStar) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → JointSpace V Act,
      (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act) →
      (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) →
      ‖x 0 - xStar‖ < δ →
      ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < ε := by
  have hxStar_int : xStar ∈ interiorSimplex V Act := hxStar.mem_interiorSimplex
  have hcont_V : ContinuousAt (fun y : JointSpace V Act ↦ klLyapunov xStar y) xStar := by
    unfold klLyapunov
    refine continuousAt_finset_sum Finset.univ fun k _ ↦
      continuousAt_finset_sum Finset.univ fun i _ ↦ ?_
    refine ContinuousAt.mul continuousAt_const ?_
    have hdiv_cont : ContinuousAt (fun y : JointSpace V Act ↦ xStar ⟨k, i⟩ / y ⟨k, i⟩) xStar :=
      ContinuousAt.div continuousAt_const
        ((PiLp.continuous_apply (2 : ENNReal)
          (β := fun _ : Σ k : V, Act k ↦ ℝ) ⟨k, i⟩).continuousAt)
        (hxStar_int.1 k i).ne'
    have hdiv_ne : xStar ⟨k, i⟩ / xStar ⟨k, i⟩ ≠ 0 := by
      rw [div_self (hxStar_int.1 k i).ne']
      exact one_ne_zero
    exact continuousAt_log_comp hdiv_cont hdiv_ne
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_V (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun x hx_int hx_deriv hx0 t ht ↦ ?_⟩
  have hanti := klLyapunov_antitone_along_qld hT hα hstrong hxStar hx_int hx_deriv
  have hVt_le : klLyapunov xStar (x t) ≤ klLyapunov xStar (x 0) :=
    hanti (le_rfl : (0 : ℝ) ≤ 0) ht ht
  have hV0_bound : klLyapunov xStar (x 0) < ε ^ 2 / 2 := by
    have hdist := hδ_ball (by simpa only [dist_eq_norm] using hx0)
    rw [klLyapunov_self hxStar_int, Real.dist_eq, sub_zero,
      abs_of_nonneg (klLyapunov_nonneg hxStar_int (hx_int 0 le_rfl))] at hdist
    exact hdist
  have hsq_lt : ‖x t - xStar‖ ^ 2 < ε ^ 2 := by
    have h1 := norm_sub_sq_le_two_mul_klLyapunov hxStar_int (hx_int t ht)
    rw [norm_sub_rev] at h1
    linarith
  nlinarith [norm_nonneg (x t - xStar)]

/-- **Global attractivity** of the unique logit QRE `xStar` under continuous-time Q-Learning
Dynamics whenever `regPseudoGrad G T` is strongly monotone on `interiorSimplex V Act`: every
interior trajectory converges to `xStar` as $t \to +\infty$. -/
theorem qld_tendsto_isQRE_of_stronglyMonotone_reg {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {α : ℝ}
    (hT : ∀ k, 0 < T k) (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act) α
      (regPseudoGrad G T))
    {xStar : JointSpace V Act} (hxStar : IsQRE G T xStar)
    {x : ℝ → JointSpace V Act}
    (hx_int : ∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) :
    Tendsto x atTop (𝓝 xStar) := by
  classical
  have hxStar_int : xStar ∈ interiorSimplex V Act := hxStar.mem_interiorSimplex
  have hanti := klLyapunov_antitone_along_qld hT hα hstrong hxStar hx_int hx_deriv
  let V₀ : ℝ := klLyapunov xStar (x 0)
  have hV_le : ∀ t ≥ (0 : ℝ), klLyapunov xStar (x t) ≤ V₀ :=
    fun t ht ↦ hanti (le_rfl : (0 : ℝ) ≤ 0) ht ht
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ klLyapunov xStar (x t) :=
    fun t ht ↦ klLyapunov_nonneg hxStar_int (hx_int t ht)
  let u : ℝ → ℝ := fun t ↦ ‖x t - xStar‖ ^ 2
  have hu_nn : ∀ t : ℝ, 0 ≤ u t := fun _ ↦ sq_nonneg _
  have hu_bdd : ∀ t ≥ (0 : ℝ), u t ≤ 2 * V₀ := by
    intro t ht
    have hv := hV_le t ht
    have hsq := norm_sub_sq_le_two_mul_klLyapunov hxStar_int (hx_int t ht)
    rw [norm_sub_rev] at hsq
    dsimp only [u, V₀] at hv ⊢
    linarith
  have hx_cont : ContinuousOn x (Ici (0 : ℝ)) :=
    fun t ht ↦ (hx_deriv t ht).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Ici (0 : ℝ)) :=
    (hx_cont.sub continuousOn_const).norm.pow 2
  have hu_int : IntegrableOn u (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V₀ / α) (0 : ℝ)
      (fun R : ℝ ↦ (hu_cont.mono fun (s : ℝ) (hs : s ∈ Icc 0 R) ↦
        hs.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_id
      (Eventually.of_forall fun R : ℝ ↦ ?_)
    by_cases hR : 0 ≤ R
    · have hreg_cont : ∀ y ∈ interiorSimplex V Act, ContinuousAt (regPseudoGrad G T) y := by
        intro y hy
        refine (PiLp.continuous_toLp 2 (fun _ : Σ k : V, Act k ↦ ℝ)).continuousAt.comp
          (tendsto_pi_nhds.mpr fun ⟨k, i⟩ ↦ ?_)
        refine (continuousAt_const.mul ((continuousAt_log_comp
          (coordCLM ⟨k, i⟩).continuous.continuousAt (hy.1 k i).ne').add continuousAt_const)).sub
          (continuous_actionReward G k i).continuousAt
      have hcomp_reg : ContinuousOn (fun t ↦ regPseudoGrad G T (x t)) (Icc (0 : ℝ) R) :=
        fun t ht ↦ (hreg_cont (x t) (hx_int t ht.1)).comp_continuousWithinAt
          (hx_cont.mono (fun (s : ℝ) (hs : s ∈ Icc 0 R) ↦ hs.1) t ht)
      have hinner_cont : ContinuousOn
          (fun t ↦ inner ℝ (regPseudoGrad G T (x t) - regPseudoGrad G T xStar) (x t - xStar))
          (Icc (0 : ℝ) R) :=
        ContinuousOn.inner (hcomp_reg.sub continuousOn_const)
          ((hx_cont.mono fun (s : ℝ) (hs : s ∈ Icc 0 R) ↦ hs.1).sub continuousOn_const)
      have hV_deriv : ∀ t ∈ uIcc (0 : ℝ) R,
          HasDerivAt (fun s ↦ -klLyapunov xStar (x s))
            (inner ℝ (regPseudoGrad G T (x t) - regPseudoGrad G T xStar) (x t - xStar)) t := by
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        convert (hasDerivAt_klLyapunov_comp hT hxStar (hx_int t ht.1) (hx_deriv t ht.1)).neg
          using 1
        ring
      have hftc : ∫ t in (0 : ℝ)..R,
          inner ℝ (regPseudoGrad G T (x t) - regPseudoGrad G T xStar) (x t - xStar) =
          V₀ - klLyapunov xStar (x R) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hV_deriv
          (hinner_cont.intervalIntegrable_of_Icc hR)]
        dsimp only [V₀]
        ring
      have hmono_int : ∫ t in (0 : ℝ)..R, α * u t ≤ ∫ t in (0 : ℝ)..R,
          inner ℝ (regPseudoGrad G T (x t) - regPseudoGrad G T xStar) (x t - xStar) :=
        intervalIntegral.integral_mono_on hR
          (((hu_cont.mono fun (s : ℝ) (hs : s ∈ Icc 0 R) ↦ hs.1).const_mul
            α).intervalIntegrable_of_Icc hR)
          (hinner_cont.intervalIntegrable_of_Icc hR)
          fun t ht ↦ hstrong (x t) (hx_int t ht.1) xStar hxStar_int
      have hnorm_eq : ∫ t in (0 : ℝ)..R, ‖u t‖ = ∫ t in (0 : ℝ)..R, u t :=
        intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (hu_nn t)
      rw [hnorm_eq, le_div_iff₀' hα, ← intervalIntegral.integral_const_mul]
      linarith [hV_nn R hR]
    · push Not at hR
      rw [intervalIntegral.integral_of_ge hR.le]
      have hnn_int : 0 ≤ ∫ t in Ioc R 0, ‖u t‖ :=
        integral_nonneg fun t : ℝ ↦ (norm_nonneg (u t) : (0 : ℝ) ≤ ‖u t‖)
      linarith [hnn_int, div_nonneg (hV_nn 0 le_rfl) hα.le]
  have hlog_bdd : ∀ (k : V) (i : Act k), ∃ L_log : ℝ, ∀ t ≥ (0 : ℝ),
      |Real.log (x t ⟨k, i⟩)| ≤ L_log := by
    intro k i
    let c : ℝ := xStar ⟨k, i⟩ * Real.exp (-(V₀ + (Fintype.card (Act k) : ℝ)) / xStar ⟨k, i⟩)
    have hc_pos : 0 < c := mul_pos (hxStar_int.1 k i) (Real.exp_pos _)
    refine ⟨max |Real.log c| |Real.log 1|, fun t ht ↦ ?_⟩
    have hc_le : c ≤ x t ⟨k, i⟩ := by
      have hexp_mono : Real.exp (-(V₀ + (Fintype.card (Act k) : ℝ)) / xStar ⟨k, i⟩) ≤
          Real.exp (-(klLyapunov xStar (x t) + (Fintype.card (Act k) : ℝ)) / xStar ⟨k, i⟩) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hV_le t ht])
          (hxStar_int.1 k i).le)
      exact (mul_le_mul_of_nonneg_left hexp_mono (hxStar_int.1 k i).le).trans
        (klLyapunov_coord_lower_bound hxStar_int (hx_int t ht) k i)
    have hx_le1 : x t ⟨k, i⟩ ≤ 1 :=
      agentSimplex.le_one ⟨fun j ↦ ((hx_int t ht).1 k j).le, (hx_int t ht).2 k⟩ i
    exact abs_le.mpr
      ⟨by linarith [Real.log_le_log hc_pos hc_le, neg_abs_le (Real.log c),
            neg_le_neg (le_max_left |Real.log c| |Real.log 1|)],
       by linarith [Real.log_le_log ((hx_int t ht).1 k i) hx_le1, le_abs_self (Real.log 1),
            le_max_right |Real.log c| |Real.log 1|]⟩
  choose L_log hL_log using hlog_bdd
  have hfield_bdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), ‖qldField G T (x t)‖ ≤ M := by
    let Cr : ℝ := ∑ k : V, ∑ i : Act k, ∑ l : V, ∑ j : Act l, |G.payoff k l i j|
    have hr_bdd : ∀ (t : ℝ) (ht : 0 ≤ t) (k : V) (i : Act k),
        |actionReward G (x t) k i| ≤ Cr := by
      intro t ht k i
      rw [actionReward_def]
      calc |∑ l ∈ G.graph.neighborFinset k, ∑ j : Act l, G.payoff k l i j * x t ⟨l, j⟩|
          ≤ ∑ l : V, ∑ j : Act l, |G.payoff k l i j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ abs_nonneg _).trans ?_)
            refine Finset.sum_le_sum fun l _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_of_pos ((hx_int t ht).1 l j)]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (agentSimplex.le_one ⟨fun a ↦ ((hx_int t ht).1 l a).le, (hx_int t ht).2 l⟩ j)
        _ ≤ Cr := by
            refine (Finset.single_le_sum
              (f := fun i' : Act k ↦ ∑ l : V, ∑ j : Act l, |G.payoff k l i' j|)
              (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans ?_
            exact Finset.single_le_sum
              (f := fun k' : V ↦ ∑ i' : Act k', ∑ l : V, ∑ j : Act l, |G.payoff k' l i' j|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ k)
    let M : ℝ := ∑ k : V, ∑ i : Act k,
      (Cr + (Fintype.card (Act k) : ℝ) * Cr + |T k| * ∑ j : Act k, (L_log k j + L_log k i))
    refine ⟨M, fun t ht ↦ ?_⟩
    calc ‖qldField G T (x t)‖
        ≤ ∑ a : Σ k : V, Act k, |qldField G T (x t) a| := norm_le_sum_abs _
      _ = ∑ k : V, ∑ i : Act k, |qldField G T (x t) ⟨k, i⟩| := Fintype.sum_sigma _
      _ ≤ M := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          rw [qldField_apply, abs_mul, abs_of_pos ((hx_int t ht).1 k i)]
          have hxi1 : x t ⟨k, i⟩ ≤ 1 :=
            agentSimplex.le_one ⟨fun a ↦ ((hx_int t ht).1 k a).le, (hx_int t ht).2 k⟩ i
          refine (mul_le_of_le_one_left (abs_nonneg _) hxi1).trans ?_
          have h1 : |actionReward G (x t) k i -
              ∑ j : Act k, x t ⟨k, j⟩ * actionReward G (x t) k j| ≤
              Cr + (Fintype.card (Act k) : ℝ) * Cr := by
            calc |actionReward G (x t) k i -
                  ∑ j : Act k, x t ⟨k, j⟩ * actionReward G (x t) k j|
                ≤ Cr + ∑ j : Act k, |x t ⟨k, j⟩ * actionReward G (x t) k j| :=
                  (abs_sub _ _).trans (add_le_add (hr_bdd t ht k i)
                    (Finset.abs_sum_le_sum_abs _ _))
              _ ≤ Cr + ∑ _j : Act k, Cr := by
                  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
                  rw [abs_mul, abs_of_pos ((hx_int t ht).1 k j)]
                  exact (mul_le_of_le_one_left (abs_nonneg _)
                    (agentSimplex.le_one ⟨fun a ↦ ((hx_int t ht).1 k a).le, (hx_int t ht).2 k⟩
                      j)).trans (hr_bdd t ht k j)
              _ = Cr + (Fintype.card (Act k) : ℝ) * Cr := by simp [nsmul_eq_mul]
          have h2 :
              |T k * ∑ j : Act k, x t ⟨k, j⟩ * (Real.log (x t ⟨k, j⟩) - Real.log (x t ⟨k, i⟩))| ≤
                |T k| * ∑ j : Act k, (L_log k j + L_log k i) := by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
              (abs_nonneg _)
            rw [abs_mul, abs_of_pos ((hx_int t ht).1 k j)]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (agentSimplex.le_one ⟨fun a ↦ ((hx_int t ht).1 k a).le, (hx_int t ht).2 k⟩ j)).trans
              ((abs_sub _ _).trans (add_le_add (hL_log k j t ht) (hL_log k i t ht)))
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
  obtain ⟨M, hM⟩ := hfield_bdd
  let ν : ℝ → ℝ := fun t ↦
    inner ℝ (x t - xStar) (qldField G T (x t)) + inner ℝ (qldField G T (x t)) (x t - xStar)
  have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt u ((0 : ℝ) + ν t) t := by
    intro t ht
    have hu_eq : u = fun s ↦ ∑ k : V, ∑ i : Act k, (x s ⟨k, i⟩ - xStar ⟨k, i⟩) ^ 2 :=
      funext fun s ↦ norm_sq_jointSpace (x s - xStar)
    rw [hu_eq]
    have hsum_d := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (((hasDerivAt_coord (hx_deriv t ht) ⟨k, i⟩).sub_const (xStar ⟨k, i⟩)).pow 2)
    convert hsum_d using 1
    dsimp only [ν]
    rw [zero_add, inner_jointSpace, inner_jointSpace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply]
    ring
  have hqld_cont : ∀ y ∈ interiorSimplex V Act, ContinuousAt (qldField G T) y := by
    intro y hy
    refine (PiLp.continuous_toLp 2 (fun _ : Σ k : V, Act k ↦ ℝ)).continuousAt.comp
      (tendsto_pi_nhds.mpr fun ⟨k, i⟩ ↦ ?_)
    refine ((coordCLM ⟨k, i⟩).continuous.continuousAt).mul
      (ContinuousAt.add (ContinuousAt.sub (continuous_actionReward G k i).continuousAt
        (continuousAt_finset_sum Finset.univ fun j _ ↦
          ((coordCLM ⟨k, j⟩).continuous.continuousAt).mul
            (continuous_actionReward G k j).continuousAt)) ?_)
    refine continuousAt_const.mul (continuousAt_finset_sum Finset.univ fun j _ ↦
      ((coordCLM ⟨k, j⟩).continuous.continuousAt).mul ?_)
    exact (continuousAt_log_comp (coordCLM ⟨k, j⟩).continuous.continuousAt (hy.1 k j).ne').sub
      (continuousAt_log_comp (coordCLM ⟨k, i⟩).continuous.continuousAt (hy.1 k i).ne')
  have hν_cont : ContinuousOn ν (Ici (0 : ℝ)) := by
    have hcomp : ContinuousOn (fun t ↦ qldField G T (x t)) (Ici (0 : ℝ)) :=
      fun t ht ↦ (hqld_cont (x t) (hx_int t ht)).comp_continuousWithinAt (hx_cont t ht)
    exact (ContinuousOn.inner (hx_cont.sub continuousOn_const) hcomp).add
      (ContinuousOn.inner hcomp (hx_cont.sub continuousOn_const))
  have hν_bdd : ∀ t ≥ (0 : ℝ), ‖ν t‖ ≤ 2 * ((Real.sqrt (2 * V₀) + 1) * max M 0) := by
    intro t ht
    have hnorm_le : ‖x t - xStar‖ ≤ Real.sqrt (2 * V₀) + 1 := by
      have hle : ‖x t - xStar‖ ≤ Real.sqrt (2 * V₀) := by
        rw [← Real.sqrt_sq (norm_nonneg (x t - xStar))]
        exact Real.sqrt_le_sqrt (hu_bdd t ht)
      linarith
    have h1 : ‖inner ℝ (x t - xStar) (qldField G T (x t))‖ ≤
        (Real.sqrt (2 * V₀) + 1) * max M 0 :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hnorm_le
        ((hM t ht).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
    have h2 : ‖inner ℝ (qldField G T (x t)) (x t - xStar)‖ ≤
        (Real.sqrt (2 * V₀) + 1) * max M 0 := real_inner_comm (qldField G T (x t)) _ ▸ h1
    exact (norm_add_le _ _).trans (by linarith)
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound (ξ := fun _ ↦ (0 : ℝ)) (ν := ν)
      hu_int hu_deriv integrableOn_zero
      (hν_cont.aestronglyMeasurable measurableSet_Ici) hν_bdd).2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hu_tendsto
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t ↦ ?_
  dsimp only [u, Function.comp_def]
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Global asymptotic stability in monotone network polymatrix games**:
if `G` is a monotone network polymatrix game (`IsMonotoneGame G`) and every agent uses a strictly
positive exploration rate `∀ k, 0 < T k`, then `G` admits a unique logit QRE `xStar`, `xStar` is
Lyapunov stable under continuous-time Q-Learning Dynamics, and every interior trajectory of
`qldField G T` converges to `xStar` as $t \to +\infty$. -/
theorem qld_tendsto_isQRE_of_isMonotoneGame {V : Type*} [Fintype V] [Nonempty V]
    {Act : V → Type*} [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} (hT : ∀ k, 0 < T k)
    (hmono : IsMonotoneGame G) :
    ∃! xStar : JointSpace V Act, IsQRE G T xStar ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → JointSpace V Act,
        (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act) →
        (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) →
        ‖x 0 - xStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < ε) ∧
      (∀ x : ℝ → JointSpace V Act,
        (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act) →
        (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) →
        Tendsto x atTop (𝓝 xStar)) := by
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_isQRE_of_isMonotoneGame hT hmono
  have hα : 0 < Finset.univ.inf' Finset.univ_nonempty T :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hT k
  have hstrong := isStronglyMonotoneOperatorOn_regPseudoGrad_of_isMonotoneGame hT hmono
  refine ⟨xStar, ⟨hxStar,
    qld_lyapunovStable_of_stronglyMonotone_reg hT hα hstrong hxStar,
    fun x hx_int hx_deriv ↦
      qld_tendsto_isQRE_of_stronglyMonotone_reg hT hα hstrong hxStar hx_int hx_deriv⟩,
    fun y hy ↦ huniq y hy.1⟩

end LyapunovConvergence

/-! ### 4. Global Forward-Invariant ODE Trajectories and Unconditional Convergence -/

section GlobalTrajectoryExistence

private lemma hasDerivAt_toLp_of_coord {V : Type*} [Finite V] {Act : V → Type*}
    [∀ k, Finite (Act k)] [ContinuousSMul ℝ (JointSpace V Act)]
    {φ : ℝ → (Σ k : V, Act k) → ℝ} {φ' : (Σ k : V, Act k) → ℝ} {t : ℝ}
    (h : ∀ a : Σ k : V, Act k, HasDerivAt (fun s ↦ φ s a) (φ' a) t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (φ s) : JointSpace V Act)) (WithLp.toLp 2 φ') t := by
  have := Fintype.ofFinite V
  have := fun k ↦ Fintype.ofFinite (Act k)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Σ k : V, Act k ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)

private noncomputable def softmaxJoint {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    (y : JointSpace V Act) : JointSpace V Act :=
  WithLp.toLp 2 fun a : Σ k : V, Act k ↦ Real.exp (y a) / ∑ j : Act a.1, Real.exp (y ⟨a.1, j⟩)

private lemma softmaxJoint_apply {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    (y : JointSpace V Act) (k : V) (i : Act k) :
    softmaxJoint y ⟨k, i⟩ = Real.exp (y ⟨k, i⟩) / ∑ j : Act k, Real.exp (y ⟨k, j⟩) := rfl

private lemma softmaxJoint_pos_of_index {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    (y : JointSpace V Act) (k : V) (i : Act k) : 0 < softmaxJoint y ⟨k, i⟩ := by
  have : Nonempty (Act k) := ⟨i⟩
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

private lemma sum_softmaxJoint_of_index {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    (y : JointSpace V Act) (k : V) (i : Act k) : ∑ j : Act k, softmaxJoint y ⟨k, j⟩ = 1 := by
  have : Nonempty (Act k) := ⟨i⟩
  simp only [softmaxJoint_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma softmaxJoint_le_one_of_index {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    (y : JointSpace V Act) (k : V) (i : Act k) : softmaxJoint y ⟨k, i⟩ ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ (softmaxJoint_pos_of_index y k j).le)
    (Finset.mem_univ i)).trans_eq (sum_softmaxJoint_of_index y k i)

private lemma softmaxJoint_mem_interiorSimplex {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)] (y : JointSpace V Act) :
    softmaxJoint y ∈ interiorSimplex V Act :=
  ⟨fun k i ↦ softmaxJoint_pos_of_index y k i,
    fun k ↦ sum_softmaxJoint_of_index y k (Classical.arbitrary (Act k))⟩

private lemma softmaxJoint_log_eq {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x₀ : JointSpace V Act} (hx₀ : x₀ ∈ interiorSimplex V Act) :
    softmaxJoint (WithLp.toLp 2 fun a : Σ k : V, Act k ↦ Real.log (x₀ a)) = x₀ := by
  ext ⟨k, i⟩
  simp only [softmaxJoint_apply, Real.exp_log (hx₀.1 k _), hx₀.2 k, div_one]

private lemma hasDerivAt_softmaxJoint_coord {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] {y : ℝ → JointSpace V Act} {y' : JointSpace V Act} {t : ℝ}
    {k : V} (hy : ∀ j : Act k, HasDerivAt (fun s ↦ y s ⟨k, j⟩) (y' ⟨k, j⟩) t) (i : Act k) :
    HasDerivAt (fun s ↦ softmaxJoint (y s) ⟨k, i⟩)
      (softmaxJoint (y t) ⟨k, i⟩ *
        (y' ⟨k, i⟩ - ∑ j : Act k, softmaxJoint (y t) ⟨k, j⟩ * y' ⟨k, j⟩)) t := by
  have : Nonempty (Act k) := ⟨i⟩
  have hexp : ∀ j : Act k, HasDerivAt (fun s ↦ Real.exp (y s ⟨k, j⟩))
      (Real.exp (y t ⟨k, j⟩) * y' ⟨k, j⟩) t :=
    fun j ↦ (hy j).exp
  have hZ : HasDerivAt (fun s ↦ ∑ j : Act k, Real.exp (y s ⟨k, j⟩))
      (∑ j : Act k, Real.exp (y t ⟨k, j⟩) * y' ⟨k, j⟩) t :=
    HasDerivAt.fun_sum fun j _ ↦ hexp j
  have hZ_pos : 0 < ∑ j : Act k, Real.exp (y t ⟨k, j⟩) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ((hexp i).fun_div hZ hZ_pos.ne').congr_deriv ?_
  set Z : ℝ := ∑ j : Act k, Real.exp (y t ⟨k, j⟩)
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  simp only [softmaxJoint_apply]
  have hsum : (∑ j : Act k, (Real.exp (y t ⟨k, j⟩) / Z) * y' ⟨k, j⟩) =
      (∑ j : Act k, Real.exp (y t ⟨k, j⟩) * y' ⟨k, j⟩) / Z := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ div_mul_eq_mul_div _ _ _
  rw [hsum]
  field_simp [hZ_ne]
  dsimp only [Z]
  ring

private lemma abs_softmaxJoint_sub_le {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (y₁ y₂ : JointSpace V Act) (k : V) (i : Act k) :
    |softmaxJoint y₁ ⟨k, i⟩ - softmaxJoint y₂ ⟨k, i⟩| ≤ 2 * ‖y₁ - y₂‖ := by
  let γ : ℝ → JointSpace V Act :=
    fun θ ↦ WithLp.toLp 2 fun a : Σ k : V, Act k ↦ y₂ a + θ * (y₁ - y₂) a
  let g : ℝ → ℝ := fun θ ↦ softmaxJoint (γ θ) ⟨k, i⟩
  let g' : ℝ → ℝ := fun θ ↦ softmaxJoint (γ θ) ⟨k, i⟩ *
    ((y₁ - y₂) ⟨k, i⟩ - ∑ j : Act k, softmaxJoint (γ θ) ⟨k, j⟩ * (y₁ - y₂) ⟨k, j⟩)
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := fun θ ↦
    hasDerivAt_softmaxJoint_coord
      (fun j ↦ (((hasDerivAt_id' θ).mul_const ((y₁ - y₂) ⟨k, j⟩)).const_add
        (y₂ ⟨k, j⟩)).congr_deriv (one_mul _)) i
  have hg'_bdd : ∀ θ ∈ Ico (0 : ℝ) 1, ‖g' θ‖ ≤ 2 * ‖y₁ - y₂‖ := by
    intro θ _
    rw [Real.norm_eq_abs, show g' θ = _ from rfl, abs_mul,
      abs_of_pos (softmaxJoint_pos_of_index (γ θ) k i)]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (softmaxJoint_le_one_of_index (γ θ) k i)).trans ?_
    have hsum_le : |∑ j : Act k, softmaxJoint (γ θ) ⟨k, j⟩ * (y₁ - y₂) ⟨k, j⟩| ≤ ‖y₁ - y₂‖ := by
      calc |∑ j : Act k, softmaxJoint (γ θ) ⟨k, j⟩ * (y₁ - y₂) ⟨k, j⟩|
          ≤ ∑ j : Act k, |softmaxJoint (γ θ) ⟨k, j⟩ * (y₁ - y₂) ⟨k, j⟩| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Act k, softmaxJoint (γ θ) ⟨k, j⟩ * ‖y₁ - y₂‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_pos (softmaxJoint_pos_of_index (γ θ) k j)]
            exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (y₁ - y₂) ⟨k, j⟩)
              (softmaxJoint_pos_of_index (γ θ) k j).le
        _ = ‖y₁ - y₂‖ := by
            rw [← Finset.sum_mul, sum_softmaxJoint_of_index (γ θ) k i, one_mul]
    have hcoord_le := abs_coord_le_norm (y₁ - y₂) ⟨k, i⟩
    exact (abs_sub _ _).trans (by linarith)
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun θ _ ↦ (hg_deriv θ).continuousAt.continuousWithinAt)
    (fun θ _ ↦ (hg_deriv θ).hasDerivWithinAt) hg'_bdd 1 ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = y₁ := by
    ext a
    simp [γ]
  have hγ0 : γ 0 = y₂ := by
    ext a
    simp [γ]
  rw [show g 1 = softmaxJoint (γ 1) ⟨k, i⟩ from rfl, hγ1,
    show g 0 = softmaxJoint (γ 0) ⟨k, i⟩ from rfl, hγ0,
    Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  exact hmvt

private lemma norm_softmaxJoint_sub_le {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (y₁ y₂ : JointSpace V Act) :
    ‖softmaxJoint y₁ - softmaxJoint y₂‖ ≤
      (2 * (Fintype.card (Σ k : V, Act k) : ℝ)) * ‖y₁ - y₂‖ := by
  calc ‖softmaxJoint y₁ - softmaxJoint y₂‖
      ≤ ∑ a : Σ k : V, Act k, |(softmaxJoint y₁ - softmaxJoint y₂) a| := norm_le_sum_abs _
    _ ≤ ∑ _a : Σ k : V, Act k, (2 * ‖y₁ - y₂‖) :=
        Finset.sum_le_sum fun ⟨k, i⟩ _ ↦ by
          rw [PiLp.sub_apply]
          exact abs_softmaxJoint_sub_le y₁ y₂ k i
    _ = (2 * (Fintype.card (Σ k : V, Act k) : ℝ)) * ‖y₁ - y₂‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private noncomputable def payoffAbsSum {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) : ℝ :=
  ∑ k : V, ∑ i : Act k, ∑ l : V, ∑ j : Act l, |G.payoff k l i j|

private lemma payoffAbsSum_nonneg {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) : 0 ≤ payoffAbsSum G :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_actionReward_sub_le {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act)
    (x₁ x₂ : JointSpace V Act) (k : V) (i : Act k) :
    |actionReward G x₁ k i - actionReward G x₂ k i| ≤ payoffAbsSum G * ‖x₁ - x₂‖ := by
  classical
  rw [actionReward_def, actionReward_def, ← Finset.sum_sub_distrib]
  calc |∑ l ∈ G.graph.neighborFinset k,
          ((∑ j : Act l, G.payoff k l i j * x₁ ⟨l, j⟩) -
            ∑ j : Act l, G.payoff k l i j * x₂ ⟨l, j⟩)|
      ≤ ∑ l ∈ G.graph.neighborFinset k,
          |∑ j : Act l, G.payoff k l i j * (x₁ ⟨l, j⟩ - x₂ ⟨l, j⟩)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun l _ ↦ congrArg abs <|
          (Finset.sum_sub_distrib _ _).symm.trans
            (Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm)
    _ ≤ (∑ l : V, ∑ j : Act l, |G.payoff k l i j|) * ‖x₁ - x₂‖ := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ abs_nonneg _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (x₁ - x₂) ⟨l, j⟩) (abs_nonneg _)
    _ ≤ payoffAbsSum G * ‖x₁ - x₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (Finset.single_le_sum
          (f := fun i' : Act k ↦ ∑ l : V, ∑ j : Act l, |G.payoff k l i' j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans ?_
        exact Finset.single_le_sum
          (f := fun k' : V ↦ ∑ i' : Act k', ∑ l : V, ∑ j : Act l, |G.payoff k' l i' j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ k)

private noncomputable def qSpaceField {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    (y : JointSpace V Act) : JointSpace V Act :=
  WithLp.toLp 2 fun a : Σ k : V, Act k ↦ actionReward G (softmaxJoint y) a.1 a.2 - T a.1 * y a

private noncomputable def qSpaceLipConst {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ) : NNReal :=
  ⟨∑ a : Σ k : V, Act k, (payoffAbsSum G * (2 * (Fintype.card (Σ k : V, Act k) : ℝ)) + |T a.1|),
    Finset.sum_nonneg fun _ _ ↦
      add_nonneg (mul_nonneg (payoffAbsSum_nonneg G) (by positivity)) (abs_nonneg _)⟩

private lemma lipschitzWith_qSpaceField {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ) :
    LipschitzWith (qSpaceLipConst G T) (qSpaceField G T) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_le_sum_abs _).trans ((Finset.sum_le_sum fun ⟨k, i⟩ _ ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)
  dsimp only [qSpaceField, PiLp.sub_apply, WithLp.ofLp_toLp]
  have hrew : (actionReward G (softmaxJoint y₁) k i - T k * y₁ ⟨k, i⟩) -
      (actionReward G (softmaxJoint y₂) k i - T k * y₂ ⟨k, i⟩) =
      (actionReward G (softmaxJoint y₁) k i - actionReward G (softmaxJoint y₂) k i) -
        T k * (y₁ - y₂) ⟨k, i⟩ := by
    simp only [PiLp.sub_apply]
    ring
  rw [hrew]
  have h1 : |actionReward G (softmaxJoint y₁) k i - actionReward G (softmaxJoint y₂) k i| ≤
      payoffAbsSum G * (2 * (Fintype.card (Σ k : V, Act k) : ℝ)) * ‖y₁ - y₂‖ :=
    ((abs_actionReward_sub_le G _ _ k i).trans (mul_le_mul_of_nonneg_left
      (norm_softmaxJoint_sub_le y₁ y₂) (payoffAbsSum_nonneg G))).trans_eq (by ring)
  have h2 : |T k * (y₁ - y₂) ⟨k, i⟩| ≤ |T k| * ‖y₁ - y₂‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (y₁ - y₂) ⟨k, i⟩) (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith)

/-- Canonical global trajectory of the continuous-time Q-Learning Dynamics
starting from `x₀`, constructed via Picard–Lindelöf global flow (`ODE.globalSolution`) of the
globally Lipschitz Boltzmann log-coordinate ODE $\dot{y}_{ki} = r_{ki}(\sigma(y)) - T_k y_{ki}$
projected back onto `interiorSimplex V Act` by `softmaxJoint`. -/
noncomputable def qldTrajectory {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    (x₀ : JointSpace V Act) (t : ℝ) : JointSpace V Act :=
  softmaxJoint (ODE.globalSolution (qSpaceField G T) (lipschitzWith_qSpaceField G T)
    (WithLp.toLp 2 fun a : Σ k : V, Act k ↦ Real.log (x₀ a)) t)

/-- For any `x₀ ∈ interiorSimplex V Act`, `qldTrajectory G T x₀ 0 = x₀`. -/
@[simp]
theorem qldTrajectory_zero {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) {x₀ : JointSpace V Act}
    (hx₀ : x₀ ∈ interiorSimplex V Act) :
    qldTrajectory G T x₀ 0 = x₀ := by
  rw [qldTrajectory, ODE.globalSolution_zero]
  exact softmaxJoint_log_eq hx₀

/-- Global forward (and two-sided) invariance of `interiorSimplex V Act` along `qldTrajectory`:
for any `x₀ ∈ interiorSimplex V Act` and every `t : ℝ`, `qldTrajectory G T x₀ t` stays strictly
inside `interiorSimplex V Act`. -/
theorem qldTrajectory_mem_interiorSimplex {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    {x₀ : JointSpace V Act} (hx₀ : x₀ ∈ interiorSimplex V Act) (t : ℝ) :
    qldTrajectory G T x₀ t ∈ interiorSimplex V Act := by
  have : ∀ k : V, Nonempty (Act k) :=
    fun k ↦ jointSimplex.nonempty_act (interiorSimplex_subset_jointSimplex V Act hx₀) k
  exact softmaxJoint_mem_interiorSimplex (V := V) (Act := Act) _

/-- `qldTrajectory G T x₀` solves the continuous-time Q-Learning Dynamics ODE
`HasDerivAt (qldTrajectory G T x₀) (qldField G T (qldTrajectory G T x₀ t)) t` for all `t : ℝ`. -/
theorem hasDerivAt_qldTrajectory {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    {x₀ : JointSpace V Act} (hx₀ : x₀ ∈ interiorSimplex V Act) (t : ℝ) :
    HasDerivAt (qldTrajectory G T x₀) (qldField G T (qldTrajectory G T x₀ t)) t := by
  let y₀ : JointSpace V Act := WithLp.toLp 2 fun a : Σ k : V, Act k ↦ Real.log (x₀ a)
  let y : ℝ → JointSpace V Act :=
    ODE.globalSolution (qSpaceField G T) (lipschitzWith_qSpaceField G T) y₀
  have hy_deriv : HasDerivAt y (qSpaceField G T (y t)) t :=
    ODE.hasDerivAt_globalSolution (qSpaceField G T) (lipschitzWith_qSpaceField G T) y₀ t
  have hx_int : softmaxJoint (y t) ∈ interiorSimplex V Act :=
    qldTrajectory_mem_interiorSimplex G T hx₀ t
  refine hasDerivAt_toLp_of_coord (V := V) (Act := Act) fun ⟨k, i⟩ ↦ ?_
  have hc := hasDerivAt_softmaxJoint_coord (fun j ↦ hasDerivAt_coord hy_deriv ⟨k, j⟩) i
  refine hc.congr_deriv ?_
  have : Nonempty (Act k) := ⟨i⟩
  let Z : ℝ := ∑ j : Act k, Real.exp (y t ⟨k, j⟩)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog_diff : ∀ j : Act k,
      Real.log (softmaxJoint (y t) ⟨k, j⟩) - Real.log (softmaxJoint (y t) ⟨k, i⟩) =
        y t ⟨k, j⟩ - y t ⟨k, i⟩ := fun j ↦ by
    rw [softmaxJoint_apply, softmaxJoint_apply, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne',
      Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp, Real.log_exp]
    ring
  symm
  change qldField G T (softmaxJoint (y t)) ⟨k, i⟩ = _
  rw [qldField_apply]
  simp_rw [hlog_diff]
  dsimp only [qSpaceField, WithLp.ofLp_toLp]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx_int.2 k, one_mul,
    Finset.mul_sum]
  have hcomm : (∑ x : Act k, T k * (softmaxJoint (y t) ⟨k, x⟩ * y t ⟨k, x⟩)) =
      ∑ x : Act k, softmaxJoint (y t) ⟨k, x⟩ * (T k * y t ⟨k, x⟩) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [hcomm]
  ring

/-- **Global forward-invariant ODE trajectory existence**: starting from any
`x₀ ∈ interiorSimplex V Act`, there exists a global trajectory `x : ℝ → JointSpace V Act` on
`[0, ∞)` with `x 0 = x₀` that stays in `interiorSimplex V Act` and satisfies `qldField G T` for
all `t ≥ 0`. -/
theorem qld_exists_global_trajectory {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    {x₀ : JointSpace V Act} (hx₀ : x₀ ∈ interiorSimplex V Act) :
    ∃ x : ℝ → JointSpace V Act, x 0 = x₀ ∧
      (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) :=
  ⟨qldTrajectory G T x₀, qldTrajectory_zero G T hx₀,
    fun t _ ↦ qldTrajectory_mem_interiorSimplex G T hx₀ t,
    fun t _ ↦ hasDerivAt_qldTrajectory G T hx₀ t⟩

/-- Any interior-simplex trajectory `x` of `qldField G T` on `[0, ∞)` starting at
`x 0 = x₀ ∈ interiorSimplex V Act` agrees with `qldTrajectory G T x₀` on `[0, ∞)`. -/
theorem eqOn_qldTrajectory_of_hasDerivAt {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    {x₀ : JointSpace V Act} (hx₀ : x₀ ∈ interiorSimplex V Act)
    {x : ℝ → JointSpace V Act} (hx0 : x 0 = x₀)
    (hx_int : ∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) :
    EqOn x (qldTrajectory G T x₀) (Ici (0 : ℝ)) := by
  intro R hR
  change 0 ≤ R at hR
  rcases hR.eq_or_lt with rfl | hR_pos
  · exact hx0.trans (qldTrajectory_zero G T hx₀).symm
  · let hk : V → ℝ → ℝ := fun k s ↦
      (∑ j : Act k, x s ⟨k, j⟩ * actionReward G (x s) k j) -
        T k * ∑ j : Act k, x s ⟨k, j⟩ * Real.log (x s ⟨k, j⟩)
    have hhk_cont : ∀ k : V, ContinuousOn (fun s ↦ Real.exp (T k * s) * hk k s) (Icc 0 R) := by
      intro k s hs
      have hxs : ContinuousAt x s := (hx_deriv s hs.1).continuousAt
      have hhk_at : ContinuousAt (hk k) s := by
        refine ContinuousAt.sub
          (continuousAt_finset_sum Finset.univ fun j _ ↦
            ((coordCLM ⟨k, j⟩).continuous.continuousAt.comp hxs).mul
              ((continuous_actionReward G k j).continuousAt.comp hxs))
          (continuousAt_const.mul (continuousAt_finset_sum Finset.univ fun j _ ↦
            ((coordCLM ⟨k, j⟩).continuous.continuousAt.comp hxs).mul
              (continuousAt_log_comp ((coordCLM ⟨k, j⟩).continuous.continuousAt.comp hxs)
                ((hx_int s hs.1).1 k j).ne')))
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
        hhk_at).continuousWithinAt
    let ck : V → ℝ → ℝ := fun k t ↦
      Real.exp (-T k * t) * ∫ s in (0 : ℝ)..t, Real.exp (T k * s) * hk k s
    have hck_deriv : ∀ (k : V) (t : ℝ), t ∈ Icc 0 R →
        HasDerivWithinAt (ck k) (-T k * ck k t + hk k t) (Icc 0 R) t := by
      intro k t ht
      have : Fact (t ∈ Icc (0 : ℝ) R) := ⟨ht⟩
      have hint : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.exp (T k * s) * hk k s)
          (Real.exp (T k * t) * hk k t) (Icc 0 R) t :=
        intervalIntegral.integral_hasDerivWithinAt_right
          ((hhk_cont k).mono (uIcc_subset_Icc ⟨le_rfl, hR_pos.le⟩ ht)).intervalIntegrable
          ((hhk_cont k).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hhk_cont k t ht)
      have hexp_n : HasDerivWithinAt (fun r ↦ Real.exp (-T k * r))
          (Real.exp (-T k * t) * (-T k)) (Icc 0 R) t :=
        (((hasDerivAt_id' t).const_mul (-T k)).exp.congr_deriv (by ring)).hasDerivWithinAt
      convert hexp_n.mul hint using 1
      dsimp only [ck]
      have hmul1 : Real.exp (-T k * t) * Real.exp (T k * t) = 1 := by
        rw [← Real.exp_add]
        simp
      linear_combination hk k t * hmul1.symm
    let y₀ : JointSpace V Act := WithLp.toLp 2 fun a : Σ k : V, Act k ↦ Real.log (x₀ a)
    let y : ℝ → JointSpace V Act := fun t ↦
      WithLp.toLp 2 fun a : Σ k : V, Act k ↦ Real.log (x t a) + ck a.1 t
    have hy0 : y 0 = y₀ := by
      ext ⟨k, i⟩
      simp [y, y₀, ck, hx0]
    have hsoft_y : ∀ t ∈ Icc (0 : ℝ) R, softmaxJoint (y t) = x t := by
      intro t ht
      ext ⟨k, i⟩
      simp only [softmaxJoint_apply, y, Real.exp_add,
        Real.exp_log ((hx_int t ht.1).1 k _), ← Finset.sum_mul, (hx_int t ht.1).2 k, one_mul]
      exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'
    have hy_d_Icc : ∀ t ∈ Icc (0 : ℝ) R,
        HasDerivWithinAt y (qSpaceField G T (y t)) (Icc 0 R) t := by
      intro t ht
      let eSym := (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Σ k : V, Act k ↦ ℝ)).symm.toContinuousLinearMap
      refine eSym.hasFDerivWithinAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_pi.mpr fun ⟨k, i⟩ ↦ ?_) (mapsTo_univ _ _)
      have hlog_d : HasDerivWithinAt (fun s ↦ Real.log (x s ⟨k, i⟩))
          (qldField G T (x t) ⟨k, i⟩ / x t ⟨k, i⟩) (Icc 0 R) t :=
        ((hasDerivAt_coord (hx_deriv t ht.1) ⟨k, i⟩).log
          ((hx_int t ht.1).1 k i).ne').hasDerivWithinAt
      convert hlog_d.add (hck_deriv k t ht) using 1
      dsimp only [qSpaceField, WithLp.ofLp_toLp, y, hk]
      rw [hsoft_y t ht, qldField_apply, mul_div_cancel_left₀ _ ((hx_int t ht.1).1 k i).ne']
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hx_int t ht.1).2 k, one_mul]
      ring
    have hlip := lipschitzWith_qSpaceField G T
    have hy_eq := ODE_solution_unique
      (fun _ ↦ hlip)
      (HasDerivWithinAt.continuousOn hy_d_Icc)
      (fun t ht ↦ (hy_d_Icc t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset
          (inter_mem (self_mem_nhdsWithin (s := Ici t))
            (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)))
          fun s (hs : s ∈ Ici t ∩ Iio R) ↦ ⟨ht.1.trans hs.1, hs.2.le⟩))
      (ODE.continuous_globalSolution_apply (qSpaceField G T) hlip y₀).continuousOn
      (fun t _ ↦ (ODE.hasDerivAt_globalSolution (qSpaceField G T) hlip y₀ t).hasDerivWithinAt)
      (hy0.trans (ODE.globalSolution_zero (qSpaceField G T) hlip y₀).symm)
    rw [← hsoft_y R ⟨hR_pos.le, le_rfl⟩, hy_eq ⟨hR_pos.le, le_rfl⟩]
    rfl

/-- **Forward uniqueness on `[0, ∞)`**: any two interior-simplex trajectories of `qldField G T`
with the same initial state `x₁ 0 = x₂ 0` coincide at all nonnegative times `t ≥ 0`. -/
theorem qld_trajectory_unique_on_Ici {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ)
    {x₁ x₂ : ℝ → JointSpace V Act}
    (hx₁_int : ∀ t ≥ (0 : ℝ), x₁ t ∈ interiorSimplex V Act)
    (hx₁_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x₁ (qldField G T (x₁ t)) t)
    (hx₂_int : ∀ t ≥ (0 : ℝ), x₂ t ∈ interiorSimplex V Act)
    (hx₂_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x₂ (qldField G T (x₂ t)) t)
    (h0 : x₁ 0 = x₂ 0) :
    EqOn x₁ x₂ (Ici (0 : ℝ)) := by
  have h1 := eqOn_qldTrajectory_of_hasDerivAt G T (hx₁_int 0 le_rfl) rfl hx₁_int hx₁_deriv
  have h2 := eqOn_qldTrajectory_of_hasDerivAt G T (hx₁_int 0 le_rfl) h0.symm hx₂_int hx₂_deriv
  exact fun t ht ↦ (h1 ht).trans (h2 ht).symm

/-- **Unconditional Lyapunov stability** of `qldTrajectory` from initial states
`x₀ ∈ interiorSimplex V Act` whenever `regPseudoGrad G T` is strongly monotone. -/
theorem qldTrajectory_lyapunovStable_of_stronglyMonotone_reg {V : Type*} [Fintype V]
    {Act : V → Type*} [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {α : ℝ}
    (hT : ∀ k, 0 < T k) (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act) α
      (regPseudoGrad G T))
    {xStar : JointSpace V Act} (hxStar : IsQRE G T xStar) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ interiorSimplex V Act,
      ‖x₀ - xStar‖ < δ →
      ∀ t ≥ (0 : ℝ), ‖qldTrajectory G T x₀ t - xStar‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hstab⟩ :=
    qld_lyapunovStable_of_stronglyMonotone_reg hT hα hstrong hxStar ε hε
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hdist t ht ↦ ?_⟩
  refine hstab (qldTrajectory G T x₀)
    (fun s _ ↦ qldTrajectory_mem_interiorSimplex G T hx₀ s)
    (fun s _ ↦ hasDerivAt_qldTrajectory G T hx₀ s) ?_ t ht
  rwa [qldTrajectory_zero G T hx₀]

/-- **Unconditional global attractivity** of `qldTrajectory G T x₀` starting from any initial
state `x₀ ∈ interiorSimplex V Act` whenever `regPseudoGrad G T` is strongly monotone. -/
theorem qldTrajectory_tendsto_isQRE_of_stronglyMonotone_reg {V : Type*} [Fintype V]
    {Act : V → Type*} [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {α : ℝ}
    (hT : ∀ k, 0 < T k) (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act) α
      (regPseudoGrad G T))
    {xStar : JointSpace V Act} (hxStar : IsQRE G T xStar)
    {x₀ : JointSpace V Act} (hx₀ : x₀ ∈ interiorSimplex V Act) :
    Tendsto (qldTrajectory G T x₀) atTop (𝓝 xStar) :=
  qld_tendsto_isQRE_of_stronglyMonotone_reg hT hα hstrong hxStar
    (fun t _ ↦ qldTrajectory_mem_interiorSimplex G T hx₀ t)
    (fun t _ ↦ hasDerivAt_qldTrajectory G T hx₀ t)

/-- **Unconditional trajectory existence and convergence** from any initial state
`x₀ ∈ interiorSimplex V Act` whenever `regPseudoGrad G T` is strongly monotone. -/
theorem qld_exists_tendsto_isQRE_of_stronglyMonotone_reg {V : Type*} [Fintype V]
    {Act : V → Type*} [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {α : ℝ}
    (hT : ∀ k, 0 < T k) (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act) α
      (regPseudoGrad G T))
    {xStar : JointSpace V Act} (hxStar : IsQRE G T xStar)
    {x₀ : JointSpace V Act} (hx₀ : x₀ ∈ interiorSimplex V Act) :
    ∃ x : ℝ → JointSpace V Act, x 0 = x₀ ∧
      (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) ∧
      Tendsto x atTop (𝓝 xStar) :=
  ⟨qldTrajectory G T x₀, qldTrajectory_zero G T hx₀,
    fun t _ ↦ qldTrajectory_mem_interiorSimplex G T hx₀ t,
    fun t _ ↦ hasDerivAt_qldTrajectory G T hx₀ t,
    qldTrajectory_tendsto_isQRE_of_stronglyMonotone_reg hT hα hstrong hxStar hx₀⟩

/-- **Unconditional global asymptotic stability in monotone network polymatrix games**: if `G`
is a monotone network polymatrix game (`IsMonotoneGame G`) and
`∀ k, 0 < T k`, then `G` admits a unique logit QRE `xStar`, `qldTrajectory G T` is Lyapunov stable
around `xStar`, and for every initial condition `x₀ ∈ interiorSimplex V Act`, a global
forward-invariant interior QLD trajectory starting at `x₀` exists, is unique on `[0, ∞)`, and
converges to `xStar` as $t \to +\infty$. -/
theorem qld_global_convergence_of_isMonotoneGame {V : Type*} [Fintype V] [Nonempty V]
    {Act : V → Type*} [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} (hT : ∀ k, 0 < T k)
    (hmono : IsMonotoneGame G) :
    ∃! xStar : JointSpace V Act, IsQRE G T xStar ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ interiorSimplex V Act,
        ‖x₀ - xStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖qldTrajectory G T x₀ t - xStar‖ < ε) ∧
      (∀ x₀ ∈ interiorSimplex V Act,
        ∃ x : ℝ → JointSpace V Act, x 0 = x₀ ∧
          (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V Act) ∧
          (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) ∧
          Tendsto x atTop (𝓝 xStar)) := by
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_isQRE_of_isMonotoneGame hT hmono
  have hα : 0 < Finset.univ.inf' Finset.univ_nonempty T :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hT k
  have hstrong := isStronglyMonotoneOperatorOn_regPseudoGrad_of_isMonotoneGame hT hmono
  refine ⟨xStar, ⟨hxStar,
    qldTrajectory_lyapunovStable_of_stronglyMonotone_reg hT hα hstrong hxStar,
    fun x₀ hx₀ ↦ qld_exists_tendsto_isQRE_of_stronglyMonotone_reg hT hα hstrong hxStar hx₀⟩,
    fun y hy ↦ huniq y hy.1⟩

end GlobalTrajectoryExistence

end Papers.arxiv_2503_10186
