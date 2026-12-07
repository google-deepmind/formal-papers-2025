module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathilde Gaillard, Ulysse Herbach,
   "Efficient stochastic simulation of gene regulatory networks using hybrid models of
   transcriptional bursting", arXiv:2507.01922 (v3), https://arxiv.org/abs/2507.01922, DOI:
   https://doi.org/10.1007/978-3-032-01436-8_7. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01922.Model
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Koopman, Jump, and Transition Operators on $C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$

This module constructs the bounded linear Markov contraction operators acting on the Banach space
`ZeroAtInftyContinuousMap (GeneState n) ℝ` of continuous functions vanishing at infinity in
Section 5 (`sec_proof`) of Gaillard and Herbach (`arXiv:2507.01922v3`):

* `koopmanOp`: the deterministic flow (Koopman) operator $K_t f(y, z) = f(\varphi(y, z, t))$,
  together with its contraction bound $\|K_t\| \le 1$, semigroup property $K_{s+t} = K_s \circ K_t$,
  and strong continuity $\lim_{t \to 0^+} \|K_t f - f\|_\infty = 0$.
* `burstShift`, `burstAvg`: the mRNA burst shift $(y, z) \mapsto (y + h e_i, z)$ and its
  exponential average against $\mathcal{E}(b_i)$.
* `jumpOp`: the jump-thinning operator
  $J f(y, z) = f(y, z) + \lambda^{-1} \sum_{i=1}^n k_{\mathrm{on},i}(z) \int_0^\infty
  (f(y + h e_i, z) - f(y, z)) b_i e^{-b_i h}\,dh$.
* `transitionOp`: the discrete-time Markov chain transition operator
  $P f(y, z) = \int_0^\infty K_s J f(y, z) \lambda e^{-\lambda s}\,ds$.

## Source correspondence

* `article_simulation.tex` Section 5 (`sec_proof`, lines 305–345): Banach space
  $C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$, jump operator $J$ (line 333),
  Koopman operator $K_t$ (line 335), and transition operator $P$ (lines 337–344).
* `article_simulation.tex` Section 5 (line 368): uniform convergence $K_t f \to f$ as $t \to 0^+$.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_01922

noncomputable section

namespace BurstyGeneNetwork

variable {n : ℕ} (net : BurstyGeneNetwork n)

/-! ### Koopman Flow Operators `K_t` -/

/-- Underlying `ZeroAtInftyContinuousMap (GeneState n) ℝ` element for
$K_t f(y, z) = f(\varphi(y, z, t))$. -/
def koopmanMap (t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  f.comp (net.flowCocompactMap t)

@[simp]
theorem koopmanMap_apply (t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    net.koopmanMap t f x = f (net.flow x t) := by
  rw [koopmanMap, ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun, Function.comp_apply,
    flowCocompactMap_apply]

theorem norm_koopmanMap_le (t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ‖net.koopmanMap t f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  simp only [ZeroAtInftyContinuousMap.toBCF_apply, koopmanMap_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF (net.flow x t)

/-- Koopman flow operator $K_t : C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})
\toL[\mathbb{R}] C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$ defined by
$(K_t f)(x) = f(\varphi(x, t))$. -/
def koopmanOp (t : ℝ≥0) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ]
      ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  LinearMap.mkContinuous
    (ZeroAtInftyContinuousMap.compLinearMap (net.flowCocompactMap t))
    1
    (fun f ↦ by
      rw [one_mul]
      exact net.norm_koopmanMap_le t f)

@[simp]
theorem koopmanOp_apply (t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    net.koopmanOp t f x = f (net.flow x t) := by
  rw [koopmanOp, LinearMap.mkContinuous_apply]
  exact net.koopmanMap_apply t f x

theorem norm_koopmanOp_le (t : ℝ≥0) : ‖net.koopmanOp t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_koopmanOp_apply_le (t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ‖net.koopmanOp t f‖ ≤ ‖f‖ :=
  net.norm_koopmanMap_le t f

@[simp]
theorem koopmanOp_zero :
    net.koopmanOp 0 =
      ContinuousLinearMap.id ℝ (ZeroAtInftyContinuousMap (GeneState n) ℝ) := by
  ext f x
  simp

theorem koopmanOp_add (s t : ℝ≥0) :
    net.koopmanOp (s + t) = (net.koopmanOp s).comp (net.koopmanOp t) := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, koopmanOp_apply]
  rw [net.flow_add]

theorem koopmanOp_add_apply (s t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    net.koopmanOp (s + t) f = net.koopmanOp s (net.koopmanOp t f) := by
  rw [net.koopmanOp_add, ContinuousLinearMap.comp_apply]

/-- Strong continuity at $0$: $\|K_t f - f\|_\infty \to 0$ as $t \to 0^+$ for every
$f \in C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$. -/
theorem tendsto_koopmanOp_zero (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ net.koopmanOp t f) (𝓝 0) (𝓝 f) := by
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  set ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK_comp, hK_far⟩ := Filter.mem_cocompact.mp
    (Metric.tendsto_nhds.mp (zero_at_infty f) ε' hε')
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : GeneState n)
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hK_ball : K ⊆ Metric.closedBall (0 : GeneState n) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set D : ℝ := max (∑ i, net.d0 i) (∑ i, net.d1 i)
  have hD_nonneg : 0 ≤ D :=
    le_trans (Finset.sum_nonneg fun i _ ↦ (net.d0_pos i).le) (le_max_left _ _)
  set R' : ℝ := Real.exp D * R
  set K' : Set (GeneState n) := Metric.closedBall (0 : GeneState n) R'
  have hK'_comp : IsCompact K' := isCompact_closedBall _ _
  have hIic : IsCompact (Set.Iic (1 : ℝ≥0)) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have huc : UniformContinuousOn (fun p : GeneState n × ℝ≥0 ↦ f (net.flow p.1 p.2))
      (K' ×ˢ Set.Iic (1 : ℝ≥0)) :=
    (hK'_comp.prod hIic).uniformContinuousOn_of_continuous
      ((map_continuous f).comp net.continuous_flow).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ≥0) (lt_min zero_lt_one hδ_pos)] with t ht x
  rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
    abs_of_nonneg t.coe_nonneg, lt_min_iff] at ht
  by_cases hx : x ∈ K'
  · have hp : (x, t) ∈ K' ×ˢ Set.Iic (1 : ℝ≥0) := ⟨hx, NNReal.coe_le_coe.mp ht.1.le⟩
    have hq : (x, (0 : ℝ≥0)) ∈ K' ×ˢ Set.Iic (1 : ℝ≥0) := ⟨hx, zero_le_one⟩
    have hpq : dist (x, t) (x, (0 : ℝ≥0)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, NNReal.dist_eq, NNReal.coe_zero,
        sub_zero, abs_of_nonneg t.coe_nonneg]
      exact ht.2
    have hclose := hδ (x, t) hp (x, (0 : ℝ≥0)) hq hpq
    dsimp only at hclose
    rw [net.flow_zero, dist_comm] at hclose
    rw [koopmanOp_apply]
    dsimp only [ε'] at hclose
    linarith
  · have hx_not_K : x ∉ K := by
      intro hxK
      apply hx
      dsimp only [K']
      rw [Metric.mem_closedBall]
      have h1 : dist x 0 ≤ R := Metric.mem_closedBall.mp (hK_ball hxK)
      have h2 : R ≤ R' := le_mul_of_one_le_left hR_nonneg (Real.one_le_exp hD_nonneg)
      exact h1.trans h2
    have hfx_not_K : net.flow x t ∉ K := by
      intro hfxK
      apply hx
      dsimp only [K']
      rw [Metric.mem_closedBall]
      have hfl : dist (net.flow x t) 0 ≤ R := Metric.mem_closedBall.mp (hK_ball hfxK)
      have hexp : Real.exp (D * (t : ℝ)) ≤ Real.exp D := by
        rw [Real.exp_le_exp]
        nlinarith [t.coe_nonneg]
      calc
        dist x 0 ≤ Real.exp (D * (t : ℝ)) * dist (net.flow x t) 0 :=
          net.dist_le_exp_mul_dist_flow x t
        _ ≤ Real.exp D * R := mul_le_mul hexp hfl dist_nonneg (Real.exp_nonneg _)
    have h1 : dist (f x) 0 < ε' := hK_far hx_not_K
    have h2 : dist (f (net.flow x t)) 0 < ε' := hK_far hfx_not_K
    rw [koopmanOp_apply]
    have htri : dist (f x) (f (net.flow x t)) ≤ dist (f x) 0 + dist 0 (f (net.flow x t)) :=
      dist_triangle (f x) 0 (f (net.flow x t))
    rw [dist_comm 0 (f (net.flow x t))] at htri
    dsimp only [ε'] at h1 h2
    linarith

/-! ### Burst Shift and Jump Operator `J` -/

/-- Instantaneous mRNA burst shift $(y, z) \mapsto (y + h_+ e_i, z)$ in `GeneState n`. -/
def burstShift (i : Fin n) (h : ℝ) (x : GeneState n) : GeneState n :=
  (Function.update x.1 i (x.1 i + h.toNNReal), x.2)

@[simp]
theorem burstShift_fst (i : Fin n) (h : ℝ) (x : GeneState n) :
    (burstShift i h x).1 = Function.update x.1 i (x.1 i + h.toNNReal) := by
  unfold burstShift; rfl

@[simp]
theorem burstShift_snd (i : Fin n) (h : ℝ) (x : GeneState n) :
    (burstShift i h x).2 = x.2 := by
  unfold burstShift; rfl

theorem continuous_burstShift (i : Fin n) (h : ℝ) :
    Continuous (burstShift i h) := by
  refine Continuous.prodMk ?_ continuous_snd
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact ((continuous_apply j).comp continuous_fst).add continuous_const
  · simp only [Function.update_of_ne hj]
    exact (continuous_apply j).comp continuous_fst

theorem measurable_burstShift_right (i : Fin n) (x : GeneState n) :
    Measurable (fun h : ℝ ↦ burstShift i h x) := by
  refine Measurable.prodMk ?_ measurable_const
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact measurable_const.add measurable_real_toNNReal
  · simp only [Function.update_of_ne hj]
    exact measurable_const

theorem dist_le_dist_burstShift (i : Fin n) (h : ℝ) (x : GeneState n) :
    dist x 0 ≤ dist (burstShift i h x) 0 := by
  unfold burstShift
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
  refine ⟨?_, le_max_right _ _⟩
  refine (@dist_pi_le_iff (Fin n) (fun _ ↦ ℝ≥0) _ _ (f := x.1) (g := (0 : Fin n → ℝ≥0)) _
    (dist_nonneg : (0 : ℝ) ≤ dist (burstShift i h x) 0)).mpr fun j ↦ ?_
  have hj_le : dist (x.1 j) (0 : ℝ≥0) ≤ dist ((burstShift i h x).1 j) (0 : ℝ≥0) := by
    rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_zero, sub_zero, sub_zero,
      abs_of_nonneg (x.1 j).coe_nonneg, abs_of_nonneg ((burstShift i h x).1 j).coe_nonneg]
    by_cases hj : j = i <;> simp [hj]
  exact hj_le.trans
    ((dist_le_pi_dist (burstShift i h x).1 (0 : Fin n → ℝ≥0) j).trans
      (le_max_left _ (dist (burstShift i h x).2 (0 : Fin n → ℝ≥0))))

private lemma norm_apply_le_norm (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

/-- Exponentially averaged post-burst expectation
$\int_0^\infty f(y + h e_i, z) b_i e^{-b_i h}\,dh$ expressed via `expMeasure (net.b i)`. -/
def burstAvg (i : Fin n) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    ℝ :=
  ∫ h, f (burstShift i h x) ∂expMeasure (net.b i)

theorem burstAvg_def (i : Fin n) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    net.burstAvg i f x = ∫ h, f (burstShift i h x) ∂expMeasure (net.b i) := by
  unfold burstAvg
  rfl

theorem burstAvg_eq_integral_Ioi (i : Fin n) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    net.burstAvg i f x =
      ∫ h in Ioi (0 : ℝ),
        (net.b i * Real.exp (-(net.b i * h))) * f (burstShift i h x) := by
  rw [burstAvg, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (net.b_pos i)]
  rfl

theorem norm_burstAvg_le (i : Fin n) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    ‖net.burstAvg i f x‖ ≤ ‖f‖ := by
  have : IsProbabilityMeasure (expMeasure (net.b i)) :=
    isProbabilityMeasure_expMeasure (net.b_pos i)
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun h ↦ norm_apply_le_norm f _)).trans (by simp)

theorem continuous_burstAvg (i : Fin n) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Continuous (net.burstAvg i f) := by
  have : IsProbabilityMeasure (expMeasure (net.b i)) :=
    isProbabilityMeasure_expMeasure (net.b_pos i)
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
    (fun x ↦ ((map_continuous f).measurable.comp
      (measurable_burstShift_right i x)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun h ↦ norm_apply_le_norm f _)
    (integrable_const ‖f‖)
    (ae_of_all _ fun h ↦ (map_continuous f).comp (continuous_burstShift i h))

theorem tendsto_burstAvg_cocompact (i : Fin n) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Tendsto (net.burstAvg i f) (cocompact (GeneState n)) (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure (net.b i)) :=
    isProbabilityMeasure_expMeasure (net.b_pos i)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK_comp, hK_far⟩ := Filter.mem_cocompact.mp
    (Metric.tendsto_nhds.mp (zero_at_infty f) (ε / 2) (half_pos hε))
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : GeneState n)
  set R : ℝ := max R₀ 0
  have hK_ball : K ⊆ Metric.closedBall (0 : GeneState n) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : GeneState n) R,
    isCompact_closedBall _ _, fun x hx ↦ ?_⟩
  have hbound : ‖net.burstAvg i f x‖ ≤ ε / 2 := by
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) (ae_of_all _ fun h ↦ ?_)).trans
      (by simp)
    have hshift : burstShift i h x ∉ K := by
      intro hmem
      apply hx
      rw [Metric.mem_closedBall]
      exact (dist_le_dist_burstShift i h x).trans (Metric.mem_closedBall.mp (hK_ball hmem))
    have hfar := hK_far hshift
    rw [Set.mem_ofPred_eq, dist_zero_right] at hfar
    exact hfar.le
  rw [Set.mem_ofPred_eq, dist_zero_right]
  exact hbound.trans_lt (half_lt_self hε)

/-- Pointwise definition of the jump-thinning operator
$J f(y, z) = p_0(z) f(y, z) + \sum_{i=1}^n p_i(z) \int_0^\infty f(y + h e_i, z) b_i e^{-b_i h}\,dh$.
-/
def jumpFun (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) : ℝ :=
  net.jumpProb x.2 none * f x +
    ∑ i : Fin n, net.jumpProb x.2 (some i) * net.burstAvg i f x

theorem jumpFun_def (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    net.jumpFun f x =
      net.jumpProb x.2 none * f x +
        ∑ i : Fin n, net.jumpProb x.2 (some i) * net.burstAvg i f x := by
  unfold jumpFun
  rfl

theorem jumpFun_eq_generator_form (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    net.jumpFun f x =
      f x + (1 / net.rateBound) *
        ∑ i : Fin n, net.kOn i x.2 *
          ∫ h, (f (burstShift i h x) - f x) ∂expMeasure (net.b i) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (net.b i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (net.b_pos i)
  have hint_sub : ∀ i : Fin n,
      ∫ h, (f (burstShift i h x) - f x) ∂expMeasure (net.b i) =
        net.burstAvg i f x - f x := by
    intro i
    have hint1 : Integrable (fun h ↦ f (burstShift i h x)) (expMeasure (net.b i)) :=
      Integrable.of_bound
        ((map_continuous f).measurable.comp
          (measurable_burstShift_right i x)).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun h ↦ norm_apply_le_norm f _)
    rw [integral_sub hint1 (integrable_const (f x)), burstAvg]
    simp
  simp only [jumpFun, jumpProb_none, jumpProb_some, totalKOn_def, hint_sub,
    div_eq_mul_inv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_assoc]
  have hsum :
      ∑ j : Fin n, net.kOn j x.2 * (net.rateBound⁻¹ * net.burstAvg j f x) =
        net.rateBound⁻¹ * ∑ j : Fin n, net.kOn j x.2 * net.burstAvg j f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- `ZeroAtInftyContinuousMap (GeneState n) ℝ` element for `net.jumpFun f`. -/
def jumpMap (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ where
  toFun := net.jumpFun f
  continuous_toFun := by
    unfold jumpFun
    refine (((net.continuous_jumpProb none).comp continuous_snd).mul (map_continuous f)).add ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((net.continuous_jumpProb (some a)).comp continuous_snd).mul
        (net.continuous_burstAvg a f)).add ih
  zero_at_infty' := by
    unfold jumpFun
    have h0 : Tendsto (fun x : GeneState n ↦ net.jumpProb x.2 none * f x)
        (cocompact (GeneState n)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
        (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (net.jumpProb_nonneg x.2 none)]
      have hp_le : net.jumpProb x.2 none ≤ 1 := by
        rw [jumpProb_none, sub_le_self_iff]
        exact div_nonneg (net.totalKOn_nonneg x.2) net.rateBound_pos.le
      exact mul_le_of_le_one_left (abs_nonneg _) hp_le
    have hterm : ∀ i : Fin n,
        Tendsto (fun x : GeneState n ↦ net.jumpProb x.2 (some i) * net.burstAvg i f x)
          (cocompact (GeneState n)) (𝓝 0) := by
      intro i
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
        (tendsto_zero_iff_norm_tendsto_zero.mp (net.tendsto_burstAvg_cocompact i f))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (net.jumpProb_nonneg x.2 (some i))]
      have hp_le : net.jumpProb x.2 (some i) ≤ 1 := by
        rw [jumpProb_some]
        exact (div_le_one net.rateBound_pos).mpr
          ((Finset.single_le_sum (fun j _ ↦ net.kOn_nonneg j x.2) (Finset.mem_univ i)).trans
            (net.sum_kOn_le_rateBound x.2))
      exact mul_le_of_le_one_left (abs_nonneg _) hp_le
    have hsum : Tendsto
        (fun x : GeneState n ↦ ∑ i : Fin n, net.jumpProb x.2 (some i) * net.burstAvg i f x)
        (cocompact (GeneState n)) (𝓝 0) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa using (hterm a).add ih
    simpa using h0.add hsum

@[simp]
theorem jumpMap_apply (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    net.jumpMap f x = net.jumpFun f x := by
  unfold jumpMap; rfl

theorem norm_jumpMap_le (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ‖net.jumpMap f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  simp only [ZeroAtInftyContinuousMap.toBCF_apply, jumpMap_apply, jumpFun]
  have hfx : |f x| ≤ ‖f‖ := norm_apply_le_norm f x
  have hsum_abs :
      |∑ i : Fin n, net.jumpProb x.2 (some i) * net.burstAvg i f x| ≤
        ∑ i : Fin n, |net.jumpProb x.2 (some i) * net.burstAvg i f x| :=
    Finset.abs_sum_le_sum_abs _ _
  calc
    |net.jumpProb x.2 none * f x + ∑ i : Fin n, net.jumpProb x.2 (some i) * net.burstAvg i f x|
      ≤ |net.jumpProb x.2 none * f x| +
          |∑ i : Fin n, net.jumpProb x.2 (some i) * net.burstAvg i f x| := abs_add_le _ _
    _ ≤ |net.jumpProb x.2 none * f x| +
          ∑ i : Fin n, |net.jumpProb x.2 (some i) * net.burstAvg i f x| :=
        add_le_add_right hsum_abs _
    _ = net.jumpProb x.2 none * |f x| +
          ∑ i : Fin n, net.jumpProb x.2 (some i) * ‖net.burstAvg i f x‖ := by
        simp only [abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (net.jumpProb_nonneg x.2 none),
          abs_of_nonneg (net.jumpProb_nonneg x.2 (some _))]
    _ ≤ net.jumpProb x.2 none * ‖f‖ + ∑ i : Fin n, net.jumpProb x.2 (some i) * ‖f‖ := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hfx (net.jumpProb_nonneg x.2 none))
          (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (net.norm_burstAvg_le i f x)
              (net.jumpProb_nonneg x.2 (some i)))
    _ = (∑ opt : Option (Fin n), net.jumpProb x.2 opt) * ‖f‖ := by
        rw [Fintype.sum_option, add_mul, Finset.sum_mul]
    _ = ‖f‖ := by
        rw [net.sum_jumpProb_eq_one, one_mul]

/-- Jump-thinning Markov operator
$J : C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R}) \toL[\mathbb{R}]
C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$. -/
def jumpOp :
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ]
      ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  LinearMap.mkContinuous
    { toFun := net.jumpMap
      map_add' := fun f g ↦ by
        ext x
        simp only [add_apply, jumpMap_apply, jumpFun, burstAvg]
        have : ∀ i, IsProbabilityMeasure (expMeasure (net.b i)) :=
          fun i ↦ isProbabilityMeasure_expMeasure (net.b_pos i)
        have hint : ∀ i : Fin n,
            ∫ h, (f (burstShift i h x) + g (burstShift i h x)) ∂expMeasure (net.b i) =
              (∫ h, f (burstShift i h x) ∂expMeasure (net.b i)) +
                ∫ h, g (burstShift i h x) ∂expMeasure (net.b i) := by
          intro i
          refine integral_add ?_ ?_
          · exact Integrable.of_bound
              ((map_continuous f).measurable.comp
                (measurable_burstShift_right i x)).aestronglyMeasurable
              ‖f‖ (ae_of_all _ fun h ↦ norm_apply_le_norm f _)
          · exact Integrable.of_bound
              ((map_continuous g).measurable.comp
                (measurable_burstShift_right i x)).aestronglyMeasurable
              ‖g‖ (ae_of_all _ fun h ↦ norm_apply_le_norm g _)
        simp only [hint, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c f ↦ by
        ext x
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
          jumpMap_apply, jumpFun, burstAvg, integral_const_mul]
        simp only [mul_left_comm, ← Finset.mul_sum]
        ring }
    1
    (fun f ↦ by
      rw [one_mul]
      exact net.norm_jumpMap_le f)

@[simp]
theorem jumpOp_apply (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    net.jumpOp f x = net.jumpFun f x := by
  rw [jumpOp, LinearMap.mkContinuous_apply]
  rfl

theorem norm_jumpOp_le : ‖net.jumpOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_jumpOp_apply_le (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ‖net.jumpOp f‖ ≤ ‖f‖ :=
  net.norm_jumpMap_le f

theorem jumpOp_apply_eq_integral_Ioi (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    net.jumpOp f x =
      f x + (1 / net.rateBound) *
        ∑ i : Fin n, net.kOn i x.2 *
          ∫ h in Ioi (0 : ℝ),
            (f (burstShift i h x) - f x) * (net.b i * Real.exp (-(net.b i * h))) := by
  rw [jumpOp_apply, net.jumpFun_eq_generator_form]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (net.b_pos i)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-! ### Discrete-Time Markov Chain Transition Operator `P` -/

/-- Pointwise formula $P f(x) = \int_0^\infty (K_s J f)(x) \lambda e^{-\lambda s}\,ds$
for the transition operator of the embedded chain $(Y_k, Z_k)_{k \ge 0}$. -/
def transitionFun (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) : ℝ :=
  ∫ s, net.koopmanOp s.toNNReal (net.jumpOp f) x ∂expMeasure net.rateBound

theorem transitionFun_def (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    net.transitionFun f x =
      ∫ s, net.koopmanOp s.toNNReal (net.jumpOp f) x ∂expMeasure net.rateBound := by
  unfold transitionFun
  rfl

theorem transitionFun_eq_integral_Ioi (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    net.transitionFun f x =
      ∫ s in Ioi (0 : ℝ),
        (net.rateBound * Real.exp (-(net.rateBound * s))) *
          net.koopmanOp s.toNNReal (net.jumpOp f) x := by
  rw [transitionFun, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi net.rateBound_pos]
  rfl

theorem norm_transitionFun_le (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    ‖net.transitionFun f x‖ ≤ ‖f‖ := by
  have : IsProbabilityMeasure (expMeasure net.rateBound) :=
    isProbabilityMeasure_expMeasure net.rateBound_pos
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖) (ae_of_all _ fun s ↦ ?_)).trans
    (by simp)
  exact (norm_apply_le_norm (net.jumpOp f) _).trans (net.norm_jumpOp_apply_le f)

private lemma measurable_koopman_apply_real (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) :
    Measurable (fun s : ℝ ↦ net.koopmanOp s.toNNReal f x) := by
  have heq : (fun s : ℝ ↦ net.koopmanOp s.toNNReal f x) =
      fun s : ℝ ↦ f (net.flow (x, s.toNNReal).1 (x, s.toNNReal).2) := by
    funext s
    simp [koopmanOp_apply]
  rw [heq]
  exact (map_continuous f).measurable.comp
    (net.continuous_flow.measurable.comp (measurable_const.prodMk measurable_real_toNNReal))

/-- `ZeroAtInftyContinuousMap (GeneState n) ℝ` element for `net.transitionFun f`. -/
def transitionMap (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ where
  toFun := net.transitionFun f
  continuous_toFun := by
    have : IsProbabilityMeasure (expMeasure net.rateBound) :=
      isProbabilityMeasure_expMeasure net.rateBound_pos
    refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun x ↦ (net.measurable_koopman_apply_real (net.jumpOp f) x).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun s ↦
        (norm_apply_le_norm (net.jumpOp f) _).trans (net.norm_jumpOp_apply_le f))
      (integrable_const ‖f‖)
      (ae_of_all _ fun s ↦ by
        have hcont : Continuous (fun x : GeneState n ↦ (net.jumpOp f) (net.flow x s.toNNReal)) :=
          (map_continuous (net.jumpOp f)).comp (net.continuous_flow_left s.toNNReal)
        simpa only [koopmanOp_apply] using hcont)
  zero_at_infty' := by
    have : IsProbabilityMeasure (expMeasure net.rateBound) :=
      isProbabilityMeasure_expMeasure net.rateBound_pos
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hf : ‖f‖ = 0
    · refine Filter.mem_cocompact.mpr ⟨∅, isCompact_empty, fun x _ ↦ ?_⟩
      rw [Set.mem_ofPred_eq, dist_zero_right]
      have h0 : ‖net.transitionFun f x‖ ≤ 0 := by simpa [hf] using net.norm_transitionFun_le f x
      exact h0.trans_lt hε
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
      obtain ⟨K, hK_comp, hK_far⟩ := Filter.mem_cocompact.mp
        (Metric.tendsto_nhds.mp (zero_at_infty (net.jumpOp f)) (ε / 3) (by positivity))
      obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : GeneState n)
      set R : ℝ := max R₀ 0
      have hK_ball : K ⊆ Metric.closedBall (0 : GeneState n) R :=
        hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
      obtain ⟨T, hT_pos, hT_exp⟩ :
          ∃ T : ℝ, 0 < T ∧ Real.exp (-net.rateBound * T) * ‖f‖ < ε / 3 := by
        obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
          ((Real.tendsto_exp_atBot.comp
            (Filter.tendsto_id.const_mul_atTop_of_neg
              (neg_lt_zero.mpr net.rateBound_pos))).eventually
            (Metric.ball_mem_nhds 0 (div_pos (by positivity : 0 < ε / 3) hf_pos)))
        refine ⟨max T₀ 1, by positivity, ?_⟩
        have h1 := hT₀ (max T₀ 1) (le_max_left _ _)
        simp only [Function.comp_apply, id_eq, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_nonneg _)] at h1
        exact (mul_lt_mul_of_pos_right h1 hf_pos).trans_eq (div_mul_cancel₀ _ hf)
      set D : ℝ := max (∑ i, net.d0 i) (∑ i, net.d1 i)
      have hD_nonneg : 0 ≤ D :=
        le_trans (Finset.sum_nonneg fun i _ ↦ (net.d0_pos i).le) (le_max_left _ _)
      set R' : ℝ := Real.exp (D * T) * R
      refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : GeneState n) R',
        isCompact_closedBall _ _, fun x hx ↦ ?_⟩
      set μ := expMeasure net.rateBound
      set g : ℝ → ℝ := fun s ↦ net.koopmanOp s.toNNReal (net.jumpOp f) x
      have hg_int : Integrable g μ :=
        Integrable.of_bound
          (net.measurable_koopman_apply_real (net.jumpOp f) x).aestronglyMeasurable
          ‖f‖ (ae_of_all _ fun s ↦
            (norm_apply_le_norm (net.jumpOp f) _).trans (net.norm_jumpOp_apply_le f))
      have hsplit : ∫ s, g s ∂μ = (∫ s in Iic T, g s ∂μ) + (∫ s in Ioi T, g s ∂μ) := by
        have h := integral_add_compl (measurableSet_Iic (a := T)) hg_int
        rw [Set.compl_Iic] at h
        exact h.symm
      have h1 : ‖∫ s in Iic T, g s ∂μ‖ ≤ ε / 3 := by
        refine (norm_setIntegral_le_of_norm_le_const (C := ε / 3) (by simp) fun s hs ↦ ?_).trans ?_
        · have hnotK : net.flow x s.toNNReal ∉ K := by
            intro hmem
            apply hx
            rw [Metric.mem_closedBall]
            have fl : dist (net.flow x s.toNNReal) 0 ≤ R := Metric.mem_closedBall.mp (hK_ball hmem)
            have hs_le : (s.toNNReal : ℝ) ≤ T := max_le hs hT_pos.le
            have hexp : Real.exp (D * (s.toNNReal : ℝ)) ≤ Real.exp (D * T) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hD_nonneg)
            calc
              dist x 0 ≤ Real.exp (D * (s.toNNReal : ℝ)) * dist (net.flow x s.toNNReal) 0 :=
                net.dist_le_exp_mul_dist_flow x s.toNNReal
              _ ≤ Real.exp (D * T) * R := mul_le_mul hexp fl dist_nonneg (Real.exp_nonneg _)
          have hfar := hK_far hnotK
          rw [Set.mem_ofPred_eq, dist_zero_right] at hfar
          dsimp only [g]
          rw [koopmanOp_apply]
          exact hfar.le
        · have hμ_le : μ.real (Iic T) ≤ 1 := by
            rw [Measure.real]
            exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          exact mul_le_of_le_one_right (by positivity) hμ_le
      have h2 : ‖∫ s in Ioi T, g s ∂μ‖ ≤ ε / 3 := by
        refine (norm_setIntegral_le_of_norm_le_const (by simp) fun s _ ↦
          (norm_apply_le_norm (net.jumpOp f) _).trans (net.norm_jumpOp_apply_le f)).trans ?_
        rw [Measure.real, TauCeti.Probability.measure_Ioi_expMeasure net.rateBound_pos T,
          ite_eq_left hT_pos.le, ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm, ← neg_mul]
        exact hT_exp.le
      rw [Set.mem_ofPred_eq, dist_zero_right, transitionFun, hsplit]
      calc
        ‖(∫ s in Iic T, g s ∂μ) + (∫ s in Ioi T, g s ∂μ)‖
          ≤ ‖∫ s in Iic T, g s ∂μ‖ + ‖∫ s in Ioi T, g s ∂μ‖ := norm_add_le _ _
        _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
        _ < ε := by linarith

@[simp]
theorem transitionMap_apply (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    net.transitionMap f x = net.transitionFun f x := by
  unfold transitionMap; rfl

/-- Embedded Markov chain transition operator
$P : C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R}) \toL[\mathbb{R}]
C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$. -/
def transitionOp :
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ]
      ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  LinearMap.mkContinuous
    { toFun := net.transitionMap
      map_add' := fun f g ↦ by
        ext x
        have : IsProbabilityMeasure (expMeasure net.rateBound) :=
          isProbabilityMeasure_expMeasure net.rateBound_pos
        simp only [add_apply, transitionMap_apply, transitionFun, map_add]
        refine integral_add ?_ ?_
        · exact Integrable.of_bound
            (net.measurable_koopman_apply_real (net.jumpOp f) x).aestronglyMeasurable
            ‖f‖ (ae_of_all _ fun s ↦
              (norm_apply_le_norm (net.jumpOp f) _).trans (net.norm_jumpOp_apply_le f))
        · exact Integrable.of_bound
            (net.measurable_koopman_apply_real (net.jumpOp g) x).aestronglyMeasurable
            ‖g‖ (ae_of_all _ fun s ↦
              (norm_apply_le_norm (net.jumpOp g) _).trans (net.norm_jumpOp_apply_le g))
      map_smul' := fun c f ↦ by
        ext x
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, transitionMap_apply,
          transitionFun, map_smul, integral_const_mul] }
    1
    (fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      exact net.norm_transitionFun_le f x)

@[simp]
theorem transitionOp_apply (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (x : GeneState n) :
    net.transitionOp f x = net.transitionFun f x := by
  rw [transitionOp, LinearMap.mkContinuous_apply]
  rfl

theorem norm_transitionOp_le : ‖net.transitionOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_transitionOp_apply_le (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ‖net.transitionOp f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  exact net.norm_transitionFun_le f x

end BurstyGeneNetwork

end

end Papers.arxiv_2507_01922
