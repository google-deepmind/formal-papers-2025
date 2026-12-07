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

public import Papers.arxiv_2507_01922.Semigroup
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Infinitesimal Generator of the Bursty Gene Regulatory PDMP

This module formalizes the infinitesimal generator $L$ (`eq_generator`, lines 182–187) and the
generator identification of Theorem 1 (`sec_proof`, lines 322–324 and 365–373) in Gaillard and
Herbach (`arXiv:2507.01922v3`):

* `RealGeneState`, `toRealState`, `driftVec`: ambient Euclidean space
  $\mathbb{R}^n \times \mathbb{R}^n$, canonical embedding of $\mathbb{R}_+^n \times \mathbb{R}_+^n$,
  and the deterministic ODE drift vector field
  $F(y, z) = ((-d_{0,i} y_i)_{i=1}^n, (s_{1,i} y_i - d_{1,i} z_i)_{i=1}^n)$.
* `IsSmoothTestFun`, `burstyGenerator`, `burstyGenerator_apply`, `burstyGenerator_congr_ext`:
  smooth $C^1$ test functions whose first derivatives decay faster than $(1 + \|(y, z)\|)^{-1}$ at
  infinity, extension-independence of the generator on $\mathbb{R}_+^n \times \mathbb{R}_+^n$, and
  the infinitesimal generator
  $$L f(y, z) = \sum_{i=1}^n \left[ -d_{0,i} y_i \frac{\partial f}{\partial y_i}(y, z)
    + (s_{1,i} y_i - d_{1,i} z_i) \frac{\partial f}{\partial z_i}(y, z)
    + k_{\mathrm{on},i}(z) \int_0^{+\infty} (f(y + h e_i, z) - f(y, z)) b_i e^{-b_i h}\,dh \right]$$
  as an element of `ZeroAtInftyContinuousMap (GeneState n) ℝ`.
* `tendsto_koopman_quot`, `tendsto_avg_koopman_jump_koopman`,
  `tendsto_semigroupOp_quot_iff_koopman`, `pdmpSemigroup_domain_eq_koopmanSemigroup_domain`,
  `pdmpSemigroup_generator_eq_koopman_add`:
  uniform difference-quotient and jump-average limits in Section 5 (line 368) and exact full-domain
  characterization $\mathcal{D}(\mathcal{A}) = \mathcal{D}(\mathcal{A}_K)$,
  $\mathcal{A} f = \mathcal{A}_K f + \lambda (J f - f)$ for all
  $f \in C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$.
* `mem_pdmpSemigroup_domain`, `mem_pdmpSemigroup_domain_of_isSmoothTestFun`,
  `pdmpSemigroup_generator_eq`, `pdmpSemigroup_eq_of_generator_eq`: Theorem 1 (lines 322–324 and
  372–373), proving that every smooth test function $f$ lies in the domain of the generator of
  `net.pdmpSemigroup` with $\mathcal{A} f = L f$, and that `net.pdmpSemigroup` is uniquely
  determined by its generator.
* `gaussianTestFun`, `toggleSwitch_generator_witness`: joint non-vacuity witness on
  `toggleSwitchNetwork` ($n = 2$).

## Source correspondence

* `article_simulation.tex` Section 2 (`eq_generator`, lines 182–187): infinitesimal generator $L$.
* `article_simulation.tex` Section 5 (`sec_proof`, lines 322–324, 365–373): Theorem 1,
  uniform convergence proof for $(T(t) f - f) / t \to L f$, and characterization of $(T(t))_{t \ge
  0}$
  by its infinitesimal generator.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_01922

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

/-- Ambient Euclidean state space $\mathbb{R}^n \times \mathbb{R}^n$. -/
abbrev RealGeneState (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ)

/-- Canonical embedding $\mathbb{R}_+^n \times \mathbb{R}_+^n \hookrightarrow
\mathbb{R}^n \times \mathbb{R}^n$. -/
def toRealState {n : ℕ} (x : GeneState n) : RealGeneState n :=
  (fun i ↦ (x.1 i : ℝ), fun i ↦ (x.2 i : ℝ))

@[simp]
theorem toRealState_fst_apply {n : ℕ} (x : GeneState n) (i : Fin n) :
    (toRealState x).1 i = (x.1 i : ℝ) := by
  unfold toRealState; rfl

@[simp]
theorem toRealState_snd_apply {n : ℕ} (x : GeneState n) (i : Fin n) :
    (toRealState x).2 i = (x.2 i : ℝ) := by
  unfold toRealState; rfl

theorem isometry_toRealState (n : ℕ) : Isometry (toRealState (n := n)) := by
  intro x₁ x₂
  rw [Prod.edist_eq, Prod.edist_eq]
  congr 1

theorem continuous_toRealState (n : ℕ) : Continuous (toRealState (n := n)) :=
  (isometry_toRealState n).continuous

theorem norm_toRealState_eq_dist {n : ℕ} (x : GeneState n) :
    ‖toRealState x‖ = dist x 0 := by
  have h0 : toRealState (0 : GeneState n) = 0 := by
    ext i <;> rfl
  rw [← dist_zero_right, ← h0, (isometry_toRealState n).dist_eq x 0]

theorem tendsto_toRealState_cocompact (n : ℕ) :
    Tendsto (toRealState (n := n)) (cocompact (GeneState n)) (cocompact (RealGeneState n)) := by
  rw [tendsto_def]
  intro S hS
  obtain ⟨K, hK_comp, hKS⟩ := Filter.mem_cocompact.mp hS
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : RealGeneState n)
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : GeneState n) R,
    isCompact_closedBall _ _, fun x hx ↦ hKS ?_⟩
  intro hxK
  apply hx
  rw [Metric.mem_closedBall, ← norm_toRealState_eq_dist, ← dist_zero_right]
  exact Metric.mem_closedBall.mp (hR hxK)

/-- Regularity predicate for smooth test functions $f \in C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n)$
admitting a $C^1$ extension to $\mathbb{R}^n \times \mathbb{R}^n$ whose gradient decays faster
than $(1 + \|p\|)^{-1}$ at infinity. -/
def IsSmoothTestFun {n : ℕ} (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) : Prop :=
  ∃ fExt : RealGeneState n → ℝ,
    ContDiff ℝ 1 fExt ∧
    (∀ x : GeneState n, fExt (toRealState x) = f x) ∧
    Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)

/-- Two $C^1$ functions on $\mathbb{R}^n \times \mathbb{R}^n$ that agree on the nonnegative
orthant $\mathbb{R}_+^n \times \mathbb{R}_+^n$ have identical Fréchet derivatives at every point
of $\mathbb{R}_+^n \times \mathbb{R}_+^n$. -/
theorem fderiv_eq_of_eq_on_toRealState {n : ℕ} {fExt₁ fExt₂ : RealGeneState n → ℝ}
    (hf₁ : ContDiff ℝ 1 fExt₁) (hf₂ : ContDiff ℝ 1 fExt₂)
    (heq : ∀ x : GeneState n, fExt₁ (toRealState x) = fExt₂ (toRealState x))
    (x : GeneState n) :
    fderiv ℝ fExt₁ (toRealState x) = fderiv ℝ fExt₂ (toRealState x) := by
  let U : Set (RealGeneState n) :=
    {p : RealGeneState n | (∀ i : Fin n, 0 < p.1 i) ∧ (∀ i : Fin n, 0 < p.2 i)}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : RealGeneState n | ∀ i : Fin n, 0 < p.1 i} := by
      have hset :
          {p : RealGeneState n | ∀ i : Fin n, 0 < p.1 i} =
            ⋂ i : Fin n, {p : RealGeneState n | 0 < p.1 i} := by
        ext p; simp
      rw [hset]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioi.preimage ((continuous_apply i).comp continuous_fst)
    have h2 : IsOpen {p : RealGeneState n | ∀ i : Fin n, 0 < p.2 i} := by
      have hset :
          {p : RealGeneState n | ∀ i : Fin n, 0 < p.2 i} =
            ⋂ i : Fin n, {p : RealGeneState n | 0 < p.2 i} := by
        ext p; simp
      rw [hset]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioi.preimage ((continuous_apply i).comp continuous_snd)
    exact h1.inter h2
  have hU_fderiv : ∀ p ∈ U, fderiv ℝ fExt₁ p = fderiv ℝ fExt₂ p := by
    intro p hp
    have hev : fExt₁ =ᶠ[𝓝 p] fExt₂ := by
      filter_upwards [hU_open.mem_nhds hp] with q hq
      let y : GeneState n :=
        (fun i ↦ ⟨q.1 i, (hq.1 i).le⟩, fun i ↦ ⟨q.2 i, (hq.2 i).le⟩)
      have hy : toRealState y = q := by ext i <;> rfl
      rw [← hy]
      exact heq y
    exact hev.fderiv_eq
  let u : ℕ → RealGeneState n := fun k ↦
    (fun i ↦ (x.1 i : ℝ) + 1 / ((k : ℝ) + 1), fun i ↦ (x.2 i : ℝ) + 1 / ((k : ℝ) + 1))
  have hu_mem : ∀ k : ℕ, u k ∈ U := fun k ↦
    ⟨fun i ↦ by positivity, fun i ↦ by positivity⟩
  have hu_lim : Tendsto u atTop (𝓝 (toRealState x)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim1 : Tendsto (fun k : ℕ ↦ fderiv ℝ fExt₁ (u k)) atTop
      (𝓝 (fderiv ℝ fExt₁ (toRealState x))) :=
    ((hf₁.continuous_fderiv one_ne_zero).tendsto (toRealState x)).comp hu_lim
  have hlim2 : Tendsto (fun k : ℕ ↦ fderiv ℝ fExt₂ (u k)) atTop
      (𝓝 (fderiv ℝ fExt₂ (toRealState x))) :=
    ((hf₂.continuous_fderiv one_ne_zero).tendsto (toRealState x)).comp hu_lim
  have hseq_eq : (fun k : ℕ ↦ fderiv ℝ fExt₁ (u k)) = (fun k : ℕ ↦ fderiv ℝ fExt₂ (u k)) :=
    funext fun k ↦ hU_fderiv (u k) (hu_mem k)
  rw [hseq_eq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Every $f \in C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$ admitting a compactly
supported $C^1$ extension to $\mathbb{R}^n \times \mathbb{R}^n$ is a smooth test function. -/
theorem isSmoothTestFun_of_hasCompactSupport {n : ℕ}
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hagree : ∀ x : GeneState n, fExt (toRealState x) = f x)
    (hsupp : HasCompactSupport fExt) :
    IsSmoothTestFun f := by
  refine ⟨fExt, hfExt, hagree, ?_⟩
  have hev_zero :
      (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖) =ᶠ[cocompact (RealGeneState n)]
        0 := by
    filter_upwards [Filter.mem_cocompact.mpr ⟨tsupport fExt, hsupp, fun _ hp ↦ hp⟩] with p hp
    have hloc : fExt =ᶠ[𝓝 p] Function.const (RealGeneState n) (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport fExt).isOpen_compl.mem_nhds hp] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hfd : fderiv ℝ fExt p = 0 := by
      rw [hloc.fderiv_eq, fderiv_const]
      rfl
    simp [hfd]
  exact tendsto_const_nhds.congr' hev_zero.symm

namespace BurstyGeneNetwork

variable {n : ℕ} (net : BurstyGeneNetwork n)

/-- Deterministic ODE drift vector field
$F(y, z) = ((-d_{0,i} y_i)_{i=1}^n, (s_{1,i} y_i - d_{1,i} z_i)_{i=1}^n)$
in $\mathbb{R}^n \times \mathbb{R}^n$. -/
def driftVec (x : GeneState n) : RealGeneState n :=
  (fun i ↦ -net.d0 i * (x.1 i : ℝ),
   fun i ↦ net.s1 i * (x.1 i : ℝ) - net.d1 i * (x.2 i : ℝ))

theorem continuous_driftVec : Continuous net.driftVec := by
  unfold driftVec
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i ↦ continuous_const.mul ?_
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_fst)
  · refine continuous_pi fun i ↦ ?_
    exact (continuous_const.mul (NNReal.continuous_coe.comp
        ((continuous_apply i).comp continuous_fst))).sub
      (continuous_const.mul (NNReal.continuous_coe.comp
        ((continuous_apply i).comp continuous_snd)))

/-- Linear growth bound constant $\sum_{i=1}^n (d_{0,i} + s_{1,i} + d_{1,i})$ for the ODE drift
vector field. -/
def driftGrowthConst : ℝ :=
  ∑ i : Fin n, (net.d0 i + net.s1 i + net.d1 i)

theorem driftGrowthConst_nonneg : 0 ≤ net.driftGrowthConst := by
  unfold driftGrowthConst
  exact Finset.sum_nonneg fun i _ ↦ by
    linarith [net.d0_pos i, net.s1_nonneg i, net.d1_pos i]

theorem norm_driftVec_le (x : GeneState n) :
    ‖net.driftVec x‖ ≤ net.driftGrowthConst * ‖toRealState x‖ := by
  rw [Prod.norm_def, max_le_iff]
  have hC : 0 ≤ net.driftGrowthConst := net.driftGrowthConst_nonneg
  have hx_nonneg : 0 ≤ ‖toRealState x‖ := norm_nonneg _
  have hy_coord : ∀ i : Fin n, |(x.1 i : ℝ)| ≤ ‖toRealState x‖ := fun i ↦ by
    have h1 : |(x.1 i : ℝ)| ≤ ‖(toRealState x).1‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (toRealState x).1 i
    exact h1.trans (le_max_left _ _)
  have hz_coord : ∀ i : Fin n, |(x.2 i : ℝ)| ≤ ‖toRealState x‖ := fun i ↦ by
    have h1 : |(x.2 i : ℝ)| ≤ ‖(toRealState x).2‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (toRealState x).2 i
    exact h1.trans (le_max_right _ _)
  have hi_le : ∀ i : Fin n, net.d0 i + net.s1 i + net.d1 i ≤ net.driftGrowthConst := fun i ↦
    Finset.single_le_sum (f := fun j ↦ net.d0 j + net.s1 j + net.d1 j)
      (fun j _ ↦ by linarith [net.d0_pos j, net.s1_nonneg j, net.d1_pos j]) (Finset.mem_univ i)
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC hx_nonneg)]
    intro i
    rw [Real.norm_eq_abs]
    dsimp only [driftVec]
    rw [abs_mul, abs_neg, abs_of_pos (net.d0_pos i)]
    have h1 : net.d0 i ≤ net.driftGrowthConst := by
      linarith [hi_le i, net.s1_nonneg i, net.d1_pos i]
    exact mul_le_mul h1 (hy_coord i) (abs_nonneg _) hC
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC hx_nonneg)]
    intro i
    rw [Real.norm_eq_abs]
    dsimp only [driftVec]
    calc
      |net.s1 i * (x.1 i : ℝ) - net.d1 i * (x.2 i : ℝ)|
        ≤ |net.s1 i * (x.1 i : ℝ)| + |net.d1 i * (x.2 i : ℝ)| := abs_sub _ _
      _ = net.s1 i * |(x.1 i : ℝ)| + net.d1 i * |(x.2 i : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (net.s1_nonneg i), abs_of_pos (net.d1_pos i)]
      _ ≤ net.s1 i * ‖toRealState x‖ + net.d1 i * ‖toRealState x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hy_coord i) (net.s1_nonneg i))
            (mul_le_mul_of_nonneg_left (hz_coord i) (net.d1_pos i).le)
      _ = (net.s1 i + net.d1 i) * ‖toRealState x‖ := by ring
      _ ≤ net.driftGrowthConst * ‖toRealState x‖ := by
          have h1 : net.s1 i + net.d1 i ≤ net.driftGrowthConst := by
            linarith [hi_le i, net.d0_pos i]
          exact mul_le_mul_of_nonneg_right h1 hx_nonneg

/-- Real-time extension of the deterministic flow $\varphi(y, z, \tau)$
for $\tau \in \mathbb{R}$. -/
def realFlow (x : GeneState n) (τ : ℝ) : RealGeneState n :=
  (fun i ↦ Real.exp (-net.d0 i * τ) * (x.1 i : ℝ),
   fun i ↦ Real.exp (-net.d1 i * τ) * (x.2 i : ℝ) +
     (Real.exp (-net.d1 i * τ) - Real.exp (-net.d0 i * τ)) *
       net.couplingCoeff i * (x.1 i : ℝ))

theorem realFlow_eq_toRealState_flow (x : GeneState n) (t : ℝ≥0) :
    net.realFlow x (t : ℝ) = toRealState (net.flow x t) := by
  ext i <;> simp [realFlow, toRealState]

theorem hasDerivAt_realFlow (x : GeneState n) (t : ℝ≥0) :
    HasDerivAt (net.realFlow x) (net.driftVec (net.flow x t)) (t : ℝ) := by
  have hf1 :
      HasFDerivAt (fun (τ : ℝ) (i : Fin n) ↦ Real.exp (-net.d0 i * τ) * (x.1 i : ℝ))
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((net.driftVec (net.flow x t)).1 i)) (t : ℝ) :=
    hasFDerivAt_pi.mpr fun i ↦ by
      simpa [driftVec] using (net.hasDerivAt_flowM_real x.1 i (t : ℝ)).hasFDerivAt
  have hd1 : HasDerivAt (fun τ : ℝ ↦ (net.realFlow x τ).1)
      (net.driftVec (net.flow x t)).1 (t : ℝ) := by
    have h1 := hf1.hasDerivAt
    have heq :
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((net.driftVec (net.flow x t)).1 i)) 1 =
          (net.driftVec (net.flow x t)).1 := by
      ext i
      simp
    rwa [heq] at h1
  have hf2 :
      HasFDerivAt
        (fun (τ : ℝ) (i : Fin n) ↦ Real.exp (-net.d1 i * τ) * (x.2 i : ℝ) +
          (Real.exp (-net.d1 i * τ) - Real.exp (-net.d0 i * τ)) *
            net.couplingCoeff i * (x.1 i : ℝ))
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((net.driftVec (net.flow x t)).2 i)) (t : ℝ) :=
    hasFDerivAt_pi.mpr fun i ↦ by
      simpa [driftVec] using (net.hasDerivAt_flowP_real x.1 x.2 i (t : ℝ)).hasFDerivAt
  have hd2 : HasDerivAt (fun τ : ℝ ↦ (net.realFlow x τ).2)
      (net.driftVec (net.flow x t)).2 (t : ℝ) := by
    have h2 := hf2.hasDerivAt
    have heq :
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((net.driftVec (net.flow x t)).2 i)) 1 =
          (net.driftVec (net.flow x t)).2 := by
      ext i
      simp
    rwa [heq] at h2
  exact hd1.prodMk hd2

/-- Drift directional derivative $x \mapsto D f_{\mathrm{ext}}(x)(F(x))$ on `GeneState n`. -/
def driftFun (fExt : RealGeneState n → ℝ) (x : GeneState n) : ℝ :=
  (fderiv ℝ fExt (toRealState x)) (net.driftVec x)

theorem driftFun_eq_sum (fExt : RealGeneState n → ℝ) (x : GeneState n) :
    net.driftFun fExt x =
      ∑ i : Fin n,
        ((-net.d0 i * (x.1 i : ℝ)) *
            (fderiv ℝ fExt (toRealState x)) (Pi.single i 1, 0) +
          (net.s1 i * (x.1 i : ℝ) - net.d1 i * (x.2 i : ℝ)) *
            (fderiv ℝ fExt (toRealState x)) (0, Pi.single i 1)) := by
  have hdecomp :
      net.driftVec x =
        ∑ i : Fin n,
          ((-net.d0 i * (x.1 i : ℝ)) • ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : Fin n → ℝ)) +
            (net.s1 i * (x.1 i : ℝ) - net.d1 i * (x.2 i : ℝ)) •
              ((0 : Fin n → ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ))) := by
    ext j <;>
    · simp only [driftVec, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
        Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  dsimp only [driftFun]
  rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem continuous_driftFun {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt) :
    Continuous (net.driftFun fExt) := by
  have hfd : Continuous (fun x : GeneState n ↦ fderiv ℝ fExt (toRealState x)) :=
    (hfExt.continuous_fderiv one_ne_zero).comp (continuous_toRealState n)
  exact hfd.clm_apply net.continuous_driftVec

theorem tendsto_driftFun_cocompact {fExt : RealGeneState n → ℝ}
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    Tendsto (net.driftFun fExt) (cocompact (GeneState n)) (𝓝 0) := by
  have hC : 0 ≤ net.driftGrowthConst := net.driftGrowthConst_nonneg
  have hpt : ∀ x : GeneState n,
      ‖net.driftFun fExt x‖ ≤
        net.driftGrowthConst * ((1 + ‖toRealState x‖) * ‖fderiv ℝ fExt (toRealState x)‖) := by
    intro x
    calc
      ‖(fderiv ℝ fExt (toRealState x)) (net.driftVec x)‖
        ≤ ‖fderiv ℝ fExt (toRealState x)‖ * ‖net.driftVec x‖ :=
          (fderiv ℝ fExt (toRealState x)).le_opNorm _
      _ ≤ ‖fderiv ℝ fExt (toRealState x)‖ * (net.driftGrowthConst * ‖toRealState x‖) :=
          mul_le_mul_of_nonneg_left (net.norm_driftVec_le x) (norm_nonneg _)
      _ ≤ ‖fderiv ℝ fExt (toRealState x)‖ * (net.driftGrowthConst * (1 + ‖toRealState x‖)) := by
          gcongr; linarith
      _ = net.driftGrowthConst * ((1 + ‖toRealState x‖) * ‖fderiv ℝ fExt (toRealState x)‖) := by
          ring
  have hrhs : Tendsto
      (fun x : GeneState n ↦
        net.driftGrowthConst * ((1 + ‖toRealState x‖) * ‖fderiv ℝ fExt (toRealState x)‖))
      (cocompact (GeneState n)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hdecay.comp (tendsto_toRealState_cocompact n)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) hpt

/-- Drift operator $f \mapsto \sum_{i=1}^n [-d_{0,i} y_i \partial_{y_i} f +
(s_{1,i} y_i - d_{1,i} z_i) \partial_{z_i} f]$ in `ZeroAtInftyContinuousMap (GeneState n) ℝ`. -/
def driftMap {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ where
  toFun := net.driftFun fExt
  continuous_toFun := net.continuous_driftFun hfExt
  zero_at_infty' := net.tendsto_driftFun_cocompact hdecay

/-- Infinitesimal generator $L f$ (`eq_generator`, lines 182–187) as an element of
`ZeroAtInftyContinuousMap (GeneState n) ℝ`. -/
def burstyGenerator (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  net.driftMap hfExt hdecay + net.rateBound • (net.jumpOp f - f)

/-- Exact expansion of `burstyGenerator` matching equation `(4)` (`eq_generator`, lines 182–187). -/
theorem burstyGenerator_apply (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0))
    (x : GeneState n) :
    net.burstyGenerator f hfExt hdecay x =
      ∑ i : Fin n,
        ((-net.d0 i * (x.1 i : ℝ)) *
            (fderiv ℝ fExt (toRealState x)) (Pi.single i 1, 0) +
          (net.s1 i * (x.1 i : ℝ) - net.d1 i * (x.2 i : ℝ)) *
            (fderiv ℝ fExt (toRealState x)) (0, Pi.single i 1) +
          net.kOn i x.2 *
            (∫ h in Ioi (0 : ℝ),
              (net.b i * Real.exp (-(net.b i * h))) * (f (burstShift i h x) - f x))) := by
  dsimp only [burstyGenerator, driftMap]
  rw [add_apply, smul_apply, sub_apply, ZeroAtInftyContinuousMap.coe_mk,
    net.driftFun_eq_sum, net.jumpOp_apply, net.jumpFun_eq_generator_form]
  have hrate :
      net.rateBound •
          (f x + 1 / net.rateBound *
            ∑ i : Fin n, net.kOn i x.2 *
              (∫ h : ℝ, f (burstShift i h x) - f x ∂expMeasure (net.b i)) - f x) =
        ∑ i : Fin n, net.kOn i x.2 *
          (∫ h : ℝ, f (burstShift i h x) - f x ∂expMeasure (net.b i)) := by
    rw [smul_eq_mul]
    have hne : net.rateBound ≠ 0 := net.rateBound_pos.ne'
    field_simp [hne]
    ring
  rw [hrate, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (net.b_pos i)]
  simp only [smul_eq_mul]

/-- Independence of `burstyGenerator` from the choice of $C^1$ extension of $f$ off
$\mathbb{R}_+^n \times \mathbb{R}_+^n$. -/
theorem burstyGenerator_congr_ext (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt₁ fExt₂ : RealGeneState n → ℝ}
    (hf₁ : ContDiff ℝ 1 fExt₁) (hf₂ : ContDiff ℝ 1 fExt₂)
    (hagree₁ : ∀ x : GeneState n, fExt₁ (toRealState x) = f x)
    (hagree₂ : ∀ x : GeneState n, fExt₂ (toRealState x) = f x)
    (hdecay₁ : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt₁ p‖)
      (cocompact (RealGeneState n)) (𝓝 0))
    (hdecay₂ : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt₂ p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    net.burstyGenerator f hf₁ hdecay₁ = net.burstyGenerator f hf₂ hdecay₂ := by
  ext x
  dsimp only [burstyGenerator, driftMap]
  simp only [add_apply, ZeroAtInftyContinuousMap.coe_mk]
  dsimp only [driftFun]
  rw [fderiv_eq_of_eq_on_toRealState hf₁ hf₂ (fun y ↦ (hagree₁ y).trans (hagree₂ y).symm) x]

/-! ### Uniform Difference-Quotient Limits (`sec_proof`, Line 368) -/

/-- Uniform convergence of the Koopman difference quotient $(K_t f - f)/t \to D f(F)$
as $t \to 0^+$ (`sec_proof`, line 368). -/
theorem tendsto_koopman_quot (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hagree : ∀ x : GeneState n, fExt (toRealState x) = f x)
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    Tendsto
      (fun t : ℝ ↦ (1 / t) • (net.koopmanOp t.toNNReal f - f))
      (𝓝[>] (0 : ℝ)) (𝓝 (net.driftMap hfExt hdecay)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' : ℝ := ε / 4
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK_comp, hK_far⟩ := Filter.mem_cocompact.mp
    (Metric.tendsto_nhds.mp (net.tendsto_driftFun_cocompact hdecay) ε' hε')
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
  have hIcc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  let G : GeneState n × ℝ → ℝ := fun p ↦ net.driftFun fExt (net.flow p.1 p.2.toNNReal)
  have hG_cont : Continuous G :=
    (net.continuous_driftFun hfExt).comp
      (net.continuous_flow.comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp continuous_snd)))
  have huc : UniformContinuousOn G (K' ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hK'_comp.prod hIcc).uniformContinuousOn_of_continuous hG_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  refine ⟨min 1 δ, by positivity, fun {t} ht_mem ht_dist ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := ht_mem
  have ht_lt_min : t < min 1 δ := by
    simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
  have ht_lt_one : t < 1 := lt_of_lt_of_le ht_lt_min (min_le_left _ _)
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_lt_min (min_le_right _ _)
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_)
    (half_lt_self hε)
  have hftc :
      f (net.flow x t.toNNReal) - f x =
        ∫ τ in (0 : ℝ)..t, G (x, τ) := by
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ ↦ fExt (net.realFlow x s)) (G (x, τ)) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le ht_pos.le] at hτ
      have hτ_eq : (τ.toNNReal : ℝ) = τ := Real.coe_toNNReal τ hτ.1
      have hd1 : HasDerivAt (net.realFlow x) (net.driftVec (net.flow x τ.toNNReal)) τ := by
        simpa only [hτ_eq] using net.hasDerivAt_realFlow x τ.toNNReal
      have hd2 : HasFDerivAt fExt (fderiv ℝ fExt (net.realFlow x τ)) (net.realFlow x τ) :=
        (hfExt.differentiable one_ne_zero (net.realFlow x τ)).hasFDerivAt
      have hcomp := (hd2.comp τ hd1).hasDerivAt
      have hrf : net.realFlow x τ = toRealState (net.flow x τ.toNNReal) := by
        conv_lhs => rw [← hτ_eq, net.realFlow_eq_toRealState_flow]
      dsimp only [G, driftFun]
      rw [hrf] at hcomp
      have hcomp' :
          HasDerivAt (fExt ∘ net.realFlow x)
            ((fderiv ℝ fExt (toRealState (net.flow x τ.toNNReal)))
              (net.driftVec (net.flow x τ.toNNReal))) τ := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul] using hcomp
      exact hcomp'
    have hint : IntervalIntegrable (fun τ : ℝ ↦ G (x, τ)) volume 0 t :=
      (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hg0 : fExt (net.realFlow x 0) = f x := by
      have h0 : net.realFlow x 0 = toRealState (net.flow x 0) :=
        net.realFlow_eq_toRealState_flow x 0
      rw [h0, net.flow_zero, hagree]
    have hgt : fExt (net.realFlow x t) = f (net.flow x t.toNNReal) := by
      have ht_eq : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_pos.le
      conv_lhs => rw [← ht_eq, net.realFlow_eq_toRealState_flow]
      exact hagree _
    linarith
  have hdiff_eq :
      ((1 / t) • (net.koopmanOp t.toNNReal f - f) - net.driftMap hfExt hdecay) x =
        (1 / t) * ∫ τ in (0 : ℝ)..t, (G (x, τ) - G (x, 0)) := by
    have hG0 : G (x, 0) = net.driftMap hfExt hdecay x := by
      dsimp only [G, driftMap]
      simp [net.flow_zero]
    have hconst : G (x, 0) = (1 / t) * ∫ _τ in (0 : ℝ)..t, G (x, 0) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [ht_pos.ne']
    rw [sub_apply, smul_apply, sub_apply, koopmanOp_apply, smul_eq_mul, hftc, ← hG0]
    conv_lhs => rw [hconst]
    rw [← mul_sub]
    congr 1
    exact (intervalIntegral.integral_sub
      ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
      intervalIntegrable_const).symm
  have hintegrand_le : ∀ τ ∈ Set.Icc (0 : ℝ) t, |G (x, τ) - G (x, 0)| ≤ 2 * ε' := by
    intro τ hτ
    by_cases hx : x ∈ K'
    · have hp : (x, τ) ∈ K' ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hx, ⟨hτ.1, hτ.2.trans ht_lt_one.le⟩⟩
      have hq : (x, (0 : ℝ)) ∈ K' ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hx, ⟨le_rfl, zero_le_one⟩⟩
      have hpq : dist (x, τ) (x, (0 : ℝ)) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero,
          abs_of_nonneg hτ.1]
        exact lt_of_le_of_lt hτ.2 ht_lt_δ
      have hcl := hδ (x, τ) hp (x, (0 : ℝ)) hq hpq
      rw [Real.dist_eq] at hcl
      linarith
    · have hx_not_K : x ∉ K := by
        intro hxK
        apply hx
        dsimp only [K']
        rw [Metric.mem_closedBall]
        exact (Metric.mem_closedBall.mp (hK_ball hxK)).trans
          (le_mul_of_one_le_left hR_nonneg (Real.one_le_exp hD_nonneg))
      have hfx_not_K : net.flow x τ.toNNReal ∉ K := by
        intro hfxK
        apply hx
        dsimp only [K']
        rw [Metric.mem_closedBall]
        have hfl : dist (net.flow x τ.toNNReal) 0 ≤ R := Metric.mem_closedBall.mp (hK_ball hfxK)
        have hexp : Real.exp (D * (τ.toNNReal : ℝ)) ≤ Real.exp D := by
          rw [Real.exp_le_exp, Real.coe_toNNReal τ hτ.1]
          nlinarith [hτ.2, ht_lt_one.le]
        calc
          dist x 0 ≤ Real.exp (D * (τ.toNNReal : ℝ)) * dist (net.flow x τ.toNNReal) 0 :=
            net.dist_le_exp_mul_dist_flow x τ.toNNReal
          _ ≤ Real.exp D * R := mul_le_mul hexp hfl dist_nonneg (Real.exp_nonneg _)
      have h1 : |G (x, 0)| < ε' := by
        have h0 := hK_far hx_not_K
        dsimp only [G]
        simpa [Real.dist_eq, net.flow_zero] using h0
      have h2 : |G (x, τ)| < ε' := by
        have h0 := hK_far hfx_not_K
        dsimp only [G]
        simpa [Real.dist_eq] using h0
      calc
        |G (x, τ) - G (x, 0)| ≤ |G (x, τ)| + |G (x, 0)| := abs_sub _ _
        _ ≤ ε' + ε' := add_le_add h2.le h1.le
        _ = 2 * ε' := by ring
  change ‖((1 / t) • (net.koopmanOp t.toNNReal f - f) - net.driftMap hfExt hdecay) x‖ ≤ ε / 2
  rw [hdiff_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr ht_pos)]
  have hint_norm :
      ‖∫ τ in (0 : ℝ)..t, (G (x, τ) - G (x, 0))‖ ≤ (2 * ε') * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le ht_pos.le] at hτ
    rw [Real.norm_eq_abs]
    exact hintegrand_le τ ⟨hτ.1.le, hτ.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hint_norm
  calc
    (1 / t) * |∫ τ in (0 : ℝ)..t, (G (x, τ) - G (x, 0))|
      ≤ (1 / t) * ((2 * ε') * t) :=
        mul_le_mul_of_nonneg_left hint_norm (one_div_nonneg.mpr ht_pos.le)
    _ = 2 * ε' := by field_simp [ht_pos.ne']
    _ ≤ ε / 2 := by dsimp only [ε']; linarith

/-- Uniform convergence of the single-jump time average
$\frac{1}{t} \int_0^t K_u J K_{t-u} f \, du \to J f$ as $t \to 0^+$ (`sec_proof`, line 368). -/
theorem tendsto_avg_koopman_jump_koopman (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (1 / t) •
          (∫ u in (0 : ℝ)..t,
            net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f))))
      (𝓝[>] (0 : ℝ)) (𝓝 (net.jumpOp f)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.tendsto_nhds_nhds.mp (net.tendsto_koopmanOp_zero f) (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.tendsto_nhds_nhds.mp (net.tendsto_koopmanOp_zero (net.jumpOp f)) (ε / 4) (by positivity)
  refine ⟨min δ₁ δ₂, by positivity, fun {t} ht_mem ht_dist ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := ht_mem
  have ht_lt : t < min δ₁ δ₂ := by
    simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
  have hrewrite :
      (1 / t) •
          (∫ u in (0 : ℝ)..t,
            net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f))) -
        net.jumpOp f =
      (1 / t) •
        (∫ u in (0 : ℝ)..t,
          (net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f)) -
            net.jumpOp f)) := by
    have hcont : Continuous (fun u : ℝ ↦
        net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f))) :=
      net.continuous_koopman_jump.comp
        (continuous_real_toNNReal.prodMk
          ((net.continuous_koopmanOp_apply f).comp
            (continuous_const.sub continuous_real_toNNReal)))
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
      one_div_mul_cancel ht_pos.ne', one_smul]
  rw [dist_eq_norm, hrewrite, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr ht_pos)]
  have hint_le :
      ‖∫ u in (0 : ℝ)..t,
        (net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f)) -
          net.jumpOp f)‖ ≤ (ε / 2) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le ht_pos.le] at hu
    have hu_nn : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1.le
    have hu_dist2 : dist u.toNNReal 0 < δ₂ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg u.toNNReal.coe_nonneg, hu_nn]
      exact lt_of_le_of_lt hu.2 (lt_of_lt_of_le ht_lt (min_le_right _ _))
    have htu_dist1 : dist (t.toNNReal - u.toNNReal) 0 < δ₁ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      have hle : ((t.toNNReal - u.toNNReal : ℝ≥0) : ℝ) ≤ t := by
        calc
          ((t.toNNReal - u.toNNReal : ℝ≥0) : ℝ) ≤ (t.toNNReal : ℝ) :=
            NNReal.coe_le_coe.mpr tsub_le_self
          _ = t := Real.coe_toNNReal t ht_pos.le
      exact lt_of_le_of_lt hle (lt_of_lt_of_le ht_lt (min_le_left _ _))
    have h1 : ‖net.koopmanOp (t.toNNReal - u.toNNReal) f - f‖ < ε / 4 := by
      simpa [dist_eq_norm] using hδ₁ htu_dist1
    have h2 : ‖net.koopmanOp u.toNNReal (net.jumpOp f) - net.jumpOp f‖ < ε / 4 := by
      simpa [dist_eq_norm] using hδ₂ hu_dist2
    have hsplit :
        net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f)) -
          net.jumpOp f =
        net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f - f)) +
          (net.koopmanOp u.toNNReal (net.jumpOp f) - net.jumpOp f) := by
      rw [map_sub, map_sub]
      abel
    rw [hsplit]
    have hterm1 :
        ‖net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f - f))‖ <
          ε / 4 := by
      calc
        ‖net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f - f))‖
          ≤ ‖net.koopmanOp u.toNNReal‖ *
              ‖net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f - f)‖ :=
            (net.koopmanOp _).le_opNorm _
        _ ≤ 1 * (‖net.jumpOp‖ * ‖net.koopmanOp (t.toNNReal - u.toNNReal) f - f‖) :=
            mul_le_mul (net.norm_koopmanOp_le _) (net.jumpOp.le_opNorm _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖net.koopmanOp (t.toNNReal - u.toNNReal) f - f‖) := by
            gcongr; exact net.norm_jumpOp_le
        _ = ‖net.koopmanOp (t.toNNReal - u.toNNReal) f - f‖ := by ring
        _ < ε / 4 := h1
    calc
      ‖net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f - f)) +
          (net.koopmanOp u.toNNReal (net.jumpOp f) - net.jumpOp f)‖
        ≤ ‖net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f - f))‖ +
            ‖net.koopmanOp u.toNNReal (net.jumpOp f) - net.jumpOp f‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hterm1.le h2.le
      _ = ε / 2 := by ring
  rw [sub_zero, abs_of_pos ht_pos] at hint_le
  calc
    (1 / t) * ‖∫ u in (0 : ℝ)..t,
        (net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f)) -
          net.jumpOp f)‖
      ≤ (1 / t) * ((ε / 2) * t) :=
        mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr ht_pos.le)
    _ = ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Theorem 1: Infinitesimal Generator Identification (`sec_proof`, Lines 322–324) -/

/-- Difference-quotient convergence $(T(t) f - f) / t \to L f$ in
$C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$ for every smooth test function $f$
(Theorem 1, lines 322–324 and 365–371). -/
theorem tendsto_semigroupOp_quot (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hagree : ∀ x : GeneState n, fExt (toRealState x) = f x)
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    Tendsto
      (fun t : ℝ ↦ (1 / t) • (net.pdmpSemigroup.realOperator t f - f))
      (𝓝[>] (0 : ℝ)) (𝓝 (net.burstyGenerator f hfExt hdecay)) := by
  have hexp_lim :
      Tendsto (fun t : ℝ ↦ Real.exp (-net.rateBound * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-net.rateBound * t)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hexp_slope :
      Tendsto (fun t : ℝ ↦ (Real.exp (-net.rateBound * t) - 1) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (-net.rateBound)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-net.rateBound * t)) (-net.rateBound) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-net.rateBound)).exp
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hwithin :=
      hslope.mono_left (nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (h : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt h)
    refine hwithin.congr fun t ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hrem_lim :
      Tendsto (fun t : ℝ ↦ (1 / t) • net.semigroupRemainder t.toNNReal f)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm_lim :
        Tendsto (fun t : ℝ ↦ (‖net.semigroupRemainder t.toNNReal‖ / t) * ‖f‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using net.tendsto_norm_semigroupRemainder_div.mul_const ‖f‖
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht), one_div,
      inv_mul_eq_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((net.semigroupRemainder t.toNNReal).le_opNorm f) ht.le
  have hterm1 := hexp_lim.smul (net.tendsto_koopman_quot f hfExt hagree hdecay)
  have hterm2 := hexp_slope.smul (tendsto_const_nhds (x := f))
  have hterm3 :=
    ((tendsto_const_nhds (x := net.rateBound)).mul hexp_lim).smul
      (net.tendsto_avg_koopman_jump_koopman f)
  have hsum := ((hterm1.add hterm2).add hterm3).add hrem_lim
  have hlim_eq :
      (1 : ℝ) • net.driftMap hfExt hdecay + (-net.rateBound) • f +
          (net.rateBound * 1) • net.jumpOp f + 0 =
        net.burstyGenerator f hfExt hdecay := by
    dsimp only [burstyGenerator]
    rw [one_smul, mul_one, add_zero, smul_sub, neg_smul]
    abel
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_eq : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, pdmpSemigroup_apply,
    net.semigroupOp_first_order t.toNNReal f, ht_eq]
  ext x
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_mul]
  ring

/-- Every smooth test function $f$ belongs to the domain of the generator of `net.pdmpSemigroup`. -/
theorem mem_pdmpSemigroup_domain (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hagree : ∀ x : GeneState n, fExt (toRealState x) = f x)
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    f ∈ net.pdmpSemigroup.domain :=
  (net.pdmpSemigroup.mem_domain_iff_tendsto f).mpr
    ⟨net.burstyGenerator f hfExt hdecay,
      net.tendsto_semigroupOp_quot f hfExt hagree hdecay⟩

/-- Theorem 1 (`sec_proof`, lines 322–324): on every smooth test function $f$, the infinitesimal
generator $\mathcal{A}$ of the strongly continuous transition semigroup $(T(t))_{t \ge 0}$
coincides with the operator $L$ defined in equation `(4)` (`eq_generator`, lines 182–187). -/
theorem pdmpSemigroup_generator_eq (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    {fExt : RealGeneState n → ℝ} (hfExt : ContDiff ℝ 1 fExt)
    (hagree : ∀ x : GeneState n, fExt (toRealState x) = f x)
    (hdecay : Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ fExt p‖)
      (cocompact (RealGeneState n)) (𝓝 0)) :
    net.pdmpSemigroup.generator
      ⟨f, by
        rw [net.pdmpSemigroup.generator_domain]
        exact net.mem_pdmpSemigroup_domain f hfExt hagree hdecay⟩ =
      net.burstyGenerator f hfExt hdecay :=
  net.pdmpSemigroup.generator_eq_of_tendsto
    (net.mem_pdmpSemigroup_domain f hfExt hagree hdecay)
    (net.tendsto_semigroupOp_quot f hfExt hagree hdecay)

/-- Every smooth test function $f$ (`IsSmoothTestFun f`) belongs to the domain of the generator of
`net.pdmpSemigroup`. -/
theorem mem_pdmpSemigroup_domain_of_isSmoothTestFun
    {f : ZeroAtInftyContinuousMap (GeneState n) ℝ} (hf : IsSmoothTestFun f) :
    f ∈ net.pdmpSemigroup.domain := by
  obtain ⟨fExt, hfExt, hagree, hdecay⟩ := hf
  exact net.mem_pdmpSemigroup_domain f hfExt hagree hdecay

/-! ### Full-Domain Generator Characterization and Semigroup Uniqueness -/

/-- Exact full-domain difference-quotient equivalence for all
$f, g \in C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$:
$(T(t) f - f) / t \to g$ as $t \to 0^+$ if and only if
$(K_t f - f) / t \to g - \lambda (J f - f)$ as $t \to 0^+$. -/
theorem tendsto_semigroupOp_quot_iff_koopman
    (f g : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (net.pdmpSemigroup.realOperator t f - f)) (𝓝[>] 0) (𝓝 g) ↔
      Tendsto (fun t : ℝ ↦ (1 / t) • (net.koopmanSemigroup.realOperator t f - f)) (𝓝[>] 0)
        (𝓝 (g - net.rateBound • (net.jumpOp f - f))) := by
  have hexp_neg :
      Tendsto (fun t : ℝ ↦ Real.exp (-net.rateBound * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-net.rateBound * t)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hexp_pos :
      Tendsto (fun t : ℝ ↦ Real.exp (net.rateBound * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (net.rateBound * t)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hexp_slope :
      Tendsto (fun t : ℝ ↦ (Real.exp (-net.rateBound * t) - 1) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (-net.rateBound)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-net.rateBound * t)) (-net.rateBound) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-net.rateBound)).exp
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hwithin :=
      hslope.mono_left
        (nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (h : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt h)
    refine hwithin.congr fun t ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hrem_lim :
      Tendsto (fun t : ℝ ↦ (1 / t) • net.semigroupRemainder t.toNNReal f)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm_lim :
        Tendsto (fun t : ℝ ↦ (‖net.semigroupRemainder t.toNNReal‖ / t) * ‖f‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using net.tendsto_norm_semigroupRemainder_div.mul_const ‖f‖
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht), one_div,
      inv_mul_eq_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((net.semigroupRemainder t.toNNReal).le_opNorm f) ht.le
  let P : ℝ → ZeroAtInftyContinuousMap (GeneState n) ℝ :=
    fun t ↦ (1 / t) • (net.pdmpSemigroup.realOperator t f - f)
  let K : ℝ → ZeroAtInftyContinuousMap (GeneState n) ℝ :=
    fun t ↦ (1 / t) • (net.koopmanSemigroup.realOperator t f - f)
  let B : ℝ → ZeroAtInftyContinuousMap (GeneState n) ℝ := fun t ↦
    ((Real.exp (-net.rateBound * t) - 1) / t) • f +
      (net.rateBound * Real.exp (-net.rateBound * t)) •
        ((1 / t) •
          (∫ u in (0 : ℝ)..t,
            net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t.toNNReal - u.toNNReal) f)))) +
      (1 / t) • net.semigroupRemainder t.toNNReal f
  have hB_lim :
      Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 (net.rateBound • (net.jumpOp f - f))) := by
    have h1 := hexp_slope.smul (tendsto_const_nhds (x := f))
    have h2 :=
      ((tendsto_const_nhds (x := net.rateBound)).mul hexp_neg).smul
        (net.tendsto_avg_koopman_jump_koopman f)
    have hsum := (h1.add h2).add hrem_lim
    have hlim_eq :
        (-net.rateBound) • f + (net.rateBound * 1) • net.jumpOp f + 0 =
          net.rateBound • (net.jumpOp f - f) := by
      rw [mul_one, add_zero, smul_sub, neg_smul]
      abel
    rwa [hlim_eq] at hsum
  have hPK : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      P t = Real.exp (-net.rateBound * t) • K t + B t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_eq : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    dsimp only [P, K, B]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, pdmpSemigroup_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, koopmanSemigroup_apply,
      net.semigroupOp_first_order t.toNNReal f, ht_eq]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_mul]
    ring
  have hKP : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      K t = Real.exp (net.rateBound * t) • (P t - B t) := by
    filter_upwards [hPK] with t ht
    rw [ht]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    have hexp_inv : Real.exp (net.rateBound * t) * Real.exp (-net.rateBound * t) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    calc
      K t x = 1 * K t x := (one_mul _).symm
      _ = (Real.exp (net.rateBound * t) * Real.exp (-net.rateBound * t)) * K t x := by
          rw [hexp_inv]
      _ = Real.exp (net.rateBound * t) *
            (Real.exp (-net.rateBound * t) * K t x + B t x - B t x) := by ring
  constructor
  · intro hP
    have hlim := hexp_pos.smul (hP.sub hB_lim)
    rw [one_smul] at hlim
    exact hlim.congr' (hKP.mono fun _ h ↦ h.symm)
  · intro hK
    have hlim := (hexp_neg.smul hK).add hB_lim
    rw [one_smul, sub_add_cancel] at hlim
    exact hlim.congr' (hPK.mono fun _ h ↦ h.symm)

/-- Exact equality of generator domains $\mathcal{D}(\mathcal{A}) = \mathcal{D}(\mathcal{A}_K)$
between the PDMP transition semigroup and the deterministic Koopman semigroup. -/
theorem pdmpSemigroup_domain_eq_koopmanSemigroup_domain :
    net.pdmpSemigroup.domain = net.koopmanSemigroup.domain := by
  ext f
  rw [net.pdmpSemigroup.mem_domain_iff_tendsto, net.koopmanSemigroup.mem_domain_iff_tendsto]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g - net.rateBound • (net.jumpOp f - f),
      (net.tendsto_semigroupOp_quot_iff_koopman f g).mp hg⟩
  · rintro ⟨h, hh⟩
    refine ⟨h + net.rateBound • (net.jumpOp f - f),
      (net.tendsto_semigroupOp_quot_iff_koopman f _).mpr ?_⟩
    simpa only [add_sub_cancel_right] using hh

/-- Full-domain bounded perturbation identity
$\mathcal{A} f = \mathcal{A}_K f + \lambda (J f - f)$ for every
$f \in \mathcal{D}(\mathcal{A})$. -/
theorem pdmpSemigroup_generator_eq_koopman_add
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) (hf : f ∈ net.pdmpSemigroup.domain) :
    net.pdmpSemigroup.generator ⟨f, by rwa [net.pdmpSemigroup.generator_domain]⟩ =
      net.koopmanSemigroup.generator
        ⟨f, by rwa [net.koopmanSemigroup.generator_domain,
          ← net.pdmpSemigroup_domain_eq_koopmanSemigroup_domain]⟩ +
        net.rateBound • (net.jumpOp f - f) := by
  have htend :=
    (net.tendsto_semigroupOp_quot_iff_koopman f
      (net.pdmpSemigroup.generator ⟨f, by rwa [net.pdmpSemigroup.generator_domain]⟩)).mp
      (net.pdmpSemigroup.generator_tendsto ⟨f, hf⟩)
  have hfK : f ∈ net.koopmanSemigroup.domain := by
    rwa [← net.pdmpSemigroup_domain_eq_koopmanSemigroup_domain]
  have hK := net.koopmanSemigroup.generator_eq_of_tendsto hfK htend
  exact eq_add_of_sub_eq hK.symm

/-- Uniqueness of the strongly continuous transition semigroup $(T(t))_{t \ge 0}$ from its
infinitesimal generator (`sec_proof`, lines 372–373). -/
theorem pdmpSemigroup_eq_of_generator_eq
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup
      (ZeroAtInftyContinuousMap (GeneState n) ℝ))
    (hgen : S.generator = net.pdmpSemigroup.generator) :
    S = net.pdmpSemigroup :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq hgen

end BurstyGeneNetwork

/-! ### Joint Intended-Domain Non-Vacuity Witness on `toggleSwitchNetwork` -/

private lemma norm_sq_le_sum_sq {n : ℕ} (p : RealGeneState n) :
    ‖p‖ ^ 2 ≤ ∑ i : Fin n, p.1 i ^ 2 + ∑ i : Fin n, p.2 i ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h12 | h21
  · rw [max_eq_right h12]
    rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with hemp | hne
    · have : IsEmpty (Fin n) := ⟨fun i ↦ by
        have hm := Finset.mem_univ i
        simp [hemp] at hm⟩
      have hp2 : p.2 = 0 := Subsingleton.elim _ _
      simp [hp2]
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖p.2 i‖) hne
      have hp2_le : ‖p.2‖ ≤ |p.2 i₀| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro i; simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
      have hsq : ‖p.2‖ ^ 2 ≤ p.2 i₀ ^ 2 := by
        nlinarith [abs_nonneg (p.2 i₀), sq_abs (p.2 i₀), norm_nonneg p.2]
      have hsum1 : 0 ≤ ∑ i : Fin n, p.1 i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hsingle : p.2 i₀ ^ 2 ≤ ∑ i : Fin n, p.2 i ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ p.2 i ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      linarith
  · rw [max_eq_left h21]
    rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with hemp | hne
    · have : IsEmpty (Fin n) := ⟨fun i ↦ by
        have hm := Finset.mem_univ i
        simp [hemp] at hm⟩
      have hp1 : p.1 = 0 := Subsingleton.elim _ _
      simp [hp1]
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖p.1 i‖) hne
      have hp1_le : ‖p.1‖ ≤ |p.1 i₀| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro i; simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
      have hsq : ‖p.1‖ ^ 2 ≤ p.1 i₀ ^ 2 := by
        nlinarith [abs_nonneg (p.1 i₀), sq_abs (p.1 i₀), norm_nonneg p.1]
      have hsum2 : 0 ≤ ∑ i : Fin n, p.2 i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hsingle : p.1 i₀ ^ 2 ≤ ∑ i : Fin n, p.1 i ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ p.1 i ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      linarith

/-- Smooth Gaussian test function extension $p \mapsto \exp(-\sum_i y_i^2 - \sum_i z_i^2)$ on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
def gaussianTestFunExt (n : ℕ) (p : RealGeneState n) : ℝ :=
  Real.exp (-(∑ i : Fin n, p.1 i ^ 2 + ∑ i : Fin n, p.2 i ^ 2))

theorem contDiff_gaussianTestFunExt (n : ℕ) : ContDiff ℝ 1 (gaussianTestFunExt n) := by
  unfold gaussianTestFunExt
  fun_prop

theorem tendsto_weighted_fderiv_gaussianTestFunExt (n : ℕ) :
    Tendsto (fun p : RealGeneState n ↦ (1 + ‖p‖) * ‖fderiv ℝ (gaussianTestFunExt n) p‖)
      (cocompact (RealGeneState n)) (𝓝 0) := by
  let q : RealGeneState n → ℝ := fun p ↦ ∑ i : Fin n, p.1 i ^ 2 + ∑ i : Fin n, p.2 i ^ 2
  have hq_contDiff : ContDiff ℝ 1 q := by dsimp only [q]; fun_prop
  have hfderiv_eq : ∀ p : RealGeneState n,
      fderiv ℝ (gaussianTestFunExt n) p =
        (-Real.exp (-q p)) • fderiv ℝ q p := fun p ↦ by
    have hd1 : HasFDerivAt q (fderiv ℝ q p) p :=
      (hq_contDiff.differentiable one_ne_zero p).hasFDerivAt
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-q p)) (q p) := by
      simpa using ((hasDerivAt_id (q p)).neg).exp
    exact (hd2.comp_hasFDerivAt p hd1).fderiv
  have hq_grad_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : RealGeneState n, ‖fderiv ℝ q p‖ ≤ C * ‖p‖ := by
    refine ⟨(2 * n : ℝ) * 2, by positivity, fun p ↦ ?_⟩
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro v
    have hfd_v : (fderiv ℝ q p) v =
        ∑ i : Fin n, (2 * p.1 i * v.1 i) + ∑ i : Fin n, (2 * p.2 i * v.2 i) := by
      have hd1 : HasFDerivAt (fun u : RealGeneState n ↦ ∑ i : Fin n, u.1 i ^ 2)
          (∑ i : Fin n,
            ((2 * p.1 i) •
              ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))))) p := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simpa using hasFDerivAt_const (0 : ℝ) p
        | @insert i S hi ih =>
          simp only [Finset.sum_insert hi]
          have hcoord : HasFDerivAt (fun u : RealGeneState n ↦ u.1 i)
              ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) p :=
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).hasFDerivAt).comp
              p (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt
          have hsq_i : HasFDerivAt (fun u : RealGeneState n ↦ u.1 i ^ 2)
              ((2 * p.1 i) •
                ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))) p := by
            simpa using hcoord.pow 2
          exact hsq_i.add ih
      have hd2 : HasFDerivAt (fun u : RealGeneState n ↦ ∑ i : Fin n, u.2 i ^ 2)
          (∑ i : Fin n,
            ((2 * p.2 i) •
              ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))))) p := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simpa using hasFDerivAt_const (0 : ℝ) p
        | @insert i S hi ih =>
          simp only [Finset.sum_insert hi]
          have hcoord : HasFDerivAt (fun u : RealGeneState n ↦ u.2 i)
              ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) p :=
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).hasFDerivAt).comp
              p (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt
          have hsq_i : HasFDerivAt (fun u : RealGeneState n ↦ u.2 i ^ 2)
              ((2 * p.2 i) •
                ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)))) p := by
            simpa using hcoord.pow 2
          exact hsq_i.add ih
      have hq_fd : HasFDerivAt q
          ((∑ i : Fin n,
              ((2 * p.1 i) •
                ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))))) +
            (∑ i : Fin n,
              ((2 * p.2 i) •
                ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
                  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)))))) p :=
        hd1.add hd2
      rw [hq_fd.fderiv]
      simp [mul_assoc]
    rw [hfd_v, Real.norm_eq_abs]
    have hp1 : ∀ i, |p.1 i| ≤ ‖p‖ := fun i ↦
      (norm_le_pi_norm p.1 i).trans (le_max_left _ _)
    have hp2 : ∀ i, |p.2 i| ≤ ‖p‖ := fun i ↦
      (norm_le_pi_norm p.2 i).trans (le_max_right _ _)
    have hv1 : ∀ i, |v.1 i| ≤ ‖v‖ := fun i ↦
      (norm_le_pi_norm v.1 i).trans (le_max_left _ _)
    have hv2 : ∀ i, |v.2 i| ≤ ‖v‖ := fun i ↦
      (norm_le_pi_norm v.2 i).trans (le_max_right _ _)
    calc
      |∑ i : Fin n, 2 * p.1 i * v.1 i + ∑ i : Fin n, 2 * p.2 i * v.2 i|
        ≤ (∑ i : Fin n, 2 * |p.1 i| * |v.1 i|) + (∑ i : Fin n, 2 * |p.2 i| * |v.2 i|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            simp [abs_mul]
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            simp [abs_mul]
      _ ≤ (∑ _i : Fin n, 2 * ‖p‖ * ‖v‖) + (∑ _i : Fin n, 2 * ‖p‖ * ‖v‖) := by
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
          · gcongr
            · exact hp1 i
            · exact hv1 i
          · gcongr
            · exact hp2 i
            · exact hv2 i
      _ = ((2 * n : ℝ) * 2) * ‖p‖ * ‖v‖ := by
          simp; ring
  obtain ⟨C, hC_nonneg, hC⟩ := hq_grad_bound
  have h1d : Tendsto (fun r : ℝ ↦ C * (r + r ^ 2) * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.exp (-r)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have h2sq : Tendsto (fun r : ℝ ↦ (r ^ 2) ^ 2 * Real.exp (-r ^ 2)) atTop (𝓝 0) :=
      h2.comp hsq
    have h2sq_zero : Tendsto (fun r : ℝ ↦ (r ^ 2) ^ 2 * Real.exp (-r ^ 2) + 0) atTop (𝓝 0) := by
      simpa using h2sq
    have h2' : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sq_zero ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _
        exact mul_nonneg (sq_nonneg r) (Real.exp_nonneg _)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [add_zero]
        have hr2 : 1 ≤ r ^ 2 := by nlinarith
        have hr4 : r ^ 2 ≤ (r ^ 2) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hr4 (Real.exp_nonneg _)
    have h1' : Tendsto (fun r : ℝ ↦ r * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sq_zero ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        exact mul_nonneg hr (Real.exp_nonneg _)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [add_zero]
        have hr2 : r ≤ r ^ 2 := by nlinarith
        have hr4 : r ^ 2 ≤ (r ^ 2) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (hr2.trans hr4) (Real.exp_nonneg _)
    simpa [mul_add, add_mul, mul_assoc] using (h1'.add h2').const_mul C
  have hnorm_atTop : Tendsto (fun p : RealGeneState n ↦ ‖p‖) (cocompact (RealGeneState n)) atTop :=
    tendsto_norm_cocompact_atTop
  have hrhs := h1d.comp hnorm_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hfderiv_eq,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.exp_nonneg _)]
  have hexp_le : Real.exp (-q p) ≤ Real.exp (-‖p‖ ^ 2) :=
    Real.exp_le_exp.mpr (neg_le_neg (norm_sq_le_sum_sq p))
  calc
    (1 + ‖p‖) * (Real.exp (-q p) * ‖fderiv ℝ q p‖)
      ≤ (1 + ‖p‖) * (Real.exp (-‖p‖ ^ 2) * (C * ‖p‖)) := by
        gcongr
        exact hC p
    _ = C * (‖p‖ + ‖p‖ ^ 2) * Real.exp (-‖p‖ ^ 2) := by ring

/-- Smooth Gaussian test function $f(y, z) = \exp(-\|y\|_2^2 - \|z\|_2^2)$ in
`ZeroAtInftyContinuousMap (GeneState n) ℝ`. -/
def gaussianTestFun (n : ℕ) : ZeroAtInftyContinuousMap (GeneState n) ℝ where
  toFun x := gaussianTestFunExt n (toRealState x)
  continuous_toFun := (contDiff_gaussianTestFunExt n).continuous.comp (continuous_toRealState n)
  zero_at_infty' := by
    have h1d : Tendsto (fun r : ℝ ↦ Real.exp (-r ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))
    have hnorm : Tendsto (fun x : GeneState n ↦ ‖toRealState x‖)
        (cocompact (GeneState n)) atTop :=
      tendsto_norm_cocompact_atTop.comp (tendsto_toRealState_cocompact n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1d.comp hnorm)
      (fun _ ↦ Real.exp_nonneg _) fun x ↦ ?_
    dsimp only [gaussianTestFunExt, Function.comp_apply]
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact norm_sq_le_sum_sq (toRealState x)

theorem isSmoothTestFun_gaussianTestFun (n : ℕ) : IsSmoothTestFun (gaussianTestFun n) :=
  ⟨gaussianTestFunExt n, contDiff_gaussianTestFunExt n, fun _ ↦ rfl,
    tendsto_weighted_fderiv_gaussianTestFunExt n⟩

/-- Non-vacuity witness on the two-gene toggle switch network (`toggleSwitchNetwork`, `fig4`):
the smooth Gaussian observable `gaussianTestFun 2` is nonzero (`gaussianTestFun 2 0 = 1`),
lies in the domain of `toggleSwitchNetwork.pdmpSemigroup.generator`, and satisfies Theorem 1. -/
theorem toggleSwitch_generator_witness :
    gaussianTestFun 2 0 = 1 ∧
      gaussianTestFun 2 ∈ toggleSwitchNetwork.pdmpSemigroup.domain ∧
      toggleSwitchNetwork.pdmpSemigroup.generator
        ⟨gaussianTestFun 2, by
          rw [toggleSwitchNetwork.pdmpSemigroup.generator_domain]
          exact toggleSwitchNetwork.mem_pdmpSemigroup_domain (gaussianTestFun 2)
            (contDiff_gaussianTestFunExt 2) (fun _ ↦ rfl)
            (tendsto_weighted_fderiv_gaussianTestFunExt 2)⟩ =
        toggleSwitchNetwork.burstyGenerator (gaussianTestFun 2)
          (contDiff_gaussianTestFunExt 2)
          (tendsto_weighted_fderiv_gaussianTestFunExt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [gaussianTestFun, gaussianTestFunExt, toRealState]
  · exact toggleSwitchNetwork.mem_pdmpSemigroup_domain (gaussianTestFun 2)
      (contDiff_gaussianTestFunExt 2) (fun _ ↦ rfl)
      (tendsto_weighted_fderiv_gaussianTestFunExt 2)
  · exact toggleSwitchNetwork.pdmpSemigroup_generator_eq (gaussianTestFun 2)
      (contDiff_gaussianTestFunExt 2) (fun _ ↦ rfl)
      (tendsto_weighted_fderiv_gaussianTestFunExt 2)

end

end Papers.arxiv_2507_01922
