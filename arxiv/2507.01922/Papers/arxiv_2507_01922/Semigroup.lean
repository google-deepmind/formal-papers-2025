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

public import Papers.arxiv_2507_01922.Dyson
public import TauCeti.Analysis.Semigroups.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Markov Transition Semigroup and First-Order Jump Expansion

This module constructs the transition semigroup $(T(t))_{t \ge 0}$ of the bursty gene regulatory
PDMP on `ZeroAtInftyContinuousMap (GeneState n) ℝ` as the convergent Dyson series
$T(t) = \sum_{m=0}^\infty Q_m(t)$ and establishes its expectation representation, first-order
Taylor/jump expansion, semigroup property, and strong continuity (Gaillard and Herbach,
`arXiv:2507.01922v3`, Section 5, `sec_proof`, lines 322–364 and 372–373):

* `semigroupOp`, `norm_semigroupOp_le`: the transition operator $T(t) = \sum_{m=0}^\infty Q_m(t)$
  as a contraction on $C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$.
* `integral_pdmpState_eq_semigroupOp`: $T(t) f(y, z) = \mathbb{E}_{y,z}[f(Y(t), Z(t))]$
  (`eq_semigroup`, line 347).
* `semigroupRemainder`, `semigroupOp_first_order`, `norm_semigroupRemainder_le`,
  `tendsto_norm_semigroupRemainder_div`: the first-order decomposition
  $T(t) f = e^{-\lambda t} K_t f + \lambda e^{-\lambda t} \int_0^t K_u J K_{t-u} f\,du + R(t, f)$
  (`eq_dvp_expression_semigroup`, line 359) and remainder bound
  $\|R(t, f)\|_\infty \le \|f\|_\infty (1 - e^{-\lambda t}(1 + \lambda t)) = o(t)$ (lines 362–364).
* `iteratedJumpOp_add`, `semigroupOp_add`, `tendsto_semigroupOp_zero`, `pdmpSemigroup`,
  `koopmanContractionSemigroup`, `koopmanSemigroup`, `pdmpContractionSemigroup`:
  Dyson convolution identity $Q_k(s + t) = \sum_{a + b = k} Q_a(s) \circ Q_b(t)$, semigroup law
  $T(s + t) = T(s) \circ T(t)$, strong continuity at $0$, and packaging of both $(K_t)_{t \ge 0}$
  and $(T(t))_{t \ge 0}$ as `TauCeti.Semigroups.StronglyContinuousSemigroup` and
  `TauCeti.Semigroups.ContractionSemigroup` (Theorem 1, strong continuity assertion,
  lines 323 and 372–373).

## Source correspondence

* `article_simulation.tex` Section 5 (`sec_proof`, lines 322–364, 372–373): transition semigroup
  $T(t)$ (line 328), Dyson series (`eq_semigroup`, line 347), first-order jump expansion
  (`eq_dvp_expression_semigroup`, line 359), remainder estimate (lines 362–364), and strong
  continuity of $(T(t))_{t \ge 0}$ (lines 372–373).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_01922

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

noncomputable section

namespace BurstyGeneNetwork

variable {n : ℕ} (net : BurstyGeneNetwork n)

private lemma exp_eq_tsum_pow_div_factorial (x : ℝ) :
    Real.exp x = ∑' m : ℕ, x ^ m / (m ! : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma sum_antidiagonal_succ_eq {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal (k + 1), g p =
      g (0, k + 1) + ∑ q ∈ Finset.antidiagonal k, g (q.1 + 1, q.2) := by
  have himg :
      Finset.antidiagonal (k + 1) =
        insert (0, k + 1)
          ((Finset.antidiagonal k).image (fun q : ℕ × ℕ ↦ (q.1 + 1, q.2))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image,
      Prod.exists]
    constructor
    · intro h
      cases a with
      | zero => exact Or.inl ⟨rfl, by omega⟩
      | succ a' => exact Or.inr ⟨a', b, by omega, rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨a', b', h, rfl, rfl⟩) <;> omega
  have hnot : (0, k + 1) ∉ (Finset.antidiagonal k).image (fun q : ℕ × ℕ ↦ (q.1 + 1, q.2)) := by
    simp
  have hinj : Set.InjOn (fun q : ℕ × ℕ ↦ (q.1 + 1, q.2)) ↑(Finset.antidiagonal k) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  rw [himg, Finset.sum_insert hnot, Finset.sum_image hinj]

/-! ### Convergent Dyson Series and Transition Semigroup $T(t)$ -/

/-- Absolute summability of the Dyson series $\sum_{m=0}^\infty \|Q_m(t)\| \le 1$. -/
theorem summable_norm_iteratedJumpOp (t : ℝ≥0) :
    Summable (fun m : ℕ ↦ ‖net.iteratedJumpOp m t‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial (net.rateBound * (t : ℝ))).mul_left
      (Real.exp (-net.rateBound * (t : ℝ))))
  calc
    ‖net.iteratedJumpOp m t‖
      ≤ Real.exp (-net.rateBound * (t : ℝ)) * (net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ) :=
        net.norm_iteratedJumpOp_le m t
    _ = Real.exp (-net.rateBound * (t : ℝ)) *
          ((net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ)) := by ring

/-- Summability of the Dyson series $\sum_{m=0}^\infty Q_m(t)$ in operator norm. -/
theorem summable_iteratedJumpOp (t : ℝ≥0) :
    Summable (fun m : ℕ ↦ net.iteratedJumpOp m t) :=
  (net.summable_norm_iteratedJumpOp t).of_norm

/-- The transition semigroup operator $T(t) = \sum_{m=0}^\infty Q_m(t)$ on
$C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$ (`eq_semigroup`, line 347). -/
def semigroupOp (t : ℝ≥0) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ]
      ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  ∑' m : ℕ, net.iteratedJumpOp m t

theorem semigroupOp_def (t : ℝ≥0) :
    net.semigroupOp t = ∑' m : ℕ, net.iteratedJumpOp m t := by
  unfold semigroupOp
  rfl

/-- Contraction bound $\|T(t)\| \le 1$ for every $t \ge 0$. -/
theorem norm_semigroupOp_le (t : ℝ≥0) : ‖net.semigroupOp t‖ ≤ 1 := by
  rw [semigroupOp_def]
  calc
    ‖∑' m : ℕ, net.iteratedJumpOp m t‖
      ≤ ∑' m : ℕ, ‖net.iteratedJumpOp m t‖ :=
        norm_tsum_le_tsum_norm (net.summable_norm_iteratedJumpOp t)
    _ ≤ ∑' m : ℕ,
          Real.exp (-net.rateBound * (t : ℝ)) * ((net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ)) := by
        refine (net.summable_norm_iteratedJumpOp t).tsum_le_tsum (fun m ↦ ?_)
          ((Real.summable_pow_div_factorial (net.rateBound * (t : ℝ))).mul_left _)
        calc
          ‖net.iteratedJumpOp m t‖
            ≤ Real.exp (-net.rateBound * (t : ℝ)) * (net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ) :=
              net.norm_iteratedJumpOp_le m t
          _ = Real.exp (-net.rateBound * (t : ℝ)) *
                ((net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ)) := by ring
    _ = Real.exp (-net.rateBound * (t : ℝ)) *
          ∑' m : ℕ, (net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ) :=
        tsum_mul_left
    _ = Real.exp (-net.rateBound * (t : ℝ)) * Real.exp (net.rateBound * (t : ℝ)) := by
        rw [← exp_eq_tsum_pow_div_factorial]
    _ = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

/-- Probabilistic representation of the transition semigroup (`eq_semigroup`, lines 328 & 347):
$T(t) f(y, z) = \mathbb{E}_{y,z}[f(Y(t), Z(t))]$. -/
theorem integral_pdmpState_eq_semigroupOp (x₀ : GeneState n) (t : ℝ≥0)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ∫ ω : SimSample n, f (net.pdmpState x₀ t ω) ∂simMeasure n =
      net.semigroupOp t f x₀ := by
  let _ : MeasurableSpace ℕ := ⊤
  have hcount_meas : Measurable (net.poissonCount t) := by
    have heq : net.poissonCount t =
        ProbabilityTheory.poissonCountingProcess net.rateBoundNNReal t ∘ Prod.fst :=
      funext fun ω ↦ net.poissonCount_def t ω
    rw [heq]
    exact (ProbabilityTheory.measurable_poissonCountingProcess _ t).comp measurable_fst
  have hpdmp_meas : Measurable (net.pdmpState x₀ t) := by
    have hchain : ∀ k : ℕ, Measurable (net.chainState x₀ k) := by
      intro k
      induction k with
      | zero =>
        have h0 : net.chainState x₀ 0 = fun _ : SimSample n ↦ x₀ :=
          funext fun ω ↦ net.chainState_zero x₀ ω
        rw [h0]; exact measurable_const
      | succ k ih =>
        have hs : net.chainState x₀ (k + 1) = fun ω : SimSample n ↦
            net.stepState (net.chainState x₀ k ω) (net.interArrival k ω, ω.2.1 k, ω.2.2 k) :=
          funext fun ω ↦ net.chainState_succ x₀ k ω
        have hint : Measurable (net.interArrival k) := by
          have hi : net.interArrival k = fun ω : SimSample n ↦ ω.1 k / net.rateBoundNNReal :=
            funext fun ω ↦ net.interArrival_def k ω
          rw [hi]
          exact ((measurable_pi_apply k).comp measurable_fst).div_const _
        rw [hs]
        exact net.measurable_stepState.comp
          (ih.prodMk (hint.prodMk
            (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))))
    have hjump : ∀ k : ℕ, Measurable (net.jumpTime k) := fun k ↦ by
      have hj : net.jumpTime k = fun ω : SimSample n ↦
          ∑ j ∈ Finset.range k, ω.1 j / net.rateBoundNNReal := by
        funext ω; rw [net.jumpTime_def]; simp only [net.interArrival_def]
      rw [hj]
      exact Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp measurable_fst).div_const _
    have hp : Measurable (fun ω : SimSample n ↦
        (net.chainState x₀ (net.poissonCount t ω) ω,
          t - net.jumpTime (net.poissonCount t ω) ω)) :=
      ((measurable_from_prod_countable_right
          (f := fun p : ℕ × SimSample n ↦ net.chainState x₀ p.1 p.2) hchain).comp
        (hcount_meas.prodMk measurable_id)).prodMk
        (measurable_const.sub ((measurable_from_prod_countable_right
          (f := fun p : ℕ × SimSample n ↦ net.jumpTime p.1 p.2) hjump).comp
          (hcount_meas.prodMk measurable_id)))
    have hpd : net.pdmpState x₀ t =
        (fun p : GeneState n × ℝ≥0 ↦ net.flow p.1 p.2) ∘
          (fun ω : SimSample n ↦
            (net.chainState x₀ (net.poissonCount t ω) ω,
              t - net.jumpTime (net.poissonCount t ω) ω)) :=
      funext fun ω ↦ net.pdmpState_def x₀ t ω
    rw [hpd]
    exact net.continuous_flow.measurable.comp hp
  let term : ℕ → SimSample n → ℝ := fun m ω ↦
    {ω' : SimSample n | net.poissonCount t ω' = m}.indicator
      (fun ω' ↦ f (net.pdmpState x₀ t ω')) ω
  have hpoint : ∀ ω : SimSample n, f (net.pdmpState x₀ t ω) = ∑' m : ℕ, term m ω := by
    intro ω
    have hsum : HasSum (fun m : ℕ ↦ term m ω) (term (net.poissonCount t ω) ω) :=
      hasSum_single (net.poissonCount t ω) fun m hm ↦ by
        have hnot : ω ∉ {ω' : SimSample n | net.poissonCount t ω' = m} := Ne.symm hm
        exact Set.indicator_of_notMem hnot _
    have hmem : ω ∈ {ω' : SimSample n | net.poissonCount t ω' = net.poissonCount t ω} := rfl
    rw [hsum.tsum_eq]
    exact (Set.indicator_of_mem hmem (fun ω' : SimSample n ↦ f (net.pdmpState x₀ t ω'))).symm
  have hterm_meas : ∀ m : ℕ, AEStronglyMeasurable (term m) (simMeasure n) := fun m ↦
    (((map_continuous f).measurable.comp hpdmp_meas).indicator
      (hcount_meas (measurableSet_singleton m))).aestronglyMeasurable
  have hterm_lint :
      (∑' m : ℕ, ∫⁻ ω : SimSample n, ‖term m ω‖ₑ ∂simMeasure n) ≠ ⊤ := by
    have hle :
        (∑' m : ℕ, ∫⁻ ω : SimSample n, ‖term m ω‖ₑ ∂simMeasure n) ≤
          ENNReal.ofReal ‖f‖ := by
      have hterm_bound : ∀ m : ℕ,
          (∫⁻ ω : SimSample n, ‖term m ω‖ₑ ∂simMeasure n) ≤
            ENNReal.ofReal ‖f‖ * (simMeasure n) ((net.poissonCount t) ⁻¹' {m}) := by
        intro m
        have hpt_le : ∀ ω : SimSample n,
            ‖term m ω‖ₑ ≤
              ((net.poissonCount t) ⁻¹' {m}).indicator (fun _ ↦ ENNReal.ofReal ‖f‖) ω := by
          intro ω
          dsimp only [term]
          by_cases hm : net.poissonCount t ω = m
          · have h1 : ω ∈ {ω' : SimSample n | net.poissonCount t ω' = m} := hm
            have h2 : ω ∈ (net.poissonCount t) ⁻¹' {m} := hm
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Real.eNorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF _
          · have h1 : ω ∉ {ω' : SimSample n | net.poissonCount t ω' = m} := hm
            have h2 : ω ∉ (net.poissonCount t) ⁻¹' {m} := hm
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, eNorm_zero]
        calc
          ∫⁻ ω : SimSample n, ‖term m ω‖ₑ ∂simMeasure n
            ≤ ∫⁻ ω : SimSample n,
                ((net.poissonCount t) ⁻¹' {m}).indicator (fun _ ↦ ENNReal.ofReal ‖f‖) ω
                  ∂simMeasure n :=
              lintegral_mono hpt_le
          _ = ENNReal.ofReal ‖f‖ * (simMeasure n) ((net.poissonCount t) ⁻¹' {m}) :=
              lintegral_indicator_const (hcount_meas (measurableSet_singleton m)) _
      calc
        ∑' m : ℕ, ∫⁻ ω : SimSample n, ‖term m ω‖ₑ ∂simMeasure n
          ≤ ∑' m : ℕ, ENNReal.ofReal ‖f‖ * (simMeasure n) ((net.poissonCount t) ⁻¹' {m}) :=
            tsum_le_tsum hterm_bound
        _ = ENNReal.ofReal ‖f‖ * ∑' m : ℕ, (simMeasure n) ((net.poissonCount t) ⁻¹' {m}) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ‖f‖ * (simMeasure n) (⋃ m : ℕ, (net.poissonCount t) ⁻¹' {m}) := by
            rw [measure_iUnion (fun i j hij ↦ (Set.disjoint_singleton.mpr hij).preimage _)
              (fun m ↦ hcount_meas (measurableSet_singleton m))]
        _ = ENNReal.ofReal ‖f‖ * (simMeasure n) Set.univ := by
            have huniv : (⋃ m : ℕ, (net.poissonCount t) ⁻¹' {m}) = Set.univ := by
              ext ω; simp
            rw [huniv]
        _ = ENNReal.ofReal ‖f‖ := by
            rw [measure_univ, mul_one]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  simp_rw [hpoint]
  rw [MeasureTheory.integral_tsum hterm_meas hterm_lint]
  let evOp := ContinuousLinearMap.apply ℝ (ZeroAtInftyContinuousMap (GeneState n) ℝ) f
  have hsum_f : Summable (fun m : ℕ ↦ net.iteratedJumpOp m t f) :=
    ((net.summable_iteratedJumpOp t).hasSum.map evOp evOp.continuous).summable
  have hsum_apply :
      (∑' m : ℕ, net.iteratedJumpOp m t) f = ∑' m : ℕ, net.iteratedJumpOp m t f := by
    change evOp (∑' m : ℕ, net.iteratedJumpOp m t) = ∑' m : ℕ, evOp (net.iteratedJumpOp m t)
    exact evOp.map_tsum (net.summable_iteratedJumpOp t)
  have hsum_eval :
      net.semigroupOp t f x₀ = ∑' m : ℕ, net.iteratedJumpOp m t f x₀ := by
    rw [semigroupOp_def, hsum_apply, ← evalFunctional_apply x₀,
      (evalFunctional x₀).map_tsum hsum_f]
    simp only [evalFunctional_apply]
  rw [hsum_eval]
  congr 1
  funext m
  exact net.integral_indicator_poissonCount_pdmpState m x₀ t f

/-! ### First-Order Jump Expansion (`eq_dvp_expression_semigroup`, lines 359–364) -/

/-- Two-or-more-jump remainder operator $R(t) = \sum_{m=0}^\infty Q_{m+2}(t)$
(`eq_dvp_expression_semigroup`, line 359). -/
def semigroupRemainder (t : ℝ≥0) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ]
      ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  ∑' m : ℕ, net.iteratedJumpOp (m + 2) t

/-- First-order jump expansion (`eq_dvp_expression_semigroup`, line 359):
$T(t) f = e^{-\lambda t} K_t f + \lambda e^{-\lambda t} \int_0^t K_u J K_{t-u} f\,du + R(t) f$. -/
theorem semigroupOp_first_order (t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    net.semigroupOp t f =
      Real.exp (-net.rateBound * (t : ℝ)) • net.koopmanOp t f +
        (net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
          (∫ u in (0 : ℝ)..(t : ℝ),
            net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f))) +
        net.semigroupRemainder t f := by
  have hsplit := ((net.summable_iteratedJumpOp t).sum_add_tsum_nat_add 2).symm
  rw [semigroupOp_def, hsplit]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    add_apply, iteratedJumpOp_zero, smul_apply, iteratedJumpOp_succ_apply]
  have h1 :
      (∫ u in (0 : ℝ)..(t : ℝ),
        (net.rateBound * Real.exp (-net.rateBound * u)) •
          net.koopmanOp u.toNNReal
            (net.jumpOp (Real.exp (-net.rateBound * ((t - u.toNNReal : ℝ≥0) : ℝ)) •
              net.koopmanOp (t - u.toNNReal) f))) =
      (net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
        (∫ u in (0 : ℝ)..(t : ℝ),
          net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f))) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hu
    have hu_le : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hsub : ((t - u.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - u := by
      rw [NNReal.coe_sub hu_le, Real.coe_toNNReal u hu.1]
    rw [map_smul, map_smul, smul_smul, hsub]
    congr 1
    calc
      (net.rateBound * Real.exp (-net.rateBound * u)) *
          Real.exp (-net.rateBound * ((t : ℝ) - u))
        = net.rateBound * (Real.exp (-net.rateBound * u) *
            Real.exp (-net.rateBound * ((t : ℝ) - u))) := by ring
      _ = net.rateBound * Real.exp (-net.rateBound * (t : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [h1]
  dsimp only [semigroupRemainder]

/-- Exact Poisson tail bound on the remainder operator (line 362):
$\|R(t)\| \le 1 - e^{-\lambda t}(1 + \lambda t)$. -/
theorem norm_semigroupRemainder_le (t : ℝ≥0) :
    ‖net.semigroupRemainder t‖ ≤
      1 - Real.exp (-net.rateBound * (t : ℝ)) * (1 + net.rateBound * (t : ℝ)) := by
  set x : ℝ := net.rateBound * (t : ℝ)
  have hsum_norm : Summable (fun m : ℕ ↦ ‖net.iteratedJumpOp (m + 2) t‖) :=
    (net.summable_norm_iteratedJumpOp t).comp_injective (add_left_injective 2)
  have hsum_rhs :
      Summable (fun m : ℕ ↦ Real.exp (-x) * (x ^ (m + 2) / ((m + 2) ! : ℝ))) :=
    ((Real.summable_pow_div_factorial x).comp_injective (add_left_injective 2)).mul_left _
  have htail :
      (∑' m : ℕ, x ^ (m + 2) / ((m + 2) ! : ℝ)) = Real.exp x - (1 + x) := by
    have hs := (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add 2
    rw [← exp_eq_tsum_pow_div_factorial] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at hs
    linarith
  calc
    ‖net.semigroupRemainder t‖
      ≤ ∑' m : ℕ, ‖net.iteratedJumpOp (m + 2) t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, Real.exp (-x) * (x ^ (m + 2) / ((m + 2) ! : ℝ)) := by
        refine hsum_norm.tsum_le_tsum (fun m ↦ ?_) hsum_rhs
        calc
          ‖net.iteratedJumpOp (m + 2) t‖
            ≤ Real.exp (-x) * x ^ (m + 2) / ((m + 2) ! : ℝ) := by
              simpa [x] using net.norm_iteratedJumpOp_le (m + 2) t
          _ = Real.exp (-x) * (x ^ (m + 2) / ((m + 2) ! : ℝ)) := by ring
    _ = Real.exp (-x) * ∑' m : ℕ, x ^ (m + 2) / ((m + 2) ! : ℝ) := tsum_mul_left
    _ = Real.exp (-x) * (Real.exp x - (1 + x)) := by rw [htail]
    _ = Real.exp (-x) * Real.exp x - Real.exp (-x) * (1 + x) := by ring
    _ = 1 - Real.exp (-net.rateBound * (t : ℝ)) * (1 + net.rateBound * (t : ℝ)) := by
        dsimp only [x]
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

/-- Little-$o(t)$ remainder decay $\|R(t)\| / t \to 0$ as $t \to 0^+$ (line 364). -/
theorem tendsto_norm_semigroupRemainder_div :
    Tendsto (fun t : ℝ ↦ ‖net.semigroupRemainder t.toNNReal‖ / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-net.rateBound * t) * (1 + net.rateBound * t)
  have hg_deriv : HasDerivAt g 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-net.rateBound * t)) (-net.rateBound) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-net.rateBound)).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + net.rateBound * t) net.rateBound 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul net.rateBound).const_add 1
    have hprod := h1.mul h2
    simp only [mul_zero, Real.exp_zero, one_mul, add_zero] at hprod
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hprod).congr_deriv (by ring)
  have hg_lim : Tendsto (fun t : ℝ ↦ g t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
    have hwithin : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hslope.mono_left (nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (h : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt h)
    refine hwithin.congr fun t ↦ ?_
    simp [g, smul_eq_mul, div_eq_inv_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (norm_nonneg _) ht.le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine div_le_div_of_nonneg_right ?_ ht.le
    have hrem := net.norm_semigroupRemainder_le t.toNNReal
    rwa [Real.coe_toNNReal t ht.le] at hrem

/-! ### Semigroup Property and Strong Continuity (`pdmpSemigroup`, Theorem 1) -/

/-- At $t = 0$, $T(0) = \mathrm{Id}$. -/
theorem semigroupOp_zero :
    net.semigroupOp 0 =
      ContinuousLinearMap.id ℝ (ZeroAtInftyContinuousMap (GeneState n) ℝ) := by
  rw [semigroupOp_def, Summable.tsum_eq_zero_add (net.summable_iteratedJumpOp 0)]
  have htail : (∑' m : ℕ, net.iteratedJumpOp (m + 1) 0) = 0 := by
    have h0 : (fun m : ℕ ↦ net.iteratedJumpOp (m + 1) 0) = fun _ ↦ 0 := by
      funext m
      ext f
      simp [iteratedJumpOp_succ_apply]
    rw [h0, tsum_zero]
  rw [htail, add_zero, iteratedJumpOp_zero]
  simp

/-- Dyson convolution identity $Q_k(s + t) = \sum_{a + b = k} Q_a(s) \circ Q_b(t)$. -/
theorem iteratedJumpOp_add (k : ℕ) (s t : ℝ≥0) :
    net.iteratedJumpOp k (s + t) =
      ∑ p ∈ Finset.antidiagonal k,
        (net.iteratedJumpOp p.1 s).comp (net.iteratedJumpOp p.2 t) := by
  induction k generalizing s t with
  | zero =>
    ext f x
    simp only [iteratedJumpOp_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      ContinuousLinearMap.comp_apply, smul_apply, koopmanOp_apply,
      smul_eq_mul, NNReal.coe_add, mul_add, Real.exp_add, net.flow_add]
    ring
  | succ k ih =>
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [iteratedJumpOp_succ_apply, NNReal.coe_add]
    let Φ : ℝ → ZeroAtInftyContinuousMap (GeneState n) ℝ := fun u ↦
      (net.rateBound * Real.exp (-net.rateBound * u)) •
        net.koopmanOp u.toNNReal (net.jumpOp (net.iteratedJumpOp k (s + t - u.toNNReal) f))
    have hΦ_cont : Continuous Φ := by
      have h1 : Continuous (fun u : ℝ ↦ net.rateBound * Real.exp (-net.rateBound * u)) := by
        fun_prop
      exact h1.smul (net.continuous_koopman_jump.comp
        (continuous_real_toNNReal.prodMk
          ((net.continuous_iteratedJumpOp_apply k f).comp
            (continuous_const.sub continuous_real_toNNReal))))
    change (∫ u in (0 : ℝ)..((s : ℝ) + (t : ℝ)), Φ u) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hΦ_cont.intervalIntegrable 0 (s : ℝ))
      (hΦ_cont.intervalIntegrable (s : ℝ) ((s : ℝ) + (t : ℝ)))]
    have hfirst :
        (∫ u in (0 : ℝ)..(s : ℝ), Φ u) =
          ∑ p ∈ Finset.antidiagonal k,
            net.iteratedJumpOp (p.1 + 1) s (net.iteratedJumpOp p.2 t f) := by
      have hcongr :
          ∀ u ∈ Set.uIcc (0 : ℝ) (s : ℝ),
            Φ u = ∑ p ∈ Finset.antidiagonal k,
              (net.rateBound * Real.exp (-net.rateBound * u)) •
                net.koopmanOp u.toNNReal
                  (net.jumpOp (net.iteratedJumpOp p.1 (s - u.toNNReal)
                    (net.iteratedJumpOp p.2 t f))) := by
        intro u hu
        rw [Set.uIcc_of_le s.coe_nonneg] at hu
        have hu_le : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr hu.2
        have hsub : s + t - u.toNNReal = (s - u.toNNReal) + t :=
          (tsub_add_eq_add_tsub hu_le).symm
        dsimp only [Φ]
        rw [hsub, ih (s - u.toNNReal) t, sum_apply, map_sum, map_sum,
          Finset.smul_sum]
        rfl
      have hint_sum :
          (∫ u in (0 : ℝ)..(s : ℝ), ∑ p ∈ Finset.antidiagonal k,
            (net.rateBound * Real.exp (-net.rateBound * u)) •
              net.koopmanOp u.toNNReal
                (net.jumpOp (net.iteratedJumpOp p.1 (s - u.toNNReal)
                  (net.iteratedJumpOp p.2 t f)))) =
          ∑ p ∈ Finset.antidiagonal k,
            ∫ u in (0 : ℝ)..(s : ℝ),
              (net.rateBound * Real.exp (-net.rateBound * u)) •
                net.koopmanOp u.toNNReal
                  (net.jumpOp (net.iteratedJumpOp p.1 (s - u.toNNReal)
                    (net.iteratedJumpOp p.2 t f))) := by
        induction Finset.antidiagonal k using Finset.induction_on with
        | empty => simp
        | insert a S ha ihS =>
          simp only [Finset.sum_insert ha]
          have h1 : Continuous (fun u : ℝ ↦ net.rateBound * Real.exp (-net.rateBound * u)) := by
            fun_prop
          have ha_int : IntervalIntegrable
              (fun u : ℝ ↦ (net.rateBound * Real.exp (-net.rateBound * u)) •
                net.koopmanOp u.toNNReal
                  (net.jumpOp (net.iteratedJumpOp a.1 (s - u.toNNReal)
                    (net.iteratedJumpOp a.2 t f)))) volume 0 (s : ℝ) :=
            (h1.smul (net.continuous_koopman_jump.comp
              (continuous_real_toNNReal.prodMk
                ((net.continuous_iteratedJumpOp_apply a.1 (net.iteratedJumpOp a.2 t f)).comp
                  (continuous_const.sub continuous_real_toNNReal))))).intervalIntegrable 0 (s : ℝ)
          have hS_int : IntervalIntegrable
              (fun u : ℝ ↦ ∑ p ∈ S, (net.rateBound * Real.exp (-net.rateBound * u)) •
                net.koopmanOp u.toNNReal
                  (net.jumpOp (net.iteratedJumpOp p.1 (s - u.toNNReal)
                    (net.iteratedJumpOp p.2 t f)))) volume 0 (s : ℝ) := by
            have hS_cont : Continuous
                (fun u : ℝ ↦ ∑ p ∈ S, (net.rateBound * Real.exp (-net.rateBound * u)) •
                  net.koopmanOp u.toNNReal
                    (net.jumpOp (net.iteratedJumpOp p.1 (s - u.toNNReal)
                      (net.iteratedJumpOp p.2 t f)))) := by
              clear ha ihS
              induction S using Finset.induction_on with
              | empty => simpa using continuous_const
              | @insert b T hb ihT =>
                simp only [Finset.sum_insert hb]
                exact (h1.smul (net.continuous_koopman_jump.comp
                  (continuous_real_toNNReal.prodMk
                    ((net.continuous_iteratedJumpOp_apply b.1 (net.iteratedJumpOp b.2 t f)).comp
                      (continuous_const.sub continuous_real_toNNReal))))).add ihT
            exact hS_cont.intervalIntegrable 0 (s : ℝ)
          rw [intervalIntegral.integral_add ha_int hS_int, ihS]
      rw [intervalIntegral.integral_congr hcongr, hint_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [iteratedJumpOp_succ_apply]
    have hsecond :
        (∫ u in (s : ℝ)..((s : ℝ) + (t : ℝ)), Φ u) =
          net.iteratedJumpOp 0 s (net.iteratedJumpOp (k + 1) t f) := by
      have hshift :
          (∫ u in (s : ℝ)..((s : ℝ) + (t : ℝ)), Φ u) =
            ∫ v in (0 : ℝ)..(t : ℝ), Φ (v + (s : ℝ)) := by
        have hcomp := intervalIntegral.integral_comp_add_right Φ (s : ℝ) (a := 0) (b := (t : ℝ))
        simpa only [zero_add, add_comm (t : ℝ) (s : ℝ)] using hcomp.symm
      have hint_t :
          IntervalIntegrable
            (fun v : ℝ ↦
              (net.rateBound * Real.exp (-net.rateBound * v)) •
                net.koopmanOp v.toNNReal
                  (net.jumpOp (net.iteratedJumpOp k (t - v.toNNReal) f)))
            volume 0 (t : ℝ) := by
        have h1 : Continuous (fun v : ℝ ↦ net.rateBound * Real.exp (-net.rateBound * v)) := by
          fun_prop
        exact (h1.smul (net.continuous_koopman_jump.comp
          (continuous_real_toNNReal.prodMk
            ((net.continuous_iteratedJumpOp_apply k f).comp
              (continuous_const.sub continuous_real_toNNReal))))).intervalIntegrable 0 (t : ℝ)
      rw [hshift, iteratedJumpOp_succ_apply, iteratedJumpOp_zero,
        smul_apply,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (net.koopmanOp s) hint_t,
        ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hv
      have hnn : (v + (s : ℝ)).toNNReal = s + v.toNNReal := by
        rw [Real.toNNReal_add hv.1 s.coe_nonneg, Real.toNNReal_coe, add_comm]
      have hsub : s + t - (s + v.toNNReal) = t - v.toNNReal :=
        add_tsub_add_eq_tsub_left s t v.toNNReal
      have hcoeff :
          (net.rateBound * Real.exp (-net.rateBound * (v + (s : ℝ)))) =
            Real.exp (-net.rateBound * (s : ℝ)) *
              (net.rateBound * Real.exp (-net.rateBound * v)) := by
        have heq : -net.rateBound * (v + (s : ℝ)) =
            -net.rateBound * (s : ℝ) + -net.rateBound * v := by ring
        rw [heq, Real.exp_add]
        ring
      dsimp only [Φ]
      rw [hnn, hsub, net.koopmanOp_add_apply, hcoeff, ← smul_smul, map_smul, smul_comm]
    rw [hfirst, hsecond]
    have hanti :=
      sum_antidiagonal_succ_eq (fun p : ℕ × ℕ ↦
        (net.iteratedJumpOp p.1 s).comp (net.iteratedJumpOp p.2 t)) k
    rw [hanti, add_apply, sum_apply, add_comm]
    rfl

/-- Semigroup property $T(s + t) = T(s) \circ T(t)$ for all $s, t \ge 0$. -/
theorem semigroupOp_add (s t : ℝ≥0) :
    net.semigroupOp (s + t) = (net.semigroupOp s).comp (net.semigroupOp t) := by
  have hmul :
      ((net.semigroupOp s).comp (net.semigroupOp t)) =
        ∑' z : ℕ × ℕ, (net.iteratedJumpOp z.1 s).comp (net.iteratedJumpOp z.2 t) := by
    rw [semigroupOp_def, semigroupOp_def]
    exact tsum_mul_tsum_of_summable_norm
      (net.summable_norm_iteratedJumpOp s) (net.summable_norm_iteratedJumpOp t)
  have hsum_prod :
      Summable (fun z : ℕ × ℕ ↦ (net.iteratedJumpOp z.1 s).comp (net.iteratedJumpOp z.2 t)) := by
    refine Summable.of_norm_bounded
      ((net.summable_norm_iteratedJumpOp s).mul_of_nonneg (net.summable_norm_iteratedJumpOp t)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)) fun z ↦ ?_
    exact ContinuousLinearMap.opNorm_comp_le _ _
  let e : (Σ k : ℕ, ↥(Finset.antidiagonal k)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ s.2.1
      invFun := fun z ↦ ⟨z.1 + z.2, ⟨z, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨k, ⟨z, hz⟩⟩ ↦ by
        obtain rfl := Finset.mem_antidiagonal.mp hz
        rfl
      right_inv := fun _ ↦ rfl }
  have hsum_sig :
      Summable (fun p : Σ k : ℕ, ↥(Finset.antidiagonal k) ↦
        (net.iteratedJumpOp (e p).1 s).comp (net.iteratedJumpOp (e p).2 t)) :=
    e.summable_iff.mpr hsum_prod
  rw [hmul, ← e.tsum_eq,
    hsum_sig.tsum_sigma' (fun k ↦ hsum_sig.comp_injective sigma_mk_injective), semigroupOp_def]
  congr 1
  funext k
  rw [net.iteratedJumpOp_add k s t, tsum_fintype]
  exact (Finset.sum_coe_sort (Finset.antidiagonal k)
    (fun p ↦ (net.iteratedJumpOp p.1 s).comp (net.iteratedJumpOp p.2 t))).symm

/-- Strong continuity at $0$: $\|T(t) f - f\|_\infty \to 0$ as $t \to 0^+$. -/
theorem tendsto_semigroupOp_zero (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ net.semigroupOp t f) (𝓝 0) (𝓝 f) := by
  have hlam : 0 < net.rateBound := net.rateBound_pos
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.tendsto_nhds_nhds.mp (net.tendsto_koopmanOp_zero f) (ε / 4) (by positivity)
  have hexp_lim :
      Tendsto (fun t : ℝ≥0 ↦ Real.exp (-net.rateBound * (t : ℝ))) (𝓝 0) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ≥0 ↦ Real.exp (-net.rateBound * (t : ℝ))) := by fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.tendsto_nhds_nhds.mp hexp_lim (ε / (4 * (‖f‖ + 1))) (by positivity)
  set δ₃ : ℝ := ε / (4 * (net.rateBound * (‖f‖ + 1)))
  have hδ₃_pos : 0 < δ₃ := by positivity
  set δ₄ : ℝ := Real.sqrt (ε / (4 * (net.rateBound ^ 2 * (‖f‖ + 1))))
  have hδ₄_pos : 0 < δ₄ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), by positivity, fun t ht ↦ ?_⟩
  have ht1 : dist t 0 < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : dist t 0 < δ₂ := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : dist t 0 < δ₃ :=
    lt_of_lt_of_le ht ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht4 : dist t 0 < δ₄ :=
    lt_of_lt_of_le ht ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  have ht_lt3 : (t : ℝ) < δ₃ := by
    simpa [NNReal.dist_eq, abs_of_nonneg ht_nonneg] using ht3
  have ht_lt4 : (t : ℝ) < δ₄ := by
    simpa [NNReal.dist_eq, abs_of_nonneg ht_nonneg] using ht4
  rw [dist_eq_norm, net.semigroupOp_first_order t f]
  have hsplit :
      (Real.exp (-net.rateBound * (t : ℝ)) • net.koopmanOp t f +
        (net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
          (∫ u in (0 : ℝ)..(t : ℝ),
            net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f))) +
        net.semigroupRemainder t f) - f =
      (Real.exp (-net.rateBound * (t : ℝ)) • (net.koopmanOp t f - f) +
        (Real.exp (-net.rateBound * (t : ℝ)) - 1) • f) +
      (((net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
        (∫ u in (0 : ℝ)..(t : ℝ),
          net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f)))) +
        net.semigroupRemainder t f) := by
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  have hterm1 : ‖Real.exp (-net.rateBound * (t : ℝ)) • (net.koopmanOp t f - f)‖ < ε / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have hexp_le : Real.exp (-net.rateBound * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hk_lt : ‖net.koopmanOp t f - f‖ < ε / 4 := by
      simpa [dist_eq_norm] using hδ₁ ht1
    calc
      Real.exp (-net.rateBound * (t : ℝ)) * ‖net.koopmanOp t f - f‖
        ≤ 1 * ‖net.koopmanOp t f - f‖ :=
          mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ = ‖net.koopmanOp t f - f‖ := one_mul _
      _ < ε / 4 := hk_lt
  have hterm2 : ‖(Real.exp (-net.rateBound * (t : ℝ)) - 1) • f‖ < ε / 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff_lt : |Real.exp (-net.rateBound * (t : ℝ)) - 1| < ε / (4 * (‖f‖ + 1)) := by
      simpa [Real.dist_eq] using hδ₂ ht2
    calc
      |Real.exp (-net.rateBound * (t : ℝ)) - 1| * ‖f‖
        ≤ |Real.exp (-net.rateBound * (t : ℝ)) - 1| * (‖f‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (4 * (‖f‖ + 1))) * (‖f‖ + 1) :=
          mul_lt_mul_of_pos_right hdiff_lt (by positivity)
      _ = ε / 4 := by
          have hne : (4 : ℝ) * (‖f‖ + 1) ≠ 0 := by positivity
          field_simp [hne]
  have hterm3 :
      ‖(net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
        (∫ u in (0 : ℝ)..(t : ℝ),
          net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f)))‖ < ε / 4 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _))]
    have hexp_le : Real.exp (-net.rateBound * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hint_le :
        ‖∫ u in (0 : ℝ)..(t : ℝ),
          net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f))‖ ≤
          ‖f‖ * (t : ℝ) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := ‖f‖)
        (ae_of_all _ fun u _ ↦ ?_)).trans ?_
      · calc
          ‖net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f))‖
            ≤ ‖net.koopmanOp u.toNNReal‖ *
                ‖net.jumpOp (net.koopmanOp (t - u.toNNReal) f)‖ :=
              (net.koopmanOp _).le_opNorm _
          _ ≤ 1 * (‖net.jumpOp‖ * ‖net.koopmanOp (t - u.toNNReal) f‖) :=
              mul_le_mul (net.norm_koopmanOp_le _) ((net.jumpOp).le_opNorm _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * (1 * (‖net.koopmanOp (t - u.toNNReal)‖ * ‖f‖)) := by
              gcongr
              · exact net.norm_jumpOp_le
              · exact (net.koopmanOp _).le_opNorm f
          _ ≤ 1 * (1 * (1 * ‖f‖)) := by
              gcongr; exact net.norm_koopmanOp_le _
          _ = ‖f‖ := by ring
      · rw [sub_zero, abs_of_nonneg ht_nonneg]
    calc
      net.rateBound * Real.exp (-net.rateBound * (t : ℝ)) *
          ‖∫ u in (0 : ℝ)..(t : ℝ),
            net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f))‖
        ≤ (net.rateBound * 1) * ((‖f‖ + 1) * (t : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hlam.le)
            (hint_le.trans (mul_le_mul_of_nonneg_right (by linarith) ht_nonneg))
            (norm_nonneg _) (by positivity)
      _ < net.rateBound * ((‖f‖ + 1) * δ₃) := by
          have hpos : 0 < net.rateBound * (‖f‖ + 1) := by positivity
          nlinarith
      _ = ε / 4 := by
          dsimp only [δ₃]
          have hne : (4 : ℝ) * (net.rateBound * (‖f‖ + 1)) ≠ 0 := by positivity
          field_simp [hne]
  have hterm4 : ‖net.semigroupRemainder t f‖ < ε / 4 := by
    have hx_nonneg : 0 ≤ net.rateBound * (t : ℝ) := mul_nonneg hlam.le ht_nonneg
    have hrem_quad :
        1 - Real.exp (-net.rateBound * (t : ℝ)) * (1 + net.rateBound * (t : ℝ)) ≤
          (net.rateBound * (t : ℝ)) ^ 2 := by
      have hexp_ge : 1 - net.rateBound * (t : ℝ) ≤ Real.exp (-net.rateBound * (t : ℝ)) := by
        linarith [Real.add_one_le_exp (-net.rateBound * (t : ℝ))]
      have hmul :
          (1 - net.rateBound * (t : ℝ)) * (1 + net.rateBound * (t : ℝ)) ≤
            Real.exp (-net.rateBound * (t : ℝ)) * (1 + net.rateBound * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_ge (by linarith)
      nlinarith
    calc
      ‖net.semigroupRemainder t f‖
        ≤ ‖net.semigroupRemainder t‖ * ‖f‖ := (net.semigroupRemainder t).le_opNorm f
      _ ≤ (1 - Real.exp (-net.rateBound * (t : ℝ)) * (1 + net.rateBound * (t : ℝ))) *
            (‖f‖ + 1) :=
          mul_le_mul (net.norm_semigroupRemainder_le t) (by linarith) (norm_nonneg f)
            (sub_nonneg.mpr (by
              have h1 := Real.add_one_le_exp (net.rateBound * (t : ℝ))
              have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-net.rateBound * (t : ℝ)))
              rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at h2
              ring_nf at h2 ⊢
              linarith))
      _ ≤ (net.rateBound * (t : ℝ)) ^ 2 * (‖f‖ + 1) :=
          mul_le_mul_of_nonneg_right hrem_quad (by positivity)
      _ = (net.rateBound ^ 2 * (‖f‖ + 1)) * (t : ℝ) ^ 2 := by ring
      _ < (net.rateBound ^ 2 * (‖f‖ + 1)) * δ₄ ^ 2 := by
          have hsq : (t : ℝ) ^ 2 < δ₄ ^ 2 := sq_lt_sq.mpr (by
            rwa [abs_of_nonneg ht_nonneg, abs_of_nonneg hδ₄_pos.le])
          exact mul_lt_mul_of_pos_left hsq (by positivity)
      _ = ε / 4 := by
          dsimp only [δ₄]
          rw [Real.sq_sqrt (by positivity)]
          have hne : (4 : ℝ) * (net.rateBound ^ 2 * (‖f‖ + 1)) ≠ 0 := by positivity
          field_simp [hne]
  have hpair1 :
      ‖Real.exp (-net.rateBound * (t : ℝ)) • (net.koopmanOp t f - f) +
        (Real.exp (-net.rateBound * (t : ℝ)) - 1) • f‖ < ε / 4 + ε / 4 :=
    (norm_add_le _ _).trans_lt (add_lt_add hterm1 hterm2)
  have hpair2 :
      ‖((net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
        (∫ u in (0 : ℝ)..(t : ℝ),
          net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f)))) +
        net.semigroupRemainder t f‖ < ε / 4 + ε / 4 :=
    (norm_add_le _ _).trans_lt (add_lt_add hterm3 hterm4)
  calc
    ‖(Real.exp (-net.rateBound * (t : ℝ)) • (net.koopmanOp t f - f) +
        (Real.exp (-net.rateBound * (t : ℝ)) - 1) • f) +
      (((net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
        (∫ u in (0 : ℝ)..(t : ℝ),
          net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f)))) +
        net.semigroupRemainder t f)‖
      ≤ ‖Real.exp (-net.rateBound * (t : ℝ)) • (net.koopmanOp t f - f) +
          (Real.exp (-net.rateBound * (t : ℝ)) - 1) • f‖ +
        ‖((net.rateBound * Real.exp (-net.rateBound * (t : ℝ))) •
          (∫ u in (0 : ℝ)..(t : ℝ),
            net.koopmanOp u.toNNReal (net.jumpOp (net.koopmanOp (t - u.toNNReal) f)))) +
          net.semigroupRemainder t f‖ := norm_add_le _ _
    _ < (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := add_lt_add hpair1 hpair2
    _ = ε := by ring

/-- The strongly continuous transition semigroup $(T(t))_{t \ge 0}$ of the bursty gene
regulatory PDMP on $C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$
(Theorem 1, strong continuity assertion, lines 323 and 372–373). -/
def pdmpSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (ZeroAtInftyContinuousMap (GeneState n) ℝ) where
  toFun := net.semigroupOp
  map_zero' := net.semigroupOp_zero
  map_add' := net.semigroupOp_add
  continuousAt_zero' := fun f ↦ by
    rw [ContinuousAt, net.semigroupOp_zero, ContinuousLinearMap.id_apply]
    exact net.tendsto_semigroupOp_zero f

@[simp]
theorem pdmpSemigroup_apply (t : ℝ≥0) :
    net.pdmpSemigroup t = net.semigroupOp t := by
  unfold pdmpSemigroup
  rfl

/-- The deterministic Koopman flow contraction semigroup $(K_t)_{t \ge 0}$ on
$C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$. -/
def koopmanContractionSemigroup :
    TauCeti.Semigroups.ContractionSemigroup
      (ZeroAtInftyContinuousMap (GeneState n) ℝ) where
  toFun := net.koopmanOp
  map_zero' := net.koopmanOp_zero
  map_add' := net.koopmanOp_add
  continuousAt_zero' := fun f ↦ by
    rw [ContinuousAt, net.koopmanOp_zero, ContinuousLinearMap.id_apply]
    exact net.tendsto_koopmanOp_zero f
  contracting := net.norm_koopmanOp_le

@[simp]
theorem koopmanContractionSemigroup_apply (t : ℝ≥0) :
    net.koopmanContractionSemigroup t = net.koopmanOp t := by
  unfold koopmanContractionSemigroup
  rfl

/-- The strongly continuous Koopman flow semigroup $(K_t)_{t \ge 0}$ on
$C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$. -/
def koopmanSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (ZeroAtInftyContinuousMap (GeneState n) ℝ) :=
  net.koopmanContractionSemigroup.toStronglyContinuousSemigroup

@[simp]
theorem koopmanSemigroup_apply (t : ℝ≥0) :
    net.koopmanSemigroup t = net.koopmanOp t := by
  unfold koopmanSemigroup
  rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    net.koopmanContractionSemigroup_apply]

/-- The PDMP transition contraction semigroup $(T(t))_{t \ge 0}$ on
$C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$. -/
def pdmpContractionSemigroup :
    TauCeti.Semigroups.ContractionSemigroup
      (ZeroAtInftyContinuousMap (GeneState n) ℝ) :=
  { net.pdmpSemigroup with
    contracting := net.norm_semigroupOp_le }

@[simp]
theorem pdmpContractionSemigroup_apply (t : ℝ≥0) :
    net.pdmpContractionSemigroup t = net.semigroupOp t := by
  unfold pdmpContractionSemigroup
  rw [← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  exact net.pdmpSemigroup_apply t

theorem pdmpContractionSemigroup_toStronglyContinuousSemigroup :
    net.pdmpContractionSemigroup.toStronglyContinuousSemigroup = net.pdmpSemigroup := by
  unfold pdmpContractionSemigroup
  rfl

end BurstyGeneNetwork

end

end Papers.arxiv_2507_01922
