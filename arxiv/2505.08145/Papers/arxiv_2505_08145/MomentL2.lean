module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Compression.LayerSmooth
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2505_08145.MomentCoefficients

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Layer `L^2` Closure, Product-Measure Lifting, and Conditional-Mean Primitives

This module establishes Tonelli-based `L^2` (`MemLp 2`) closure and integrability across all
layers of the QMLHFL protocol (`blockStep`, `nodeBlock`, `aggStep`, `qmlhflRound`,
`blockGradVec`, `blockGradSq`, `blockDriftSq`, `roundGradVec`, `roundGradSq`, `roundDriftSq`),
universe-lifting and measure-preserving transition bridges, and conditional-mean variance
primitives for `arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.memLp_grad_comp`, `memLp_prod_g_loc`: `L^2` closure for smooth
  global gradients and local stochastic gradient oracle calls.
* `Papers.arxiv_2505_08145.memLp_blockStep`, `memLp_nodeBlock`, `memLp_aggStep`,
  `memLp_qmlhflRound`, `memLp_blockGradVec`, `integrable_blockGradSq`, `integrable_blockDriftSq`,
  `memLp_roundGradVec`, `integrable_roundGradSq`, `integrable_roundDriftSq`: Tonelli-based `L^2`
  closure and integrability across every hierarchical layer.
* `Papers.arxiv_2505_08145.memLp_cond_mean`, `integral_prod_inner_sub_cond_mean_eq_zero`,
  `integral_prod_norm_sub_sq_eq_add_var`, `integral_prod_norm_sub_cond_mean_sq_le`: conditional
  expectation orthogonality and orthogonal variance minimization primitives.

## Source correspondence

* Appendix A (`Proof of Theorem 1`, `QMLHFL_Revised2.tex:905–982`): `L^2` and integrability
  closure enabling Fubini/Tonelli factorization across hierarchical product probability spaces.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u v

/-! ### Smooth Gradient, Local Oracle, and Measure-Preserving Lifting Primitives -/

section L2Primitives

private theorem aestronglyMeasurable_prod_g_loc {N d : ℕ} (H : Hierarchy.{u} N)
    {R_g : Type u} [MeasurableSpace R_g]
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} (μ_g : Measure R_g) {i : H.Node 0}
    (hg_meas : StronglyMeasurable (Function.uncurry (g_loc i)))
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P₀) :
    AEStronglyMeasurable (fun p : Ω₀ × R_g ↦ g_loc i (x p.1) p.2) (P₀.prod μ_g) :=
  ⟨fun p ↦ g_loc i (hx.mk x p.1) p.2, hg_meas.comp_measurable
    ((hx.stronglyMeasurable_mk.measurable.comp measurable_fst).prodMk measurable_snd),
    by filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hx.ae_eq_mk]
        with p hp; simp only [hp]⟩

/-- Composition of an `L`-Lipschitz gradient map `gradF` with an `L^2` vector variable `x` remains
in `L^2`. -/
theorem memLp_grad_comp {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L F gradF) {x : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hx : MemLp x 2 P₀) : MemLp (fun ω ↦ gradF (x ω)) 2 P₀ := by
  have hae := hF.continuous_grad.comp_aestronglyMeasurable hx.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have hdom : Integrable (fun ω ↦ 2 * L ^ 2 * ‖x ω‖ ^ 2 + 2 * ‖gradF 0‖ ^ 2) P₀ :=
    (((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx).const_mul
      (2 * L ^ 2)).add (integrable_const _)
  refine hdom.mono' (hae.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hlip : ‖gradF (x ω) - gradF 0‖ ≤ L * ‖x ω‖ := by
    simpa only [sub_zero] using hF.lipschitz (x ω) 0
  have h0 := norm_add_le (gradF (x ω) - gradF 0) (gradF 0)
  rw [sub_add_cancel] at h0
  have htri : ‖gradF (x ω)‖ ^ 2 ≤ (L * ‖x ω‖ + ‖gradF 0‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h0.trans (by linarith)) 2
  nlinarith [sq_nonneg (L * ‖x ω‖ - ‖gradF 0‖)]

/-- Tonelli `L^2` closure for a single stochastic gradient oracle call `g_loc i (x p.1) p.2` on
`P₀ ⊗ μ_g` under `L`-smoothness of `F` and bounded variance `σ ^ 2`. -/
theorem memLp_prod_g_loc {N d : ℕ} (H : Hierarchy.{u} N)
    {R_g : Type u} [MeasurableSpace R_g]
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {μ_g : Measure R_g} [IsProbabilityMeasure μ_g] {L σ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (i : H.Node 0)
    (hg_meas : StronglyMeasurable (Function.uncurry (g_loc i)))
    (hg_mem : ∀ w, MemLp (g_loc i w) 2 μ_g)
    (hg_var : ∀ w, ∫ r, ‖g_loc i w r - gradF w‖ ^ 2 ∂μ_g ≤ σ ^ 2)
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun p : Ω₀ × R_g ↦ g_loc i (x p.1) p.2) 2 (P₀.prod μ_g) := by
  have hae := aestronglyMeasurable_prod_g_loc H g_loc μ_g hg_meas hx.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have hsq_ae : AEStronglyMeasurable (fun p : Ω₀ × R_g ↦ ‖g_loc i (x p.1) p.2‖ ^ 2) (P₀.prod μ_g) :=
    hae.norm.pow 2
  refine (integrable_prod_iff hsq_ae).mpr ⟨ae_of_all _ fun ω ↦
    (memLp_two_iff_integrable_sq_norm (hg_mem (x ω)).aestronglyMeasurable).mp (hg_mem (x ω)), ?_⟩
  have hgrad := memLp_grad_comp hF hx
  have hdom : Integrable (fun ω ↦ 2 * σ ^ 2 + 2 * ‖gradF (x ω)‖ ^ 2) P₀ :=
    (integrable_const (2 * σ ^ 2)).add
      (((memLp_two_iff_integrable_sq_norm hgrad.aestronglyMeasurable).mp hgrad).const_mul 2)
  refine hdom.mono' hsq_ae.norm.integral_prod_right' (ae_of_all _ fun ω ↦ ?_)
  have hint_lhs := (memLp_two_iff_integrable_sq_norm (hg_mem (x ω)).aestronglyMeasurable).mp
    (hg_mem (x ω))
  have hsub := (hg_mem (x ω)).sub (memLp_const (gradF (x ω)))
  have hint_sub : Integrable (fun r ↦ ‖g_loc i (x ω) r - gradF (x ω)‖ ^ 2) μ_g :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hint_rhs : Integrable
      (fun r ↦ 2 * ‖g_loc i (x ω) r - gradF (x ω)‖ ^ 2 + 2 * ‖gradF (x ω)‖ ^ 2) μ_g :=
    (hint_sub.const_mul 2).add (integrable_const _)
  have hle := integral_mono hint_lhs hint_rhs fun r ↦ by
    have hy := Optimization.norm_add_sq_le_young (g_loc i (x ω) r - gradF (x ω)) (gradF (x ω))
      zero_lt_one
    rw [sub_add_cancel] at hy; norm_num at hy; linarith
  rw [integral_add (hint_sub.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle
  have hnorm : ‖∫ r, ‖‖g_loc i (x ω) r‖ ^ 2‖ ∂μ_g‖ = ∫ r, ‖g_loc i (x ω) r‖ ^ 2 ∂μ_g := by
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hnorm]; linarith [hg_var (x ω)]

/-- Product measure-preserving projection extracting the `r`-step prefix and the `r`-th sample. -/
theorem mp_prod_prefix_stepAt {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {R : Type u} [MeasurableSpace R] (ν : Measure R)
    [IsProbabilityMeasure ν] {M r : ℕ} (hr : r < M) :
    MeasurePreserving (fun p : Ω₀ × LoopSample R M ↦
        ((p.1, loopSamplePrefix (Nat.le_of_lt hr) p.2), loopSampleStepAt r hr p.2))
      (P₀.prod (loopSampleMeasure ν M)) ((P₀.prod (loopSampleMeasure ν r)).prod ν) :=
  (measurePreserving_prodAssoc P₀ (loopSampleMeasure ν r) ν).symm.comp
    ((MeasurePreserving.id P₀).prod (measurePreserving_loopSamplePrefix_prod_stepAt ν hr))

/-- Measure-preserving decomposition of `P₀ ⊗ StepNoise` into child-block noise and quantizer
noise. -/
theorem mp_prod_stepNoiseEquiv {N : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ)
    {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)] (k : Fin N) :
    MeasurePreserving (fun p : Ω₀ × StepNoise H τ R_g R_q k ↦
        ((p.1, (stepNoiseEquiv H τ R_g R_q k p.2).1), (stepNoiseEquiv H τ R_g R_q k p.2).2))
      (P₀.prod (stepNoiseMeasure H τ μ_g μ_q k))
      ((P₀.prod (Measure.pi fun _ : H.Node k.castSucc ↦
          blockNoiseMeasure H τ μ_g μ_q k.val k.isLt)).prod
        (Measure.pi fun _ : H.Node k.castSucc ↦ μ_q k)) :=
  (measurePreserving_prodAssoc P₀ _ _).symm.comp
    ((MeasurePreserving.id P₀).prod (measurePreserving_stepNoiseEquiv H τ μ_g μ_q k))

/-- Product measure-preserving projection evaluating a finite product space at coordinate `i`. -/
theorem mp_prod_pi_eval {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) :
    MeasurePreserving (fun p : Ω₀ × (∀ j, α j) ↦ (p.1, p.2 i))
      (P₀.prod (Measure.pi ν)) (P₀.prod (ν i)) :=
  (MeasurePreserving.id P₀).prod (measurePreserving_eval ν i)

/-- Universe-lifted probability measure on `ULift.{u, v} Ω₀` induced by `P₀`. -/
noncomputable def uliftMeasure {Ω₀ : Type v} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) :
    Measure (ULift.{u, v} Ω₀) := P₀.map (MeasurableEquiv.ulift.{v, u}).symm

theorem uliftMeasure_def {Ω₀ : Type v} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) :
    uliftMeasure.{u, v} P₀ = P₀.map (MeasurableEquiv.ulift.{v, u}).symm := (rfl)

/-- Probability-measure property for `uliftMeasure`. -/
theorem isProb_uliftMeasure {Ω₀ : Type v} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] : IsProbabilityMeasure (uliftMeasure.{u, v} P₀) :=
  ⟨by rw [uliftMeasure_def, Measure.map_apply (MeasurableEquiv.ulift.{v, u}).symm.measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Downward `MeasurableEquiv.ulift` map is measure-preserving from `uliftMeasure P₀` to `P₀`. -/
theorem mp_ulift_down {Ω₀ : Type v} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) :
    MeasurePreserving (MeasurableEquiv.ulift.{v, u}) (uliftMeasure.{u, v} P₀) P₀ :=
  ⟨(MeasurableEquiv.ulift.{v, u}).measurable, by
    rw [uliftMeasure_def, Measure.map_map (MeasurableEquiv.ulift.{v, u}).measurable
      (MeasurableEquiv.ulift.{v, u}).symm.measurable]; simp⟩

private theorem mp_ulift_prod {Ω₀ : Type v} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {R : Type u} [MeasurableSpace R] (ν : Measure R)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : Ω₀ × R ↦ ((MeasurableEquiv.ulift.{v, u}).symm p.1, p.2))
      (P₀.prod ν) ((uliftMeasure.{u, v} P₀).prod ν) :=
  have := isProb_uliftMeasure.{u, v} P₀
  (MeasurePreserving.mk (MeasurableEquiv.ulift.{v, u}).symm.measurable rfl).prod
    (MeasurePreserving.id ν)

/-- Transfers `MemLp f 2` from the universe-lifted product `(uliftMeasure P₀) ⊗ ν` back to
`P₀ ⊗ ν`. -/
theorem memLp_of_ulift {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {R : Type u} [MeasurableSpace R] {ν : Measure R}
    [IsProbabilityMeasure ν] {E : Type*} [NormedAddCommGroup E] {f : Ω₀ × R → E}
    (hf : MemLp (fun p : ULift.{u, v} Ω₀ × R ↦ f (MeasurableEquiv.ulift.{v, u} p.1, p.2)) 2
      ((uliftMeasure.{u, v} P₀).prod ν)) : MemLp f 2 (P₀.prod ν) := by
  have hc := hf.comp_measurePreserving (mp_ulift_prod P₀ ν)
  exact hc.ae_eq (ae_of_all _ fun p ↦ by simp)

/-- Transfers `Integrable f` from `(uliftMeasure P₀) ⊗ ν` back to `P₀ ⊗ ν`. -/
theorem integrable_of_ulift {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {R : Type u} [MeasurableSpace R] {ν : Measure R}
    [IsProbabilityMeasure ν] {E : Type*} [NormedAddCommGroup E] {f : Ω₀ × R → E}
    (hf : Integrable (fun p : ULift.{u, v} Ω₀ × R ↦ f (MeasurableEquiv.ulift.{v, u} p.1, p.2))
      ((uliftMeasure.{u, v} P₀).prod ν)) : Integrable f (P₀.prod ν) := by
  have hc := (mp_ulift_prod P₀ ν).integrable_comp_of_integrable hf
  exact hc.congr (ae_of_all _ fun p ↦ by simp)

/-- Equivalence of product integrals between `P₀ ⊗ ν` and `(uliftMeasure P₀) ⊗ ν`. -/
theorem integral_prod_ulift_eq {Ω₀ : Type v} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {R : Type u} [MeasurableSpace R] (ν : Measure R)
    [IsProbabilityMeasure ν] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ω₀ × R → E) :
    ∫ p : Ω₀ × R, f p ∂(P₀.prod ν) =
      ∫ p : ULift.{u, v} Ω₀ × R, f (MeasurableEquiv.ulift.{v, u} p.1, p.2)
        ∂((uliftMeasure.{u, v} P₀).prod ν) := by
  have hemb :
      MeasurableEmbedding (fun p : Ω₀ × R ↦ ((MeasurableEquiv.ulift.{v, u}).symm p.1, p.2)) :=
    (MeasurableEquiv.ulift.{v, u}).symm.measurableEmbedding.prodMap MeasurableEmbedding.id
  have h := (mp_ulift_prod P₀ ν).integral_comp hemb
    (fun p : ULift.{u, v} Ω₀ × R ↦ f (MeasurableEquiv.ulift.{v, u} p.1, p.2))
  simpa only [MeasurableEquiv.apply_symm_apply] using h

/-- Measure-preserving projection from `P₀ ⊗ BlockNoise (k + 1)` to the `s`-step prefix product
paired with child `v`'s fresh `BlockNoise k`. -/
theorem mp_blockSucc_step_child {N : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ)
    {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)]
    {k : ℕ} (hk : k + 1 < N) {s : ℕ} (hs : s < τ ⟨k + 1, hk⟩)
    (v : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).castSucc) :
    MeasurePreserving (fun p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk ↦
        ((p.1, loopSamplePrefix (Nat.le_of_lt hs) (blockNoiseSuccEquiv H τ R_g R_q hk p.2)),
          (stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
            (loopSampleStepAt s hs (blockNoiseSuccEquiv H τ R_g R_q hk p.2))).1 v))
      (P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk))
      ((P₀.prod (loopSampleMeasure (stepNoiseMeasure H τ μ_g μ_q ⟨k, Nat.lt_of_succ_lt hk⟩) s)).prod
        (blockNoiseMeasure H τ μ_g μ_q k (Nat.lt_of_succ_lt hk))) :=
  let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
  ((MeasurePreserving.id _).prod ((measurePreserving_eval _ v).comp
    (measurePreserving_stepNoiseEquiv_fst H τ μ_g μ_q k'))).comp
      ((mp_prod_prefix_stepAt P₀ (stepNoiseMeasure H τ μ_g μ_q k') hs).comp
        ((MeasurePreserving.id P₀).prod (measurePreserving_blockNoiseSuccEquiv H τ μ_g μ_q hk)))

/-- Measure-preserving projection from `P₀ ⊗ RoundNoise` to child `u`'s top-layer `BlockNoise`. -/
theorem mp_prod_round_child {N : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ)
    {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
    {Ω₀ : Type v} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)] (hN : 0 < N)
    (u : H.Node (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).castSucc) :
    MeasurePreserving (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
        (p.1, (stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          (roundNoiseEquiv H τ R_g R_q hN p.2)).1 u))
      (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN))
      (P₀.prod (blockNoiseMeasure H τ μ_g μ_q (N - 1) (Nat.sub_lt hN zero_lt_one))) :=
  (MeasurePreserving.id P₀).prod (((measurePreserving_eval _ u).comp
    (measurePreserving_stepNoiseEquiv_fst H τ μ_g μ_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)).comp
      (measurePreserving_roundNoiseEquiv H τ μ_g μ_q hN))

/-- Sequential `L^2` closure for `loopIntermediate stepFn m` whenever `stepFn` preserves `L^2`. -/
theorem memLp_prod_loopIntermediate {d : ℕ} {R : Type u} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (stepFn : R → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)},
      MemLp y 2 P₁ → MemLp (fun q : Ω₁ × R ↦ stepFn q.2 (y q.1)) 2 (P₁.prod ν)) :
    ∀ {M : ℕ} (m : ℕ) (hm : m ≤ M) {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
      [IsProbabilityMeasure P₀] {x : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x 2 P₀ →
      MemLp (fun p : Ω₀ × LoopSample R M ↦ loopIntermediate stepFn m hm p.2 (x p.1)) 2
        (P₀.prod (loopSampleMeasure ν M))
  | _, 0, _, _, _, P₀, _, _, hx => by
    simpa only [loopIntermediate_zero] using hx.comp_fst (loopSampleMeasure ν _)
  | M, m + 1, hm, _, _, P₀, _, x, hx => by
    have hprev : MemLp (fun q : _ × LoopSample R m ↦ runLoopSteps stepFn m q.2 (x q.1)) 2
        (P₀.prod (loopSampleMeasure ν m)) := by
      simpa only [loopIntermediate_top] using
        memLp_prod_loopIntermediate ν stepFn hstep m le_rfl P₀ hx
    have hcomp := (hstep _ hprev).comp_measurePreserving (mp_prod_prefix_stepAt P₀ ν hm)
    have heq : (fun p : _ × LoopSample R M ↦ loopIntermediate stepFn (m + 1) hm p.2 (x p.1)) =
        fun p ↦ stepFn (loopSampleStepAt m hm p.2)
          (runLoopSteps stepFn m (loopSamplePrefix (Nat.le_of_lt hm) p.2) (x p.1)) := by
      funext p; rw [loopIntermediate_succ stepFn hm p.2 (x p.1), loopIntermediate_def]
    rw [heq]; exact hcomp

end L2Primitives

/-! ### Multi-Layer `L^2` and Integrability Closure -/

section LayerL2Closure

noncomputable section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  {μ_g : Measure R_g} {μ_q : ∀ n, Measure (R_q n)}
  [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)]
  {L σ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : Fin N → ℝ}
  (hF : TauCeti.HasLipschitzGrad L F gradF)
  (hg_meas : ∀ i, StronglyMeasurable (Function.uncurry (g_loc i)))
  (hg_mem : ∀ i w, MemLp (g_loc i w) 2 μ_g)
  (hg_var : ∀ i w, ∫ r, ‖g_loc i w r - gradF w‖ ^ 2 ∂μ_g ≤ σ ^ 2)
  (hQ_meas : ∀ n, StronglyMeasurable (Function.uncurry (Q n)))
  (hQ_comp : ∀ n, Optimization.IsUnbiasedCompressor (Q n) (μ_q n) (q n))

include hF hg_meas hg_mem hg_var hQ_meas hQ_comp

private theorem memLp_blockStep_max :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      {x : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x 2 P₀ →
      MemLp (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
          blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1)) 2
        (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk))
  | 0, h0, i, m, hm, _, _, P₀, _, x, hx => by
    let i₀ : H.Node 0 := i
    change MemLp (fun p : _ × BlockNoise H τ R_g R_q 0 h0 ↦
        blockStep H τ μ g_loc Q 0 h0 i₀ m hm p.2 (x p.1)) 2 _
    have hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
        [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
        MemLp (fun q : Ω₁ × R_g ↦ localStep H μ g_loc i₀ q.2 (y q.1)) 2 (P₁.prod μ_g) := by
      intro _ _ P₁ _ y hy; simp only [localStep_apply]
      exact (hy.comp_fst μ_g).sub
        ((memLp_prod_g_loc H g_loc hF i₀ (hg_meas i₀) (hg_mem i₀) (hg_var i₀) hy).const_smul μ)
    simp_rw [blockStep_zero]
    exact (memLp_prod_loopIntermediate μ_g (localStep H μ g_loc i₀) hstep m hm P₀
      hx).comp_measurePreserving
        ((MeasurePreserving.id P₀).prod (measurePreserving_blockNoiseZeroEquiv H τ μ_g μ_q h0))
  | k + 1, hk, u, m, hm, _, _, P₀, _, _, hx => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
        [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
        MemLp (fun q : Ω₁ × StepNoise H τ R_g R_q k' ↦ aggStep H τ μ g_loc Q k' u q.2 (y q.1)) 2
          (P₁.prod (stepNoiseMeasure H τ μ_g μ_q k')) := by
      intro _ _ P₁ _ y hy
      let P_c := Measure.pi fun _ : H.Node k'.castSucc ↦ blockNoiseMeasure H τ μ_g μ_q k k'.isLt
      have hv : ∀ v ∈ H.children k' u,
          MemLp (fun q : _ × (H.Node k'.castSucc → BlockNoise H τ R_g R_q k k'.isLt) ↦
              nodeBlock H τ μ g_loc Q k k'.isLt v (q.2 v) (y q.1) - y q.1) 2 (P₁.prod P_c) :=
        fun v _ ↦ by
          have hih : MemLp (fun q : _ × BlockNoise H τ R_g R_q k k'.isLt ↦
              nodeBlock H τ μ g_loc Q k k'.isLt v q.2 (y q.1)) 2
                (P₁.prod (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := by
            simpa only [blockStep_top] using
              memLp_blockStep_max k k'.isLt v (τ ⟨k, k'.isLt⟩) le_rfl P₁ hy
          exact (hih.comp_measurePreserving (mp_prod_pi_eval P₁ (fun _ : H.Node k'.castSucc ↦
            blockNoiseMeasure H τ μ_g μ_q k k'.isLt) v)).sub (hy.comp_fst P_c)
      simpa only [aggStep_apply, Function.comp_def] using
        (IsUnbiasedCompressor.memLp_prod_pi_add_sum_smul (hQ_comp k') (hQ_meas k') (H.children k' u)
          (fun v ↦ (H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) (hy.comp_fst P_c)
          hv).comp_measurePreserving (mp_prod_stepNoiseEquiv H τ P₁ μ_g μ_q k')
    simp_rw [blockStep_succ]
    exact (memLp_prod_loopIntermediate (stepNoiseMeasure H τ μ_g μ_q k')
      (aggStep H τ μ g_loc Q k' u) hstep m hm P₀ hx).comp_measurePreserving
        ((MeasurePreserving.id P₀).prod (measurePreserving_blockNoiseSuccEquiv H τ μ_g μ_q hk))

/-- `L^2` closure for `blockStep` at any layer `k < N` and partial step count `m ≤ τ k`. -/
theorem memLp_blockStep {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
        blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1)) 2
      (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have := isProb_uliftMeasure.{u, v} P₀
  exact memLp_of_ulift (memLp_blockStep_max H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
    k hk u m hm (uliftMeasure.{u, v} P₀) (hx.comp_measurePreserving (mp_ulift_down.{u, v} P₀)))

/-- `L^2` closure for a full `nodeBlock` at any layer `k < N`. -/
theorem memLp_nodeBlock {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
        nodeBlock H τ μ g_loc Q k hk u p.2 (x p.1)) 2
      (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  simpa only [blockStep_top] using
    memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k hk u (τ ⟨k, hk⟩)
      le_rfl hx

/-- `L^2` closure for a single quantized aggregation step `aggStep` at layer `k : Fin N`. -/
theorem memLp_aggStep {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : Fin N) (u : H.Node k.succ)
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun p : Ω₀ × StepNoise H τ R_g R_q k ↦ aggStep H τ μ g_loc Q k u p.2 (x p.1)) 2
      (P₀.prod (stepNoiseMeasure H τ μ_g μ_q k)) := by
  let P_c := Measure.pi fun _ : H.Node k.castSucc ↦ blockNoiseMeasure H τ μ_g μ_q k.val k.isLt
  have hv : ∀ v ∈ H.children k u,
      MemLp (fun q : Ω₀ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt) ↦
          nodeBlock H τ μ g_loc Q k.val k.isLt v (q.2 v) (x q.1) - x q.1) 2 (P₀.prod P_c) :=
    fun v _ ↦ ((memLp_nodeBlock H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k.val k.isLt
      v hx).comp_measurePreserving (mp_prod_pi_eval P₀ (fun _ : H.Node k.castSucc ↦
        blockNoiseMeasure H τ μ_g μ_q k.val k.isLt) v)).sub (hx.comp_fst P_c)
  simpa only [aggStep_apply, Function.comp_def] using
    (IsUnbiasedCompressor.memLp_prod_pi_add_sum_smul (hQ_comp k) (hQ_meas k) (H.children k u)
      (fun v ↦ (H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) (hx.comp_fst P_c)
      hv).comp_measurePreserving (mp_prod_stepNoiseEquiv H τ P₀ μ_g μ_q k)

/-- `L^2` closure for one global QMLHFL round `qmlhflRound`. -/
theorem memLp_qmlhflRound {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hN : 0 < N) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦ qmlhflRound H τ μ g_loc Q hN p.2 (x p.1)) 2
      (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) :=
  ((memLp_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN) hx).comp_measurePreserving
        ((MeasurePreserving.id P₀).prod (measurePreserving_roundNoiseEquiv H τ μ_g μ_q hN))).ae_eq
          (ae_of_all _ fun p ↦ by simp [qmlhflRound_apply])

/-- `L^2` closure for `s` steps of `aggStep` at layer `k`. -/
theorem memLp_runLoopSteps_aggStep {k : Fin N} (u : H.Node k.succ) (s : ℕ)
    {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k) s ↦
        runLoopSteps (aggStep H τ μ g_loc Q k u) s q.2 (x q.1)) 2
      (P₀.prod (loopSampleMeasure (stepNoiseMeasure H τ μ_g μ_q k) s)) := by
  simpa only [loopIntermediate_top] using
    memLp_prod_loopIntermediate (stepNoiseMeasure H τ μ_g μ_q k) (aggStep H τ μ g_loc Q k u)
      (fun _ _ _ hy ↦ memLp_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k u hy)
      s le_rfl P₀ hx

private theorem memLp_blockGradVec_max :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      {x : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x 2 P₀ →
      MemLp (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
          blockGradVec H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)) 2
        (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk))
  | 0, h0, i, m, hm, _, _, P₀, _, _, hx => by
    let i₀ : H.Node 0 := i
    change MemLp (fun p : _ × BlockNoise H τ R_g R_q 0 h0 ↦
        blockGradVec H τ μ g_loc Q gradF 0 h0 i₀ m hm p.2 _) 2 _
    simp_rw [blockGradVec_zero]
    refine memLp_finsetSum Finset.univ fun s _ ↦ memLp_grad_comp hF ?_
    have hb := memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp 0 h0 i₀
      s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) hx
    simpa only [blockStep_zero] using hb
  | k + 1, hk, u, m, hm, _, _, P₀, _, _, hx => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    simp_rw [blockGradVec_succ]
    refine memLp_finsetSum Finset.univ fun s _ ↦ memLp_finsetSum (H.children k' u) fun v _ ↦ ?_
    exact (memLp_blockGradVec_max k k'.isLt v (τ k') le_rfl _ (memLp_runLoopSteps_aggStep H τ μ
      g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp (k := k') u s.val P₀
      hx)).comp_measurePreserving
        (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk (lt_of_lt_of_le s.isLt hm) v)

/-- `L^2` closure for `blockGradVec` at every layer `k < N` and partial step count `m ≤ τ k`. -/
theorem memLp_blockGradVec {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
        blockGradVec H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)) 2
      (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have := isProb_uliftMeasure.{u, v} P₀
  exact memLp_of_ulift (memLp_blockGradVec_max H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp k hk u m hm (uliftMeasure.{u, v} P₀)
    (hx.comp_measurePreserving (mp_ulift_down.{u, v} P₀)))

private theorem integrable_blockGradSq_max :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      {x : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x 2 P₀ →
      Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
          blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1))
        (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk))
  | 0, h0, i, m, hm, _, _, P₀, _, _, hx => by
    let i₀ : H.Node 0 := i
    change Integrable (fun p : _ × BlockNoise H τ R_g R_q 0 h0 ↦
        blockGradSq H τ μ g_loc Q gradF 0 h0 i₀ m hm p.2 _) _
    simp_rw [blockGradSq_zero]
    refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
    have hb := memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp 0 h0 i₀
      s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) hx
    simp_rw [blockStep_zero] at hb
    have hg := memLp_grad_comp hF hb
    exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  | k + 1, hk, u, m, hm, _, _, P₀, _, _, hx => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    simp_rw [blockGradSq_succ]
    refine integrable_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum (H.children k' u) fun v _ ↦ ?_
    exact (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk (lt_of_lt_of_le s.isLt hm)
      v).integrable_comp_of_integrable (integrable_blockGradSq_max k k'.isLt v (τ k') le_rfl _
        (memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
          (k := k') u s.val P₀ hx))

/-- Integrability of `blockGradSq` at every layer `k < N` and partial step count `m ≤ τ k`. -/
theorem integrable_blockGradSq {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
        blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1))
      (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have := isProb_uliftMeasure.{u, v} P₀
  exact integrable_of_ulift (integrable_blockGradSq_max H τ μ g_loc Q hF hg_meas hg_mem hg_var
    hQ_meas hQ_comp k hk u m hm (uliftMeasure.{u, v} P₀)
    (hx.comp_measurePreserving (mp_ulift_down.{u, v} P₀)))

private theorem integrable_blockDriftSq_max :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      {x_ref x : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x_ref 2 P₀ → MemLp x 2 P₀ →
      Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
          blockDriftSq H τ μ g_loc Q (x_ref p.1) k hk u m hm p.2 (x p.1))
        (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk))
  | 0, h0, i, m, hm, _, _, P₀, _, x_ref, x, hxref, hx => by
    let i₀ : H.Node 0 := i
    change Integrable (fun p : _ × BlockNoise H τ R_g R_q 0 h0 ↦
        blockDriftSq H τ μ g_loc Q (x_ref p.1) 0 h0 i₀ m hm p.2 (x p.1)) _
    simp_rw [blockDriftSq_zero]
    refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
    have hb := memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp 0 h0 i₀
      s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) hx
    simp_rw [blockStep_zero] at hb
    have hdiff := hb.sub (hxref.comp_fst _)
    exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  | k + 1, hk, u, m, hm, _, _, P₀, _, x_ref, x, hxref, hx => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    simp_rw [blockDriftSq_succ]
    refine integrable_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum (H.children k' u) fun v _ ↦ ?_
    exact (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk (lt_of_lt_of_le s.isLt hm)
      v).integrable_comp_of_integrable (integrable_blockDriftSq_max k k'.isLt v (τ k') le_rfl _
        (hxref.comp_fst _) (memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var
          hQ_meas hQ_comp (k := k') u s.val P₀ hx))

/-- Integrability of `blockDriftSq` relative to any `L^2` reference variable `x_ref`. -/
theorem integrable_blockDriftSq {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩) {x_ref x : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxref : MemLp x_ref 2 P₀) (hx : MemLp x 2 P₀) :
    Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
        blockDriftSq H τ μ g_loc Q (x_ref p.1) k hk u m hm p.2 (x p.1))
      (P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have := isProb_uliftMeasure.{u, v} P₀
  exact integrable_of_ulift (integrable_blockDriftSq_max H τ μ g_loc Q hF hg_meas hg_mem hg_var
    hQ_meas hQ_comp k hk u m hm (uliftMeasure.{u, v} P₀)
    (hxref.comp_measurePreserving (mp_ulift_down.{u, v} P₀))
    (hx.comp_measurePreserving (mp_ulift_down.{u, v} P₀)))

/-- `L^2` closure for `roundGradVec` across one global round. -/
theorem memLp_roundGradVec {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hN : 0 < N) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
        roundGradVec H τ μ g_loc Q gradF hN p.2 (x p.1)) 2
      (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  simp_rw [roundGradVec_def]
  exact memLp_finsetSum (H.children kTop (topCloud H hN)) fun u _ ↦
    (memLp_blockGradVec H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val kTop.isLt
      u (τ kTop) le_rfl hx).comp_measurePreserving (mp_prod_round_child H τ P₀ μ_g μ_q hN u)

/-- Integrability of `roundGradSq` across one global round. -/
theorem integrable_roundGradSq {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hN : 0 < N) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
        roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1))
      (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  simp_rw [roundGradSq_def]
  exact integrable_finsetSum (H.children kTop (topCloud H hN)) fun u _ ↦
    (mp_prod_round_child H τ P₀ μ_g μ_q hN u).integrable_comp_of_integrable
      (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
        kTop.isLt u (τ kTop) le_rfl hx)

/-- Integrability of `roundDriftSq` across one global round. -/
theorem integrable_roundDriftSq {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hN : 0 < N) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
        roundDriftSq H τ μ g_loc Q hN p.2 (x p.1))
      (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  simp_rw [roundDriftSq_def]
  exact integrable_finsetSum (H.children kTop (topCloud H hN)) fun u _ ↦
    (mp_prod_round_child H τ P₀ μ_g μ_q hN u).integrable_comp_of_integrable
      (integrable_blockDriftSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
        kTop.isLt u (τ kTop) le_rfl hx hx)

end

end LayerL2Closure

/-! ### Conditional Mean and Second-Moment Decomposition Primitives -/

section ConditionalMeanPrimitives

/-- Inner product of two `L^2` functions is integrable. -/
theorem integrable_inner_two {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) ν :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

/-- Jensen inequality for the squared norm of a Bochner integral on a probability space. -/
theorem norm_integral_sq_le_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ω → E} (hf : MemLp f 2 ν) : ‖∫ ω, f ω ∂ν‖ ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂ν := by
  have h1 := hf.integrable one_le_two
  have h2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  set c := ∫ ω, ‖f ω‖ ∂ν
  have hnn : 0 ≤ ∫ ω, (‖f ω‖ - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ ω, (‖f ω‖ - c) ^ 2 = ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖ + c ^ 2 := fun _ ↦ by ring
  simp_rw [hexp] at hnn
  have h1c : Integrable (fun ω ↦ 2 * c * ‖f ω‖) ν := h1.norm.const_mul (2 * c)
  have hsub : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) ν := h2.sub h1c
  rw [integral_add hsub (integrable_const _), integral_sub h2 h1c, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hnn
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans (by nlinarith)

/-- Almost-everywhere slice membership in `L^2(ν)` for a product-`L^2` function. -/
theorem memLp_prod_right_ae {Ω₀ R E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace R]
    {P₀ : Measure Ω₀} {ν : Measure R} [IsProbabilityMeasure P₀] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] {f : Ω₀ × R → E} (hf : MemLp f 2 (P₀.prod ν)) :
    ∀ᵐ ω₀ ∂P₀, MemLp (fun r ↦ f (ω₀, r)) 2 ν := by
  filter_upwards [(hf.integrable one_le_two).prod_right_ae,
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).prod_right_ae]
    with ω₀ h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mpr h2

/-- Conditional expectation `ω₀ ↦ ∫ r, f (ω₀, r) ∂ν` preserves `L^2` membership. -/
theorem memLp_cond_mean {Ω₀ R E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace R]
    {P₀ : Measure Ω₀} {ν : Measure R} [IsProbabilityMeasure P₀] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω₀ × R → E} (hf : MemLp f 2 (P₀.prod ν)) :
    MemLp (fun ω₀ ↦ ∫ r, f (ω₀, r) ∂ν) 2 P₀ := by
  have hae := hf.aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have hdom := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).integral_prod_left
  refine hdom.mono' (hae.norm.pow 2) ?_
  filter_upwards [memLp_prod_right_ae hf] with ω₀ hω₀
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_integral_sq_le_integral_norm_sq hω₀

/-- Orthogonality of any `L^2(P₀)` vector `w` against the centered fluctuation `f - E_ν[f]`. -/
theorem integral_prod_inner_sub_cond_mean_eq_zero {Ω₀ R E : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace R] {P₀ : Measure Ω₀} {ν : Measure R} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Ω₀ × R → E} {w : Ω₀ → E} (hf : MemLp f 2 (P₀.prod ν)) (hw : MemLp w 2 P₀) :
    ∫ p : Ω₀ × R, ⟪w p.1, f p - ∫ r, f (p.1, r) ∂ν⟫_ℝ ∂(P₀.prod ν) = 0 := by
  have hmf := memLp_cond_mean hf
  have hint : Integrable (fun p : Ω₀ × R ↦ ⟪w p.1, f p - ∫ r, f (p.1, r) ∂ν⟫_ℝ) (P₀.prod ν) :=
    integrable_inner_two (hw.comp_fst ν) (hf.sub (hmf.comp_fst ν))
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(hf.integrable one_le_two).prod_right_ae] with ω₀ h1
  have hsub : Integrable (fun r ↦ f (ω₀, r) - ∫ r', f (ω₀, r') ∂ν) ν := h1.sub (integrable_const _)
  rw [integral_inner hsub (w ω₀), integral_sub h1 (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self, inner_zero_right]; rfl

/-- Orthogonal second-moment decomposition around conditional expectation `∫ r, f (p.1, r) ∂ν`. -/
theorem integral_prod_norm_sub_sq_eq_add_var {Ω₀ R E : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace R] {P₀ : Measure Ω₀} {ν : Measure R} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Ω₀ × R → E} {g : Ω₀ → E} (hf : MemLp f 2 (P₀.prod ν)) (hg : MemLp g 2 P₀) :
    ∫ p : Ω₀ × R, ‖f p - g p.1‖ ^ 2 ∂(P₀.prod ν) =
      ∫ p : Ω₀ × R, ‖(∫ r, f (p.1, r) ∂ν) - g p.1‖ ^ 2 ∂(P₀.prod ν) +
        ∫ p : Ω₀ × R, ‖f p - ∫ r, f (p.1, r) ∂ν‖ ^ 2 ∂(P₀.prod ν) := by
  let mf : Ω₀ → E := fun ω₀ ↦ ∫ r, f (ω₀, r) ∂ν
  have hmg : MemLp (fun ω₀ ↦ mf ω₀ - g ω₀) 2 P₀ := (memLp_cond_mean hf).sub hg
  have ha : MemLp (fun p : Ω₀ × R ↦ mf p.1 - g p.1) 2 (P₀.prod ν) := hmg.comp_fst ν
  have hb : MemLp (fun p : Ω₀ × R ↦ f p - mf p.1) 2 (P₀.prod ν) :=
    hf.sub ((memLp_cond_mean hf).comp_fst ν)
  have h1 := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have h2 := (integrable_inner_two ha hb).const_mul 2
  have h3 := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have hexp : ∀ p : Ω₀ × R,
      ‖f p - g p.1‖ ^ 2 = ‖mf p.1 - g p.1‖ ^ 2 + 2 * ⟪mf p.1 - g p.1, f p - mf p.1⟫_ℝ +
        ‖f p - mf p.1‖ ^ 2 := fun p ↦ by
    have : f p - g p.1 = (mf p.1 - g p.1) + (f p - mf p.1) := by abel
    rw [this, norm_add_sq_real]
  simp_rw [hexp]
  have h12 : Integrable (fun p : Ω₀ × R ↦
      ‖mf p.1 - g p.1‖ ^ 2 + 2 * ⟪mf p.1 - g p.1, f p - mf p.1⟫_ℝ) (P₀.prod ν) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_prod_inner_sub_cond_mean_eq_zero hf hmg, mul_zero, add_zero]

/-- Conditional variance minimization: `E[‖f - E_ν[f]‖^2] ≤ E[‖f - g‖^2]` for any `g ∈ L^2(P₀)`.
-/
theorem integral_prod_norm_sub_cond_mean_sq_le {Ω₀ R E : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace R] {P₀ : Measure Ω₀} {ν : Measure R} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Ω₀ × R → E} {g : Ω₀ → E} (hf : MemLp f 2 (P₀.prod ν)) (hg : MemLp g 2 P₀) :
    ∫ p : Ω₀ × R, ‖f p - ∫ r, f (p.1, r) ∂ν‖ ^ 2 ∂(P₀.prod ν) ≤
      ∫ p : Ω₀ × R, ‖f p - g p.1‖ ^ 2 ∂(P₀.prod ν) := by
  rw [integral_prod_norm_sub_sq_eq_add_var hf hg]
  linarith [integral_nonneg (μ := P₀.prod ν) fun p ↦ sq_nonneg ‖(∫ r, f (p.1, r) ∂ν) - g p.1‖]

end ConditionalMeanPrimitives

end Papers.arxiv_2505_08145
