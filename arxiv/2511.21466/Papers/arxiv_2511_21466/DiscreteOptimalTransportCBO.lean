module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21466.BarronNeuralNet
public import Papers.arxiv_2511_21466.ConsensusBasedOpt
public import Papers.arxiv_2511_21466.OptimalTransportCBO
public import Papers.arxiv_2511_21466.WassersteinOverWasserstein

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Discrete Empirical Optimal Transport CBO for Two-Layer Neural Networks

This module formalizes Section 5.3 (*Example 4: Square Approximation*, lines 608–636) of De Deyn,
Herty, and Samaey (`arXiv:2511.21466v3`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Empirical parameter measures (`\eqref{eq:empirical_measures_experiment}`)**:
   `empiricalParamMeasure` as `MeasureTheory.empiricalMeasureP2` on `ParamSpace d`, its product
   Dirac decomposition under `paramEquiv d`, and equality of `meanFieldNet` with
   `scaledTwoLayerNet`.
2. **Noise-free discrete permutation OT-CBO updates**: component updates `otDiscreteDetW`,
   `otDiscreteDetB`, `otDiscreteDetC` (`main.tex` lines 616–620), exact equality with `otCboUpdate`
   via a measurable permutation-realizing map, existence of a Kantorovich optimal transport map
   for distinct particle atoms (`exists_isKantorovichOptimalTransportMap_empiricalParamMeasure`),
   and one-step $W_2$ contraction.
3. **Noisy discrete OT-CBO updates (`\eqref{eq:OT_discrete_w}`–`\eqref{eq:OT_discrete_c}`)**:
   component updates `otDiscreteNoisyW`, `otDiscreteNoisyB`, `otDiscreteNoisyC`, exact first-moment
   and second-moment identities revealing the additive noise floor
   $(d + 2) \tilde{\sigma}^2 \Delta t$,
   one-step $W_2^2$ expectation bound (`expected_wassersteinDist_sq_otDiscreteNoisy_le`), and
   convergence to zero under decaying noise schedules including the $0.9$-every-$100$-steps
   schedule (`tendsto_zero_of_otDiscreteNoisy_schedule`).

## Main declarations

* `empiricalParamMeasure`, `empiricalParamMeasure_toMeasure`,
  `map_paramEquiv_empiricalParamMeasure`, `meanFieldNet_empiricalParamMeasure_eq_scaledTwoLayerNet`.
* `otDiscreteDetW`, `otDiscreteDetB`, `otDiscreteDetC`, `paramMk_otDiscreteDet_eq`,
  `otCboUpdate_empiricalParamMeasure_eq`, `dist_empiricalParamMeasure_otDiscreteDet_le`,
  `exists_isKantorovichOptimalTransportMap_empiricalParamMeasure`.
* `otDiscreteNoisyW`, `otDiscreteNoisyB`, `otDiscreteNoisyC`, `paramMk_otDiscreteNoisy_eq`,
  `expected_otDiscreteNoisy_atom`, `expected_norm_sq_otDiscreteNoisy_sub`,
  `expected_norm_sq_otDiscreteNoisy_sub_stdGaussian`,
  `expected_wassersteinDist_sq_otDiscreteNoisy_le`, `otDiscreteNoiseSchedule`,
  `tendsto_otDiscreteNoiseSchedule_zero`, `tendsto_zero_of_otDiscreteNoisy_schedule`.

## Source correspondence

* `main.tex` (Section 5.3, lines 611–636):
  * Empirical parameter measure `\eqref{eq:empirical_measures_experiment}`:
    `empiricalParamMeasure`, `map_paramEquiv_empiricalParamMeasure`,
    `meanFieldNet_empiricalParamMeasure_eq_scaledTwoLayerNet`.
  * Noise-free `(w, b, c)` permutation updates (lines 616–620):
    `otDiscreteDetW`, `otDiscreteDetB`, `otDiscreteDetC`,
    `otCboUpdate_empiricalParamMeasure_eq`,
    `exists_isKantorovichOptimalTransportMap_empiricalParamMeasure`.
  * Noisy `(w, b, c)` updates `\eqref{eq:OT_discrete_w}`–`\eqref{eq:OT_discrete_c}` and
    geometric noise schedule (lines 622–636): `otDiscreteNoisyW`, `otDiscreteNoisyB`,
    `otDiscreteNoisyC`, `expected_wassersteinDist_sq_otDiscreteNoisy_le`,
    `tendsto_zero_of_otDiscreteNoisy_schedule`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology Papers.arxiv_2511_21466

namespace Papers.arxiv_2511_21466

/-! ### 1. Empirical Parameter Measures `\eqref{eq:empirical_measures_experiment}` -/

section EmpiricalParamMeasures

/-- Uniform $M$-atom empirical parameter measure in $\mathcal{P}_2(\mathbb{R}^{d+2})$
for weights `w`, biases `b`, and output weights `c` (`\eqref{eq:empirical_measures_experiment}`). -/
def empiricalParamMeasure {d M : ℕ} (hM : 0 < M) (w : Fin M → EuclideanSpace ℝ (Fin d))
    (b c : Fin M → ℝ) : TauCeti.WassersteinSpace 2 (ParamSpace d) :=
  MeasureTheory.empiricalMeasureP2 hM (fun i ↦ paramMk (w i) (b i) (c i))

/-- Definitional equation for `empiricalParamMeasure`. -/
theorem empiricalParamMeasure_def {d M : ℕ} (hM : 0 < M)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    empiricalParamMeasure hM w b c =
      MeasureTheory.empiricalMeasureP2 hM (fun i ↦ paramMk (w i) (b i) (c i)) := rfl

/-- Underlying `Measure (ParamSpace d)` of `empiricalParamMeasure`. -/
@[simp]
theorem empiricalParamMeasure_toMeasure {d M : ℕ} (hM : 0 < M)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
      Measure (ParamSpace d)) =
      MeasureTheory.uniformProbMeasure (fun i ↦ paramMk (w i) (b i) (c i)) :=
  MeasureTheory.empiricalMeasureP2_toMeasure hM _

/-- Pushforward of `empiricalParamMeasure` under `paramEquiv d` decomposes explicitly into the
sum of triple product Dirac measures
$\frac{1}{M} \sum_{i=1}^M \delta_{\bm{w}_i} \otimes \delta_{b_i} \otimes \delta_{c_i}$
(`\eqref{eq:empirical_measures_experiment}`). -/
theorem map_paramEquiv_empiricalParamMeasure {d M : ℕ} (hM : 0 < M)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    (((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
      Measure (ParamSpace d))).map (paramEquiv d) =
      (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M,
        (Measure.dirac (w i)).prod ((Measure.dirac (b i)).prod (Measure.dirac (c i))) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [empiricalParamMeasure_toMeasure,
    MeasureTheory.map_uniformProbMeasure _ (paramEquiv d).continuous.measurable,
    MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_def,
    Fintype.card_fin]
  simp_rw [Function.comp_apply, paramEquiv_apply, paramW_paramMk, paramB_paramMk, paramC_paramMk,
    Measure.dirac_prod_dirac]
  rw [← Finset.smul_sum, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hM), ENNReal.ofReal_natCast]

/-- Evaluating `meanFieldNet σ` at `empiricalParamMeasure` reproduces `scaledTwoLayerNet`. -/
theorem meanFieldNet_empiricalParamMeasure_eq_scaledTwoLayerNet {d M : ℕ} (hM : 0 < M)
    (σ : ℝ → ℝ) (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanFieldNet σ (empiricalParamMeasure hM w b c) x = scaledTwoLayerNet σ w b c x :=
  (scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2 hM σ w b c x).symm

end EmpiricalParamMeasures

/-! ### 2. Noise-Free Discrete OT-CBO Updates and `otCboUpdate` Correspondence -/

section NoiseFreeDiscreteOT

/-- Noise-free discrete OT-CBO update for hidden-layer weights $\bm{w}_i$ (`main.tex` line 617). -/
def otDiscreteDetW {d M : ℕ} (dt : ℝ) (w wBar : Fin M → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin M)) (i : Fin M) : EuclideanSpace ℝ (Fin d) :=
  w i - dt • (w i - wBar (σ i))

theorem otDiscreteDetW_def {d M : ℕ} (dt : ℝ) (w wBar : Fin M → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetW dt w wBar σ i = w i - dt • (w i - wBar (σ i)) := rfl

@[simp] theorem otDiscreteDetW_zero {d M : ℕ} (w wBar : Fin M → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetW 0 w wBar σ i = w i := by simp [otDiscreteDetW_def]

@[simp] theorem otDiscreteDetW_one {d M : ℕ} (w wBar : Fin M → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetW 1 w wBar σ i = wBar (σ i) := by simp [otDiscreteDetW_def]

/-- Noise-free discrete OT-CBO update for hidden-layer biases $b_i$ (`main.tex` line 618). -/
def otDiscreteDetB {M : ℕ} (dt : ℝ) (b bBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) : ℝ :=
  b i - dt * (b i - bBar (σ i))

theorem otDiscreteDetB_def {M : ℕ} (dt : ℝ) (b bBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetB dt b bBar σ i = b i - dt * (b i - bBar (σ i)) := rfl

@[simp] theorem otDiscreteDetB_zero {M : ℕ} (b bBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetB 0 b bBar σ i = b i := by simp [otDiscreteDetB_def]

@[simp] theorem otDiscreteDetB_one {M : ℕ} (b bBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetB 1 b bBar σ i = bBar (σ i) := by simp [otDiscreteDetB_def]

/-- Noise-free discrete OT-CBO update for output weights $c_i$ (`main.tex` line 619). -/
def otDiscreteDetC {M : ℕ} (dt : ℝ) (c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) : ℝ :=
  c i - dt * (c i - cBar (σ i))

theorem otDiscreteDetC_def {M : ℕ} (dt : ℝ) (c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetC dt c cBar σ i = c i - dt * (c i - cBar (σ i)) := rfl

@[simp] theorem otDiscreteDetC_zero {M : ℕ} (c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetC 0 c cBar σ i = c i := by simp [otDiscreteDetC_def]

@[simp] theorem otDiscreteDetC_one {M : ℕ} (c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    otDiscreteDetC 1 c cBar σ i = cBar (σ i) := by simp [otDiscreteDetC_def]

/-- Combining the component updates `(otDiscreteDetW, otDiscreteDetB, otDiscreteDetC)` via
`paramMk` equals the geodesic convex combination `(1 - dt) • θ_i + dt • θBar_{σ(i)}`. -/
theorem paramMk_otDiscreteDet_eq {d M : ℕ} (dt : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    paramMk (otDiscreteDetW dt w wBar σ i) (otDiscreteDetB dt b bBar σ i)
        (otDiscreteDetC dt c cBar σ i) =
      (1 - dt) • paramMk (w i) (b i) (c i) +
        dt • paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i)) := by
  rw [← paramMk_paramW_paramB_paramC ((1 - dt) • paramMk (w i) (b i) (c i) +
    dt • paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i)))]
  simp only [paramW_add, paramW_smul, paramW_paramMk, paramB_add, paramB_smul, paramB_paramMk,
    paramC_add, paramC_smul, paramC_paramMk]
  congr 1
  · ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, otDiscreteDetW_def]
    ring
  · simp only [otDiscreteDetB_def]; ring
  · simp only [otDiscreteDetC_def]; ring

/-- Whenever a measurable map `T : ParamSpace d → ParamSpace d` matches the permutation
assignment `θ_i ↦ θBar_{σ(i)}` on every atom, the OT-CBO measure update `otCboUpdate` equals
the empirical measure of `(otDiscreteDetW, otDiscreteDetB, otDiscreteDetC)`. -/
theorem otCboUpdate_empiricalParamMeasure_eq {d M : ℕ} (hM : 0 < M) (dt : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (T : ParamSpace d → ParamSpace d) (hT_meas : Measurable T)
    (hT_eq : ∀ i : Fin M,
      T (paramMk (w i) (b i) (c i)) = paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i)))
    (hT : MemLp T 2
      ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d))) :
    otCboUpdate dt (empiricalParamMeasure hM w b c) T hT =
      empiricalParamMeasure hM (otDiscreteDetW dt w wBar σ)
        (otDiscreteDetB dt b bBar σ) (otDiscreteDetC dt c cBar σ) := by
  have hm : Measurable (fun x : ParamSpace d ↦ (1 - dt) • x + dt • T x) :=
    (measurable_id.const_smul (1 - dt)).add (hT_meas.const_smul dt)
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [otCboUpdate_toMeasure, otCboNextMeasure_def, empiricalParamMeasure_toMeasure,
    empiricalParamMeasure_toMeasure, MeasureTheory.map_uniformProbMeasure _ hm]
  congr 1
  ext i
  simp [Function.comp_apply, hT_eq i, paramMk_otDiscreteDet_eq]

/-- Unconditional $W_2$ contraction of the noise-free discrete `(w, b, c)` update along any
Birkhoff-optimal permutation `σ` for `Δt ∈ [0, 1]`. -/
theorem dist_empiricalParamMeasure_otDiscreteDet_le {d M : ℕ} (hM : 0 < M)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M))
    (hσ : dist (empiricalParamMeasure hM w b c) (empiricalParamMeasure hM wBar bBar cBar) ^ 2 =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        dist (paramMk (w i) (b i) (c i)) (paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))) ^ 2)
    {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1) :
    dist (empiricalParamMeasure hM (otDiscreteDetW Δt w wBar σ)
        (otDiscreteDetB Δt b bBar σ) (otDiscreteDetC Δt c cBar σ))
      (empiricalParamMeasure hM wBar bBar cBar) ≤
      (1 - Δt) * dist (empiricalParamMeasure hM w b c)
        (empiricalParamMeasure hM wBar bBar cBar) := by
  set θ : Fin M → ParamSpace d := fun i ↦ paramMk (w i) (b i) (c i)
  set θBar : Fin M → ParamSpace d := fun i ↦ paramMk (wBar i) (bBar i) (cBar i)
  set θNext : Fin M → ParamSpace d := fun i ↦
    paramMk (otDiscreteDetW Δt w wBar σ i) (otDiscreteDetB Δt b bBar σ i)
      (otDiscreteDetC Δt c cBar σ i)
  have h1dt : 0 ≤ 1 - Δt := sub_nonneg.2 hΔt.2
  have hsq :
      dist (empiricalParamMeasure hM (otDiscreteDetW Δt w wBar σ)
        (otDiscreteDetB Δt b bBar σ) (otDiscreteDetC Δt c cBar σ))
        (empiricalParamMeasure hM wBar bBar cBar) ^ 2 ≤
        ((1 - Δt) * dist (empiricalParamMeasure hM w b c)
          (empiricalParamMeasure hM wBar bBar cBar)) ^ 2 := by
    rw [empiricalParamMeasure_def, empiricalParamMeasure_def]
    refine (MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_le_perm hM θNext θBar σ).trans_eq ?_
    have hterm : ∀ i : Fin M,
        dist (θNext i) (θBar (σ i)) ^ 2 = (1 - Δt) ^ 2 * dist (θ i) (θBar (σ i)) ^ 2 :=
      fun i ↦ by
        have hdiff : θNext i - θBar (σ i) = (1 - Δt) • (θ i - θBar (σ i)) := by
          dsimp only [θNext]
          rw [paramMk_otDiscreteDet_eq]
          module
        rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg h1dt, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    dsimp only [θ, θBar]
    rw [mul_left_comm, ← hσ, ← empiricalParamMeasure_def]
    ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h1dt dist_nonneg) two_ne_zero).1 hsq

/-- **Exact Kantorovich optimal transport map and geodesic equality for distinct neuron atoms**:
if the atoms `i ↦ paramMk (w i) (b i) (c i)` of particle `n` are injective, then any
Birkhoff-optimal permutation `σ` induces a measurable Kantorovich optimal transport map `T`
witnessing exact equality between `otCboUpdate` and the discrete `(w, b, c)` update in
`main.tex` lines 616–620. -/
theorem exists_isKantorovichOptimalTransportMap_empiricalParamMeasure {d M : ℕ} (hM : 0 < M)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (hinj : Function.Injective (fun i : Fin M ↦ paramMk (w i) (b i) (c i)))
    (σ : Equiv.Perm (Fin M))
    (hσ : dist (empiricalParamMeasure hM w b c) (empiricalParamMeasure hM wBar bBar cBar) ^ 2 =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        dist (paramMk (w i) (b i) (c i)) (paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))) ^ 2) :
    ∃ (T : ParamSpace d → ParamSpace d),
      Measurable T ∧
      ∃ (hT_opt : TauCeti.IsKantorovichOptimalTransportMap
        (fun z : ParamSpace d × ParamSpace d ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
          Measure (ParamSpace d))
        ((empiricalParamMeasure hM wBar bBar cBar : ProbabilityMeasure (ParamSpace d)) :
          Measure (ParamSpace d)) T),
      (∀ i : Fin M,
        T (paramMk (w i) (b i) (c i)) = paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))) ∧
      ∀ {Δt : ℝ}, Δt ∈ Set.Icc (0 : ℝ) 1 →
        otCboUpdate Δt (empiricalParamMeasure hM w b c) T
          (memLp_of_hasLaw_wassersteinSpace _ _ T hT_opt.toHasLaw) =
          empiricalParamMeasure hM (otDiscreteDetW Δt w wBar σ)
            (otDiscreteDetB Δt b bBar σ) (otDiscreteDetC Δt c cBar σ) ∧
        dist (empiricalParamMeasure hM (otDiscreteDetW Δt w wBar σ)
            (otDiscreteDetB Δt b bBar σ) (otDiscreteDetC Δt c cBar σ))
          (empiricalParamMeasure hM wBar bBar cBar) =
          (1 - Δt) * dist (empiricalParamMeasure hM w b c)
            (empiricalParamMeasure hM wBar bBar cBar) := by
  set θ : Fin M → ParamSpace d := fun i ↦ paramMk (w i) (b i) (c i)
  set θBar : Fin M → ParamSpace d := fun i ↦ paramMk (wBar i) (bBar i) (cBar i)
  let T : ParamSpace d → ParamSpace d :=
    fun x ↦ ∑ i : Fin M, if x = θ i then θBar (σ i) else 0
  have hT_meas : Measurable T :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const
  have hT_eq : ∀ i : Fin M, T (θ i) = θBar (σ i) := fun i ↦ by
    dsimp only [T]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show θ i ≠ θ j from fun heq ↦ hji (hinj heq).symm]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hlaw : HasLaw T
      ((empiricalParamMeasure hM wBar bBar cBar : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d))
      ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d)) := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    rw [empiricalParamMeasure_toMeasure, empiricalParamMeasure_toMeasure,
      MeasureTheory.map_uniformProbMeasure _ hT_meas, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_def,
      MeasureTheory.finiteProbMeasure_def]
    conv_rhs => rw [← Equiv.sum_comp σ]
    dsimp only [θ, θBar] at hT_eq
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp_apply, hT_eq i]
  have hπc : TauCeti.IsCoupling
      (TauCeti.graphPlan T
        ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
          Measure (ParamSpace d)))
      ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d))
      ((empiricalParamMeasure hM wBar bBar cBar : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d)) :=
    TauCeti.isCoupling_graphPlan hlaw
  have hint :
      ∫ z : ParamSpace d × ParamSpace d, ‖z.1 - z.2‖ ^ 2
        ∂TauCeti.graphPlan T
          ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
            Measure (ParamSpace d)) ≤
        dist (empiricalParamMeasure hM w b c) (empiricalParamMeasure hM wBar bBar cBar) ^ 2 := by
    have hcont : Continuous (fun z : ParamSpace d × ParamSpace d ↦ ‖z.1 - z.2‖ ^ 2) := by
      fun_prop
    rw [TauCeti.integral_graphPlan hT_meas.aemeasurable hcont.aestronglyMeasurable,
      empiricalParamMeasure_toMeasure, MeasureTheory.integral_uniformProbMeasure,
      Fintype.card_fin, smul_eq_mul, hσ]
    refine le_of_eq (congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [dist_eq_norm, hT_eq i]
  have hopt_ed :
      TauCeti.IsOptimalCoupling (fun z : ParamSpace d × ParamSpace d ↦ edist z.1 z.2 ^ (2 : ℝ))
      (TauCeti.graphPlan T
        ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
          Measure (ParamSpace d)))
      ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d))
      ((empiricalParamMeasure hM wBar bBar cBar : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d)) :=
    TauCeti.WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq hπc hint
  have hopt_half : TauCeti.IsOptimalCoupling
      (fun z : ParamSpace d × ParamSpace d ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan T
        ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
          Measure (ParamSpace d)))
      ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d))
      ((empiricalParamMeasure hM wBar bBar cBar : ProbabilityMeasure (ParamSpace d)) :
        Measure (ParamSpace d)) :=
    TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two hopt_ed
  have hc_aem : AEMeasurable
      (fun z : ParamSpace d × ParamSpace d ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan T
        ((empiricalParamMeasure hM w b c : ProbabilityMeasure (ParamSpace d)) :
          Measure (ParamSpace d))) :=
    TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable
  have hT_opt :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hlaw hc_aem).2
      hopt_half
  refine ⟨T, hT_meas, hT_opt, hT_eq, fun {Δt} hΔt ↦ ?_⟩
  have hupd := otCboUpdate_empiricalParamMeasure_eq hM Δt w wBar b bBar c cBar σ T hT_meas hT_eq
    (memLp_of_hasLaw_wassersteinSpace _ _ T hT_opt.toHasLaw)
  refine ⟨hupd, ?_⟩
  rw [← hupd]
  exact dist_otCboUpdate_target _ _ T hT_opt hΔt

end NoiseFreeDiscreteOT

/-! ### 3. Noisy Discrete OT-CBO Updates (`\eqref{eq:OT_discrete_w}`–`\eqref{eq:OT_discrete_c}`) -/

section NoisyDiscreteOT

/-- Noisy discrete OT-CBO update for hidden-layer weights $\bm{w}_i$
(`\eqref{eq:OT_discrete_w}`). -/
def otDiscreteNoisyW {d M : ℕ} (dt lam sigma : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin M))
    (ξW : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) : EuclideanSpace ℝ (Fin d) :=
  w i - (lam * dt) • (w i - wBar (σ i)) + (sigma * Real.sqrt dt) • ξW i

theorem otDiscreteNoisyW_def {d M : ℕ} (dt lam sigma : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin M))
    (ξW : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    otDiscreteNoisyW dt lam sigma w wBar σ ξW i =
      w i - (lam * dt) • (w i - wBar (σ i)) + (sigma * Real.sqrt dt) • ξW i := rfl

@[simp] theorem otDiscreteNoisyW_sigma_zero {d M : ℕ} (dt lam : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin M))
    (ξW : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    otDiscreteNoisyW dt lam 0 w wBar σ ξW i = otDiscreteDetW (lam * dt) w wBar σ i := by
  simp [otDiscreteNoisyW_def, otDiscreteDetW_def]

/-- Noisy discrete OT-CBO update for hidden-layer biases $b_i$
(`\eqref{eq:OT_discrete_b}`). -/
def otDiscreteNoisyB {M : ℕ} (dt lam sigma : ℝ) (b bBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (ξB : Fin M → ℝ) (i : Fin M) : ℝ :=
  b i - lam * dt * (b i - bBar (σ i)) + sigma * Real.sqrt dt * ξB i

theorem otDiscreteNoisyB_def {M : ℕ} (dt lam sigma : ℝ) (b bBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (ξB : Fin M → ℝ) (i : Fin M) :
    otDiscreteNoisyB dt lam sigma b bBar σ ξB i =
      b i - lam * dt * (b i - bBar (σ i)) + sigma * Real.sqrt dt * ξB i := rfl

@[simp] theorem otDiscreteNoisyB_sigma_zero {M : ℕ} (dt lam : ℝ) (b bBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (ξB : Fin M → ℝ) (i : Fin M) :
    otDiscreteNoisyB dt lam 0 b bBar σ ξB i = otDiscreteDetB (lam * dt) b bBar σ i := by
  simp [otDiscreteNoisyB_def, otDiscreteDetB_def]

/-- Noisy discrete OT-CBO update for output weights $c_i$
(`\eqref{eq:OT_discrete_c}`). -/
def otDiscreteNoisyC {M : ℕ} (dt lam sigma : ℝ) (c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (ξC : Fin M → ℝ) (i : Fin M) : ℝ :=
  c i - lam * dt * (c i - cBar (σ i)) + sigma * Real.sqrt dt * ξC i

theorem otDiscreteNoisyC_def {M : ℕ} (dt lam sigma : ℝ) (c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (ξC : Fin M → ℝ) (i : Fin M) :
    otDiscreteNoisyC dt lam sigma c cBar σ ξC i =
      c i - lam * dt * (c i - cBar (σ i)) + sigma * Real.sqrt dt * ξC i := rfl

@[simp] theorem otDiscreteNoisyC_sigma_zero {M : ℕ} (dt lam : ℝ) (c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (ξC : Fin M → ℝ) (i : Fin M) :
    otDiscreteNoisyC dt lam 0 c cBar σ ξC i = otDiscreteDetC (lam * dt) c cBar σ i := by
  simp [otDiscreteNoisyC_def, otDiscreteDetC_def]

/-- Bundled `ParamSpace d` identity combining `\eqref{eq:OT_discrete_w}`–`\eqref{eq:OT_discrete_c}`.
-/
theorem paramMk_otDiscreteNoisy_eq {d M : ℕ} (dt lam sigma : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (ξW : Fin M → EuclideanSpace ℝ (Fin d)) (ξB ξC : Fin M → ℝ)
    (i : Fin M) :
    paramMk (otDiscreteNoisyW dt lam sigma w wBar σ ξW i)
        (otDiscreteNoisyB dt lam sigma b bBar σ ξB i)
        (otDiscreteNoisyC dt lam sigma c cBar σ ξC i) =
      paramMk (w i) (b i) (c i) -
        (lam * dt) • (paramMk (w i) (b i) (c i) - paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))) +
        (sigma * Real.sqrt dt) • paramMk (ξW i) (ξB i) (ξC i) := by
  rw [← paramMk_paramW_paramB_paramC (paramMk (w i) (b i) (c i) -
    (lam * dt) • (paramMk (w i) (b i) (c i) - paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))) +
    (sigma * Real.sqrt dt) • paramMk (ξW i) (ξB i) (ξC i))]
  simp [otDiscreteNoisyW_def, otDiscreteNoisyB_def, otDiscreteNoisyC_def]

/-- First-moment expectation of a single noisy discrete OT-CBO neuron atom under centered noise. -/
theorem expected_otDiscreteNoisy_atom {d M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (dt lam sigma : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) {ξ : Ω → ParamSpace d}
    (hξ_int : Integrable ξ P) (hξ_mean : ∫ ω, ξ ω ∂P = 0) (i : Fin M) :
    ∫ ω, paramMk
        (otDiscreteNoisyW dt lam sigma w wBar σ (fun _ ↦ paramW (ξ ω)) i)
        (otDiscreteNoisyB dt lam sigma b bBar σ (fun _ ↦ paramB (ξ ω)) i)
        (otDiscreteNoisyC dt lam sigma c cBar σ (fun _ ↦ paramC (ξ ω)) i) ∂P =
      (1 - lam * dt) • paramMk (w i) (b i) (c i) +
        (lam * dt) • paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i)) := by
  set θi : ParamSpace d := paramMk (w i) (b i) (c i)
  set θBari : ParamSpace d := paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))
  have hexp : ∀ ω : Ω,
      paramMk (otDiscreteNoisyW dt lam sigma w wBar σ (fun _ ↦ paramW (ξ ω)) i)
          (otDiscreteNoisyB dt lam sigma b bBar σ (fun _ ↦ paramB (ξ ω)) i)
          (otDiscreteNoisyC dt lam sigma c cBar σ (fun _ ↦ paramC (ξ ω)) i) =
        (θi - (lam * dt) • (θi - θBari)) + (sigma * Real.sqrt dt) • ξ ω := fun ω ↦ by
    rw [paramMk_otDiscreteNoisy_eq, paramMk_paramW_paramB_paramC]
  have hint : Integrable (fun ω ↦ (sigma * Real.sqrt dt) • ξ ω) P :=
    hξ_int.smul (sigma * Real.sqrt dt)
  simp_rw [hexp]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_smul, hξ_mean, smul_zero, add_zero]
  module

/-- **Single-neuron expected squared distance after one noisy discrete OT-CBO step**: because the
additive noise $\tilde{\sigma} \sqrt{\Delta t}\, \xi$ in `\eqref{eq:OT_discrete_w}`–
`\eqref{eq:OT_discrete_c}` does not vanish at the barycenter, it produces the additive variance
floor $(d + 2) \tilde{\sigma}^2 \Delta t$. -/
theorem expected_norm_sq_otDiscreteNoisy_sub {d M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {dt : ℝ} (hdt : 0 ≤ dt) (lam sigma : ℝ)
    (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) {ξ : Ω → ParamSpace d}
    (hξ_int : ∀ j : Fin (d + 2), Integrable (fun ω ↦ ξ ω j) P)
    (hξ_sq : ∀ j : Fin (d + 2), Integrable (fun ω ↦ ξ ω j ^ 2) P)
    (hξ_mean : ∀ j : Fin (d + 2), ∫ ω, ξ ω j ∂P = 0)
    (hξ_var : ∀ j : Fin (d + 2), ∫ ω, ξ ω j ^ 2 ∂P = 1) (i : Fin M) :
    ∫ ω, ‖paramMk
        (otDiscreteNoisyW dt lam sigma w wBar σ (fun _ ↦ paramW (ξ ω)) i)
        (otDiscreteNoisyB dt lam sigma b bBar σ (fun _ ↦ paramB (ξ ω)) i)
        (otDiscreteNoisyC dt lam sigma c cBar σ (fun _ ↦ paramC (ξ ω)) i) -
        paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))‖ ^ 2 ∂P =
      (1 - lam * dt) ^ 2 *
        ‖paramMk (w i) (b i) (c i) - paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))‖ ^ 2 +
        ((d + 2 : ℕ) : ℝ) * sigma ^ 2 * dt := by
  set θi : ParamSpace d := paramMk (w i) (b i) (c i)
  set θBari : ParamSpace d := paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))
  have hexp : ∀ ω : Ω,
      ‖paramMk (otDiscreteNoisyW dt lam sigma w wBar σ (fun _ ↦ paramW (ξ ω)) i)
          (otDiscreteNoisyB dt lam sigma b bBar σ (fun _ ↦ paramB (ξ ω)) i)
          (otDiscreteNoisyC dt lam sigma c cBar σ (fun _ ↦ paramC (ξ ω)) i) - θBari‖ ^ 2 =
        ∑ j : Fin (d + 2),
          (((1 - lam * dt) ^ 2 * (θi j - θBari j) ^ 2) +
            (2 * (1 - lam * dt) * (θi j - θBari j) * sigma * Real.sqrt dt) * ξ ω j +
            (sigma ^ 2 * dt) * (ξ ω j ^ 2)) := fun ω ↦ by
    rw [paramMk_otDiscreteNoisy_eq, paramMk_paramW_paramB_paramC,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq_dt : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt
    calc
      (θi j - lam * dt * (θi j - θBari j) + sigma * Real.sqrt dt * ξ ω j - θBari j) ^ 2
          = (1 - lam * dt) ^ 2 * (θi j - θBari j) ^ 2 +
              2 * (1 - lam * dt) * (θi j - θBari j) * sigma * Real.sqrt dt * ξ ω j +
              sigma ^ 2 * Real.sqrt dt ^ 2 * ξ ω j ^ 2 := by ring
      _ = _ := by rw [hsq_dt]
  simp_rw [hexp]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (d + 2))), Integrable (fun ω ↦
      ((1 - lam * dt) ^ 2 * (θi j - θBari j) ^ 2) +
        (2 * (1 - lam * dt) * (θi j - θBari j) * sigma * Real.sqrt dt) * ξ ω j +
        (sigma ^ 2 * dt) * (ξ ω j ^ 2)) P := fun j _ ↦
    ((integrable_const _).add ((hξ_int j).const_mul _)).add ((hξ_sq j).const_mul _)
  rw [integral_finsetSum Finset.univ hint_j]
  have hterm : ∀ j : Fin (d + 2),
      (∫ ω, (((1 - lam * dt) ^ 2 * (θi j - θBari j) ^ 2) +
        (2 * (1 - lam * dt) * (θi j - θBari j) * sigma * Real.sqrt dt) * ξ ω j +
        (sigma ^ 2 * dt) * (ξ ω j ^ 2)) ∂P) =
        (1 - lam * dt) ^ 2 * (θi j - θBari j) ^ 2 + sigma ^ 2 * dt := fun j ↦ by
    rw [integral_add, integral_add]
    · rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        hξ_mean j, hξ_var j]
      ring
    · exact integrable_const _
    · exact (hξ_int j).const_mul _
    · exact (integrable_const _).add ((hξ_int j).const_mul _)
    · exact (hξ_sq j).const_mul _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← PiLp.sub_apply, ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- Instantiation of `expected_norm_sq_otDiscreteNoisy_sub` on standard Gaussian noise
$\xi \sim \mathcal{N}(0, I_{d+2})$ (`stdGaussian (ParamSpace d)`). -/
theorem expected_norm_sq_otDiscreteNoisy_sub_stdGaussian {d M : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    (lam sigma : ℝ) (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    ∫ ξ : ParamSpace d, ‖paramMk
        (otDiscreteNoisyW dt lam sigma w wBar σ (fun _ ↦ paramW ξ) i)
        (otDiscreteNoisyB dt lam sigma b bBar σ (fun _ ↦ paramB ξ) i)
        (otDiscreteNoisyC dt lam sigma c cBar σ (fun _ ↦ paramC ξ) i) -
        paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))‖ ^ 2
        ∂stdGaussian (ParamSpace d) =
      (1 - lam * dt) ^ 2 *
        ‖paramMk (w i) (b i) (c i) - paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))‖ ^ 2 +
        ((d + 2 : ℕ) : ℝ) * sigma ^ 2 * dt :=
  expected_norm_sq_otDiscreteNoisy_sub (stdGaussian (ParamSpace d)) hdt lam sigma w wBar b bBar
    c cBar σ
    (fun j ↦ (stdGaussian_coord_moments j j).1)
    (fun j ↦ by simpa [sq] using (stdGaussian_coord_moments j j).2.1)
    (fun j ↦ (stdGaussian_coord_moments j j).2.2.1)
    (fun j ↦ by simpa [sq] using (stdGaussian_coord_moments j j).2.2.2)
    i

/-- **Expected $W_2^2$ contraction with additive noise floor**: under centered unit-variance
per-neuron noise $\xi_{n,i}^k$ and `0 ≤ dt`, the expected squared Wasserstein distance between
the noisy empirical measure in `\eqref{eq:OT_discrete_w}`–`\eqref{eq:OT_discrete_c}` and the
empirical barycenter satisfies
$\mathbb{E}[W_2^2(\hat{\mu}', \bar{\mu})] \le
(1 - \lambda \Delta t)^2 W_2^2(\hat{\mu}, \bar{\mu}) + (d + 2) \tilde{\sigma}^2 \Delta t$. -/
theorem expected_wassersteinDist_sq_otDiscreteNoisy_le {d M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hM : 0 < M) {dt : ℝ} (hdt : 0 ≤ dt)
    (lam sigma : ℝ) (w wBar : Fin M → EuclideanSpace ℝ (Fin d)) (b bBar c cBar : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M))
    (hσ : dist (empiricalParamMeasure hM w b c) (empiricalParamMeasure hM wBar bBar cBar) ^ 2 =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        dist (paramMk (w i) (b i) (c i)) (paramMk (wBar (σ i)) (bBar (σ i)) (cBar (σ i))) ^ 2)
    {ξ : Ω → Fin M → ParamSpace d}
    (hξ_int : ∀ (i : Fin M) (j : Fin (d + 2)), Integrable (fun ω ↦ ξ ω i j) P)
    (hξ_sq : ∀ (i : Fin M) (j : Fin (d + 2)), Integrable (fun ω ↦ ξ ω i j ^ 2) P)
    (hξ_mean : ∀ (i : Fin M) (j : Fin (d + 2)), ∫ ω, ξ ω i j ∂P = 0)
    (hξ_var : ∀ (i : Fin M) (j : Fin (d + 2)), ∫ ω, ξ ω i j ^ 2 ∂P = 1) :
    ∫ ω, dist (empiricalParamMeasure hM
        (otDiscreteNoisyW dt lam sigma w wBar σ (fun i ↦ paramW (ξ ω i)))
        (otDiscreteNoisyB dt lam sigma b bBar σ (fun i ↦ paramB (ξ ω i)))
        (otDiscreteNoisyC dt lam sigma c cBar σ (fun i ↦ paramC (ξ ω i))))
        (empiricalParamMeasure hM wBar bBar cBar) ^ 2 ∂P ≤
      (1 - lam * dt) ^ 2 *
        dist (empiricalParamMeasure hM w b c) (empiricalParamMeasure hM wBar bBar cBar) ^ 2 +
        ((d + 2 : ℕ) : ℝ) * sigma ^ 2 * dt := by
  let θNext : Ω → Fin M → ParamSpace d := fun ω i ↦ paramMk
    (otDiscreteNoisyW dt lam sigma w wBar σ (fun m ↦ paramW (ξ ω m)) i)
    (otDiscreteNoisyB dt lam sigma b bBar σ (fun m ↦ paramB (ξ ω m)) i)
    (otDiscreteNoisyC dt lam sigma c cBar σ (fun m ↦ paramC (ξ ω m)) i)
  let θBar : Fin M → ParamSpace d := fun i ↦ paramMk (wBar i) (bBar i) (cBar i)
  have hcoord_aem : ∀ (i : Fin M) (j : Fin (d + 2)),
      AEMeasurable (fun ω ↦ ξ ω i j) P :=
    fun i j ↦ (hξ_int i j).aestronglyMeasurable.aemeasurable
  have hξ_aem : AEMeasurable ξ P := by
    refine aemeasurable_pi_iff.2 fun i ↦ ?_
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 (hcoord_aem i))
  have hθNext_eq : θNext = fun ω i ↦
      paramMk (w i) (b i) (c i) -
        (lam * dt) • (paramMk (w i) (b i) (c i) - θBar (σ i)) +
        (sigma * Real.sqrt dt) • ξ ω i := by
    ext ω i j
    have h := paramMk_otDiscreteNoisy_eq dt lam sigma w wBar b bBar c cBar σ
      (fun m ↦ paramW (ξ ω m)) (fun m ↦ paramB (ξ ω m)) (fun m ↦ paramC (ξ ω m)) i
    simp only [paramMk_paramW_paramB_paramC] at h
    exact congrArg (fun v : ParamSpace d ↦ v j) h
  have hθNext_aem : AEMeasurable θNext P := by
    rw [hθNext_eq]
    refine aemeasurable_pi_iff.2 fun i ↦ ?_
    exact ((measurable_const.add ((measurable_pi_apply i).const_smul
      (sigma * Real.sqrt dt)))).comp_aemeasurable hξ_aem
  have hemp_cont : Continuous (MeasureTheory.empiricalMeasureP2 (E := ParamSpace d) hM) := by
    refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_)
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.2 hM
    have hsq : dist (MeasureTheory.empiricalMeasureP2 hM x)
        (MeasureTheory.empiricalMeasureP2 hM y) ^ 2 ≤ dist x y ^ 2 := by
      refine (MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_le_perm hM x y 1).trans ?_
      rw [inv_mul_le_iff₀ hM_pos]
      calc ∑ i : Fin M, dist (x i) (y ((1 : Equiv.Perm (Fin M)) i)) ^ 2
          ≤ ∑ _ : Fin M, dist x y ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y i) 2
        _ = (M : ℝ) * dist x y ^ 2 := by simp
    simpa using (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
  have hdist_aem : AEMeasurable
      (fun ω ↦ dist (MeasureTheory.empiricalMeasureP2 hM (θNext ω))
        (empiricalParamMeasure hM wBar bBar cBar) ^ 2) P :=
    ((continuous_id.dist continuous_const).pow 2).measurable.comp_aemeasurable
      (hemp_cont.measurable.comp_aemeasurable hθNext_aem)
  have hnorm_int : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ ‖θNext ω i - θBar (σ i)‖ ^ 2) P := by
    intro i _
    have hexp : (fun ω ↦ ‖θNext ω i - θBar (σ i)‖ ^ 2) = fun ω ↦ ∑ j : Fin (d + 2),
        (((1 - lam * dt) ^ 2 * (paramMk (w i) (b i) (c i) j - θBar (σ i) j) ^ 2) +
          (2 * (1 - lam * dt) * (paramMk (w i) (b i) (c i) j - θBar (σ i) j) *
            sigma * Real.sqrt dt) * ξ ω i j +
          (sigma ^ 2 * dt) * (ξ ω i j ^ 2)) := by
      ext ω
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrArg (fun f : Ω → Fin M → ParamSpace d ↦ f ω i j) hθNext_eq
      simp only [PiLp.sub_apply, hj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq_dt : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt
      calc ((paramMk (w i) (b i) (c i) j -
              lam * dt * (paramMk (w i) (b i) (c i) j - θBar (σ i) j) +
              sigma * Real.sqrt dt * ξ ω i j) - θBar (σ i) j) ^ 2
          = (1 - lam * dt) ^ 2 * (paramMk (w i) (b i) (c i) j - θBar (σ i) j) ^ 2 +
              2 * (1 - lam * dt) * (paramMk (w i) (b i) (c i) j - θBar (σ i) j) *
                sigma * Real.sqrt dt * ξ ω i j +
              sigma ^ 2 * Real.sqrt dt ^ 2 * ξ ω i j ^ 2 := by ring
        _ = _ := by rw [hsq_dt]
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((integrable_const _).add ((hξ_int i j).const_mul _)).add ((hξ_sq i j).const_mul _)
  have hrhs_int :
      Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖θNext ω i - θBar (σ i)‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ hnorm_int).const_mul _
  have hpw : ∀ ω : Ω,
      dist (MeasureTheory.empiricalMeasureP2 hM (θNext ω))
          (empiricalParamMeasure hM wBar bBar cBar) ^ 2 ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M, ‖θNext ω i - θBar (σ i)‖ ^ 2 := fun ω ↦ by
    rw [empiricalParamMeasure_def]
    simpa only [dist_eq_norm] using
      MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_le_perm hM (θNext ω) θBar σ
  have hdist_int :
      Integrable (fun ω ↦ dist (MeasureTheory.empiricalMeasureP2 hM (θNext ω))
        (empiricalParamMeasure hM wBar bBar cBar) ^ 2) P := by
    refine hrhs_int.mono' hdist_aem.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpw ω
  calc ∫ ω, dist (empiricalParamMeasure hM
          (otDiscreteNoisyW dt lam sigma w wBar σ (fun i ↦ paramW (ξ ω i)))
          (otDiscreteNoisyB dt lam sigma b bBar σ (fun i ↦ paramB (ξ ω i)))
          (otDiscreteNoisyC dt lam sigma c cBar σ (fun i ↦ paramC (ξ ω i))))
          (empiricalParamMeasure hM wBar bBar cBar) ^ 2 ∂P
      = ∫ ω, dist (MeasureTheory.empiricalMeasureP2 hM (θNext ω))
          (empiricalParamMeasure hM wBar bBar cBar) ^ 2 ∂P := rfl
    _ ≤ ∫ ω, (M : ℝ)⁻¹ * ∑ i : Fin M, ‖θNext ω i - θBar (σ i)‖ ^ 2 ∂P :=
        integral_mono hdist_int hrhs_int hpw
    _ = (M : ℝ)⁻¹ * ∑ i : Fin M, ∫ ω, ‖θNext ω i - θBar (σ i)‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ hnorm_int]
    _ = (M : ℝ)⁻¹ * ∑ i : Fin M,
          ((1 - lam * dt) ^ 2 * ‖paramMk (w i) (b i) (c i) - θBar (σ i)‖ ^ 2 +
            ((d + 2 : ℕ) : ℝ) * sigma ^ 2 * dt) := by
        refine congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        exact expected_norm_sq_otDiscreteNoisy_sub P hdt lam sigma w wBar b bBar c cBar σ
          (hξ_int i) (hξ_sq i) (hξ_mean i) (hξ_var i) i
    _ = (1 - lam * dt) ^ 2 *
          dist (empiricalParamMeasure hM w b c) (empiricalParamMeasure hM wBar bBar cBar) ^ 2 +
          ((d + 2 : ℕ) : ℝ) * sigma ^ 2 * dt := by
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        dsimp only [θBar]
        simp_rw [← dist_eq_norm]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul, ← Finset.mul_sum,
          mul_left_comm, ← hσ]

/-- Step-decay noise schedule reducing the diffusion amplitude $\tilde{\sigma}^k$ by a factor
`ρ` (`0.9` in Section 5.3, `main.tex` line 635) every `period` iterations (`100` in Section 5.3).
-/
def otDiscreteNoiseSchedule (sigma0 rho : ℝ) (period k : ℕ) : ℝ :=
  sigma0 * rho ^ (k / period)

theorem otDiscreteNoiseSchedule_def (sigma0 rho : ℝ) (period k : ℕ) :
    otDiscreteNoiseSchedule sigma0 rho period k = sigma0 * rho ^ (k / period) := rfl

/-- When `0 ≤ ρ < 1` and `0 < period`, `otDiscreteNoiseSchedule sigma0 rho period k` converges
to `0` as `k → ∞`. -/
theorem tendsto_otDiscreteNoiseSchedule_zero (sigma0 : ℝ) {rho : ℝ}
    (hrho_nn : 0 ≤ rho) (hrho_lt : rho < 1) {period : ℕ} (hp : 0 < period) :
    Tendsto (otDiscreteNoiseSchedule sigma0 rho period) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ rho ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrho_nn hrho_lt
  have hdiv : Tendsto (fun k : ℕ ↦ k / period) atTop atTop :=
    tendsto_atTop_atTop.2 fun m ↦ ⟨m * period, fun k hk ↦ (Nat.le_div_iff_mul_le hp).2 hk⟩
  change Tendsto (fun k : ℕ ↦ sigma0 * rho ^ (k / period)) atTop (𝓝 0)
  simpa only [Function.comp_apply, mul_zero] using (hpow.comp hdiv).const_mul sigma0

/-- **Convergence to zero under decaying noise schedule (`main.tex` lines 627–635)**: if a
nonnegative variance sequence `v` satisfies `v (k + 1) ≤ r * v k + (d + 2) * (σ_k)^2 * Δt` with
`0 ≤ r < 1` and `σ_k → 0`, then `v k → 0`. -/
theorem tendsto_zero_of_otDiscreteNoisy_schedule {d : ℕ} {v sigma : ℕ → ℝ} {r dt : ℝ}
    (hv : ∀ k, 0 ≤ v k) (hr_nn : 0 ≤ r) (hr_lt : r < 1) (hdt : 0 ≤ dt)
    (hstep : ∀ k, v (k + 1) ≤ r * v k + ((d + 2 : ℕ) : ℝ) * sigma k ^ 2 * dt)
    (hsigma : Tendsto sigma atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  let err : ℕ → ℝ := fun k ↦ ((d + 2 : ℕ) : ℝ) * sigma k ^ 2 * dt
  have herr_nn : ∀ k, 0 ≤ err k := fun k ↦ by positivity
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ sigma k ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using hsigma.pow 2
    simpa only [err, mul_zero, zero_mul] using (hsq.const_mul ((d + 2 : ℕ) : ℝ)).mul_const dt
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hhalf : 0 < (1 - r) * (ε / 2) := mul_pos (sub_pos.2 hr_lt) (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 herr_lim ((1 - r) * (ε / 2)) hhalf
  have hK₁' : ∀ k ≥ K₁, err k < (1 - r) * (ε / 2) := fun k hk ↦ by
    have := hK₁ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn k)] at this
  have hr_pow : Tendsto (fun m : ℕ ↦ r ^ m * v K₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const (v K₁)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hr_pow (ε / 2) (half_pos hε)
  refine ⟨K₁ + K₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv k)]
  have hind : ∀ m : ℕ, v (K₁ + m) ≤ r ^ m * v K₁ + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul, le_add_iff_nonneg_right]
      exact (half_pos hε).le
    | succ m ih =>
      calc v (K₁ + (m + 1))
          = v ((K₁ + m) + 1) := by ring_nf
        _ ≤ r * v (K₁ + m) + err (K₁ + m) := hstep (K₁ + m)
        _ ≤ r * (r ^ m * v K₁ + ε / 2) + (1 - r) * (ε / 2) := by
            gcongr
            exact (hK₁' (K₁ + m) (Nat.le_add_right K₁ m)).le
        _ = r ^ (m + 1) * v K₁ + ε / 2 := by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm_ge : K₂ ≤ K₂ + m := Nat.le_add_right K₂ m
  have hr_lt_half : r ^ (K₂ + m) * v K₁ < ε / 2 := by
    have := hK₂ (K₂ + m) hm_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_nn _) (hv K₁))] at this
  have hbd := hind (K₂ + m)
  rw [show K₁ + (K₂ + m) = K₁ + K₂ + m by omega] at hbd
  linarith

end NoisyDiscreteOT

end Papers.arxiv_2511_21466
