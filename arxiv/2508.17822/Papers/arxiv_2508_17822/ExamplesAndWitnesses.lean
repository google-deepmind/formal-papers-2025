module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import Papers.arxiv_2508_17822.Defs
public import Papers.arxiv_2508_17822.SnrSensitivity
public import Papers.arxiv_2508_17822.SensitivityBounds
public import Papers.arxiv_2508_17822.GcnSensitivityBounds
import Papers.arxiv_2508_17822.PoissonAndEnsembles
import Papers.arxiv_2508_17822.OptimalConnectivity
public import Papers.arxiv_2508_17822.SbmHomophily
public import Papers.arxiv_2508_17822.SbmBounds
public import Papers.arxiv_2508_17822.PlantedPartition
public import Papers.arxiv_2508_17822.SbmFirstOrder
public import Papers.arxiv_2508_17822.SbmSecondOrder

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Concrete Non-Vacuity Witnesses and Counterexamples

This module provides non-degenerate joint inhabitants for the main theorems of Rubin, Loomba, and
Jones, *Limits of message passing for node classification: How class-bottlenecks restrict
signal-to-noise ratio* (`arXiv:2508.17822v1`), together with finite counterexamples for statement
discrepancies documented in `README.md` (`## Formalization Notes`):

1. **Concrete `FeatureModel` & Figure 1(b)-(c) SNR witness (`witnessFeatureModel`)**:
   - Independent Rademacher product space (`σ = φ = ψ = 1`, `dIn = 2`) on `path5Graph` (`Fin 5`)
     with two classes (`Fin 2`), verifying Figure 1(b) bottleneck impossibility (`SNR = 1/3 ≤ 1/2`)
     and Figure 1(c) mild bottleneck advantage (`SNR = 2/3 > 1/2`) via `snr_sgcEval_iid`,
     `snr_nodewiseMap_iid`, `snr_featureMat_iid`, and `snr_gt_fnn_iff_sensitivity_condition`.
2. **Non-kink `ℓ = 2` MPNN sensitivity witnesses on `path5Graph`**:
   - Linear SGC (`sgcEval`), positive-bias isotropic ReLU MPNN (`biasedReluMPNN`) avoiding all
     kinks at `X = 0`, and smooth anisotropic MPNN (`anisotropicWitnessMPNN`).
3. **Concrete sparse planted-partition SBM ensemble (`sbmWitnessProb`)**:
   - Proves `isSparseEnsemble_sbmWitnessProb` unconditionally (`|V n| = 2(n + 10)`, `k = 2`,
     `h = 1/4`, `d_n = log(n + 10)`) and jointly satisfies `sbm_higher_order_homophily_bounds`,
     `planted_partition_connectivity`, `sbm_homophily_order_one_le`, and
     `sbm_homophily_order_two_le` unconditionally under standard Lean axioms.
4. **`lemma:full_jacobian` (`main.tex:1528`) counterexamples**:
   - Negative-shift failure (`0 ≤ M.shift` omitted) and omitted `|·|` sign failure (`L1528` vs
     `L1569`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal Topology unitInterval
open scoped Papers.arxiv_2508_17822

namespace Papers.arxiv_2508_17822

/-! ### 1. Concrete Non-Degenerate `FeatureModel` and Figure 1(b)-(c) Witness -/

section FeatureWitness

/-- Fair Bernoulli coin probability measure on `Bool`. -/
noncomputable def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

scoped instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Symmetric Rademacher `±1` map on `Bool`. -/
def radBool (b : Bool) : ℝ := if b then 1 else -1

/-- Signal index space `(c, q) ∈ Fin 2 × Fin 2` for the `Fin 5` two-class witness. -/
abbrev WitnessSigIdx := Fin 2 × Fin 2

/-- Noise index space `γ ⊕ ε ∈ Fin 2 ⊕ (Fin 5 × Fin 2)` for the `Fin 5` witness. -/
abbrev WitnessNoiseIdx := Fin 2 ⊕ (Fin 5 × Fin 2)

/-- Product sample space separating independent class signals (`ω.1`) and noise (`ω.2`). -/
abbrev WitnessOmega := (WitnessSigIdx → Bool) × (WitnessNoiseIdx → Bool)

/-- Independent signal product measure on `WitnessSigIdx → Bool`. -/
noncomputable def witnessP₁ : Measure (WitnessSigIdx → Bool) :=
  Measure.pi (fun _ ↦ coinMeasure)

/-- Independent noise product measure on `WitnessNoiseIdx → Bool`. -/
noncomputable def witnessP₂ : Measure (WitnessNoiseIdx → Bool) :=
  Measure.pi (fun _ ↦ coinMeasure)

scoped instance instIsProbabilityMeasureWitnessP₁ : IsProbabilityMeasure witnessP₁ := by
  unfold witnessP₁
  infer_instance

scoped instance instIsProbabilityMeasureWitnessP₂ : IsProbabilityMeasure witnessP₂ := by
  unfold witnessP₂
  infer_instance

/-- Joint product probability measure on `WitnessOmega`. -/
noncomputable def witnessP : Measure WitnessOmega :=
  witnessP₁.prod witnessP₂

scoped instance instIsProbabilityMeasureWitnessP : IsProbabilityMeasure witnessP := by
  unfold witnessP
  infer_instance

private lemma radBool_measurable : Measurable radBool :=
  measurable_of_countable radBool

private lemma abs_radBool_le (b : Bool) : |radBool b| ≤ 1 := by
  cases b <;> simp [radBool]

private lemma integral_radBool_coin : ∫ b : Bool, radBool b ∂coinMeasure = 0 := by
  have h1 : Integrable radBool ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have h2 : Integrable radBool ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  rw [coinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [radBool]

private lemma integral_radBool_sq_coin : ∫ b : Bool, radBool b * radBool b ∂coinMeasure = 1 := by
  have h1 : Integrable (fun b ↦ radBool b * radBool b) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    Integrable.smul_measure (integrable_dirac (by simp [radBool])) (by simp)
  have h2 : Integrable (fun b ↦ radBool b * radBool b) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    Integrable.smul_measure (integrable_dirac (by simp [radBool])) (by simp)
  rw [coinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [radBool]

private lemma integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {g : Ω₁ → Ω₂}
    (hg : MeasurePreserving g μ₁ μ₂) {f : Ω₂ → ℝ} (hf : AEStronglyMeasurable f μ₂) :
    ∫ x, f (g x) ∂μ₁ = ∫ y, f y ∂μ₂ := by
  have hmap := integral_map hg.measurable.aemeasurable (hg.map_eq.symm ▸ hf)
  rw [hg.map_eq] at hmap
  exact hmap.symm

private lemma pi_eval_mean_zero {ι : Type*} [Fintype ι] (i : ι) :
    ∫ ω : ι → Bool, radBool (ω i) ∂Measure.pi (fun _ : ι ↦ coinMeasure) = 0 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ coinMeasure) i
  rw [show (fun ω : ι → Bool ↦ radBool (ω i)) = fun ω ↦ radBool (Function.eval i ω) from rfl,
    integral_comp_measurePreserving hmp radBool_measurable.aestronglyMeasurable]
  exact integral_radBool_coin

private lemma pi_eval_cov_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    cov[fun ω : ι → Bool ↦ radBool (ω i), fun ω : ι → Bool ↦ radBool (ω j);
      Measure.pi (fun _ : ι ↦ coinMeasure)] = if i = j then 1 else 0 := by
  let μ : Measure (ι → Bool) := Measure.pi (fun _ : ι ↦ coinMeasure)
  have hmeas : ∀ k : ι, Measurable (fun ω : ι → Bool ↦ radBool (ω k)) := fun k ↦
    radBool_measurable.comp (measurable_pi_apply k)
  have hmem : ∀ k : ι, MemLp (fun ω : ι → Bool ↦ radBool (ω k)) 2 μ := fun k ↦
    MemLp.of_bound (hmeas k).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_radBool_le (ω k))
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), covariance_self (hmem i).aemeasurable,
      variance_eq_integral (hmem i).aemeasurable, pi_eval_mean_zero i]
    have hmp := measurePreserving_eval (fun _ : ι ↦ coinMeasure) i
    simp_rw [sub_zero, sq]
    rw [show (fun ω : ι → Bool ↦ radBool (ω i) * radBool (ω i)) =
        fun ω ↦ (fun b ↦ radBool b * radBool b) (Function.eval i ω) from rfl,
      integral_comp_measurePreserving hmp (f := fun b ↦ radBool b * radBool b)
        (radBool_measurable.mul radBool_measurable).aestronglyMeasurable]
    exact integral_radBool_sq_coin
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    have hind_pi : iIndepFun (fun (k : ι) (ω : ι → Bool) ↦ ω k) μ :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hind : IndepFun (fun ω : ι → Bool ↦ radBool (ω i))
        (fun ω : ι → Bool ↦ radBool (ω j)) μ :=
      (hind_pi.indepFun hij).comp radBool_measurable radBool_measurable
    exact hind.covariance_eq_zero (hmem i) (hmem j)

private lemma fst_eval_mean_zero (i : WitnessSigIdx) :
    ∫ ω : WitnessOmega, radBool (ω.1 i) ∂witnessP = 0 := by
  have hmp : MeasurePreserving Prod.fst witnessP witnessP₁ := measurePreserving_fst
  have hm : Measurable (fun x : WitnessSigIdx → Bool ↦ radBool (x i)) :=
    radBool_measurable.comp (measurable_pi_apply i)
  rw [show (fun ω : WitnessOmega ↦ radBool (ω.1 i)) =
      fun ω ↦ (fun x : WitnessSigIdx → Bool ↦ radBool (x i)) ω.1 from rfl,
    integral_comp_measurePreserving hmp hm.aestronglyMeasurable]
  exact pi_eval_mean_zero i

private lemma snd_eval_mean_zero (i : WitnessNoiseIdx) :
    ∫ ω : WitnessOmega, radBool (ω.2 i) ∂witnessP = 0 := by
  have hmp : MeasurePreserving Prod.snd witnessP witnessP₂ := measurePreserving_snd
  have hm : Measurable (fun x : WitnessNoiseIdx → Bool ↦ radBool (x i)) :=
    radBool_measurable.comp (measurable_pi_apply i)
  rw [show (fun ω : WitnessOmega ↦ radBool (ω.2 i)) =
      fun ω ↦ (fun x : WitnessNoiseIdx → Bool ↦ radBool (x i)) ω.2 from rfl,
    integral_comp_measurePreserving hmp hm.aestronglyMeasurable]
  exact pi_eval_mean_zero i

private lemma cov_comp_measurePreserving {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {g : Ω₁ → Ω₂}
    (hg : MeasurePreserving g μ₁ μ₂) {f₁ f₂ : Ω₂ → ℝ} (hf₁ : MemLp f₁ 2 μ₂)
    (hf₂ : MemLp f₂ 2 μ₂) :
    cov[f₁ ∘ g, f₂ ∘ g; μ₁] = cov[f₁, f₂; μ₂] := by
  rw [covariance_eq_sub (hf₁.comp_measurePreserving hg) (hf₂.comp_measurePreserving hg),
    covariance_eq_sub hf₁ hf₂]
  have hmul : ∫ x, (f₁ ∘ g * f₂ ∘ g) x ∂μ₁ = ∫ y, (f₁ * f₂) y ∂μ₂ :=
    integral_comp_measurePreserving hg (f := f₁ * f₂)
      (hf₁.aestronglyMeasurable.mul hf₂.aestronglyMeasurable)
  have h1 : ∫ x, (f₁ ∘ g) x ∂μ₁ = ∫ y, f₁ y ∂μ₂ :=
    integral_comp_measurePreserving hg hf₁.aestronglyMeasurable
  have h2 : ∫ x, (f₂ ∘ g) x ∂μ₁ = ∫ y, f₂ y ∂μ₂ :=
    integral_comp_measurePreserving hg hf₂.aestronglyMeasurable
  rw [hmul, h1, h2]

private lemma fst_eval_cov_eq (i j : WitnessSigIdx) :
    cov[fun ω : WitnessOmega ↦ radBool (ω.1 i), fun ω : WitnessOmega ↦ radBool (ω.1 j);
      witnessP] = if i = j then 1 else 0 := by
  have hmp : MeasurePreserving Prod.fst witnessP witnessP₁ := measurePreserving_fst
  have h1 : MemLp (fun x : WitnessSigIdx → Bool ↦ radBool (x i)) 2 witnessP₁ :=
    MemLp.of_bound (radBool_measurable.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_radBool_le (x i))
  have h2 : MemLp (fun x : WitnessSigIdx → Bool ↦ radBool (x j)) 2 witnessP₁ :=
    MemLp.of_bound (radBool_measurable.comp (measurable_pi_apply j)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_radBool_le (x j))
  rw [show (fun ω : WitnessOmega ↦ radBool (ω.1 i)) =
      (fun x : WitnessSigIdx → Bool ↦ radBool (x i)) ∘ Prod.fst from rfl,
    show (fun ω : WitnessOmega ↦ radBool (ω.1 j)) =
      (fun x : WitnessSigIdx → Bool ↦ radBool (x j)) ∘ Prod.fst from rfl,
    cov_comp_measurePreserving hmp h1 h2]
  exact pi_eval_cov_eq i j

private lemma snd_eval_cov_eq (i j : WitnessNoiseIdx) :
    cov[fun ω : WitnessOmega ↦ radBool (ω.2 i), fun ω : WitnessOmega ↦ radBool (ω.2 j);
      witnessP] = if i = j then 1 else 0 := by
  have hmp : MeasurePreserving Prod.snd witnessP witnessP₂ := measurePreserving_snd
  have h1 : MemLp (fun x : WitnessNoiseIdx → Bool ↦ radBool (x i)) 2 witnessP₂ :=
    MemLp.of_bound (radBool_measurable.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_radBool_le (x i))
  have h2 : MemLp (fun x : WitnessNoiseIdx → Bool ↦ radBool (x j)) 2 witnessP₂ :=
    MemLp.of_bound (radBool_measurable.comp (measurable_pi_apply j)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_radBool_le (x j))
  rw [show (fun ω : WitnessOmega ↦ radBool (ω.2 i)) =
      (fun x : WitnessNoiseIdx → Bool ↦ radBool (x i)) ∘ Prod.snd from rfl,
    show (fun ω : WitnessOmega ↦ radBool (ω.2 j)) =
      (fun x : WitnessNoiseIdx → Bool ↦ radBool (x j)) ∘ Prod.snd from rfl,
    cov_comp_measurePreserving hmp h1 h2]
  exact pi_eval_cov_eq i j

/-- Concrete non-degenerate `FeatureModel` on `V = Fin 5`, `κ = Fin 2`, `dIn = 2`, with isotropic
unit covariance matrices `Σ = Φ = Ψ = 1`. -/
noncomputable def witnessFeatureModel :
    FeatureModel (inferInstance : MeasurableSpace WitnessOmega) witnessP (Fin 5) (Fin 2) 2 where
  mSignal := MeasurableSpace.comap Prod.fst inferInstance
  mSignal_le := measurable_fst.comap_le
  mNoise := MeasurableSpace.comap Prod.snd inferInstance
  mNoise_le := measurable_snd.comap_le
  indep_signal_noise := by
    rw [← IndepFun_iff_Indep]
    unfold witnessP
    exact indepFun_prod measurable_id measurable_id
  mu c ω := WithLp.toLp 2 fun q ↦ radBool (ω.1 (c, q))
  gamma ω := WithLp.toLp 2 fun q ↦ radBool (ω.2 (Sum.inl q))
  eps j ω := WithLp.toLp 2 fun q ↦ radBool (ω.2 (Sum.inr (j, q)))
  sigmaCov := 1
  phiCov := 1
  psiCov := 1
  mu_measurable c q := by
    have h1 : Measurable (fun x : WitnessSigIdx → Bool ↦ radBool (x (c, q))) :=
      radBool_measurable.comp (measurable_pi_apply (c, q))
    exact h1.comp (measurable_iff_comap_le.mpr le_rfl)
  mu_memLp c q := by
    have hmeas : Measurable (fun ω : WitnessOmega ↦ radBool (ω.1 (c, q))) :=
      radBool_measurable.comp ((measurable_pi_apply (c, q)).comp measurable_fst)
    exact MemLp.of_bound
      (show AEStronglyMeasurable
          (fun ω : WitnessOmega ↦ (WithLp.toLp 2 fun q' ↦ radBool (ω.1 (c, q'))).ofLp q)
          witnessP from hmeas.aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_radBool_le (ω.1 (c, q)))
  gamma_measurable q := by
    have h1 : Measurable (fun x : WitnessNoiseIdx → Bool ↦ radBool (x (Sum.inl q))) :=
      radBool_measurable.comp (measurable_pi_apply (Sum.inl q))
    exact h1.comp (measurable_iff_comap_le.mpr le_rfl)
  gamma_memLp q := by
    have hmeas : Measurable (fun ω : WitnessOmega ↦ radBool (ω.2 (Sum.inl q))) :=
      radBool_measurable.comp ((measurable_pi_apply (Sum.inl q)).comp measurable_snd)
    exact MemLp.of_bound
      (show AEStronglyMeasurable
          (fun ω : WitnessOmega ↦ (WithLp.toLp 2 fun q' ↦ radBool (ω.2 (Sum.inl q'))).ofLp q)
          witnessP from hmeas.aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_radBool_le (ω.2 (Sum.inl q)))
  eps_measurable j q := by
    have h1 : Measurable (fun x : WitnessNoiseIdx → Bool ↦ radBool (x (Sum.inr (j, q)))) :=
      radBool_measurable.comp (measurable_pi_apply (Sum.inr (j, q)))
    exact h1.comp (measurable_iff_comap_le.mpr le_rfl)
  eps_memLp j q := by
    have hmeas : Measurable (fun ω : WitnessOmega ↦ radBool (ω.2 (Sum.inr (j, q)))) :=
      radBool_measurable.comp ((measurable_pi_apply (Sum.inr (j, q))).comp measurable_snd)
    exact MemLp.of_bound
      (show AEStronglyMeasurable
          (fun ω : WitnessOmega ↦ (WithLp.toLp 2 fun q' ↦ radBool (ω.2 (Sum.inr (j, q')))).ofLp q)
          witnessP from hmeas.aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_radBool_le (ω.2 (Sum.inr (j, q))))
  gamma_mean_zero q := snd_eval_mean_zero (Sum.inl q)
  eps_mean_zero j q := snd_eval_mean_zero (Sum.inr (j, q))
  cov_mu_eq c q r := by
    change cov[fun ω ↦ radBool (ω.1 (c, q)), fun ω ↦ radBool (ω.1 (c, r)); witnessP] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) q r
    rw [fst_eval_cov_eq, Matrix.one_apply]
    simp [Prod.ext_iff]
  cov_mu_ne {c₁ c₂} hne q r := by
    change cov[fun ω ↦ radBool (ω.1 (c₁, q)), fun ω ↦ radBool (ω.1 (c₂, r)); witnessP] = 0
    rw [fst_eval_cov_eq, ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.fst h) hne)]
  cov_gamma q r := by
    change cov[fun ω ↦ radBool (ω.2 (Sum.inl q)), fun ω ↦ radBool (ω.2 (Sum.inl r)); witnessP] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) q r
    rw [snd_eval_cov_eq, Matrix.one_apply]
    simp
  cov_eps_eq j q r := by
    change cov[fun ω ↦ radBool (ω.2 (Sum.inr (j, q))),
      fun ω ↦ radBool (ω.2 (Sum.inr (j, r))); witnessP] = (1 : Matrix (Fin 2) (Fin 2) ℝ) q r
    rw [snd_eval_cov_eq, Matrix.one_apply]
    simp [Prod.ext_iff]
  cov_eps_ne {j k} hjk q r := by
    change cov[fun ω ↦ radBool (ω.2 (Sum.inr (j, q))),
      fun ω ↦ radBool (ω.2 (Sum.inr (k, r))); witnessP] = 0
    rw [snd_eval_cov_eq,
      ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.fst (Sum.inr.inj h)) hjk)]
  cov_gamma_eps j q r := by
    change cov[fun ω ↦ radBool (ω.2 (Sum.inl q)),
      fun ω ↦ radBool (ω.2 (Sum.inr (j, r))); witnessP] = 0
    rw [snd_eval_cov_eq]
    simp

/-- Figure 1(b) "bad" class-bottleneck labeling on `path5Graph`: `y 1 = 0 ≠ 1 = y 3`. -/
def fig1BadLabels : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]

/-- Figure 1(c) "mild" class-bottleneck labeling on `path5Graph`: `y 1 = 0 = y 3`. -/
def fig1GoodLabels : Fin 5 → Fin 2 := ![1, 0, 0, 0, 1]

/-- Figure 1(b)-(c) non-vacuity theorem jointly exercising `witnessFeatureModel`, `snr_sgcEval_iid`,
`snr_nodewiseMap_iid`, `snr_featureMat_iid`, `snr_gt_fnn_iff_sensitivity_condition`, and
`path5Graph_sgc_not_gt_fnn`:
1. On `fig1BadLabels`, SGC achieves SNR `1/3 ≤ 1/2 = SNR(FNN)` and fails the sensitivity condition;
2. On `fig1GoodLabels`, `classBottleneckScore = 1` and SGC achieves SNR `2/3 > 1/2 = SNR(FNN)` while
   satisfying the sensitivity condition. -/
theorem witnessFeatureModel_fig1_snr_separation :
    let F := witnessFeatureModel
    let A := path5Graph.normSymmAdjMatrix
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let sgcBad := fun ω ↦ sgcEval A W 1 (F.featureMat fig1BadLabels ω) 2 0
    let sgcGood := fun ω ↦ sgcEval A W 1 (F.featureMat fig1GoodLabels ω) 2 0
    let fnnGood := fun ω ↦ linearizedNodeMap (nodewiseMap id) (F.featureMat fig1GoodLabels ω) 2 0
    let rawGood := fun ω ↦ F.featureMat fig1GoodLabels ω 2 0
    signalNoiseRatio witnessP F.mSignal sgcBad = 1 / 3 ∧
      signalNoiseRatio witnessP F.mSignal sgcBad ≤ 1 / 2 ∧
      ¬ (∑ q : Fin 2, signalSensitivity (sgcEval A W 1) fig1BadLabels 2 0 q q >
          (1 / 2 : ℝ) * ∑ q : Fin 2, noiseSensitivity (sgcEval A W 1) 2 0 q q +
            (1 - 1 / 2 : ℝ) * ∑ q : Fin 2, globalSensitivity (sgcEval A W 1) 2 0 q q) ∧
      classBottleneckScore A 1 1 fig1GoodLabels 2 = 1 ∧
      signalNoiseRatio witnessP F.mSignal fnnGood = 1 / 2 ∧
      signalNoiseRatio witnessP F.mSignal rawGood = 1 / 2 ∧
      signalNoiseRatio witnessP F.mSignal sgcGood = 2 / 3 ∧
      signalNoiseRatio witnessP F.mSignal sgcGood > signalNoiseRatio witnessP F.mSignal fnnGood ∧
      (∑ q : Fin 2, signalSensitivity (sgcEval A W 1) fig1GoodLabels 2 0 q q >
        (1 / 2 : ℝ) * ∑ q : Fin 2, noiseSensitivity (sgcEval A W 1) 2 0 q q +
          (1 - 1 / 2 : ℝ) * ∑ q : Fin 2, globalSensitivity (sgcEval A W 1) 2 0 q q) := by
  dsimp only
  set F := witnessFeatureModel
  set A := path5Graph.normSymmAdjMatrix
  set W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hSigma : F.sigmaCov = ((1 : ℝ) ^ 2) • 1 := by simp [F, witnessFeatureModel]
  have hPhi : F.phiCov = ((1 : ℝ) ^ 2) • 1 := by simp [F, witnessFeatureModel]
  have hPsi : F.psiCov = ((1 : ℝ) ^ 2) • 1 := by simp [F, witnessFeatureModel]
  have hnoise : (0 : ℝ) < 1 ^ 2 + 1 ^ 2 := by norm_num
  have hsig : (0 : ℝ) < 1 ^ 2 := by norm_num
  have hw : 0 < ∑ q : Fin 2, W q 0 ^ 2 := by norm_num [W]
  have hcb_bad : classBottleneckScore A 1 1 fig1BadLabels 2 = 1 / 2 :=
    path5Graph_classBottleneckScore fig1BadLabels (by decide)
  have hcb_good : classBottleneckScore A 1 1 fig1GoodLabels 2 = 1 := by
    rw [classBottleneckScore_def, pow_one]
    simp only [A, path5Graph_normSymmAdj_two, Fin.sum_univ_five]
    have h13 : fig1GoodLabels 1 = fig1GoodLabels 3 := by decide
    simp [h13, kroneckerDelta_apply_eq]
    norm_num
  have hself : selfBottleneckScore A 1 1 2 = 1 / 2 := path5Graph_selfBottleneckScore
  have htot : totalBottleneckScore A 1 1 2 = 1 := path5Graph_totalBottleneckScore
  have hden : 0 < (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 1 ^ 2) * selfBottleneckScore A 1 1 2 +
      (1 - (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 1 ^ 2)) * totalBottleneckScore A 1 1 2 := by
    rw [hself, htot]; norm_num
  have hbad_snr :
      signalNoiseRatio witnessP F.mSignal (fun ω ↦ sgcEval A W 1 (F.featureMat fig1BadLabels ω) 2 0)
        = 1 / 3 := by
    rw [snr_sgcEval_iid F fig1BadLabels A W 1 2 0 hSigma hPhi hPsi hnoise hw hden,
      hcb_bad, hself, htot]
    norm_num
  have hgood_snr :
      signalNoiseRatio witnessP F.mSignal
          (fun ω ↦ sgcEval A W 1 (F.featureMat fig1GoodLabels ω) 2 0) = 2 / 3 := by
    rw [snr_sgcEval_iid F fig1GoodLabels A W 1 2 0 hSigma hPhi hPsi hnoise hw hden,
      hcb_good, hself, htot]
    norm_num
  have hbad_not_le : signalNoiseRatio witnessP F.mSignal
      (fun ω ↦ sgcEval A W 1 (F.featureMat fig1BadLabels ω) 2 0) ≤ 1 / 2 := by
    have := path5Graph_sgc_not_gt_fnn F fig1BadLabels (by decide) W 0 hSigma hPhi hPsi hnoise
    linarith
  have hfnn_jac : 0 < ∑ q : Fin 2, nodeMapPartial (nodewiseMap (V := Fin 5) id) 2 2 0 q ^ 2 := by
    have hp : nodeMapPartial
        (nodewiseMap (V := Fin 5) (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
        2 2 0 0 = 1 := by
      rw [nodeMapPartial_def]
      let L : (Fin 5 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ EuclideanSpace ℝ (Fin 2)) 2)
      have hfn : (fun X : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ nodewiseMap id X 2 0) = L := by
        ext X; simp [nodewiseMap_apply, L]
      rw [hfn, L.hasFDerivAt.fderiv]
      simp [L]
    have hp1_nonneg : 0 ≤ nodeMapPartial (nodewiseMap (V := Fin 5) id) 2 2 (0 : Fin 2)
        (1 : Fin 2) ^ 2 := sq_nonneg _
    rw [Fin.sum_univ_two, hp]
    linarith
  have hfnn_snr : signalNoiseRatio witnessP F.mSignal
      (fun ω ↦ linearizedNodeMap (nodewiseMap id) (F.featureMat fig1GoodLabels ω) 2 0) = 1 / 2 := by
    rw [snr_nodewiseMap_iid F fig1GoodLabels id 2 0 hSigma hPhi hPsi hnoise hfnn_jac]
    norm_num
  have hraw_snr : signalNoiseRatio witnessP F.mSignal (fun ω ↦ F.featureMat fig1GoodLabels ω 2 0) =
      1 / 2 := by
    rw [snr_featureMat_iid F fig1GoodLabels 2 0 hSigma hPhi hPsi]
    norm_num
  have hsgc_denom_good : 0 < (1 : ℝ) ^ 2 * ∑ q : Fin 2, globalSensitivity (sgcEval A W 1) 2 0 q q +
      (1 : ℝ) ^ 2 * ∑ q : Fin 2, noiseSensitivity (sgcEval A W 1) 2 0 q q := by
    simp only [globalSensitivity_sgcEval, noiseSensitivity_sgcEval, htot, hself, W]
    norm_num [Fin.sum_univ_two]
  have hiff_good := (snr_gt_fnn_iff_sensitivity_condition F fig1GoodLabels (sgcEval A W 1) 2 0
    hSigma hPhi hPsi hsig hnoise hsgc_denom_good).2
  have hlin_good : (fun ω ↦ linearizedNodeMap (sgcEval A W 1) (F.featureMat fig1GoodLabels ω) 2 0) =
      fun ω ↦ sgcEval A W 1 (F.featureMat fig1GoodLabels ω) 2 0 := by
    ext ω; rw [linearizedNodeMap_sgcEval]
  rw [hlin_good, hgood_snr] at hiff_good
  have hcond_good : ∑ q : Fin 2, signalSensitivity (sgcEval A W 1) fig1GoodLabels 2 0 q q >
      (1 / 2 : ℝ) * ∑ q : Fin 2, noiseSensitivity (sgcEval A W 1) 2 0 q q +
        (1 - 1 / 2 : ℝ) * ∑ q : Fin 2, globalSensitivity (sgcEval A W 1) 2 0 q q := by
    have hgt : (2 / 3 : ℝ) > (1 : ℝ) ^ 2 / (1 ^ 2 + 1 ^ 2) := by norm_num
    have hcond := hiff_good.mp hgt
    norm_num at hcond ⊢
    exact hcond
  have hcond_bad_false : ¬ (∑ q : Fin 2, signalSensitivity (sgcEval A W 1) fig1BadLabels 2 0 q q >
      (1 / 2 : ℝ) * ∑ q : Fin 2, noiseSensitivity (sgcEval A W 1) 2 0 q q +
        (1 - 1 / 2 : ℝ) * ∑ q : Fin 2, globalSensitivity (sgcEval A W 1) 2 0 q q) := by
    simp only [signalSensitivity_sgcEval, noiseSensitivity_sgcEval, globalSensitivity_sgcEval,
      hcb_bad, hself, htot, W]
    norm_num [Fin.sum_univ_two]
  refine ⟨hbad_snr, hbad_not_le, hcond_bad_false, hcb_good, hfnn_snr, hraw_snr, hgood_snr, ?_,
    hcond_good⟩
  linarith

end FeatureWitness

/-! ### 2. Non-Kink `ℓ = 2` MPNN Sensitivity Witnesses on `path5Graph` -/

section MpnnSensitivityWitnesses

/-- Concrete positive weight matrix for `ℓ = 2` MPNN sensitivity witnesses. -/
noncomputable def witnessWeightMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![0, 1]]

/-- Positive-bias isotropic ReLU MPNN on `path5Graph` avoiding kinks at `X = 0` for `ℓ = 2`. -/
noncomputable def biasedReluMPNN (Ahat : Matrix (Fin 5) (Fin 5) ℝ) :
    MPNNModel (Fin 5) (fun _ ↦ 2) (fun _ ↦ 2) where
  shift := Ahat
  updateFun _ _ m := reluVec (WithLp.toLp 2 fun p ↦ (∑ q : Fin 2, m q * witnessWeightMat q p) + 1)
  msgFun _ _ h' := h'

/-- Smooth anisotropic linear MPNN on `path5Graph` with strictly positive `α₁, α₂, β₁, β₂`. -/
noncomputable def anisotropicWitnessMPNN (Ahat : Matrix (Fin 5) (Fin 5) ℝ) :
    MPNNModel (Fin 5) (fun _ ↦ 2) (fun _ ↦ 2) where
  shift := Ahat
  updateFun _ h m := (1 / 2 : ℝ) • h + (1 / 3 : ℝ) • m
  msgFun _ h h' := (1 / 4 : ℝ) • h + (1 / 2 : ℝ) • h'

private lemma biasedReluMPNN_updateFun_eq (Ahat : Matrix (Fin 5) (Fin 5) ℝ) (r : ℕ)
    (h m : EuclideanSpace ℝ (Fin 2)) :
    (biasedReluMPNN Ahat).updateFun r h m =
      reluVec (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessWeightMatᵀ m +
        WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) := by
  ext p
  rw [biasedReluMPNN, reluVec_apply, reluVec_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma mpnnEval_biasedReluMPNN_ge_zero (Ahat : Matrix (Fin 5) (Fin 5) ℝ)
    (r : ℕ) (i : Fin 5) (p : Fin 2) :
    0 ≤ mpnnEval (biasedReluMPNN Ahat) r 0 i p := by
  induction r generalizing i p with
  | zero => simp [mpnnEval_zero]
  | succ r _ =>
    rw [mpnnEval_succ, mpnnStep_apply, biasedReluMPNN_updateFun_eq, reluVec_apply]
    exact le_max_left _ _

private lemma mpnnEval_biasedReluMPNN_agg_pos (Ahat : Matrix (Fin 5) (Fin 5) ℝ)
    (hAhat : ∀ i l : Fin 5, 0 ≤ Ahat i l) (r : ℕ) (i : Fin 5) (p : Fin 2) :
    0 < (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessWeightMatᵀ
      (∑ m : Fin 5, Ahat i m • mpnnEval (biasedReluMPNN Ahat) r 0 m) +
        WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) p := by
  have hagg : ∀ q : Fin 2,
      0 ≤ (∑ m : Fin 5, Ahat i m • mpnnEval (biasedReluMPNN Ahat) r 0 m) q := fun q ↦ by
    rw [show (∑ m : Fin 5, Ahat i m • mpnnEval (biasedReluMPNN Ahat) r 0 m) q =
        EuclideanSpace.proj q (∑ m : Fin 5, Ahat i m • mpnnEval (biasedReluMPNN Ahat) r 0 m)
      from rfl, map_sum]
    refine Finset.sum_nonneg fun m _ ↦ ?_
    simp only [PiLp.proj_apply]
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hAhat i m) (mpnnEval_biasedReluMPNN_ge_zero Ahat r m q)
  have hwt : ∀ q p' : Fin 2, 0 ≤ witnessWeightMat q p' := fun q p' ↦ by
    fin_cases q <;> fin_cases p' <;> norm_num [witnessWeightMat]
  simp only [PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.transpose_apply]
  have hsum_nn : 0 ≤ ∑ q : Fin 2, witnessWeightMat q p *
      (∑ m : Fin 5, Ahat i m • mpnnEval (biasedReluMPNN Ahat) r 0 m) q :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (hwt q p) (hagg q)
  linarith

private lemma differentiableAt_const_add_clm (L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ L y + b) L x := by
  have h := L.hasFDerivAt.add (hasFDerivAt_const b x)
  rw [add_zero] at h
  exact h

private lemma path5Graph_normSymmAdjMatrix_nonneg (i l : Fin 5) :
    0 ≤ path5Graph.normSymmAdjMatrix i l := by
  by_cases hil : i = l
  · subst hil
    rw [path5Graph.normSymmAdjMatrix_apply_self]
    split_ifs <;> norm_num
  · by_cases hadj : path5Graph.Adj i l
    · rw [path5Graph.normSymmAdjMatrix_apply_of_adj hadj]
      positivity
    · rw [path5Graph.normSymmAdjMatrix_apply_of_ne_not_adj hil hadj]

/-- Joint `ℓ = 2` sensitivity bound witness on `path5Graph` (`fig1GoodLabels`) simultaneously
exercising:
1. linear SGC (`abs_signalSensitivity_sgcEval_pow_le`,
   `abs_avgSignalSensitivity_sgcEval_pow_le_of_isSymm`),
2. positive-bias isotropic ReLU MPNN away from ReLU kinks at `X = 0`
   (`abs_nodeMapPartial_mpnnEval_le`,
   `abs_signalSensitivity_mpnnEval_isotropic_le_of_msgFun_indep`,
   `abs_avgSignalSensitivity_mpnnEval_isotropic_le_of_isSymm_of_msgFun_indep`), and
3. smooth anisotropic MPNN (`abs_signalSensitivity_mpnnEval_anisotropic_le`,
   `abs_avgSignalSensitivity_mpnnEval_anisotropic_le_of_isSymm`). -/
theorem path5Graph_ell2_mpnn_sensitivity_witnesses :
    let A := path5Graph.normSymmAdjMatrix
    let W := witnessWeightMat
    let βW := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖
    let Mr := biasedReluMPNN A
    let Ma := anisotropicWitnessMPNN A
    A.IsSymm ∧ (∀ i l, 0 ≤ A i l) ∧
      (∀ i p q r, |signalSensitivity (sgcEval A (W ^ 2) 2) fig1GoodLabels i p q r| ≤
        βW ^ 4 * classBottleneckScore A 2 2 fig1GoodLabels i) ∧
      (∀ p q r, |avgSignalSensitivity (sgcEval A (W ^ 2) 2) fig1GoodLabels p q r| ≤
        βW ^ 4 * higherOrderHomophily A 4 fig1GoodLabels) ∧
      (∀ i j p q, |nodeMapPartial (mpnnEval Mr 2) i j p q| ≤
        (mpnnJacobianBoundMatrix Mr 0 βW 0 1 ^ 2) i j) ∧
      (∀ i p q r, |signalSensitivity (mpnnEval Mr 2) fig1GoodLabels i p q r| ≤
        ∑ s ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
          ((2 : ℕ).choose s : ℝ) * ((2 : ℕ).choose t : ℝ) * (0 : ℝ) ^ (4 - s - t) *
            (βW * 1) ^ (s + t) * classBottleneckScore A s t fig1GoodLabels i) ∧
      (∀ p q r, |avgSignalSensitivity (mpnnEval Mr 2) fig1GoodLabels p q r| ≤
        ∑ u ∈ Finset.range 5, ((4 : ℕ).choose u : ℝ) * (0 : ℝ) ^ (4 - u) * (βW * 1) ^ u *
          higherOrderHomophily A u fig1GoodLabels) ∧
      (∀ i p q r, |signalSensitivity (mpnnEval Ma 2) fig1GoodLabels i p q r| ≤
        ∑ s ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
          ((2 : ℕ).choose s : ℝ) * ((2 : ℕ).choose t : ℝ) * (1 / 2 : ℝ) ^ (4 - s - t) *
            ((1 / 3 : ℝ) * (1 / 2 : ℝ)) ^ (s + t) *
            classBottleneckScore (anisotropicShift Ma) s t fig1GoodLabels i) ∧
      (∀ p q r, |avgSignalSensitivity (mpnnEval Ma 2) fig1GoodLabels p q r| ≤
        ∑ u ∈ Finset.range 5,
          ((4 : ℕ).choose u : ℝ) * (1 / 2 : ℝ) ^ (4 - u) * ((1 / 3 : ℝ) * (1 / 2 : ℝ)) ^ u *
            higherOrderHomophily (anisotropicShift Ma) u fig1GoodLabels) := by
  dsimp only
  set A := path5Graph.normSymmAdjMatrix
  set W := witnessWeightMat
  set βW := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖
  set Mr := biasedReluMPNN A
  set Ma := anisotropicWitnessMPNN A
  have hSymm : A.IsSymm := path5Graph.isSymm_normSymmAdjMatrix
  have hA_nn : ∀ i l : Fin 5, 0 ≤ A i l := path5Graph_normSymmAdjMatrix_nonneg
  have hβW : 0 ≤ βW := norm_nonneg _
  have hMr_s : Mr.shift = A := rfl
  have hMr_shift : ∀ i l : Fin 5, 0 ≤ Mr.shift i l := hA_nn
  have hMr_Symm : Mr.shift.IsSymm := hSymm
  let E := EuclideanSpace ℝ (Fin 2)
  let L : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) Wᵀ
  let bVec : E := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hMr_U_eq : Function.uncurry (Mr.updateFun 1) =
      (reluVec ∘ (fun m : E ↦ L m + bVec)) ∘ ContinuousLinearMap.snd ℝ E E := by
    funext ⟨h, m⟩
    exact biasedReluMPNN_updateFun_eq A 1 h m
  have hMr_U_eq' : ∀ r : ℕ, Function.uncurry (Mr.updateFun (r + 1)) =
      (reluVec ∘ (fun m : E ↦ L m + bVec)) ∘ ContinuousLinearMap.snd ℝ E E := fun _ ↦ hMr_U_eq
  have hMr_U_diff : ∀ r < 2, ∀ i : Fin 5,
      DifferentiableAt ℝ (Function.uncurry (Mr.updateFun (r + 1)))
        (mpnnEval Mr r 0 i,
          ∑ m : Fin 5, Mr.shift i m • Mr.msgFun (r + 1) (mpnnEval Mr r 0 i) (mpnnEval Mr r 0 m)) :=
    fun r _ i ↦ by
      rw [hMr_U_eq' r]
      have hv : ∀ p : Fin 2, (L (∑ m : Fin 5, A i m • mpnnEval Mr r 0 m) + bVec) p ≠ 0 :=
        fun p ↦ (mpnnEval_biasedReluMPNN_agg_pos A hA_nn r i p).ne'
      exact ((hasFDerivAt_reluVec hv).differentiableAt.comp
        (∑ m : Fin 5, A i m • mpnnEval Mr r 0 m)
        (differentiableAt_const_add_clm L bVec _).differentiableAt).comp
        (mpnnEval Mr r 0 i, ∑ m : Fin 5, A i m • mpnnEval Mr r 0 m)
        (ContinuousLinearMap.snd ℝ E E).differentiableAt
  have hMr_M_diff : ∀ r < 2, ∀ i l : Fin 5,
      DifferentiableAt ℝ (Function.uncurry (Mr.msgFun (r + 1)))
        (mpnnEval Mr r 0 i, mpnnEval Mr r 0 l) := fun _ _ _ _ ↦
    differentiableAt_uncurry_snd (fun _ _ ↦ rfl) differentiableAt_id
  have hMr_U₁ : ∀ r < 2, ∀ i : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Mr.updateFun (r + 1)))
        (mpnnEval Mr r 0 i, ∑ m : Fin 5, Mr.shift i m •
          Mr.msgFun (r + 1) (mpnnEval Mr r 0 i) (mpnnEval Mr r 0 m))).comp
        (ContinuousLinearMap.inl ℝ E E)‖ ≤ 0 := fun r hr i ↦ by
    rw [fderiv_uncurry_comp_inl_eq_zero_of_const_fst (hMr_U_diff r hr i) (fun _ _ _ ↦ rfl),
      norm_zero]
  have hMr_U₂ : ∀ r < 2, ∀ i : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Mr.updateFun (r + 1)))
        (mpnnEval Mr r 0 i, ∑ m : Fin 5, Mr.shift i m •
          Mr.msgFun (r + 1) (mpnnEval Mr r 0 i) (mpnnEval Mr r 0 m))).comp
        (ContinuousLinearMap.inr ℝ E E)‖ ≤ βW := fun r hr i ↦ by
    rw [fderiv_uncurry_comp_inr (hMr_U_diff r hr i)]
    let m₀ : E := ∑ m : Fin 5, A i m • mpnnEval Mr r 0 m
    have hm_eq : (fun y : E ↦ Mr.updateFun (r + 1) (mpnnEval Mr r 0 i) y) =
        reluVec ∘ (fun m : E ↦ L m + bVec) := by
      funext y
      exact biasedReluMPNN_updateFun_eq A (r + 1) (mpnnEval Mr r 0 i) y
    have hv : ∀ p : Fin 2, (L m₀ + bVec) p ≠ 0 := fun p ↦
      (mpnnEval_biasedReluMPNN_agg_pos A hA_nn r i p).ne'
    change ‖fderiv ℝ (fun y : E ↦ Mr.updateFun (r + 1) (mpnnEval Mr r 0 i) y) m₀‖ ≤ βW
    rw [hm_eq, ((hasFDerivAt_reluVec hv).differentiableAt.hasFDerivAt.comp m₀
      (differentiableAt_const_add_clm L bVec m₀)).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      ‖fderiv ℝ reluVec (L m₀ + bVec)‖ * ‖L‖ ≤ 1 * ‖L‖ :=
        mul_le_mul_of_nonneg_right (norm_fderiv_reluVec_le_one hv) (norm_nonneg _)
      _ = βW := by rw [one_mul]; exact norm_toEuclideanCLM_transpose W
  have hMr_iso : ∀ r < 2, ∀ h₁ h₂ h', Mr.msgFun (r + 1) h₁ h' = Mr.msgFun (r + 1) h₂ h' :=
    fun _ _ _ _ _ ↦ rfl
  have hMr_M₁ : ∀ r < 2, ∀ i l : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Mr.msgFun (r + 1)))
        (mpnnEval Mr r 0 i, mpnnEval Mr r 0 l)).comp (ContinuousLinearMap.inl ℝ E E)‖ ≤ 0 :=
    fderiv_msgFun_inl_le_zero_of_indep Mr 2 hMr_iso hMr_M_diff
  have hMr_M₂ : ∀ r < 2, ∀ i l : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Mr.msgFun (r + 1)))
        (mpnnEval Mr r 0 i, mpnnEval Mr r 0 l)).comp (ContinuousLinearMap.inr ℝ E E)‖ ≤ 1 :=
    fun r hr i l ↦ by
      rw [fderiv_uncurry_comp_inr (hMr_M_diff r hr i l)]
      have hid : (fun y : E ↦ Mr.msgFun (r + 1) (mpnnEval Mr r 0 i) y) =
          ContinuousLinearMap.id ℝ E := rfl
      rw [hid, ContinuousLinearMap.fderiv]
      exact ContinuousLinearMap.norm_id_le
  let clmU : E × E →L[ℝ] E :=
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ E E + (1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ E E
  let clmM : E × E →L[ℝ] E :=
    (1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ E E + (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ E E
  have hMa_U_eq : ∀ r : ℕ, Function.uncurry (Ma.updateFun (r + 1)) = clmU := fun _ ↦ rfl
  have hMa_M_eq : ∀ r : ℕ, Function.uncurry (Ma.msgFun (r + 1)) = clmM := fun _ ↦ rfl
  have hMa_U_diff : ∀ r < 2, ∀ i : Fin 5,
      DifferentiableAt ℝ (Function.uncurry (Ma.updateFun (r + 1)))
        (mpnnEval Ma r 0 i,
          ∑ m : Fin 5, Ma.shift i m • Ma.msgFun (r + 1) (mpnnEval Ma r 0 i) (mpnnEval Ma r 0 m)) :=
    fun r _ _ ↦ by rw [hMa_U_eq r]; exact clmU.differentiableAt
  have hMa_M_diff : ∀ r < 2, ∀ i l : Fin 5,
      DifferentiableAt ℝ (Function.uncurry (Ma.msgFun (r + 1)))
        (mpnnEval Ma r 0 i, mpnnEval Ma r 0 l) := fun r _ _ _ ↦ by
    rw [hMa_M_eq r]; exact clmM.differentiableAt
  have hMa_U₁ : ∀ r < 2, ∀ i : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Ma.updateFun (r + 1)))
        (mpnnEval Ma r 0 i, ∑ m : Fin 5, Ma.shift i m •
          Ma.msgFun (r + 1) (mpnnEval Ma r 0 i) (mpnnEval Ma r 0 m))).comp
        (ContinuousLinearMap.inl ℝ E E)‖ ≤ 1 / 2 := fun r _ i ↦ by
    rw [hMa_U_eq r, ContinuousLinearMap.fderiv]
    have hcomp : clmU.comp (ContinuousLinearMap.inl ℝ E E) =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E := by
      ext v p; simp [clmU]
    rw [hcomp, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hMa_U₂ : ∀ r < 2, ∀ i : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Ma.updateFun (r + 1)))
        (mpnnEval Ma r 0 i, ∑ m : Fin 5, Ma.shift i m •
          Ma.msgFun (r + 1) (mpnnEval Ma r 0 i) (mpnnEval Ma r 0 m))).comp
        (ContinuousLinearMap.inr ℝ E E)‖ ≤ 1 / 3 := fun r _ i ↦ by
    rw [hMa_U_eq r, ContinuousLinearMap.fderiv]
    have hcomp : clmU.comp (ContinuousLinearMap.inr ℝ E E) =
        (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ E := by
      ext v p; simp [clmU]
    rw [hcomp, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hMa_M₁ : ∀ r < 2, ∀ i l : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Ma.msgFun (r + 1)))
        (mpnnEval Ma r 0 i, mpnnEval Ma r 0 l)).comp (ContinuousLinearMap.inl ℝ E E)‖ ≤ 1 / 2 :=
    fun r _ _ _ ↦ by
      rw [hMa_M_eq r, ContinuousLinearMap.fderiv]
      have hcomp : clmM.comp (ContinuousLinearMap.inl ℝ E E) =
          (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E := by
        ext v p; simp [clmM]
      rw [hcomp, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact (mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le).trans
        (by norm_num)
  have hMa_M₂ : ∀ r < 2, ∀ i l : Fin 5,
      ‖(fderiv ℝ (Function.uncurry (Ma.msgFun (r + 1)))
        (mpnnEval Ma r 0 i, mpnnEval Ma r 0 l)).comp (ContinuousLinearMap.inr ℝ E E)‖ ≤ 1 / 2 :=
    fun r _ _ _ ↦ by
      rw [hMa_M_eq r, ContinuousLinearMap.fderiv]
      have hcomp : clmM.comp (ContinuousLinearMap.inr ℝ E E) =
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E := by
        ext v p; simp [clmM]
      rw [hcomp, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  refine ⟨hSymm, hA_nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p q r
    simpa [show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_signalSensitivity_sgcEval_pow_le A W 2 hA_nn fig1GoodLabels i p q r
  · intro p q r
    simpa [show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_avgSignalSensitivity_sgcEval_pow_le_of_isSymm A W 2 hA_nn hSymm fig1GoodLabels p q r
  · exact abs_nodeMapPartial_mpnnEval_le Mr 2 0 βW 0 1 le_rfl hβW le_rfl zero_le_one hMr_shift
      hMr_U_diff hMr_M_diff hMr_U₁ hMr_U₂ hMr_M₁ hMr_M₂
  · simpa [hMr_s, show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_signalSensitivity_mpnnEval_isotropic_le_of_msgFun_indep Mr 2 βW 1 hβW zero_le_one
        hMr_shift hMr_U_diff hMr_M_diff hMr_U₂ 0 le_rfl hMr_U₁ hMr_iso hMr_M₂ fig1GoodLabels
  · simpa [hMr_s, show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_avgSignalSensitivity_mpnnEval_isotropic_le_of_isSymm_of_msgFun_indep Mr 2 βW 1 hβW
        zero_le_one hMr_shift hMr_U_diff hMr_M_diff hMr_U₂ 0 le_rfl hMr_U₁ hMr_iso hMr_M₂
        hMr_Symm fig1GoodLabels
  · simpa [show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_signalSensitivity_mpnnEval_anisotropic_le Ma 2 (1 / 3) (1 / 2) (by norm_num) (by norm_num)
        hA_nn hMa_U_diff hMa_M_diff hMa_U₂ (1 / 2) (by norm_num) hMa_U₁ hMa_M₁ hMa_M₂
        fig1GoodLabels
  · simpa [show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_avgSignalSensitivity_mpnnEval_anisotropic_le_of_isSymm Ma 2 (1 / 3) (1 / 2) (by norm_num)
        (by norm_num) hA_nn hMa_U_diff hMa_M_diff hMa_U₂ (1 / 2) (by norm_num) hMa_U₁ hMa_M₁
        hMa_M₂ hSymm fig1GoodLabels

/-- Non-uniform layer-width schedule `2 → 3 → 1` for a 2-layer ReLU GCN witness. -/
def witnessDims : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | _ => 1

/-- Graded weight matrices `(2 × 3)` then `(3 × 1)` matching `witnessDims`. -/
noncomputable def witnessGradedW :
    ∀ r : ℕ, Matrix (Fin (witnessDims (r - 1))) (Fin (witnessDims r)) ℝ
  | 0 => 0
  | 1 => Matrix.of fun q p ↦ if q.val = 0 ∧ p.val ≠ 1 ∨ q.val = 1 ∧ p.val ≠ 0 then 1 else 0
  | 2 => Matrix.of fun _ _ ↦ 1
  | _ + 3 => 0

/-- Positive per-layer biases matching `witnessDims` to avoid ReLU kinks at `X = 0`. -/
noncomputable def witnessGradedB : ∀ r : ℕ, EuclideanSpace ℝ (Fin (witnessDims r))
  | r => WithLp.toLp 2 (fun _ : Fin (witnessDims r) ↦ (1 : ℝ))

/-- Non-uniform-width (`2 → 3 → 1`) 2-layer ReLU GCN sensitivity witness on `path5Graph`
(`fig1GoodLabels`), jointly exercising `reluGcnMPNN_pos_bias_hnz`,
`abs_signalSensitivity_reluGcnMPNN_le`, and `abs_avgSignalSensitivity_reluGcnMPNN_le_of_isSymm`. -/
theorem path5Graph_ell2_graded_reluGcn_witness :
    let A := path5Graph.normSymmAdjMatrix
    let β := max ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (witnessGradedW 1)).toContinuousLinearMap‖
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (witnessGradedW 2)).toContinuousLinearMap‖
    (∀ i : Fin 5, ∀ p : Fin (witnessDims 2), ∀ q r : Fin (witnessDims 0),
      |signalSensitivity (mpnnEval (reluGcnMPNN A witnessGradedW witnessGradedB) 2)
          fig1GoodLabels i p q r| ≤
        β ^ 4 * classBottleneckScore A 2 2 fig1GoodLabels i) ∧
    (∀ p : Fin (witnessDims 2), ∀ q r : Fin (witnessDims 0),
      |avgSignalSensitivity (mpnnEval (reluGcnMPNN A witnessGradedW witnessGradedB) 2)
          fig1GoodLabels p q r| ≤
        β ^ 4 * higherOrderHomophily A 4 fig1GoodLabels) := by
  dsimp only
  set A := path5Graph.normSymmAdjMatrix
  set β := max ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (witnessGradedW 1)).toContinuousLinearMap‖
    ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (witnessGradedW 2)).toContinuousLinearMap‖
  have hSymm : A.IsSymm := path5Graph.isSymm_normSymmAdjMatrix
  have hA_nn : ∀ i l : Fin 5, 0 ≤ A i l := path5Graph_normSymmAdjMatrix_nonneg
  have hβ : 0 ≤ β := le_max_of_le_left (norm_nonneg _)
  have hW : ∀ r < 2,
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (witnessGradedW (r + 1))).toContinuousLinearMap‖ ≤ β := by
    intro r hr
    rcases r with _ | _ | _
    · exact le_max_left _ _
    · exact le_max_right _ _
    · omega
  have hW_nn : ∀ r < 2, ∀ q : Fin (witnessDims r), ∀ p : Fin (witnessDims (r + 1)),
      0 ≤ witnessGradedW (r + 1) q p := by
    intro r hr q p
    rcases r with _ | _ | _
    · dsimp [witnessGradedW]; split_ifs <;> norm_num
    · dsimp [witnessGradedW]; norm_num
    · omega
  have hb_pos : ∀ r < 2, ∀ p : Fin (witnessDims (r + 1)), 0 < witnessGradedB (r + 1) p := by
    intro _ _ _; norm_num [witnessGradedB]
  have hnz := reluGcnMPNN_pos_bias_hnz A witnessGradedW witnessGradedB 2 hA_nn hW_nn hb_pos
  refine ⟨fun i p q r ↦ ?_, fun p q r ↦ ?_⟩
  · simpa [show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_signalSensitivity_reluGcnMPNN_le A witnessGradedW witnessGradedB 2 β hβ hW hA_nn hnz
        fig1GoodLabels i p q r
  · simpa [show (2 * 2 : ℕ) = 4 by norm_num] using
      abs_avgSignalSensitivity_reluGcnMPNN_le_of_isSymm A witnessGradedW witnessGradedB 2 β hβ hW
        hA_nn hnz hSymm fig1GoodLabels p q r

end MpnnSensitivityWitnesses

/-! ### 3. Concrete Sparse Planted-Partition SBM Witness (`isSparseEnsemble_sbmEdgeProb`) -/

section SbmWitness

/-- Even-sized finite vertex type `Fin (2 * (n + 10))` for the concrete SBM sequence. -/
abbrev sbmWitnessV (n : ℕ) : Type := Fin (2 * (n + 10))

/-- Balanced alternating two-class labeling on `Fin (2 * (n + 10))`. -/
def sbmWitnessY (n : ℕ) (i : sbmWitnessV n) : Fin 2 :=
  ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩

/-- Slowly growing logarithmic expected degree `d_n = log(n + 10)`. -/
noncomputable def sbmWitnessD (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 10)

/-- Concrete planted-partition block matrix (`k = 2`, `h = 1/4`, `d_n = log(n + 10)`). -/
noncomputable def sbmWitnessB (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  plantedPartitionB 2 (sbmWitnessD n) (1 / 4)

/-- Concrete `Sym2 (sbmWitnessV n) → unitInterval` SBM edge probability family. -/
noncomputable def sbmWitnessProb (n : ℕ) : Sym2 (sbmWitnessV n) → unitInterval :=
  sbmEdgeProb (sbmWitnessB n) (isSymm_plantedPartitionB 2 (sbmWitnessD n) (1 / 4))
    (sbmWitnessY n) (Fintype.card (sbmWitnessV n))

private lemma two_lt_sbmWitnessD (n : ℕ) : 2 < sbmWitnessD n := by
  have hexp2 : Real.exp 2 < (n : ℝ) + 10 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (n : ℝ) + 10)).mpr hexp2

private lemma empClassProp_sbmWitnessY (n : ℕ) (u : Fin 2) :
    empClassProp (sbmWitnessY n) u = (2 : ℝ)⁻¹ := by
  rw [empClassProp_def, Fintype.card_fin]
  let e : Fin (n + 10) × Fin 2 ≃ Fin (2 * (n + 10)) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨j, r⟩ ↦ by
        have hr := r.isLt
        ext <;> simp <;> omega
      right_inv := fun i ↦ by
        have hi := i.isLt
        ext
        simp
        omega }
  have hsum : ∑ i : Fin (2 * (n + 10)), kroneckerDelta (sbmWitnessY n i) u =
      ((n + 10 : ℕ) : ℝ) := by
    rw [← Fintype.sum_equiv e (fun p ↦ kroneckerDelta (sbmWitnessY n (e p)) u)
        (fun i ↦ kroneckerDelta (sbmWitnessY n i) u) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hpair : ∀ j : Fin (n + 10),
        ∑ r : Fin 2, kroneckerDelta (sbmWitnessY n (e (j, r))) u = 1 := fun j ↦ by
      rw [Fin.sum_univ_two]
      have h0 : sbmWitnessY n (e (j, 0)) = 0 := by ext; simp [e, sbmWitnessY, Nat.mul_mod_right]
      have h1 : sbmWitnessY n (e (j, 1)) = 1 := by ext; simp [e, sbmWitnessY]
      rw [h0, h1]
      fin_cases u <;> simp
    simp [hpair]
  rw [hsum, Nat.cast_mul, Nat.cast_ofNat]
  have hm : ((n + 10 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm]

private lemma sbmWitnessB_le_card (n : ℕ) (u v : Fin 2) :
    sbmWitnessB n u v ≤ (Fintype.card (sbmWitnessV n) : ℝ) := by
  have hd_pos : 0 < sbmWitnessD n := by linarith [two_lt_sbmWitnessD n]
  have hlog : sbmWitnessD n ≤ (n : ℝ) + 10 := by
    rw [sbmWitnessD]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 10)
    linarith
  have hbound : sbmWitnessB n u v ≤ 2 * sbmWitnessD n := by
    by_cases huv : u = v
    · subst huv
      rw [sbmWitnessB, plantedPartitionB_apply_eq]
      nlinarith
    · rw [sbmWitnessB, plantedPartitionB_apply_ne _ _ huv]
      norm_num
      nlinarith
  rw [Fintype.card_fin]
  push_cast
  linarith

private lemma sbmWitnessMeanDegree (n : ℕ) :
    sbmMeanDegree (sbmWitnessB n) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = sbmWitnessD n := by
  have hπ2 : (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [hπ2, sbmWitnessB, sbmMeanDegree_plantedPartitionB (by norm_num : 2 ≤ 2)]

private lemma sbmWitnessDegreeVec (n : ℕ) (u : Fin 2) :
    sbmDegreeVec (sbmWitnessB n) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) u = sbmWitnessD n := by
  have hπ2 : (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [hπ2, sbmWitnessB, sbmDegreeVec_plantedPartitionB (by norm_num : 2 ≤ 2)]

private lemma sbmWitness_card_tendsto :
    Tendsto (fun n ↦ (Fintype.card (sbmWitnessV n) : ℝ)) atTop atTop := by
  have h : (fun n : ℕ ↦ (Fintype.card (sbmWitnessV n) : ℝ)) =
      fun (n : ℕ) ↦ 2 * ((n : ℝ) + 10) := by
    funext n; rw [Fintype.card_fin]; push_cast; ring
  rw [h]
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two

private lemma sbmWitness_add_ten_isBigO_card :
    (fun n : ℕ ↦ ((n : ℝ) + 10) ^ (1 : ℝ)) =O[atTop]
      fun n : ℕ ↦ (Fintype.card (sbmWitnessV n) : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rw [one_mul, Real.rpow_one, Real.norm_of_nonneg (by positivity), Fintype.card_fin,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  push_cast
  linarith

private lemma sbmWitness_mean_isLittleO :
    sbmWitnessD =o[atTop] fun n ↦ (Fintype.card (sbmWitnessV n) : ℝ) := by
  have hlog_o : (fun x : ℝ ↦ Real.log x ^ (1 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 10) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcomp : (fun n : ℕ ↦ Real.log ((n : ℝ) + 10)) =o[atTop]
      fun n : ℕ ↦ ((n : ℝ) + 10) ^ (1 : ℝ) := by
    simpa only [Function.comp_def, Real.rpow_one] using hlog_o.comp_tendsto htend
  rw [show sbmWitnessD = fun n : ℕ ↦ Real.log ((n : ℝ) + 10) from rfl]
  exact hcomp.trans_isBigO sbmWitness_add_ten_isBigO_card

private lemma sbmWitness_expectedMeanDegree_eq (n : ℕ) :
    expectedMeanDegree (sbmWitnessProb n) =
      sbmWitnessD n - (Fintype.card (sbmWitnessV n) : ℝ)⁻¹ *
        ∑ u : Fin 2, (2 : ℝ)⁻¹ * sbmWitnessB n u u := by
  have hd_pos : 0 < sbmWitnessD n := by linarith [two_lt_sbmWitnessD n]
  have hB_nn : ∀ u v : Fin 2, 0 ≤ sbmWitnessB n u v := fun u v ↦
    plantedPartitionB_nonneg (by norm_num) hd_pos.le (by norm_num) (by norm_num) u v
  have hB_le : ∀ u v : Fin 2, sbmWitnessB n u v / (Fintype.card (sbmWitnessV n) : ℝ) ≤ 1 :=
    fun u v ↦ (div_le_one (by rw [Fintype.card_fin]; positivity)).mpr (sbmWitnessB_le_card n u v)
  have hB_nn' : ∀ u v : Fin 2, 0 ≤ sbmWitnessB n u v / (Fintype.card (sbmWitnessV n) : ℝ) :=
    fun u v ↦ div_nonneg (hB_nn u v) (Nat.cast_nonneg _)
  have hmean := expectedMeanDegree_sbmEdgeProb (B := sbmWitnessB n)
    (isSymm_plantedPartitionB 2 (sbmWitnessD n) (1 / 4))
    (fun _ ↦ (2 : ℝ)⁻¹) (sbmWitnessY n) rfl (by rw [Fintype.card_fin]; omega) hB_nn' hB_le
    (empClassProp_sbmWitnessY n)
  rw [show sbmWitnessProb n =
      sbmEdgeProb (sbmWitnessB n) (isSymm_plantedPartitionB 2 (sbmWitnessD n) (1 / 4))
        (sbmWitnessY n) (Fintype.card (sbmWitnessV n)) from rfl, hmean, sbmWitnessMeanDegree n]

private lemma sbmWitness_expectedMeanDegree_le (n : ℕ) :
    expectedMeanDegree (sbmWitnessProb n) ≤ sbmWitnessD n := by
  have hd_pos : 0 < sbmWitnessD n := by linarith [two_lt_sbmWitnessD n]
  have hB_nn : ∀ u v : Fin 2, 0 ≤ sbmWitnessB n u v := fun u v ↦
    plantedPartitionB_nonneg (by norm_num) hd_pos.le (by norm_num) (by norm_num) u v
  rw [sbmWitness_expectedMeanDegree_eq]
  have hdiag : 0 ≤ (Fintype.card (sbmWitnessV n) : ℝ)⁻¹ *
      ∑ u : Fin 2, (2 : ℝ)⁻¹ * sbmWitnessB n u u :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun u _ ↦ mul_nonneg (by norm_num) (hB_nn u u))
  linarith

private lemma sbmWitness_expectedMeanDegree_ge_one (n : ℕ) :
    1 ≤ expectedMeanDegree (sbmWitnessProb n) := by
  rw [sbmWitness_expectedMeanDegree_eq]
  have hsum_le : ∑ u : Fin 2, (2 : ℝ)⁻¹ * sbmWitnessB n u u ≤
      (Fintype.card (sbmWitnessV n) : ℝ) := by
    calc
      ∑ u : Fin 2, (2 : ℝ)⁻¹ * sbmWitnessB n u u
          ≤ ∑ _u : Fin 2, (2 : ℝ)⁻¹ * (Fintype.card (sbmWitnessV n) : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (sbmWitnessB_le_card n u u)
              (by norm_num)
      _ = (Fintype.card (sbmWitnessV n) : ℝ) := by simp; ring
  have hcard_pos : (0 : ℝ) < (Fintype.card (sbmWitnessV n) : ℝ) := by
    rw [Fintype.card_fin]; positivity
  have hdiag_le : (Fintype.card (sbmWitnessV n) : ℝ)⁻¹ *
      ∑ u : Fin 2, (2 : ℝ)⁻¹ * sbmWitnessB n u u ≤ 1 := by
    calc
      (Fintype.card (sbmWitnessV n) : ℝ)⁻¹ * ∑ u : Fin 2, (2 : ℝ)⁻¹ * sbmWitnessB n u u
          ≤ (Fintype.card (sbmWitnessV n) : ℝ)⁻¹ * (Fintype.card (sbmWitnessV n) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
  linarith [two_lt_sbmWitnessD n]

private lemma sbmWitness_deg_pow_isLittleO (k : ℕ) :
    (fun n ↦ (max 1 (expectedMeanDegree (sbmWitnessProb n))) ^ k) =o[atTop]
      fun n ↦ (Fintype.card (sbmWitnessV n) : ℝ) := by
  have hlog_o : (fun x : ℝ ↦ Real.log x ^ (k : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 10) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcomp : (fun n : ℕ ↦ Real.log ((n : ℝ) + 10) ^ (k : ℝ)) =o[atTop]
      fun n : ℕ ↦ ((n : ℝ) + 10) ^ (1 : ℝ) := hlog_o.comp_tendsto htend
  have hLHS : (fun n ↦ (max 1 (expectedMeanDegree (sbmWitnessProb n))) ^ k) =O[atTop]
      fun n ↦ Real.log ((n : ℝ) + 10) ^ (k : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have hlog2 : 2 < sbmWitnessD n := two_lt_sbmWitnessD n
    rw [sbmWitnessD] at hlog2
    have hmax_le : max 1 (expectedMeanDegree (sbmWitnessProb n)) ≤ Real.log ((n : ℝ) + 10) :=
      max_le (by linarith) (sbmWitness_expectedMeanDegree_le n)
    have hmax_nn : 0 ≤ max 1 (expectedMeanDegree (sbmWitnessProb n)) :=
      le_max_of_le_left zero_le_one
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg hmax_nn k),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log ((n : ℝ) + 10)) _),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow hmax_nn hmax_le (Nat.cast_nonneg k)
  exact (hLHS.trans_isLittleO hcomp).trans_isBigO sbmWitness_add_ten_isBigO_card

/-- Unconditional verification that the logarithmic-degree planted-partition SBM `sbmWitnessProb`
is a genuine `IsSparseEnsemble` inhabitant. -/
theorem isSparseEnsemble_sbmWitnessProb :
    IsSparseEnsemble sbmWitnessV sbmWitnessProb := by
  have hB : ∀ n, (sbmWitnessB n).IsSymm := fun n ↦
    isSymm_plantedPartitionB 2 (sbmWitnessD n) (1 / 4)
  let π : ∀ _ : ℕ, Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  have hB_nn : ∀ᶠ n in atTop, ∀ u v : Fin 2, 0 ≤ sbmWitnessB n u v :=
    Eventually.of_forall fun n u v ↦
      plantedPartitionB_nonneg (by norm_num) (by linarith [two_lt_sbmWitnessD n])
        (by norm_num) (by norm_num) u v
  have hB_le : ∀ᶠ n in atTop, ∀ u v : Fin 2,
      sbmWitnessB n u v ≤ (Fintype.card (sbmWitnessV n) : ℝ) :=
    Eventually.of_forall sbmWitnessB_le_card
  have hπ_pos : ∀ᶠ n in atTop, ∀ u : Fin 2, 0 < π n u :=
    Eventually.of_forall fun _ _ ↦ by norm_num
  have hπ_emp : ∀ᶠ n in atTop, ∀ u : Fin 2, empClassProp (sbmWitnessY n) u = π n u :=
    Eventually.of_forall empClassProp_sbmWitnessY
  have hd_pos : ∀ᶠ n in atTop, 0 < sbmMeanDegree (sbmWitnessB n) (π n) :=
    Eventually.of_forall fun n ↦ by
      rw [show sbmMeanDegree (sbmWitnessB n) (π n) = sbmWitnessD n from sbmWitnessMeanDegree n]
      linarith [two_lt_sbmWitnessD n]
  have hB_deg : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ u v : Fin 2,
      sbmWitnessB n u v ≤ C * sbmMeanDegree (sbmWitnessB n) (π n) := by
    refine ⟨2, by norm_num, Eventually.of_forall fun n u v ↦ ?_⟩
    rw [show sbmMeanDegree (sbmWitnessB n) (π n) = sbmWitnessD n from sbmWitnessMeanDegree n]
    have hd : 0 < sbmWitnessD n := by linarith [two_lt_sbmWitnessD n]
    by_cases huv : u = v
    · subst huv; rw [sbmWitnessB, plantedPartitionB_apply_eq]; nlinarith
    · rw [sbmWitnessB, plantedPartitionB_apply_ne _ _ huv]; norm_num; nlinarith
  have hdeg_cmp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : Fin 2,
      c₁ * sbmMeanDegree (sbmWitnessB n) (π n) ≤ sbmDegreeVec (sbmWitnessB n) (π n) u ∧
      sbmDegreeVec (sbmWitnessB n) (π n) u ≤ c₂ * sbmMeanDegree (sbmWitnessB n) (π n) := by
    refine ⟨1, 1, zero_lt_one, le_rfl, Eventually.of_forall fun n u ↦ ?_⟩
    rw [one_mul,
      show sbmDegreeVec (sbmWitnessB n) (π n) u = sbmWitnessD n from sbmWitnessDegreeVec n u,
      show sbmMeanDegree (sbmWitnessB n) (π n) = sbmWitnessD n from sbmWitnessMeanDegree n]
    exact ⟨le_rfl, le_rfl⟩
  have hmean_o : (fun n ↦ sbmMeanDegree (sbmWitnessB n) (π n)) =o[atTop]
      fun n ↦ (Fintype.card (sbmWitnessV n) : ℝ) := by
    rw [show (fun n ↦ sbmMeanDegree (sbmWitnessB n) (π n)) = sbmWitnessD from
      funext sbmWitnessMeanDegree]
    exact sbmWitness_mean_isLittleO
  exact isSparseEnsemble_sbmEdgeProb hB π (sbmWitnessY) sbmWitness_card_tendsto hB_nn hB_le
    hπ_pos hπ_emp hd_pos hB_deg hdeg_cmp hmean_o

/-- Unconditional joint application of `sbm_higher_order_homophily_bounds` and
`planted_partition_connectivity` on the concrete non-degenerate sparse SBM `sbmWitnessProb`
(`k = 2, h = 1/4, d_n = log(n + 10)`). -/
theorem sbmWitness_higher_order_and_planted_partition {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ K K_self : ℝ,
      0 < K ∧ 0 < K_self ∧
      (∀ n (G : SimpleGraph (sbmWitnessV n)), higherOrderSelfConn G.moorePenroseSymmAdj ℓ ≤ 1) ∧
      ∀ᶠ n in atTop,
        |∫ G, higherOrderHomophily G.moorePenroseSymmAdj ℓ (sbmWitnessY n)
            ∂(inhomogeneousRandomMeasure (sbmWitnessV n) (sbmWitnessProb n)) -
          ((2 : ℝ)⁻¹ *
            (1 + ((2 : ℝ) - 1) * (((2 : ℝ) * (1 / 4 : ℝ) - 1) / ((2 : ℝ) - 1)) ^ ℓ))| ≤
          K * (expectedMeanDegree (sbmWitnessProb n))⁻¹ ∧
        |∫ G, higherOrderTotalConn G.moorePenroseSymmAdj ℓ
            ∂(inhomogeneousRandomMeasure (sbmWitnessV n) (sbmWitnessProb n)) - 1| ≤
          K * (expectedMeanDegree (sbmWitnessProb n))⁻¹ ∧
        ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj ℓ
            ∂(inhomogeneousRandomMeasure (sbmWitnessV n) (sbmWitnessProb n)) ≤
          K_self * ((expectedMeanDegree (sbmWitnessProb n))⁻¹ ^ ((ℓ + 1) / 2) +
            (Fintype.card (sbmWitnessV n) : ℝ)⁻¹) := by
  obtain ⟨K, K_self, hK, hK_self, hself, hev⟩ :=
    planted_partition_connectivity (V := sbmWitnessV) (by norm_num : 2 ≤ 2) sbmWitnessD
      (fun _ ↦ (1 / 4 : ℝ)) sbmWitnessY hℓ sbmWitness_card_tendsto
      (Eventually.of_forall fun n ↦ by linarith [two_lt_sbmWitnessD n])
      (Eventually.of_forall fun _ ↦ by norm_num)
      (Eventually.of_forall fun _ ↦ by norm_num)
      (Eventually.of_forall sbmWitnessB_le_card)
      (Eventually.of_forall empClassProp_sbmWitnessY)
      sbmWitness_mean_isLittleO (sbmWitness_deg_pow_isLittleO (2 * ℓ))
  refine ⟨K, K_self, hK, hK_self, hself, ?_⟩
  filter_upwards [hev] with n hn
  exact hn (sbmWitness_expectedMeanDegree_ge_one n)

/-- Unconditional joint application of `sbm_homophily_order_one_le` and
`sbm_homophily_order_two_le` on the concrete sparse SBM `sbmWitnessProb`
(`2 < sbmDegreeVec = log(n + 10)` for every `n`). -/
theorem sbmWitness_first_and_second_order_bounds :
    let π : ∀ _ : ℕ, Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
    (∃ (ε θ : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧ Tendsto θ atTop (𝓝 0) ∧ (∀ n, 0 ≤ θ n) ∧
      ∀ᶠ n in atTop,
        ∫ G, higherOrderHomophily G.moorePenroseSymmAdj 1 (sbmWitnessY n)
            ∂(inhomogeneousRandomMeasure (sbmWitnessV n) (sbmWitnessProb n)) ≤
          (1 + ε n) * (1 + θ n) *
            ((confusionMatrix (sbmWitnessY n) (sbmWitnessY n))ᵀ *
              sbmDegInvSqrtMat (sbmWitnessB n) (π n) *
              sbmWitnessB n * sbmDegInvSqrtMat (sbmWitnessB n) (π n) *
              confusionMatrix (sbmWitnessY n) (sbmWitnessY n)).trace) ∧
    (∃ (ε₀ ε₂ θ : ℕ → ℝ),
      Tendsto ε₀ atTop (𝓝 0) ∧ Tendsto ε₂ atTop (𝓝 0) ∧
      Tendsto θ atTop (𝓝 0) ∧ (∀ n, 0 ≤ θ n) ∧
      ∀ᶠ n in atTop,
        ∫ G, higherOrderHomophily G.moorePenroseSymmAdj 2 (sbmWitnessY n)
            ∂(inhomogeneousRandomMeasure (sbmWitnessV n) (sbmWitnessProb n)) ≤
          (1 + ε₀ n) * (1 + θ n) ^ 2 *
            (π n ⬝ᵥ (sbmDegInvMat (sbmWitnessB n) (π n) *ᵥ
              (sbmWitnessB n *ᵥ (sbmDegInvMat (sbmWitnessB n) (π n) *ᵥ π n)))) +
          (1 + ε₂ n) * (1 + 2 * θ n) * (1 + θ n) *
            ((confusionMatrix (sbmWitnessY n) (sbmWitnessY n))ᵀ *
              sbmDegInvSqrtMat (sbmWitnessB n) (π n) * sbmWitnessB n *
              Matrix.diagonal (sbmDampedDiagVec (sbmWitnessB n) (π n)) * sbmPiMat (π n) *
              sbmWitnessB n * sbmDegInvSqrtMat (sbmWitnessB n) (π n) *
              confusionMatrix (sbmWitnessY n) (sbmWitnessY n)).trace) := by
  dsimp only
  set π : ∀ _ : ℕ, Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  have hB : ∀ n, (sbmWitnessB n).IsSymm := fun n ↦
    isSymm_plantedPartitionB 2 (sbmWitnessD n) (1 / 4)
  have hB_nn : ∀ᶠ n in atTop, ∀ u v : Fin 2, 0 ≤ sbmWitnessB n u v :=
    Eventually.of_forall fun n u v ↦
      plantedPartitionB_nonneg (by norm_num) (by linarith [two_lt_sbmWitnessD n])
        (by norm_num) (by norm_num) u v
  have hB_le : ∀ᶠ n in atTop, ∀ u v : Fin 2,
      sbmWitnessB n u v ≤ (Fintype.card (sbmWitnessV n) : ℝ) :=
    Eventually.of_forall sbmWitnessB_le_card
  have hπ_pos : ∀ᶠ n in atTop, ∀ u : Fin 2, 0 < π n u :=
    Eventually.of_forall fun _ _ ↦ by norm_num
  have hπ_emp : ∀ᶠ n in atTop, ∀ u : Fin 2, empClassProp (sbmWitnessY n) u = π n u :=
    Eventually.of_forall empClassProp_sbmWitnessY
  have hd_pos : ∀ᶠ n in atTop, 0 < sbmMeanDegree (sbmWitnessB n) (π n) :=
    Eventually.of_forall fun n ↦ by
      rw [show sbmMeanDegree (sbmWitnessB n) (π n) = sbmWitnessD n from sbmWitnessMeanDegree n]
      linarith [two_lt_sbmWitnessD n]
  have hB_deg : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ u v : Fin 2,
      sbmWitnessB n u v ≤ C * sbmMeanDegree (sbmWitnessB n) (π n) := by
    refine ⟨2, by norm_num, Eventually.of_forall fun n u v ↦ ?_⟩
    rw [show sbmMeanDegree (sbmWitnessB n) (π n) = sbmWitnessD n from sbmWitnessMeanDegree n]
    have hd : 0 < sbmWitnessD n := by linarith [two_lt_sbmWitnessD n]
    by_cases huv : u = v
    · subst huv; rw [sbmWitnessB, plantedPartitionB_apply_eq]; nlinarith
    · rw [sbmWitnessB, plantedPartitionB_apply_ne _ _ huv]; norm_num; nlinarith
  have hdeg_cmp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : Fin 2,
      c₁ * sbmMeanDegree (sbmWitnessB n) (π n) ≤ sbmDegreeVec (sbmWitnessB n) (π n) u ∧
      sbmDegreeVec (sbmWitnessB n) (π n) u ≤ c₂ * sbmMeanDegree (sbmWitnessB n) (π n) := by
    refine ⟨1, 1, zero_lt_one, le_rfl, Eventually.of_forall fun n u ↦ ?_⟩
    rw [one_mul,
      show sbmDegreeVec (sbmWitnessB n) (π n) u = sbmWitnessD n from sbmWitnessDegreeVec n u,
      show sbmMeanDegree (sbmWitnessB n) (π n) = sbmWitnessD n from sbmWitnessMeanDegree n]
    exact ⟨le_rfl, le_rfl⟩
  have hmean_o : (fun n ↦ sbmMeanDegree (sbmWitnessB n) (π n)) =o[atTop]
      fun n ↦ (Fintype.card (sbmWitnessV n) : ℝ) := by
    rw [show (fun n ↦ sbmMeanDegree (sbmWitnessB n) (π n)) = sbmWitnessD from
      funext sbmWitnessMeanDegree]
    exact sbmWitness_mean_isLittleO
  exact ⟨sbm_homophily_order_one_le hB π sbmWitnessY sbmWitnessY sbmWitness_card_tendsto hB_nn
    hB_le hπ_pos hπ_emp hd_pos hB_deg hdeg_cmp hmean_o,
    sbm_homophily_order_two_le hB π sbmWitnessY sbmWitnessY sbmWitness_card_tendsto hB_nn hB_le
      hπ_pos hπ_emp hd_pos hB_deg hdeg_cmp hmean_o (sbmWitness_deg_pow_isLittleO 4)⟩

end SbmWitness

/-! ### 4. `lemma:full_jacobian` (`main.tex:1528`) Counterexamples -/

section FullJacobianCounterexamples

/-- Counterexample refuting the literal statement of `lemma:full_jacobian` (`main.tex:1528`)
when the graph shift matrix `M.shift` is allowed negative entries: with `M.shift = ![![0, -1],
![-1, 0]]` and `M.msgFun _ _ h' = (-1) • h'`, all derivative operator norm bounds hold with
`α₁ = 0`, `α₂ = 1`, `β₁ = 0`, `β₂ = 1`, yet `(K ^ 1) 0 1 = -1 < 1 = nodeMapPartial (mpnnEval M 1)
0 1 0 0`. -/
theorem full_jacobian_neg_shift_counterexample :
    let M : MPNNModel (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) := {
      shift := Matrix.of ![![0, (-1 : ℝ)], ![-1, 0]]
      updateFun := fun _ _ m ↦ m
      msgFun := fun _ _ h' ↦ (-1 : ℝ) • h' }
    let E := EuclideanSpace ℝ (Fin 1)
    (∀ r < 1, ∀ _i : Fin 2,
      DifferentiableAt ℝ (Function.uncurry (M.updateFun (r + 1))) (0, 0) ∧
      ‖(fderiv ℝ (Function.uncurry (M.updateFun (r + 1))) (0, 0)).comp
        (ContinuousLinearMap.inl ℝ E E)‖ ≤ 0 ∧
      ‖(fderiv ℝ (Function.uncurry (M.updateFun (r + 1))) (0, 0)).comp
        (ContinuousLinearMap.inr ℝ E E)‖ ≤ 1) ∧
    (∀ r < 1, ∀ _i _l : Fin 2,
      DifferentiableAt ℝ (Function.uncurry (M.msgFun (r + 1))) (0, 0) ∧
      ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (0, 0)).comp
        (ContinuousLinearMap.inl ℝ E E)‖ ≤ 0 ∧
      ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (0, 0)).comp
        (ContinuousLinearMap.inr ℝ E E)‖ ≤ 1) ∧
    (mpnnJacobianBoundMatrix M 0 1 0 1 ^ 1) 0 1 = -1 ∧
    nodeMapPartial (mpnnEval M 1) 0 1 0 0 = 1 ∧
    (mpnnJacobianBoundMatrix M 0 1 0 1 ^ 1) 0 1 < nodeMapPartial (mpnnEval M 1) 0 1 0 0 := by
  dsimp only
  let M : MPNNModel (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) := {
    shift := Matrix.of ![![0, (-1 : ℝ)], ![-1, 0]]
    updateFun := fun _ _ m ↦ m
    msgFun := fun _ _ h' ↦ (-1 : ℝ) • h' }
  let E := EuclideanSpace ℝ (Fin 1)
  have hU : DifferentiableAt ℝ (Function.uncurry (M.updateFun 1)) ((0 : E), (0 : E)) :=
    (ContinuousLinearMap.snd ℝ E E).differentiableAt
  have hM : DifferentiableAt ℝ (Function.uncurry (M.msgFun 1)) ((0 : E), (0 : E)) :=
    ((-1 : ℝ) • ContinuousLinearMap.snd ℝ E E).differentiableAt
  have hK : (mpnnJacobianBoundMatrix M 0 1 0 1 ^ 1) 0 1 = -1 := by
    rw [pow_one, mpnnJacobianBoundMatrix_apply]
    simp [M]
  have hpartial : nodeMapPartial (mpnnEval M 1) 0 1 0 0 = 1 := by
    rw [nodeMapPartial_def]
    let φ : (Fin 2 → E) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ E) 1)
    have hfun : (fun X : Fin 2 → E ↦ mpnnEval M 1 X 0 0) = φ := by
      ext X
      simp [mpnnEval_succ, mpnnEval_zero, mpnnStep_apply, M, φ, Fin.sum_univ_two]
    rw [hfun, φ.hasFDerivAt.fderiv]
    simp [φ]
  refine ⟨fun r hr _ ↦ ?_, fun r hr _ _ ↦ ?_, hK, hpartial, by linarith⟩
  · have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨hU, ?_, ?_⟩
    · have h0 : (fderiv ℝ (Function.uncurry (M.updateFun 1)) ((0 : E), (0 : E))).comp
          (ContinuousLinearMap.inl ℝ E E) = 0 := by
        rw [fderiv_uncurry_comp_inl_eq_zero_of_const_fst hU (fun _ _ _ ↦ rfl)]
      rw [h0, norm_zero]
    · have hid : (fderiv ℝ (Function.uncurry (M.updateFun 1)) ((0 : E), (0 : E))).comp
          (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
        rw [fderiv_uncurry_comp_inr hU]; exact (ContinuousLinearMap.id ℝ E).fderiv
      rw [hid]; exact ContinuousLinearMap.norm_id_le
  · have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨hM, ?_, ?_⟩
    · have h0 : (fderiv ℝ (Function.uncurry (M.msgFun 1)) ((0 : E), (0 : E))).comp
          (ContinuousLinearMap.inl ℝ E E) = 0 := by
        rw [fderiv_uncurry_comp_inl_eq_zero_of_const_fst hM (fun _ _ _ ↦ rfl)]
      rw [h0, norm_zero]
    · have hneg : (fderiv ℝ (Function.uncurry (M.msgFun 1)) ((0 : E), (0 : E))).comp
          (ContinuousLinearMap.inr ℝ E E) = (-1 : ℝ) • ContinuousLinearMap.id ℝ E := by
        rw [fderiv_uncurry_comp_inr hM]
        change fderiv ℝ ((-1 : ℝ) • ContinuousLinearMap.id ℝ E) 0 = _
        exact ((-1 : ℝ) • ContinuousLinearMap.id ℝ E).fderiv
      rw [hneg, norm_smul, norm_neg, norm_one, one_mul]
      exact ContinuousLinearMap.norm_id_le

/-- Sign witness illustrating why `lemma:full_jacobian` (`main.tex:1528`) requires `|·|` as
applied at `main.tex:1569, 1585`: on a 1-node self-loop `shift = 1` with `msgFun _ _ h' =
(-2) • h'`, `nodeMapPartial = -2` satisfies the un-absoluted upper bound `≤ 1` (and `≤ 2`), yet
`|nodeMapPartial| = 2 = (mpnnJacobianBoundMatrix M 0 1 0 2 ^ 1) 0 0 > 1` and
`nodeMapPartial ^ 2 = 4 > 1`. -/
theorem full_jacobian_omitted_abs_witness :
    let M : MPNNModel (Fin 1) (fun _ ↦ 1) (fun _ ↦ 1) := {
      shift := 1
      updateFun := fun _ _ m ↦ m
      msgFun := fun _ _ h' ↦ (-2 : ℝ) • h' }
    nodeMapPartial (mpnnEval M 1) 0 0 0 0 = -2 ∧
      nodeMapPartial (mpnnEval M 1) 0 0 0 0 ≤ 1 ∧
      1 < |nodeMapPartial (mpnnEval M 1) 0 0 0 0| ∧
      1 < nodeMapPartial (mpnnEval M 1) 0 0 0 0 ^ 2 ∧
      |nodeMapPartial (mpnnEval M 1) 0 0 0 0| = (mpnnJacobianBoundMatrix M 0 1 0 2 ^ 1) 0 0 := by
  dsimp only
  let M : MPNNModel (Fin 1) (fun _ ↦ 1) (fun _ ↦ 1) := {
    shift := 1
    updateFun := fun _ _ m ↦ m
    msgFun := fun _ _ h' ↦ (-2 : ℝ) • h' }
  let E := EuclideanSpace ℝ (Fin 1)
  have hp : nodeMapPartial (mpnnEval M 1) 0 0 0 0 = -2 := by
    rw [nodeMapPartial_def]
    let φ : (Fin 1 → E) →L[ℝ] ℝ :=
      (-2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ E) 0))
    have hfun : (fun X : Fin 1 → E ↦ mpnnEval M 1 X 0 0) = φ := by
      ext X
      simp [mpnnEval_succ, mpnnEval_zero, mpnnStep_apply, M, φ]
    rw [hfun, φ.hasFDerivAt.fderiv]
    simp [φ]
  have hK : (mpnnJacobianBoundMatrix M 0 1 0 2 ^ 1) 0 0 = 2 := by
    rw [pow_one, mpnnJacobianBoundMatrix_apply]
    simp [M]
  rw [hp, hK]
  norm_num

end FullJacobianCounterexamples

end Papers.arxiv_2508_17822
