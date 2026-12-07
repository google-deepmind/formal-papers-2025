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

public import Papers.arxiv_2508_17822.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# SNR Sensitivity Relation, Sensitivity Condition, and SGC Bottlenecks

Formalizes the signal-to-noise ratio (SNR) sensitivity decomposition, the FNN sensitivity
condition, and the exact Simple Graph Convolution (SGC) bottleneck characterization from Rubin,
Loomba, and Jones, *Limits of message passing for node classification: How class-bottlenecks
restrict signal-to-noise ratio* (`arXiv:2508.17822v1`):

1. **Feature covariance & conditional expectation** (`eq:total_covariance`):
   `FeatureModel.cov_mu_gamma`, `FeatureModel.cov_mu_eps`, `FeatureModel.featureMat_memLp`,
   `featureMat_cov_of_ne_class`, `featureMat_cov_of_eq_class_ne`, `featureMat_cov_self`,
   `featureMat_condExp_eq`.
2. **SNR sensitivity relation** (`theorem:snrsensitivity`, `eq:snrsensitivity`):
   `linearizedNodeMap_condExp_eq`, `variance_condExp_linearizedNodeMap`,
   `integral_condVar_linearizedNodeMap`, `snr_linearizedNodeMap`.
3. **FNN baseline & sensitivity condition** (`corollary:gdl_criterion`, `eq:gdl_criterion`):
   `nodeMapPartial_nodewiseMap_of_ne`, `signalSensitivity_nodewiseMap`,
   `globalSensitivity_nodewiseMap`, `noiseSensitivity_nodewiseMap`, `snr_nodewiseMap_iid`,
   `snr_featureMat_iid`, `localNoiseProportion_mem_Icc`, `snr_gt_fnn_iff_sensitivity_condition`.
4. **Homophily, SGC sensitivities, SGC SNR, Figure 1(b) bottleneck, and graph averages**:
   `edgeHomophily_eq_weightedHomophily` (`main.tex:375`), `nodeMapPartial_sgcEval`,
   `linearizedNodeMap_sgcEval`, `signalSensitivity_sgcEval`, `globalSensitivity_sgcEval`,
   `noiseSensitivity_sgcEval` (`eq:individual_signal_sensitivity_sgc`), `snr_sgcEval_iid`
   (`eq:sgc_snr_isotropic`), algebraic and `Fin 5` 5-path bottleneck impossibility
   (`bottleneck_impossibility_alg`, `path5Graph`, `path5Graph_classBottleneckScore`,
   `path5Graph_selfBottleneckScore`, `path5Graph_totalBottleneckScore`,
   `path5Graph_sgc_not_gt_fnn`; `main.tex:560`), and averaging identities
   (`avgClassBottleneckScore_eq_weightedHomophily`,
   `avgClassBottleneckScore_eq_higherOrderHomophily`,
   `avgTotalBottleneckScore_eq_totalConnectivity`,
   `avgTotalBottleneckScore_eq_higherOrderTotalConn`,
   `avgSelfBottleneckScore_eq_selfConnectivity`, `avgSelfBottleneckScore_eq_higherOrderSelfConn`,
   `avgSignalSensitivity_sgcEval`, `avgSignalSensitivity_sgcEval_of_isSymm`,
   `avgGlobalSensitivity_sgcEval`, `avgGlobalSensitivity_sgcEval_of_isSymm`,
   `avgNoiseSensitivity_sgcEval`, `avgNoiseSensitivity_sgcEval_of_isSymm`;
   `eq:bottleneck_homophily_connection`, `eq:mean_signal_sensitivity_sgc`).

## Formalization notes

None for the results formalized here. Under `W : Matrix (Fin dIn) (Fin dOut) ℝ` matching
`H = Ahat^ℓ X W`, the SGC sensitivity prefactor is `(Wᵀ) p q * (Wᵀ) p r = W q p * W r p`
rather than `W p q * W p r`.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory SimpleGraph
open scoped BigOperators Topology

namespace Papers.arxiv_2508_17822

/-! ### 1. Feature Covariance Structure and Conditional Expectation -/

section FeatureCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {V κ : Type*} {dIn : ℕ}

/-- Cross-covariance between any class signal coordinate `μ c · q` and global shift coordinate
`γ · r` vanishes by `indep_signal_noise`. -/
theorem FeatureModel.cov_mu_gamma (F : FeatureModel mΩ P V κ dIn) (c : κ) (q r : Fin dIn) :
    cov[fun ω ↦ F.mu c ω q, fun ω ↦ F.gamma ω r; P] = 0 := by
  have hind : IndepFun (fun ω ↦ F.mu c ω q) (fun ω ↦ F.gamma ω r) P :=
    (IndepFun_iff_Indep _ _ _).mpr <|
      indep_of_indep_of_le F.indep_signal_noise
        (F.mu_measurable c q).comap_le (F.gamma_measurable r).comap_le
  exact hind.covariance_eq_zero (F.mu_memLp c q) (F.gamma_memLp r)

/-- Cross-covariance between any class signal coordinate `μ c · q` and node noise coordinate
`ε j · r` vanishes by `indep_signal_noise`. -/
theorem FeatureModel.cov_mu_eps (F : FeatureModel mΩ P V κ dIn) (c : κ) (j : V)
    (q r : Fin dIn) :
    cov[fun ω ↦ F.mu c ω q, fun ω ↦ F.eps j ω r; P] = 0 := by
  have hind : IndepFun (fun ω ↦ F.mu c ω q) (fun ω ↦ F.eps j ω r) P :=
    (IndepFun_iff_Indep _ _ _).mpr <|
      indep_of_indep_of_le F.indep_signal_noise
        (F.mu_measurable c q).comap_le (F.eps_measurable j r).comap_le
  exact hind.covariance_eq_zero (F.mu_memLp c q) (F.eps_memLp j r)

/-- Each scalar entry `F.featureMat y · j q` belongs to `L²(P)`. -/
theorem FeatureModel.featureMat_memLp (F : FeatureModel mΩ P V κ dIn) (y : V → κ) (j : V)
    (q : Fin dIn) :
    MemLp (fun ω ↦ F.featureMat y ω j q) 2 P := by
  have h : (fun ω ↦ F.featureMat y ω j q) =
      fun ω ↦ F.mu (y j) ω q + F.gamma ω q + F.eps j ω q := by
    ext ω
    exact F.featureMat_apply y ω j q
  rw [h]
  exact ((F.mu_memLp (y j) q).add (F.gamma_memLp q)).add (F.eps_memLp j q)

private lemma featureMat_cov_expand [IsProbabilityMeasure P] (F : FeatureModel mΩ P V κ dIn)
    (y : V → κ) (j k : V) (q r : Fin dIn) :
    cov[fun ω ↦ F.featureMat y ω j q, fun ω ↦ F.featureMat y ω k r; P] =
      cov[fun ω ↦ F.mu (y j) ω q, fun ω ↦ F.mu (y k) ω r; P] +
        F.phiCov q r +
        cov[fun ω ↦ F.eps j ω q, fun ω ↦ F.eps k ω r; P] := by
  have h1 : (fun ω ↦ F.featureMat y ω j q) =
      (fun ω ↦ F.mu (y j) ω q) + ((fun ω ↦ F.gamma ω q) + (fun ω ↦ F.eps j ω q)) := by
    ext ω; rw [Pi.add_apply, Pi.add_apply, F.featureMat_apply, add_assoc]
  have h2 : (fun ω ↦ F.featureMat y ω k r) =
      (fun ω ↦ F.mu (y k) ω r) + ((fun ω ↦ F.gamma ω r) + (fun ω ↦ F.eps k ω r)) := by
    ext ω; rw [Pi.add_apply, Pi.add_apply, F.featureMat_apply, add_assoc]
  rw [h1, h2]
  have hm1 := F.mu_memLp (y j) q
  have hm2 := F.mu_memLp (y k) r
  have hg1 := F.gamma_memLp q
  have hg2 := F.gamma_memLp r
  have he1 := F.eps_memLp j q
  have he2 := F.eps_memLp k r
  rw [covariance_add_left hm1 (hg1.add he1) (hm2.add (hg2.add he2)),
    covariance_add_right hm1 hm2 (hg2.add he2), covariance_add_right hm1 hg2 he2,
    F.cov_mu_gamma (y j) q r, F.cov_mu_eps (y j) k q r,
    covariance_add_left hg1 he1 (hm2.add (hg2.add he2)),
    covariance_add_right hg1 hm2 (hg2.add he2), covariance_add_right hg1 hg2 he2,
    covariance_comm (fun ω ↦ F.gamma ω q) (fun ω ↦ F.mu (y k) ω r),
    F.cov_mu_gamma (y k) r q, F.cov_gamma q r, F.cov_gamma_eps k q r,
    covariance_add_right he1 hm2 (hg2.add he2), covariance_add_right he1 hg2 he2,
    covariance_comm (fun ω ↦ F.eps j ω q) (fun ω ↦ F.mu (y k) ω r),
    F.cov_mu_eps (y k) j r q, covariance_comm (fun ω ↦ F.eps j ω q) (fun ω ↦ F.gamma ω r),
    F.cov_gamma_eps j r q]
  ring

/-- Feature covariance between nodes of distinct classes (`eq:total_covariance`, first branch). -/
theorem featureMat_cov_of_ne_class [IsProbabilityMeasure P] (F : FeatureModel mΩ P V κ dIn)
    (y : V → κ) {j k : V} (hy : y j ≠ y k) (q r : Fin dIn) :
    cov[fun ω ↦ F.featureMat y ω j q, fun ω ↦ F.featureMat y ω k r; P] = F.phiCov q r := by
  have hjk : j ≠ k := fun h ↦ hy (congrArg y h)
  rw [featureMat_cov_expand, F.cov_mu_ne hy q r, F.cov_eps_ne hjk q r, zero_add, add_zero]

/-- Feature covariance between distinct nodes of the same class (`eq:total_covariance`,
second branch). -/
theorem featureMat_cov_of_eq_class_ne [IsProbabilityMeasure P] (F : FeatureModel mΩ P V κ dIn)
    (y : V → κ) {j k : V} (hy : y j = y k) (hjk : j ≠ k) (q r : Fin dIn) :
    cov[fun ω ↦ F.featureMat y ω j q, fun ω ↦ F.featureMat y ω k r; P] =
      F.sigmaCov q r + F.phiCov q r := by
  rw [featureMat_cov_expand, hy, F.cov_mu_eq (y k) q r, F.cov_eps_ne hjk q r, add_zero]

/-- Feature covariance of a node with itself (`eq:total_covariance`, third branch). -/
theorem featureMat_cov_self [IsProbabilityMeasure P] (F : FeatureModel mΩ P V κ dIn)
    (y : V → κ) (j : V) (q r : Fin dIn) :
    cov[fun ω ↦ F.featureMat y ω j q, fun ω ↦ F.featureMat y ω j r; P] =
      F.sigmaCov q r + F.phiCov q r + F.psiCov q r := by
  rw [featureMat_cov_expand, F.cov_mu_eq (y j) q r, F.cov_eps_eq j q r]

/-- Conditional expectation of feature entry `X_{jq}` given `F.mSignal` equals `μ_{y_j, q}` a.s. -/
theorem featureMat_condExp_eq [IsProbabilityMeasure P] (F : FeatureModel mΩ P V κ dIn)
    (y : V → κ) (j : V) (q : Fin dIn) :
    P[fun ω ↦ F.featureMat y ω j q | F.mSignal] =ᵐ[P] fun ω ↦ F.mu (y j) ω q := by
  have hsplit : (fun ω ↦ F.featureMat y ω j q) =
      (fun ω ↦ F.mu (y j) ω q) + ((fun ω ↦ F.gamma ω q) + (fun ω ↦ F.eps j ω q)) := by
    ext ω; rw [Pi.add_apply, Pi.add_apply, F.featureMat_apply, add_assoc]
  have hm_int : Integrable (fun ω ↦ F.mu (y j) ω q) P := (F.mu_memLp (y j) q).integrable one_le_two
  have hg_int : Integrable (fun ω ↦ F.gamma ω q) P := (F.gamma_memLp q).integrable one_le_two
  have he_int : Integrable (fun ω ↦ F.eps j ω q) P := (F.eps_memLp j q).integrable one_le_two
  have hmu_ce : P[fun ω ↦ F.mu (y j) ω q | F.mSignal] = fun ω ↦ F.mu (y j) ω q :=
    condExp_of_stronglyMeasurable F.mSignal_le (F.mu_measurable (y j) q).stronglyMeasurable hm_int
  rw [hsplit]
  filter_upwards [condExp_add hm_int (hg_int.add he_int) F.mSignal,
    condExp_add hg_int he_int F.mSignal, F.gamma_condExp_eq_zero q,
    F.eps_condExp_eq_zero j q] with ω h1 h2 hg he
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 hg he
  rw [h1, hmu_ce, h2, hg, he, add_zero, add_zero]

end FeatureCovariance

/-! ### 2. SNR Sensitivity Relation (`theorem:snrsensitivity`) -/

section SnrSensitivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {V κ : Type*} [Fintype V] {dIn dOut : ℕ}

private lemma sum4_swap_vq (f : V → V → Fin dIn → Fin dIn → ℝ) :
    (∑ j : V, ∑ k : V, ∑ q : Fin dIn, ∑ r : Fin dIn, f j k q r) =
      ∑ q : Fin dIn, ∑ r : Fin dIn, ∑ j : V, ∑ k : V, f j k q r := by
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin dIn)))]

private lemma condExp_linear_feature_sum (F : FeatureModel mΩ P V κ dIn) (y : V → κ)
    (w : V → Fin dIn → ℝ) :
    P[fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * F.featureMat y ω j q | F.mSignal] =ᵐ[P]
      fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * F.mu (y j) ω q := by
  have hint : ∀ j : V, ∀ q : Fin dIn, Integrable (fun ω ↦ w j q * F.featureMat y ω j q) P :=
    fun j q ↦ ((F.featureMat_memLp y j q).integrable one_le_two).const_mul (w j q)
  have hrow_int : ∀ j : V, Integrable (fun ω ↦ ∑ q : Fin dIn, w j q * F.featureMat y ω j q) P :=
    fun j ↦ integrable_finsetSum _ fun q _ ↦ hint j q
  have hsum_eq : (fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * F.featureMat y ω j q) =
      ∑ j : V, (fun ω ↦ ∑ q : Fin dIn, w j q * F.featureMat y ω j q) := by
    ext ω; simp [Finset.sum_apply]
  have hce_term : ∀ᵐ ω ∂P, ∀ j : V, ∀ q : Fin dIn,
      P[fun ω' ↦ w j q * F.featureMat y ω' j q | F.mSignal] ω = w j q * F.mu (y j) ω q := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro q
    have hsm : (fun ω' ↦ w j q * F.featureMat y ω' j q) =
        w j q • (fun ω' ↦ F.featureMat y ω' j q) := rfl
    filter_upwards [condExp_smul (w j q) (fun ω' ↦ F.featureMat y ω' j q) F.mSignal,
      featureMat_condExp_eq F y j q] with ω hsmul hce
    rw [hsm]
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul, hce]
  have hce_rows : ∀ᵐ ω ∂P, ∀ j : V,
      P[fun ω' ↦ ∑ q : Fin dIn, w j q * F.featureMat y ω' j q | F.mSignal] ω =
        ∑ q : Fin dIn, P[fun ω' ↦ w j q * F.featureMat y ω' j q | F.mSignal] ω := by
    rw [ae_all_iff]; intro j
    have hrow : (fun ω' ↦ ∑ q : Fin dIn, w j q * F.featureMat y ω' j q) =
        ∑ q : Fin dIn, (fun ω' ↦ w j q * F.featureMat y ω' j q) := by
      ext ω; simp [Finset.sum_apply]
    rw [hrow]
    filter_upwards [condExp_finsetSum (fun q _ ↦ hint j q) F.mSignal] with ω hω
    simpa [Finset.sum_apply] using hω
  rw [hsum_eq]
  filter_upwards [condExp_finsetSum (fun j _ ↦ hrow_int j) F.mSignal,
    hce_rows, hce_term] with ω houter hinner hterm
  simp only [Finset.sum_apply] at houter
  rw [houter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hinner j]
  exact Finset.sum_congr rfl fun q _ ↦ hterm j q

/-- Conditional expectation of the linearized node map given `F.mSignal`. -/
theorem linearizedNodeMap_condExp_eq [DecidableEq V] (F : FeatureModel mΩ P V κ dIn) (y : V → κ)
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) :
    P[fun ω ↦ linearizedNodeMap H (F.featureMat y ω) i p | F.mSignal] =ᵐ[P]
      fun ω ↦ H 0 i p + ∑ j : V, ∑ q : Fin dIn, nodeMapPartial H i j p q * F.mu (y j) ω q := by
  have hsplit : (fun ω ↦ linearizedNodeMap H (F.featureMat y ω) i p) =
      (fun _ ↦ H 0 i p) +
        (fun ω ↦ ∑ j : V, ∑ q : Fin dIn, nodeMapPartial H i j p q * F.featureMat y ω j q) := by
    ext ω; exact linearizedNodeMap_apply H (F.featureMat y ω) i p
  have hint_sum : Integrable
      (fun ω ↦ ∑ j : V, ∑ q : Fin dIn, nodeMapPartial H i j p q * F.featureMat y ω j q) P :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun q _ ↦
      ((F.featureMat_memLp y j q).integrable one_le_two).const_mul _
  rw [hsplit]
  filter_upwards [condExp_add (integrable_const (H 0 i p)) hint_sum F.mSignal,
    condExp_linear_feature_sum F y (fun j q ↦ nodeMapPartial H i j p q)] with ω hadd hsum
  simp only [Pi.add_apply, condExp_const F.mSignal_le] at hadd
  rw [hadd, hsum]

/-- Variance of the conditional expectation (SNR numerator) in terms of class covariance `Σ` and
signal sensitivity `S` (`eq:final_numerator`). -/
theorem variance_condExp_linearizedNodeMap [DecidableEq V] [DecidableEq κ]
    (F : FeatureModel mΩ P V κ dIn) (y : V → κ)
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) :
    Var[P[fun ω ↦ linearizedNodeMap H (F.featureMat y ω) i p | F.mSignal]; P] =
      ∑ q : Fin dIn, ∑ r : Fin dIn, F.sigmaCov q r * signalSensitivity H y i p q r := by
  let w : V → Fin dIn → ℝ := fun j q ↦ nodeMapPartial H i j p q
  let Ssig : Ω → ℝ := fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * F.mu (y j) ω q
  have hmeas_term : ∀ j q, StronglyMeasurable (fun ω ↦ w j q * F.mu (y j) ω q) := fun j q ↦
    ((F.mu_measurable (y j) q).mono F.mSignal_le le_rfl).stronglyMeasurable.const_mul (w j q)
  have hmeas_sum : AEStronglyMeasurable Ssig P :=
    (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun q _ ↦ hmeas_term j q).aestronglyMeasurable
  have hmem_term : ∀ j q, MemLp (fun ω ↦ w j q * F.mu (y j) ω q) 2 P := fun j q ↦
    (F.mu_memLp (y j) q).const_mul (w j q)
  have hmem_row : ∀ j, MemLp (fun ω ↦ ∑ q : Fin dIn, w j q * F.mu (y j) ω q) 2 P := fun j ↦
    memLp_finsetSum _ fun q _ ↦ hmem_term j q
  have hmem_sig : MemLp Ssig 2 P := memLp_finsetSum _ fun j _ ↦ hmem_row j
  rw [variance_congr (linearizedNodeMap_condExp_eq F y H i p),
    variance_const_add hmeas_sum (H 0 i p)]
  change Var[Ssig; P] = _
  rw [← covariance_self hmem_sig.aemeasurable]
  change cov[fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * F.mu (y j) ω q,
    fun ω ↦ ∑ k : V, ∑ r : Fin dIn, w k r * F.mu (y k) ω r; P] = _
  rw [covariance_fun_sum_fun_sum hmem_row hmem_row]
  calc ∑ j : V, ∑ k : V,
        cov[fun ω ↦ ∑ q : Fin dIn, w j q * F.mu (y j) ω q,
          fun ω ↦ ∑ r : Fin dIn, w k r * F.mu (y k) ω r; P]
      = ∑ j : V, ∑ k : V, ∑ q : Fin dIn, ∑ r : Fin dIn,
          F.sigmaCov q r * (w j q * w k r * kroneckerDelta (y j) (y k)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [covariance_fun_sum_fun_sum (hmem_term j) (hmem_term k)]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right]
        by_cases hy : y j = y k
        · rw [hy, F.cov_mu_eq (y k) q r, kroneckerDelta_apply_eq]; ring
        · rw [F.cov_mu_ne hy q r, kroneckerDelta_apply_ne hy]; ring
    _ = ∑ q : Fin dIn, ∑ r : Fin dIn,
          ∑ j : V, ∑ k : V, F.sigmaCov q r * (w j q * w k r * kroneckerDelta (y j) (y k)) :=
        sum4_swap_vq _
    _ = ∑ q : Fin dIn, ∑ r : Fin dIn, F.sigmaCov q r * signalSensitivity H y i p q r := by
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [← Finset.mul_sum, signalSensitivity_def, w]

/-- Expected conditional variance (SNR denominator) in terms of `Φ`, `Ψ`, and global/noise
sensitivities (`eq:final_denominator`). -/
theorem integral_condVar_linearizedNodeMap [DecidableEq V] (F : FeatureModel mΩ P V κ dIn)
    (y : V → κ) (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) :
    (∫ ω, (Var[fun ω' ↦ linearizedNodeMap H (F.featureMat y ω') i p; P | F.mSignal]) ω ∂P) =
      ∑ q : Fin dIn, ∑ r : Fin dIn, F.phiCov q r * globalSensitivity H i p q r +
        ∑ q : Fin dIn, ∑ r : Fin dIn, F.psiCov q r * noiseSensitivity H i p q r := by
  let w : V → Fin dIn → ℝ := fun j q ↦ nodeMapPartial H i j p q
  let Ssig : Ω → ℝ := fun ω ↦ H 0 i p + ∑ j : V, ∑ q : Fin dIn, w j q * F.mu (y j) ω q
  let Snoise : Ω → ℝ := fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * (F.gamma ω q + F.eps j ω q)
  have hsplit : (fun ω ↦ linearizedNodeMap H (F.featureMat y ω) i p) = Ssig + Snoise := by
    ext ω
    rw [Pi.add_apply, linearizedNodeMap_apply]
    simp only [Ssig, Snoise, w, F.featureMat_apply, mul_add, add_assoc]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
  have hSsig_meas : StronglyMeasurable[F.mSignal] Ssig :=
    stronglyMeasurable_const.add <| Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun q _ ↦
        (F.mu_measurable (y j) q).stronglyMeasurable.const_mul _
  have hSsig_mem : MemLp Ssig 2 P :=
    (memLp_const _).add <| memLp_finsetSum _ fun j _ ↦ memLp_finsetSum _ fun q _ ↦
      (F.mu_memLp (y j) q).const_mul _
  have hnoise_term_mem : ∀ j q, MemLp (fun ω ↦ w j q * (F.gamma ω q + F.eps j ω q)) 2 P :=
    fun j q ↦ ((F.gamma_memLp q).add (F.eps_memLp j q)).const_mul _
  have hnoise_row_mem :
      ∀ j, MemLp (fun ω ↦ ∑ q : Fin dIn, w j q * (F.gamma ω q + F.eps j ω q)) 2 P :=
    fun j ↦ memLp_finsetSum _ fun q _ ↦ hnoise_term_mem j q
  have hSnoise_mem : MemLp Snoise 2 P := memLp_finsetSum _ fun j _ ↦ hnoise_row_mem j
  have hSsig_ce : P[Ssig | F.mSignal] = Ssig :=
    condExp_of_stronglyMeasurable F.mSignal_le hSsig_meas (hSsig_mem.integrable one_le_two)
  have hcondVar_ae :
      Var[fun ω' ↦ linearizedNodeMap H (F.featureMat y ω') i p; P | F.mSignal] =ᵐ[P]
        Var[Snoise; P | F.mSignal] := by
    rw [hsplit, condVar, condVar]
    refine condExp_congr_ae ?_
    filter_upwards [condExp_add (hSsig_mem.integrable one_le_two)
      (hSnoise_mem.integrable one_le_two) F.mSignal] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply] at hω ⊢
    rw [hω, hSsig_ce]
    ring
  rw [integral_congr_ae hcondVar_ae, F.integral_condVar_linear_noise w]
  change Var[Snoise; P] = _
  rw [← covariance_self hSnoise_mem.aemeasurable]
  change cov[fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * (F.gamma ω q + F.eps j ω q),
    fun ω ↦ ∑ k : V, ∑ r : Fin dIn, w k r * (F.gamma ω r + F.eps k ω r); P] = _
  rw [covariance_fun_sum_fun_sum hnoise_row_mem hnoise_row_mem]
  have hpair : ∀ j k q r,
      cov[fun ω ↦ F.gamma ω q + F.eps j ω q, fun ω ↦ F.gamma ω r + F.eps k ω r; P] =
        F.phiCov q r + if j = k then F.psiCov q r else 0 := fun j k q r ↦ by
    change cov[(fun ω ↦ F.gamma ω q) + (fun ω ↦ F.eps j ω q),
      (fun ω ↦ F.gamma ω r) + (fun ω ↦ F.eps k ω r); P] = _
    rw [covariance_add_left (F.gamma_memLp q) (F.eps_memLp j q)
        ((F.gamma_memLp r).add (F.eps_memLp k r)),
      covariance_add_right (F.gamma_memLp q) (F.gamma_memLp r) (F.eps_memLp k r),
      covariance_add_right (F.eps_memLp j q) (F.gamma_memLp r) (F.eps_memLp k r),
      F.cov_gamma q r, F.cov_gamma_eps k q r,
      covariance_comm (fun ω ↦ F.eps j ω q) (fun ω ↦ F.gamma ω r), F.cov_gamma_eps j r q]
    by_cases hjk : j = k
    · subst hjk; rw [F.cov_eps_eq j q r]; simp
    · rw [F.cov_eps_ne hjk q r]; simp [hjk]
  calc ∑ j : V, ∑ k : V,
        cov[fun ω ↦ ∑ q : Fin dIn, w j q * (F.gamma ω q + F.eps j ω q),
          fun ω ↦ ∑ r : Fin dIn, w k r * (F.gamma ω r + F.eps k ω r); P]
      = ∑ j : V, ∑ k : V, ∑ q : Fin dIn, ∑ r : Fin dIn,
          (F.phiCov q r * (w j q * w k r) +
            if j = k then F.psiCov q r * (w j q * w k r) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [covariance_fun_sum_fun_sum (hnoise_term_mem j) (hnoise_term_mem k)]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right, hpair j k q r]
        split_ifs <;> ring
    _ = (∑ j : V, ∑ k : V, ∑ q : Fin dIn, ∑ r : Fin dIn, F.phiCov q r * (w j q * w k r)) +
          ∑ j : V, ∑ k : V, ∑ q : Fin dIn, ∑ r : Fin dIn,
            if j = k then F.psiCov q r * (w j q * w k r) else 0 := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ q : Fin dIn, ∑ r : Fin dIn, ∑ j : V, ∑ k : V, F.phiCov q r * (w j q * w k r)) +
          ∑ q : Fin dIn, ∑ r : Fin dIn, ∑ j : V, ∑ k : V,
            if j = k then F.psiCov q r * (w j q * w k r) else 0 := by
        rw [sum4_swap_vq (fun j k q r ↦ F.phiCov q r * (w j q * w k r)),
          sum4_swap_vq (fun j k q r ↦ if j = k then F.psiCov q r * (w j q * w k r) else 0)]
    _ = ∑ q : Fin dIn, ∑ r : Fin dIn, F.phiCov q r * globalSensitivity H i p q r +
          ∑ q : Fin dIn, ∑ r : Fin dIn, F.psiCov q r * noiseSensitivity H i p q r := by
        congr 1
        · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [← Finset.mul_sum, globalSensitivity_def, w]
        · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
            noiseSensitivity_def, w]

/-- **SNR sensitivity relation** (`theorem:snrsensitivity`, `eq:snrsensitivity`): exact SNR of the
first-order Taylor linearization of `H` around `0`. -/
theorem snr_linearizedNodeMap [DecidableEq V] [DecidableEq κ] (F : FeatureModel mΩ P V κ dIn)
    (y : V → κ) (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) :
    signalNoiseRatio P F.mSignal (fun ω ↦ linearizedNodeMap H (F.featureMat y ω) i p) =
      (∑ q : Fin dIn, ∑ r : Fin dIn, F.sigmaCov q r * signalSensitivity H y i p q r) /
        (∑ q : Fin dIn, ∑ r : Fin dIn, F.phiCov q r * globalSensitivity H i p q r +
          ∑ q : Fin dIn, ∑ r : Fin dIn, F.psiCov q r * noiseSensitivity H i p q r) := by
  rw [signalNoiseRatio_def, variance_condExp_linearizedNodeMap F,
    integral_condVar_linearizedNodeMap F]

end SnrSensitivity

/-! ### 3. FNN Baseline SNR and Sensitivity Condition (`corollary:gdl_criterion`) -/

section GdlCriterion

variable {V κ : Type*} {dIn dOut : ℕ}

/-- Every off-diagonal partial derivative `∂((nodewiseMap f X)_i p)/∂(X_j q)` (`j ≠ i`) vanishes,
even without assuming differentiability of `f`. -/
theorem nodeMapPartial_nodewiseMap_of_ne [DecidableEq V]
    (f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut))
    {i j : V} (hji : j ≠ i) (p : Fin dOut) (q : Fin dIn) :
    nodeMapPartial (nodewiseMap f) i j p q = 0 := by
  rw [nodeMapPartial_def]
  let g : (V → EuclideanSpace ℝ (Fin dIn)) → ℝ := fun X ↦ nodewiseMap f X i p
  let v : V → EuclideanSpace ℝ (Fin dIn) := Pi.single j (EuclideanSpace.single q (1 : ℝ))
  by_contra hne
  have hg : DifferentiableAt ℝ g 0 :=
    Classical.byContradiction fun hnd ↦
      hne (by change fderiv ℝ g 0 v = 0; rw [fderiv_zero_of_not_differentiableAt hnd]; rfl)
  let c : ℕ → ℝ := fun n ↦ (n : ℝ)
  let d : ℕ → V → EuclideanSpace ℝ (Fin dIn) := fun n ↦ ((n : ℝ)⁻¹) • v
  have hd0 : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const v
  have hcd : Tendsto (fun n ↦ c n • d n) atTop (𝓝 v) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [c, d, smul_smul, mul_inv_cancel₀ hn0]
  have hlim := hg.hasFDerivAt.hasFDerivWithinAt.lim hd0
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hcd
  have hzero : Tendsto (fun n ↦ c n • (g (0 + d n) - g 0)) atTop (𝓝 0) := by
    have hconst : ∀ n, c n • (g (0 + d n) - g 0) = 0 := fun n ↦ by
      have hdi : d n i = 0 := by simp [d, v, hji.symm]
      simp [g, hdi]
    simp_rw [hconst]
    exact tendsto_const_nhds
  exact hne (tendsto_nhds_unique hlim hzero)

/-- Signal sensitivity of a non-relational `nodewiseMap` equals its noise sensitivity. -/
theorem signalSensitivity_nodewiseMap [Fintype V] [DecidableEq V] [DecidableEq κ]
    (f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)) (y : V → κ)
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    signalSensitivity (nodewiseMap f) y i p q r = noiseSensitivity (nodewiseMap f) i p q r := by
  rw [signalSensitivity_def, noiseSensitivity_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ j) h)).trans ?_
    · rw [nodeMapPartial_nodewiseMap_of_ne f hkj p r, mul_zero, zero_mul]
    · rw [kroneckerDelta_apply_eq, mul_one]
  · rw [nodeMapPartial_nodewiseMap_of_ne f hj p q, zero_mul]
    simp

/-- Global sensitivity of a non-relational `nodewiseMap` equals its noise sensitivity. -/
theorem globalSensitivity_nodewiseMap [Fintype V] [DecidableEq V]
    (f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut))
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    globalSensitivity (nodewiseMap f) i p q r = noiseSensitivity (nodewiseMap f) i p q r := by
  rw [globalSensitivity_def, noiseSensitivity_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
    rw [nodeMapPartial_nodewiseMap_of_ne f hkj p r, mul_zero]
  · rw [nodeMapPartial_nodewiseMap_of_ne f hj p q]
    simp

/-- Diagonal collapse for `nodewiseMap` noise sensitivity. -/
theorem noiseSensitivity_nodewiseMap [Fintype V] [DecidableEq V]
    (f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut))
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    noiseSensitivity (nodewiseMap f) i p q r =
      nodeMapPartial (nodewiseMap f) i i p q * nodeMapPartial (nodewiseMap f) i i p r := by
  rw [noiseSensitivity_def]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [nodeMapPartial_nodewiseMap_of_ne f hji p q, zero_mul]

private lemma sum_smul_one_mul (c : ℝ) (A : Fin dIn → Fin dIn → ℝ) :
    ∑ q : Fin dIn, ∑ r : Fin dIn,
        (c • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)) q r * A q r =
      c * ∑ q : Fin dIn, A q q := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  refine (Finset.sum_eq_single q (fun r _ hrq ↦ ?_) (fun h ↦ absurd (Finset.mem_univ q) h)).trans ?_
  · simp [Matrix.one_apply_ne hrq.symm]
  · simp [Matrix.one_apply_eq]

/-- Under IID feature covariances, the linearized SNR of any non-relational FNN `nodewiseMap f`
equals the raw baseline `σ^2 / (φ^2 + ψ^2)`. -/
theorem snr_nodewiseMap_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype V] [DecidableEq V]
    (F : FeatureModel mΩ P V κ dIn) (y : V → κ)
    (f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut))
    (i : V) (p : Fin dOut) {σ φ ψ : ℝ}
    (hSigma : F.sigmaCov = (σ ^ 2) • 1) (hPhi : F.phiCov = (φ ^ 2) • 1)
    (hPsi : F.psiCov = (ψ ^ 2) • 1) (hnoise : 0 < φ ^ 2 + ψ ^ 2)
    (hjac : 0 < ∑ q : Fin dIn, (nodeMapPartial (nodewiseMap f) i i p q) ^ 2) :
    signalNoiseRatio P F.mSignal
        (fun ω ↦ linearizedNodeMap (nodewiseMap f) (F.featureMat y ω) i p) =
      σ ^ 2 / (φ ^ 2 + ψ ^ 2) := by
  classical
  rw [snr_linearizedNodeMap, hSigma, hPhi, hPsi]
  simp only [sum_smul_one_mul, signalSensitivity_nodewiseMap, globalSensitivity_nodewiseMap,
    noiseSensitivity_nodewiseMap, ← sq]
  have hjac_ne : (∑ q : Fin dIn, nodeMapPartial (nodewiseMap f) i i p q ^ 2) ≠ 0 := hjac.ne'
  have hnoise_ne : φ ^ 2 + ψ ^ 2 ≠ 0 := hnoise.ne'
  field_simp [hjac_ne, hnoise_ne]

/-- Under IID feature covariances, the SNR of a raw single input feature coordinate `X_{ip}`
equals `σ^2 / (φ^2 + ψ^2)`. -/
theorem snr_featureMat_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (F : FeatureModel mΩ P V κ dIn) (y : V → κ)
    (i : V) (p : Fin dIn) {σ φ ψ : ℝ}
    (hSigma : F.sigmaCov = (σ ^ 2) • 1) (hPhi : F.phiCov = (φ ^ 2) • 1)
    (hPsi : F.psiCov = (ψ ^ 2) • 1) :
    signalNoiseRatio P F.mSignal (fun ω ↦ F.featureMat y ω i p) = σ ^ 2 / (φ ^ 2 + ψ ^ 2) := by
  rw [signalNoiseRatio_def]
  have hnum : Var[P[fun ω ↦ F.featureMat y ω i p | F.mSignal]; P] = σ ^ 2 := by
    rw [variance_congr (featureMat_condExp_eq F y i p),
      ← covariance_self (F.mu_memLp (y i) p).aemeasurable, F.cov_mu_eq (y i) p p, hSigma]
    simp
  let Z : Ω → ℝ := fun ω ↦ F.gamma ω p + F.eps i ω p
  have hsplit : (fun ω ↦ F.featureMat y ω i p) = (fun ω ↦ F.mu (y i) ω p) + Z := by
    ext ω; rw [Pi.add_apply, F.featureMat_apply, add_assoc]
  have hm_int : Integrable (fun ω ↦ F.mu (y i) ω p) P := (F.mu_memLp (y i) p).integrable one_le_two
  have hZ_meas : Measurable[F.mNoise] Z := (F.gamma_measurable p).add (F.eps_measurable i p)
  have hZ_mem : MemLp Z 2 P := (F.gamma_memLp p).add (F.eps_memLp i p)
  have hZ_int : Integrable Z P := hZ_mem.integrable one_le_two
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    change ∫ ω, F.gamma ω p + F.eps i ω p ∂P = 0
    rw [integral_add ((F.gamma_memLp p).integrable one_le_two)
      ((F.eps_memLp i p).integrable one_le_two), F.gamma_mean_zero p, F.eps_mean_zero i p,
      add_zero]
  have hZ_ce : P[Z | F.mSignal] =ᵐ[P] 0 := by
    have h := condExp_indep_eq F.mNoise_le F.mSignal_le hZ_meas.stronglyMeasurable
      F.indep_signal_noise.symm
    filter_upwards [h] with ω hω
    rw [hω, hZ_mean]; rfl
  have hmu_ce : P[fun ω ↦ F.mu (y i) ω p | F.mSignal] = fun ω ↦ F.mu (y i) ω p :=
    condExp_of_stronglyMeasurable F.mSignal_le (F.mu_measurable (y i) p).stronglyMeasurable hm_int
  have hcondVar_ae :
      Var[fun ω ↦ F.featureMat y ω i p; P | F.mSignal] =ᵐ[P] Var[Z; P | F.mSignal] := by
    rw [hsplit, condVar, condVar]
    refine condExp_congr_ae ?_
    filter_upwards [condExp_add hm_int hZ_int F.mSignal] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply] at hω ⊢
    rw [hω, hmu_ce]
    ring
  have htot := integral_condVar_add_variance_condExp F.mSignal_le hZ_mem
  have hvar0 : Var[P[Z | F.mSignal]; P] = 0 := by rw [variance_congr hZ_ce, variance_zero]
  rw [hvar0, add_zero] at htot
  have hden :
      (∫ ω, (Var[fun ω' ↦ F.featureMat y ω' i p; P | F.mSignal]) ω ∂P) = φ ^ 2 + ψ ^ 2 := by
    rw [integral_congr_ae hcondVar_ae, htot]
    change Var[(fun ω ↦ F.gamma ω p) + (fun ω ↦ F.eps i ω p); P] = _
    rw [variance_add (F.gamma_memLp p) (F.eps_memLp i p), F.cov_gamma_eps i p p,
      ← covariance_self (F.gamma_memLp p).aemeasurable, F.cov_gamma p p,
      ← covariance_self (F.eps_memLp i p).aemeasurable, F.cov_eps_eq i p p, hPhi, hPsi]
    simp [mul_zero, add_zero]
  rw [hnum, hden]

/-- Local noise proportion `ρ := ψ^2 / (φ^2 + ψ^2)` lies in `[0, 1]`. -/
theorem localNoiseProportion_mem_Icc {φ ψ : ℝ} (hnoise : 0 < φ ^ 2 + ψ ^ 2) :
    0 ≤ ψ ^ 2 / (φ ^ 2 + ψ ^ 2) ∧ ψ ^ 2 / (φ ^ 2 + ψ ^ 2) ≤ 1 :=
  ⟨div_nonneg (sq_nonneg ψ) hnoise.le,
    (div_le_one hnoise).mpr (le_add_of_nonneg_left (sq_nonneg φ))⟩

/-- **Sensitivity condition** (`corollary:gdl_criterion`, `eq:gdl_criterion`): under IID feature
covariances and positive variance/denominator, the linearized MPNN improves SNR over the FNN
baseline iff its signal sensitivity strictly exceeds the `ρ`-convex combination of noise and
global sensitivities. -/
theorem snr_gt_fnn_iff_sensitivity_condition {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype V] [DecidableEq V] [DecidableEq κ]
    (F : FeatureModel mΩ P V κ dIn) (y : V → κ)
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) {σ φ ψ : ℝ}
    (hSigma : F.sigmaCov = (σ ^ 2) • 1) (hPhi : F.phiCov = (φ ^ 2) • 1)
    (hPsi : F.psiCov = (ψ ^ 2) • 1) (hSig : 0 < σ ^ 2) (hNoise : 0 < φ ^ 2 + ψ ^ 2)
    (hDenom : 0 < φ ^ 2 * ∑ q : Fin dIn, globalSensitivity H i p q q +
      ψ ^ 2 * ∑ q : Fin dIn, noiseSensitivity H i p q q) :
    let ρ := ψ ^ 2 / (φ ^ 2 + ψ ^ 2)
    (0 ≤ ρ ∧ ρ ≤ 1) ∧
      (signalNoiseRatio P F.mSignal (fun ω ↦ linearizedNodeMap H (F.featureMat y ω) i p) >
          σ ^ 2 / (φ ^ 2 + ψ ^ 2) ↔
        ∑ q : Fin dIn, signalSensitivity H y i p q q >
          ρ * ∑ q : Fin dIn, noiseSensitivity H i p q q +
            (1 - ρ) * ∑ q : Fin dIn, globalSensitivity H i p q q) := by
  intro ρ
  refine ⟨localNoiseProportion_mem_Icc hNoise, ?_⟩
  rw [snr_linearizedNodeMap, hSigma, hPhi, hPsi]
  simp only [sum_smul_one_mul]
  set S : ℝ := ∑ q : Fin dIn, signalSensitivity H y i p q q
  set T : ℝ := ∑ q : Fin dIn, globalSensitivity H i p q q
  set N : ℝ := ∑ q : Fin dIn, noiseSensitivity H i p q q
  have hn : φ ^ 2 + ψ ^ 2 ≠ 0 := hNoise.ne'
  have h1ρ : 1 - ρ = φ ^ 2 / (φ ^ 2 + ψ ^ 2) := by dsimp [ρ]; field_simp [hn]; ring
  have hcomb : φ ^ 2 * T + ψ ^ 2 * N = (φ ^ 2 + ψ ^ 2) * (ρ * N + (1 - ρ) * T) := by
    rw [h1ρ]; dsimp [ρ]; field_simp [hn]; ring
  rw [gt_iff_lt, div_lt_div_iff₀ hNoise hDenom]
  have hmul : σ ^ 2 * (φ ^ 2 * T + ψ ^ 2 * N) < σ ^ 2 * S * (φ ^ 2 + ψ ^ 2) ↔
      φ ^ 2 * T + ψ ^ 2 * N < S * (φ ^ 2 + ψ ^ 2) := by
    rw [mul_assoc, mul_lt_mul_iff_right₀ hSig]
  rw [hmul, hcomb, mul_comm (φ ^ 2 + ψ ^ 2) (ρ * N + (1 - ρ) * T), mul_lt_mul_iff_left₀ hNoise]

end GdlCriterion

/-! ### 4. Edge Homophily, SGC Sensitivities, SGC SNR, Bottleneck Impossibility, and Averages -/

section SgcAndBottlenecks

/-- Edge homophily equals weighted homophily of the mean-degree normalized adjacency matrix
`(⟨d⟩)⁻¹ • A` (`main.tex:375`). -/
theorem edgeHomophily_eq_weightedHomophily {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → κ) :
    edgeHomophily G y =
      weightedHomophily
        (((Fintype.card V : ℝ)⁻¹ * ∑ i : V, (G.degree i : ℝ))⁻¹ • G.adjMatrix ℝ) y := by
  rw [edgeHomophily_def, weightedHomophily_def]
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    have hcoeff : (Fintype.card V : ℝ)⁻¹ *
        ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, (G.degree i : ℝ))⁻¹ =
        (∑ i : V, (G.degree i : ℝ))⁻¹ := by
      rw [mul_inv, inv_inv]; field_simp [hn]
    have hsum :
        (∑ i : V, ∑ j : V,
          (((Fintype.card V : ℝ)⁻¹ * ∑ i : V, (G.degree i : ℝ))⁻¹ • G.adjMatrix ℝ) i j *
            kroneckerDelta (y i) (y j)) =
          ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, (G.degree i : ℝ))⁻¹ *
            ∑ i : V, ∑ j : V, if G.Adj i j then kroneckerDelta (y i) (y j) else 0 := by
      simp_rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs <;> ring
    rw [hsum, ← mul_assoc, hcoeff]

/-- Exact partial derivative of an `ℓ`-layer SGC `H = Ahat^ℓ X W`:
`∂(H_{ip})/∂(X_{jq}) = (Ahat^ℓ)_{ij} * W_{qp}`.
Note: `W : Matrix (Fin dIn) (Fin dOut) ℝ` matches `H = Ahat^ℓ X W`; under the paper's
index convention `W_{pq} W_{pr}`, `(Wᵀ) p q * (Wᵀ) p r = W q p * W r p`. -/
theorem nodeMapPartial_sgcEval {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (i j : V) (p : Fin dOut) (q : Fin dIn) :
    nodeMapPartial (sgcEval Ahat W ℓ) i j p q = (Ahat ^ ℓ) i j * W q p := by
  rw [nodeMapPartial_def]
  let φ : (V → EuclideanSpace ℝ (Fin dIn)) →L[ℝ] ℝ :=
    ∑ j' : V, ∑ q' : Fin dIn,
      ((Ahat ^ ℓ) i j' * W q' p) •
        ((EuclideanSpace.proj q').comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin dIn)) j'))
  have hfun : (fun X : V → EuclideanSpace ℝ (Fin dIn) ↦ sgcEval Ahat W ℓ X i p) = φ := by
    ext X
    rw [sgcEval_apply]
    simp only [φ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply, PiLp.proj_apply]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q' _ ↦ by ring
  rw [hfun, φ.hasFDerivAt.fderiv]
  simp only [φ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, PiLp.proj_apply]
  rw [Finset.sum_eq_single j
    (fun j' _ hj' ↦ Finset.sum_eq_zero fun q' _ ↦ by simp [hj'])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  rw [Finset.sum_eq_single q
    (fun q' _ hq' ↦ by simp [Pi.single_eq_same, hq'])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  simp

/-- SGC is linear, so its first-order Taylor expansion around `0` equals `sgcEval` identically. -/
theorem linearizedNodeMap_sgcEval {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin dIn)) :
    linearizedNodeMap (sgcEval Ahat W ℓ) X = sgcEval Ahat W ℓ X := by
  ext i p
  have h0 : sgcEval Ahat W ℓ 0 i p = 0 := by simp
  rw [linearizedNodeMap_apply, h0, zero_add, sgcEval_apply]
  simp_rw [nodeMapPartial_sgcEval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Exact signal sensitivity of an `ℓ`-layer SGC (`eq:individual_signal_sensitivity_sgc`).
Note `(Wᵀ) p q * (Wᵀ) p r = W q p * W r p` for `W : Matrix (Fin dIn) (Fin dOut) ℝ`. -/
theorem signalSensitivity_sgcEval {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    {dIn dOut : ℕ} (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (y : V → κ) (i : V) (p : Fin dOut) (q r : Fin dIn) :
    signalSensitivity (sgcEval Ahat W ℓ) y i p q r =
      W q p * W r p * classBottleneckScore Ahat ℓ ℓ y i := by
  rw [signalSensitivity_def, classBottleneckScore_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nodeMapPartial_sgcEval, nodeMapPartial_sgcEval]; ring

/-- Exact global sensitivity of an `ℓ`-layer SGC (`eq:individual_signal_sensitivity_sgc`). -/
theorem globalSensitivity_sgcEval {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    globalSensitivity (sgcEval Ahat W ℓ) i p q r =
      W q p * W r p * totalBottleneckScore Ahat ℓ ℓ i := by
  rw [globalSensitivity_def, totalBottleneckScore_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nodeMapPartial_sgcEval, nodeMapPartial_sgcEval]; ring

/-- Exact noise sensitivity of an `ℓ`-layer SGC (`eq:individual_signal_sensitivity_sgc`). -/
theorem noiseSensitivity_sgcEval {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    noiseSensitivity (sgcEval Ahat W ℓ) i p q r =
      W q p * W r p * selfBottleneckScore Ahat ℓ ℓ i := by
  rw [noiseSensitivity_def, selfBottleneckScore_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nodeMapPartial_sgcEval, nodeMapPartial_sgcEval]; ring

/-- Exact isotropic SNR of an `ℓ`-layer SGC (`eq:sgc_snr_isotropic`): all trainable weight factors
cancel whenever `0 < ∑ q, W q p ^ 2`. -/
theorem snr_sgcEval_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    {dIn dOut : ℕ} (F : FeatureModel mΩ P V κ dIn) (y : V → κ)
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (i : V) (p : Fin dOut) {σ φ ψ : ℝ}
    (hSigma : F.sigmaCov = (σ ^ 2) • 1) (hPhi : F.phiCov = (φ ^ 2) • 1)
    (hPsi : F.psiCov = (ψ ^ 2) • 1) (hnoise : 0 < φ ^ 2 + ψ ^ 2)
    (hw : 0 < ∑ q : Fin dIn, W q p ^ 2)
    (hdenom : 0 < (ψ ^ 2 / (φ ^ 2 + ψ ^ 2)) * selfBottleneckScore Ahat ℓ ℓ i +
      (1 - ψ ^ 2 / (φ ^ 2 + ψ ^ 2)) * totalBottleneckScore Ahat ℓ ℓ i) :
    let ρ := ψ ^ 2 / (φ ^ 2 + ψ ^ 2)
    signalNoiseRatio P F.mSignal (fun ω ↦ sgcEval Ahat W ℓ (F.featureMat y ω) i p) =
      (σ ^ 2 / (φ ^ 2 + ψ ^ 2)) *
        (classBottleneckScore Ahat ℓ ℓ y i /
          (ρ * selfBottleneckScore Ahat ℓ ℓ i + (1 - ρ) * totalBottleneckScore Ahat ℓ ℓ i)) := by
  intro ρ
  have hlin : (fun ω ↦ sgcEval Ahat W ℓ (F.featureMat y ω) i p) =
      fun ω ↦ linearizedNodeMap (sgcEval Ahat W ℓ) (F.featureMat y ω) i p := by
    ext ω; rw [linearizedNodeMap_sgcEval]
  rw [hlin, snr_linearizedNodeMap, hSigma, hPhi, hPsi,
    sum_smul_one_mul, sum_smul_one_mul, sum_smul_one_mul]
  simp_rw [signalSensitivity_sgcEval, globalSensitivity_sgcEval, noiseSensitivity_sgcEval,
    ← sq, ← Finset.sum_mul]
  have hw_ne : (∑ q : Fin dIn, W q p ^ 2) ≠ 0 := hw.ne'
  have hnoise_ne : φ ^ 2 + ψ ^ 2 ≠ 0 := hnoise.ne'
  have hdenom_ne :
      ρ * selfBottleneckScore Ahat ℓ ℓ i + (1 - ρ) * totalBottleneckScore Ahat ℓ ℓ i ≠ 0 :=
    hdenom.ne'
  dsimp [ρ] at hdenom_ne ⊢
  field_simp [hw_ne, hnoise_ne, hdenom_ne]; ring

/-- Algebraic Figure 1(b) bottleneck impossibility (`main.tex:560`): when `h = 1/2`, `τ = 1`,
and `η = 1/2`, no `ρ ≤ 1` (in particular no `ρ ∈ [0, 1]`) satisfies `h > ρ * η + (1 - ρ) * τ`. -/
theorem bottleneck_impossibility_alg {ρ : ℝ} (h1 : ρ ≤ 1) :
    ¬ ((1 / 2 : ℝ) > ρ * (1 / 2 : ℝ) + (1 - ρ) * 1) := by linarith

/-- Concrete 5-path graph `0 - 1 - 2 - 3 - 4` on `Fin 5`, realizing the Figure 1(b) bottleneck
around target vertex `2` with source neighbors `1` and `3`. -/
def path5Graph : SimpleGraph (Fin 5) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency instance for the 5-path graph `path5Graph`. -/
scoped instance instDecidableRelPath5GraphAdj :
    DecidableRel path5Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

private lemma path5Graph_degree_mid (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    path5Graph.degree k = 2 := by
  rw [← card_neighborFinset_eq_degree]
  rcases hk with rfl | rfl | rfl
  · have : path5Graph.neighborFinset 1 = {0, 2} := by
      ext x; rw [mem_neighborFinset]
      fin_cases x <;> simp only [path5Graph, Finset.mem_insert, Finset.mem_singleton] <;> decide
    rw [this]; decide
  · have : path5Graph.neighborFinset 2 = {1, 3} := by
      ext x; rw [mem_neighborFinset]
      fin_cases x <;> simp only [path5Graph, Finset.mem_insert, Finset.mem_singleton] <;> decide
    rw [this]; decide
  · have : path5Graph.neighborFinset 3 = {2, 4} := by
      ext x; rw [mem_neighborFinset]
      fin_cases x <;> simp only [path5Graph, Finset.mem_insert, Finset.mem_singleton] <;> decide
    rw [this]; decide

/-- Explicit row `2` entries of `path5Graph.normSymmAdjMatrix`: `1/2` at neighbors `1` and `3`,
and `0` elsewhere. -/
theorem path5Graph_normSymmAdj_two (j : Fin 5) :
    path5Graph.normSymmAdjMatrix 2 j = if j = 1 ∨ j = 3 then (1 / 2 : ℝ) else 0 := by
  have hd1 := path5Graph_degree_mid 1 (Or.inl rfl)
  have hd2 := path5Graph_degree_mid 2 (Or.inr (Or.inl rfl))
  have hd3 := path5Graph_degree_mid 3 (Or.inr (Or.inr rfl))
  have hadj1 : path5Graph.Adj 2 1 := Or.inr rfl
  have hadj3 : path5Graph.Adj 2 3 := Or.inl rfl
  fin_cases j
  · have hn : ¬ path5Graph.Adj 2 0 := by simp only [path5Graph]; decide
    simp [path5Graph.normSymmAdjMatrix_apply_of_ne_not_adj (by decide) hn]
  · simp [hd2, hd1, hadj1]
  · simp [hd2]
  · simp [hd2, hd3, hadj3]
  · have hn : ¬ path5Graph.Adj 2 4 := by simp only [path5Graph]; decide
    simp [path5Graph.normSymmAdjMatrix_apply_of_ne_not_adj (by decide) hn]

/-- On `path5Graph`, when `y 1 ≠ y 3`, the 1-hop class-bottlenecking score at node `2` is `1/2`. -/
theorem path5Graph_classBottleneckScore {κ : Type*} [DecidableEq κ] (y : Fin 5 → κ)
    (hy : y 1 ≠ y 3) :
    classBottleneckScore path5Graph.normSymmAdjMatrix 1 1 y 2 = 1 / 2 := by
  rw [classBottleneckScore_def, pow_one]
  simp only [path5Graph_normSymmAdj_two, Fin.sum_univ_five]
  simp [kroneckerDelta_apply_eq, kroneckerDelta_apply_ne hy, kroneckerDelta_apply_ne hy.symm]
  norm_num

/-- On `path5Graph`, the 1-hop self-bottlenecking score at node `2` is `1/2`. -/
theorem path5Graph_selfBottleneckScore :
    selfBottleneckScore path5Graph.normSymmAdjMatrix 1 1 2 = 1 / 2 := by
  rw [selfBottleneckScore_def, pow_one]
  simp only [path5Graph_normSymmAdj_two, Fin.sum_univ_five]; norm_num

/-- On `path5Graph`, the 1-hop total-bottlenecking score at node `2` is `1`. -/
theorem path5Graph_totalBottleneckScore :
    totalBottleneckScore path5Graph.normSymmAdjMatrix 1 1 2 = 1 := by
  rw [totalBottleneckScore_def, pow_one]
  simp only [path5Graph_normSymmAdj_two, Fin.sum_univ_five]; norm_num

/-- On the concrete Figure 1(b) bottleneck `path5Graph` (`y 1 ≠ y 3`), a 1-layer SGC cannot strictly
improve SNR at node `2` over the FNN baseline `σ^2 / (φ^2 + ψ^2)` for any weight matrix `W`. -/
theorem path5Graph_sgc_not_gt_fnn {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Type*} {dIn dOut : ℕ}
    (F : FeatureModel mΩ P (Fin 5) κ dIn) (y : Fin 5 → κ) (hy : y 1 ≠ y 3)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (p : Fin dOut) {σ φ ψ : ℝ}
    (hSigma : F.sigmaCov = (σ ^ 2) • 1) (hPhi : F.phiCov = (φ ^ 2) • 1)
    (hPsi : F.psiCov = (ψ ^ 2) • 1) (hnoise : 0 < φ ^ 2 + ψ ^ 2) :
    signalNoiseRatio P F.mSignal
        (fun ω ↦ sgcEval path5Graph.normSymmAdjMatrix W 1 (F.featureMat y ω) 2 p) ≤
      σ ^ 2 / (φ ^ 2 + ψ ^ 2) := by
  classical
  by_cases hw : 0 < ∑ q : Fin dIn, W q p ^ 2
  · let ρ := ψ ^ 2 / (φ ^ 2 + ψ ^ 2)
    have hρ : 0 ≤ ρ ∧ ρ ≤ 1 := localNoiseProportion_mem_Icc hnoise
    have hden : 0 < ρ * selfBottleneckScore path5Graph.normSymmAdjMatrix 1 1 2 +
        (1 - ρ) * totalBottleneckScore path5Graph.normSymmAdjMatrix 1 1 2 := by
      rw [path5Graph_selfBottleneckScore, path5Graph_totalBottleneckScore]; linarith
    rw [snr_sgcEval_iid F y path5Graph.normSymmAdjMatrix W 1 2 p hSigma hPhi hPsi hnoise hw hden,
      path5Graph_classBottleneckScore y hy, path5Graph_selfBottleneckScore,
      path5Graph_totalBottleneckScore]
    exact mul_le_of_le_one_right (div_nonneg (sq_nonneg σ) hnoise.le)
      ((div_le_one (by linarith)).mpr (by linarith))
  · have hw0 : ∑ q : Fin dIn, W q p ^ 2 = 0 :=
      le_antisymm (not_lt.mp hw) (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)
    have hlin : (fun ω ↦ sgcEval path5Graph.normSymmAdjMatrix W 1 (F.featureMat y ω) 2 p) =
        fun ω ↦ linearizedNodeMap (sgcEval path5Graph.normSymmAdjMatrix W 1)
          (F.featureMat y ω) 2 p := by
      ext ω; rw [linearizedNodeMap_sgcEval]
    rw [hlin, snr_linearizedNodeMap, hSigma, hPhi, hPsi,
      sum_smul_one_mul, sum_smul_one_mul, sum_smul_one_mul]
    simp_rw [signalSensitivity_sgcEval, globalSensitivity_sgcEval, noiseSensitivity_sgcEval,
      ← sq, ← Finset.sum_mul, hw0, zero_mul, mul_zero, add_zero, zero_div]
    exact div_nonneg (sq_nonneg σ) hnoise.le

/-- Graph average of class-bottlenecking scores (`eq:bottleneck_homophily_connection`, general). -/
theorem avgClassBottleneckScore_eq_weightedHomophily {V κ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] (Ahat : Matrix V V ℝ) (r s : ℕ) (y : V → κ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, classBottleneckScore Ahat r s y i =
      weightedHomophily ((Ahat ^ r)ᵀ * Ahat ^ s) y := by
  rw [weightedHomophily_def]; congr 1
  simp only [classBottleneckScore_def, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]

/-- Graph average of class-bottlenecking scores for symmetric `Ahat`. -/
theorem avgClassBottleneckScore_eq_higherOrderHomophily {V κ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] {Ahat : Matrix V V ℝ} (hSymm : Ahat.IsSymm) (r s : ℕ) (y : V → κ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, classBottleneckScore Ahat r s y i =
      higherOrderHomophily Ahat (r + s) y := by
  rw [avgClassBottleneckScore_eq_weightedHomophily, higherOrderHomophily_def,
    Matrix.transpose_pow, hSymm.eq, ← pow_add]

/-- Graph average of total-bottlenecking scores (`eq:p_order_connectivity`, general). -/
theorem avgTotalBottleneckScore_eq_totalConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r s : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, totalBottleneckScore Ahat r s i =
      totalConnectivity ((Ahat ^ r)ᵀ * Ahat ^ s) := by
  rw [totalConnectivity_def]; congr 1
  simp only [totalBottleneckScore_def, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Graph average of total-bottlenecking scores for symmetric `Ahat`. -/
theorem avgTotalBottleneckScore_eq_higherOrderTotalConn {V : Type*} [Fintype V] [DecidableEq V]
    {Ahat : Matrix V V ℝ} (hSymm : Ahat.IsSymm) (r s : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, totalBottleneckScore Ahat r s i =
      higherOrderTotalConn Ahat (r + s) := by
  rw [avgTotalBottleneckScore_eq_totalConnectivity, higherOrderTotalConn_def,
    Matrix.transpose_pow, hSymm.eq, ← pow_add]

/-- Graph average of self-bottlenecking scores (`eq:p_order_connectivity`, general). -/
theorem avgSelfBottleneckScore_eq_selfConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r s : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, selfBottleneckScore Ahat r s i =
      selfConnectivity ((Ahat ^ r)ᵀ * Ahat ^ s) := by
  rw [selfConnectivity_def]; congr 1
  simp only [selfBottleneckScore_def, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Graph average of self-bottlenecking scores for symmetric `Ahat`. -/
theorem avgSelfBottleneckScore_eq_higherOrderSelfConn {V : Type*} [Fintype V] [DecidableEq V]
    {Ahat : Matrix V V ℝ} (hSymm : Ahat.IsSymm) (r s : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, selfBottleneckScore Ahat r s i =
      higherOrderSelfConn Ahat (r + s) := by
  rw [avgSelfBottleneckScore_eq_selfConnectivity, higherOrderSelfConn_def,
    Matrix.transpose_pow, hSymm.eq, ← pow_add]

/-- Average signal sensitivity of an `ℓ`-layer SGC for general `Ahat`. -/
theorem avgSignalSensitivity_sgcEval {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    {dIn dOut : ℕ} (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (y : V → κ) (p : Fin dOut) (q r : Fin dIn) :
    avgSignalSensitivity (sgcEval Ahat W ℓ) y p q r =
      W q p * W r p * weightedHomophily ((Ahat ^ ℓ)ᵀ * Ahat ^ ℓ) y := by
  rw [avgSignalSensitivity_def, ← avgClassBottleneckScore_eq_weightedHomophily]
  simp only [signalSensitivity_sgcEval, ← Finset.mul_sum]; ring

/-- Average signal sensitivity of an `ℓ`-layer SGC for symmetric `Ahat`
(`eq:mean_signal_sensitivity_sgc`). -/
theorem avgSignalSensitivity_sgcEval_of_isSymm {V κ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] {dIn dOut : ℕ} {Ahat : Matrix V V ℝ} (hSymm : Ahat.IsSymm)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ) (y : V → κ)
    (p : Fin dOut) (q r : Fin dIn) :
    avgSignalSensitivity (sgcEval Ahat W ℓ) y p q r =
      W q p * W r p * higherOrderHomophily Ahat (2 * ℓ) y := by
  rw [avgSignalSensitivity_sgcEval, higherOrderHomophily_def, Matrix.transpose_pow, hSymm.eq,
    ← pow_add, ← two_mul]

/-- Average global sensitivity of an `ℓ`-layer SGC for general `Ahat`. -/
theorem avgGlobalSensitivity_sgcEval {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (p : Fin dOut) (q r : Fin dIn) :
    avgGlobalSensitivity (sgcEval Ahat W ℓ) p q r =
      W q p * W r p * totalConnectivity ((Ahat ^ ℓ)ᵀ * Ahat ^ ℓ) := by
  rw [avgGlobalSensitivity_def, ← avgTotalBottleneckScore_eq_totalConnectivity]
  simp only [globalSensitivity_sgcEval, ← Finset.mul_sum]; ring

/-- Average global sensitivity of an `ℓ`-layer SGC for symmetric `Ahat`
(`eq:mean_signal_sensitivity_sgc`). -/
theorem avgGlobalSensitivity_sgcEval_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {dIn dOut : ℕ} {Ahat : Matrix V V ℝ} (hSymm : Ahat.IsSymm)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ) (p : Fin dOut) (q r : Fin dIn) :
    avgGlobalSensitivity (sgcEval Ahat W ℓ) p q r =
      W q p * W r p * higherOrderTotalConn Ahat (2 * ℓ) := by
  rw [avgGlobalSensitivity_sgcEval, higherOrderTotalConn_def, Matrix.transpose_pow, hSymm.eq,
    ← pow_add, ← two_mul]

/-- Average noise sensitivity of an `ℓ`-layer SGC for general `Ahat`. -/
theorem avgNoiseSensitivity_sgcEval {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (p : Fin dOut) (q r : Fin dIn) :
    avgNoiseSensitivity (sgcEval Ahat W ℓ) p q r =
      W q p * W r p * selfConnectivity ((Ahat ^ ℓ)ᵀ * Ahat ^ ℓ) := by
  rw [avgNoiseSensitivity_def, ← avgSelfBottleneckScore_eq_selfConnectivity]
  simp only [noiseSensitivity_sgcEval, ← Finset.mul_sum]; ring

/-- Average noise sensitivity of an `ℓ`-layer SGC for symmetric `Ahat`
(`eq:mean_signal_sensitivity_sgc`). -/
theorem avgNoiseSensitivity_sgcEval_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {dIn dOut : ℕ} {Ahat : Matrix V V ℝ} (hSymm : Ahat.IsSymm)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ) (p : Fin dOut) (q r : Fin dIn) :
    avgNoiseSensitivity (sgcEval Ahat W ℓ) p q r =
      W q p * W r p * higherOrderSelfConn Ahat (2 * ℓ) := by
  rw [avgNoiseSensitivity_sgcEval, higherOrderSelfConn_def, Matrix.transpose_pow, hSymm.eq,
    ← pow_add, ← two_mul]

end SgcAndBottlenecks

end Papers.arxiv_2508_17822
