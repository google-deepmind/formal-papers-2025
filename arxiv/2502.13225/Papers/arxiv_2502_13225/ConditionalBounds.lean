module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. K. Kazemi, S. M. Taheri, "Entropy of
   spatial network with applications to non-extensive statistical mechanics", arXiv:2502.13225
   (v1), https://arxiv.org/abs/2502.13225. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13225.EnsembleEntropies

import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import PaperLib.Probability.StochasticGeometry.RandomConnectionDensity
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Conditional Entropy Bounds, Special Connection Laws, and Connection Moments

Formalization of Remark 4, Remark 5, and Theorem 7 from Section 4 of Kazemi and Taheri,
*Entropy of spatial network with applications to non-extensive statistical mechanics*
(`arXiv:2502.13225v1`):

1. **Pointwise and radial-density conditional bounds (Remark 4)**:
   Edgewise Tsallis subadditivity `ensembleTsallisEntropy_rcmCondLaw_le_sum` (Eq. (13)),
   exact edgewise Shannon identity `ensembleShannonEntropy_rcmCondLaw_eq_sum`, radial-density
   Tsallis upper bound `rcmCondTsallisEntropy_le_edgeCount_integral` (Eq. (14)), and
   exact radial-density Shannon identity `rcmCondShannonEntropy_eq_edgeCount_integral`
   (Eq. (15)).
2. **Special connection laws (Remark 5)**:
   Hard-disk threshold vanishing `rcmCondTsallisEntropy_indicator_dist_le_eq_zero`, and constant
   half-probability conditional Shannon and Tsallis entropies `rcmCondShannonEntropy_half` and
   `rcmCondTsallisEntropy_half`.
3. **Connection moments and uniform entropy bounds (Theorem 7)**:
   $q$-th connection moment `connectionMoment` (Eq. (21)), quadratic Shannon lower bounds
   `shannonCondIntegral_ge_moment_diff` and `edgeCount_mul_moment_diff_le_rcmCondShannonEntropy`
   (Eq. (22)), and uniform Tsallis upper bounds `tsallisCondIntegral_le_edgeCount` and
   `rcmCondTsallisEntropy_le_edgeCount` (Eq. (23)).

## Main declarations

- `Papers.arxiv_2502_13225.ensembleTsallisEntropy_rcmCondLaw_le_sum`,
  `Papers.arxiv_2502_13225.ensembleShannonEntropy_rcmCondLaw_eq_sum`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_le_edgeCount_integral`,
  `Papers.arxiv_2502_13225.rcmCondShannonEntropy_eq_edgeCount_integral`.
- `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_indicator_dist_le_eq_zero`,
  `Papers.arxiv_2502_13225.rcmCondShannonEntropy_half`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_half`.
- `Papers.arxiv_2502_13225.connectionMoment`,
  `Papers.arxiv_2502_13225.connectionMoment_def`,
  `Papers.arxiv_2502_13225.shannonCondIntegral_ge_moment_diff`,
  `Papers.arxiv_2502_13225.edgeCount_mul_moment_diff_le_rcmCondShannonEntropy`,
  `Papers.arxiv_2502_13225.tsallisCondIntegral_le_edgeCount`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_le_edgeCount`.

## Source correspondence

In `manu.tex` (Section 4):
- Remark 4 (Eqs. (13)–(15)):
  `ensembleTsallisEntropy_rcmCondLaw_le_sum`, `ensembleShannonEntropy_rcmCondLaw_eq_sum`,
  `rcmCondTsallisEntropy_le_edgeCount_integral`, `rcmCondShannonEntropy_eq_edgeCount_integral`.
- Remark 5 (Eq. (16)): `rcmCondTsallisEntropy_indicator_dist_le_eq_zero`,
  `rcmCondShannonEntropy_half`, `rcmCondTsallisEntropy_half`.
- Theorem 7 (Eqs. (21)–(26)): `connectionMoment`,
  `shannonCondIntegral_ge_moment_diff`, `edgeCount_mul_moment_diff_le_rcmCondShannonEntropy`,
  `tsallisCondIntegral_le_edgeCount`, `rcmCondTsallisEntropy_le_edgeCount`.
-/

public section

open scoped BigOperators ENNReal Topology unitInterval
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set SimpleGraph

namespace Papers.arxiv_2502_13225

section RemarksAndMoments

private def condBernoulliPMF (p : unitInterval) : Bool → ℝ :=
  fun b ↦ if b then (p : ℝ) else 1 - (p : ℝ)

private lemma isProbDist_condBernoulliPMF (p : unitInterval) :
    IsProbDist (condBernoulliPMF p) := by
  rw [isProbDist_iff]
  refine ⟨fun b ↦ ?_, by simp [condBernoulliPMF]⟩
  cases b <;> simp [condBernoulliPMF, p.2.1, sub_nonneg.mpr p.2.2]

private lemma finiteShannonEntropy_condBernoulliPMF (p : unitInterval) :
    finiteShannonEntropy (condBernoulliPMF p) = binShannonEntropy (p : ℝ) := by
  rw [finiteShannonEntropy_def, binShannonEntropy_def, Fintype.sum_bool]
  simp [condBernoulliPMF, add_comm]

private lemma tsallisEntropy_condBernoulliPMF (q : ℝ) (p : unitInterval) :
    tsallisEntropy q (condBernoulliPMF p) = binTsallisEntropy q (p : ℝ) := by
  by_cases hq : q = 1
  · subst hq
    simp [finiteShannonEntropy_condBernoulliPMF]
  · rw [tsallisEntropy_of_ne_one hq, binTsallisEntropy_of_ne_one hq, Fintype.sum_bool]
    simp only [condBernoulliPMF, ↓reduceIte, Bool.false_eq_true]

private lemma rcmCondLaw_edgeConfig_eq_prod (V : Type*) [Fintype V] [DecidableEq V] {X : Type*}
    [PseudoMetricSpace X] (g : ℝ → unitInterval) (x : V → X) :
    (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦
      (rcmCondLaw V g x).real {SimpleGraph.topBondOpenGraphEquiv V ω}) =
      fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦
        ∏ e : (⊤ : SimpleGraph V).edgeSet, condBernoulliPMF (rcmEdgeProb g x e.1) (ω e) := by
  ext ω
  rw [rcmCondLaw_def, SimpleGraph.inhomogRandom_real_singleton]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmem : e.1 ∈ (SimpleGraph.topBondOpenGraphEquiv V ω).edgeSet ↔ ω e = true := by
    rw [← SimpleGraph.topBondOpenGraphEquiv_symm_apply_eq_true V,
      Equiv.symm_apply_apply]
  dsimp only [condBernoulliPMF]
  by_cases hω : ω e = true
  · have he : e.1 ∈ (SimpleGraph.topBondOpenGraphEquiv V ω).edgeSet := hmem.mpr hω
    rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true hω)]
  · have he : e.1 ∉ (SimpleGraph.topBondOpenGraphEquiv V ω).edgeSet :=
      fun h ↦ hω (hmem.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false hω)]

private lemma measurable_rcmCondLaw_real_singleton_aux (V : Type*) [Finite V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {g : ℝ → unitInterval} (hg : Measurable g)
    (G : SimpleGraph V) :
    Measurable (fun x : V → X ↦ (rcmCondLaw V g x).real {G}) := by
  have hcoe : (fun x : V → X ↦ (rcmCondLaw V g x).real {G}) =
      fun x : V → X ↦ (rcmCondLaw V g x {G}).toReal := rfl
  rw [hcoe]
  exact ((Measure.measurable_coe (SimpleGraph.measurableSet_singleton G)).comp
    (measurable_rcmCondLaw V hg)).ennreal_toReal

private lemma measurable_ensembleTsallisEntropy_rcmCondLaw_aux (V : Type*) [Fintype V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {g : ℝ → unitInterval} (hg : Measurable g) (q : ℝ) :
    Measurable (fun x : V → X ↦ ensembleTsallisEntropy V q (rcmCondLaw V g x)) := by
  classical
  by_cases hq : q = 1
  · subst hq
    simp_rw [ensembleTsallisEntropy_one, ensembleShannonEntropy_def, finiteShannonEntropy_def]
    refine Measurable.neg (Finset.measurable_sum Finset.univ fun G _ ↦ ?_)
    have hm := measurable_rcmCondLaw_real_singleton_aux V (X := X) hg G
    exact hm.mul (Real.measurable_log.comp hm)
  · simp_rw [ensembleTsallisEntropy_def, tsallisEntropy_of_ne_one hq]
    refine (measurable_const.sub (Finset.measurable_sum Finset.univ fun G _ ↦ ?_)).div_const _
    exact (measurable_rcmCondLaw_real_singleton_aux V (X := X) hg G).pow_const q

/-- **Pointwise conditional Tsallis entropy bound (Eq. (13))**:
for every $q \ge 1$ and vertex configuration $x : V \to X$,
$H^T(\mathcal{G} \mid x) \le \sum_{e} H_2^T(g(\mathrm{dist}(x_u, x_v)))$. -/
theorem ensembleTsallisEntropy_rcmCondLaw_le_sum (V : Type*) [Fintype V] [DecidableEq V] {X : Type*}
    [PseudoMetricSpace X] (g : ℝ → unitInterval) (x : V → X) {q : ℝ} (hq : 1 ≤ q) :
    ensembleTsallisEntropy V q (rcmCondLaw V g x) ≤
      ∑ e : (⊤ : SimpleGraph V).edgeSet, binTsallisEntropy q (rcmEdgeProb g x e.1 : ℝ) := by
  have hπ : IsProbDist
      (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦
        ∏ e : (⊤ : SimpleGraph V).edgeSet, condBernoulliPMF (rcmEdgeProb g x e.1) (ω e)) := by
    rw [← rcmCondLaw_edgeConfig_eq_prod]
    exact (isProbDist_graphEnsemblePMF V (rcmCondLaw V g x)).comp_equiv
      (SimpleGraph.topBondOpenGraphEquiv V)
  rw [ensembleTsallisEntropy_eq_edgeConfig, rcmCondLaw_edgeConfig_eq_prod]
  let νe : (⊤ : SimpleGraph V).edgeSet → Bool → ℝ :=
    fun e ↦ condBernoulliPMF (rcmEdgeProb g x e.1)
  have hνe : ∀ e, IsProbDist (νe e) := fun e ↦ isProbDist_condBernoulliPMF _
  have hsub := tsallisEntropy_pi_marginal_le_sum hq hπ
  have hmarg : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      tsallisEntropy q
        (fun b : Bool ↦
          ∑ ω ∈ Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω e = b),
            ∏ i : (⊤ : SimpleGraph V).edgeSet, νe i (ω i)) =
        binTsallisEntropy q (rcmEdgeProb g x e.1 : ℝ) := fun e ↦ by
    have hfn : (fun b : Bool ↦
        ∑ ω ∈ Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω e = b),
          ∏ i : (⊤ : SimpleGraph V).edgeSet, νe i (ω i)) = νe e := by
      ext b
      have hfilt :
          (∑ ω ∈ Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω e = b),
            ∏ i, νe i (ω i)) =
          ∑ xo : OtherTypes (fun _ : (⊤ : SimpleGraph V).edgeSet ↦ Bool) e,
            ∏ i, νe i (extendProfile e b xo i) := by
        let S := Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω e = b)
        let eqv : OtherTypes (fun _ : (⊤ : SimpleGraph V).edgeSet ↦ Bool) e ≃ S :=
          { toFun := fun xo ↦
              ⟨extendProfile e b xo,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendProfile_self e b xo⟩⟩
            invFun := fun ω ↦ restrictOther e ω.1
            left_inv := fun xo ↦ restrictOther_extendProfile e b xo
            right_inv := fun ω ↦ Subtype.ext (by
              have hω : ω.1 e = b := (Finset.mem_filter.mp ω.2).2
              conv_rhs => rw [← extendProfile_restrictOther_self e ω.1, hω]) }
        rw [← Finset.sum_coe_sort S]
        exact (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm
      rw [hfilt]
      have hterm : ∀ xo : OtherTypes (fun _ : (⊤ : SimpleGraph V).edgeSet ↦ Bool) e,
          (∏ i, νe i (extendProfile e b xo i)) = νe e b * otherTypeDist νe e xo := fun xo ↦ by
        have hp := prodTypeDist_extendProfile νe e b xo
        rw [prodTypeDist_apply] at hp
        simpa [extendProfile_self] using hp
      simp_rw [hterm, ← Finset.mul_sum, sum_otherTypeDist hνe e, mul_one]
    rw [hfn]
    exact tsallisEntropy_condBernoulliPMF q _
  exact hsub.trans_eq (Finset.sum_congr rfl fun e _ ↦ hmarg e)

/-- **Pointwise conditional Shannon entropy identity**:
at $q = 1$, $H^S(\mathcal{G} \mid x) = \sum_{e} H_2^S(g(\mathrm{dist}(x_u, x_v)))$. -/
theorem ensembleShannonEntropy_rcmCondLaw_eq_sum (V : Type*) [Fintype V] [DecidableEq V] {X : Type*}
    [PseudoMetricSpace X] (g : ℝ → unitInterval) (x : V → X) :
    ensembleShannonEntropy V (rcmCondLaw V g x) =
      ∑ e : (⊤ : SimpleGraph V).edgeSet, binShannonEntropy (rcmEdgeProb g x e.1 : ℝ) := by
  rw [ensembleShannonEntropy_eq_edgeConfig, rcmCondLaw_edgeConfig_eq_prod,
    finiteShannonEntropy_pi (fun _ ↦ isProbDist_condBernoulliPMF _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact finiteShannonEntropy_condBernoulliPMF _

private lemma continuous_binTsallisEntropy {q : ℝ} (hq : 0 < q) :
    Continuous (binTsallisEntropy q) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hfun : binTsallisEntropy 1 = Real.binEntropy :=
      funext fun p ↦ (binTsallisEntropy_one p).trans (binShannonEntropy_eq_binEntropy p)
    rw [hfun]
    exact Real.binEntropy_continuous
  · have hfun : binTsallisEntropy q =
        fun p : ℝ ↦ (1 - (p ^ q + (1 - p) ^ q)) / (q - 1) :=
      funext (binTsallisEntropy_of_ne_one hq1)
    rw [hfun]
    have hc1 : Continuous (fun p : ℝ ↦ p ^ q) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hq.le
    have hc2 : Continuous (fun p : ℝ ↦ (1 - p) ^ q) :=
      (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq.le
    exact (continuous_const.sub (hc1.add hc2)).div_const (q - 1)

private lemma integral_binTsallisEntropy_rcmEdgeProb (V : Type*) [Fintype V] [DecidableEq V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf_meas : Measurable f) (hf_nonneg : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r)))
    {q : ℝ} (hq : 0 < q) :
    (∫ x : V → X,
      ∑ e : (⊤ : SimpleGraph V).edgeSet, binTsallisEntropy q (rcmEdgeProb g x e.1 : ℝ)
      ∂(uniformSampleMeasure V ν)) =
      edgeCount (Fintype.card V) * ∫ r in (0 : ℝ)..D, f r * binTsallisEntropy q (g r : ℝ) := by
  have hmeas_bin : Measurable (fun r : ℝ ↦ binTsallisEntropy q (g r : ℝ)) :=
    (continuous_binTsallisEntropy hq).measurable.comp (continuous_subtype_val.measurable.comp hg)
  have hint_edge : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      Integrable (fun x : V → X ↦ binTsallisEntropy q (rcmEdgeProb g x e.1 : ℝ))
        (uniformSampleMeasure V ν) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hm : Measurable
          (fun x : V → X ↦ binTsallisEntropy q (g (Dist.dist (x u) (x v)) : ℝ)) :=
        hmeas_bin.comp
          (measurable_dist.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v)))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      simp only [rcmEdgeProb_mk]
      rw [Real.norm_of_nonneg (binTsallisEntropy_nonneg hq (g _).2.1 (g _).2.2)]
      exact binTsallisEntropy_le_one hq (g _).2.1 (g _).2.2
  rw [integral_finsetSum Finset.univ fun e _ ↦ hint_edge e]
  have hterm : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      (∫ x : V → X, binTsallisEntropy q (rcmEdgeProb g x e.1 : ℝ) ∂(uniformSampleMeasure V ν)) =
        ∫ r in (0 : ℝ)..D, f r * binTsallisEntropy q (g r : ℝ) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj ((⊤ : SimpleGraph V).mem_edgeSet.mp he)
      have hmp : MeasurePreserving (fun x : V → X ↦ (x u, x v))
          (uniformSampleMeasure V ν) (ν.prod ν) := by
        rw [uniformSampleMeasure_def]
        exact TauCeti.measurePreserving_eval_pair (fun _ : V ↦ ν) huv
      have hmeas_pair : Measurable
          (fun p : X × X ↦ binTsallisEntropy q (g (Dist.dist p.1 p.2) : ℝ)) :=
        hmeas_bin.comp measurable_dist
      simp_rw [rcmEdgeProb_mk]
      have hasm : AEStronglyMeasurable
          (fun p : X × X ↦ binTsallisEntropy q (g (Dist.dist p.1 p.2) : ℝ))
          ((uniformSampleMeasure V ν).map (fun x : V → X ↦ (x u, x v))) := by
        rw [hmp.map_eq]
        exact hmeas_pair.aestronglyMeasurable
      have himg : (∫ x : V → X, binTsallisEntropy q (g (Dist.dist (x u) (x v)) : ℝ)
            ∂(uniformSampleMeasure V ν)) =
          ∫ p : X × X, binTsallisEntropy q (g (Dist.dist p.1 p.2) : ℝ)
            ∂((uniformSampleMeasure V ν).map (fun x : V → X ↦ (x u, x v))) :=
        (integral_map hmp.measurable.aemeasurable hasm).symm
      rw [himg, hmp.map_eq,
        integral_comp_dist_eq_intervalIntegral hD hf_meas hf_nonneg hmap hmeas_bin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, edgeCount_eq_card_edgeSet]

/-- **Radial-density upper bound on conditional Tsallis entropy (Eq. (14))**:
for $q \ge 1$ and pair-distance density $f$ on $[0, D]$,
$H^T(\mathcal{G} \mid \mathcal{X}) \le c_n \int_0^D f(x) H_2^T(g(x))\,dx$. -/
theorem rcmCondTsallisEntropy_le_edgeCount_integral (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf_meas : Measurable f) (hf_nonneg : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r)))
    {q : ℝ} (hq : 1 ≤ q) :
    rcmCondTsallisEntropy V ν g q ≤
      edgeCount (Fintype.card V) * ∫ r in (0 : ℝ)..D, f r * binTsallisEntropy q (g r : ℝ) := by
  classical
  have hq0 : 0 < q := by linarith
  have hint_lhs : Integrable (fun x : V → X ↦ ensembleTsallisEntropy V q (rcmCondLaw V g x))
      (uniformSampleMeasure V ν) := by
    refine Integrable.of_bound
      (measurable_ensembleTsallisEntropy_rcmCondLaw_aux V hg q).aestronglyMeasurable
      (edgeCount (Fintype.card V)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (ensembleTsallisEntropy_nonneg V hq0 (rcmCondLaw V g x))]
    calc ensembleTsallisEntropy V q (rcmCondLaw V g x)
        ≤ ∑ e : (⊤ : SimpleGraph V).edgeSet, binTsallisEntropy q (rcmEdgeProb g x e.1 : ℝ) :=
          ensembleTsallisEntropy_rcmCondLaw_le_sum V g x hq
      _ ≤ ∑ _ : (⊤ : SimpleGraph V).edgeSet, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ binTsallisEntropy_le_one hq0 (rcmEdgeProb g x e.1).2.1
            (rcmEdgeProb g x e.1).2.2
      _ = edgeCount (Fintype.card V) := by
          simp [edgeCount_eq_card_edgeSet]
  have hint_rhs : Integrable
      (fun x : V → X ↦ ∑ e : (⊤ : SimpleGraph V).edgeSet,
        binTsallisEntropy q (rcmEdgeProb g x e.1 : ℝ))
      (uniformSampleMeasure V ν) := by
    refine integrable_finsetSum Finset.univ fun e _ ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hmeas_bin : Measurable (fun r : ℝ ↦ binTsallisEntropy q (g r : ℝ)) :=
        (continuous_binTsallisEntropy hq0).measurable.comp
          (continuous_subtype_val.measurable.comp hg)
      have hm : Measurable
          (fun x : V → X ↦ binTsallisEntropy q (g (Dist.dist (x u) (x v)) : ℝ)) :=
        hmeas_bin.comp
          (measurable_dist.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v)))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      simp only [rcmEdgeProb_mk]
      rw [Real.norm_of_nonneg (binTsallisEntropy_nonneg hq0 (g _).2.1 (g _).2.2)]
      exact binTsallisEntropy_le_one hq0 (g _).2.1 (g _).2.2
  rw [rcmCondTsallisEntropy_def,
    ← integral_binTsallisEntropy_rcmEdgeProb V hg hD hf_meas hf_nonneg hmap hq0]
  exact integral_mono hint_lhs hint_rhs fun x ↦ ensembleTsallisEntropy_rcmCondLaw_le_sum V g x hq

/-- **Exact radial-density formula for conditional Shannon entropy (Eq. (15))**:
$H^S(\mathcal{G} \mid \mathcal{X}) = c_n \int_0^D f(x) H_2^S(g(x))\,dx$. -/
theorem rcmCondShannonEntropy_eq_edgeCount_integral (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf_meas : Measurable f) (hf_nonneg : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r))) :
    rcmCondShannonEntropy V ν g =
      edgeCount (Fintype.card V) * ∫ r in (0 : ℝ)..D, f r * binShannonEntropy (g r : ℝ) := by
  classical
  rw [rcmCondShannonEntropy_def]
  simp_rw [ensembleShannonEntropy_rcmCondLaw_eq_sum, ← binTsallisEntropy_one]
  exact integral_binTsallisEntropy_rcmEdgeProb V hg hD hf_meas hf_nonneg hmap zero_lt_one

/-- Explicit counterexample to the sign typo in Eq. (15) (`manu.tex:264`), which writes
$g \log(g) - (1 - g) \log(1 - g)$: at $g = 1/2$, that expression vanishes whereas the true binary
Shannon entropy equals $\log 2 > 0$. -/
theorem binShannonEntropy_sign_typo_counterexample :
    ((1 / 2 : ℝ) * Real.log (1 / 2) - (1 - 1 / 2 : ℝ) * Real.log (1 - 1 / 2)) = 0 ∧
      binShannonEntropy (1 / 2) = Real.log 2 ∧
      ((1 / 2 : ℝ) * Real.log (1 / 2) - (1 - 1 / 2 : ℝ) * Real.log (1 - 1 / 2)) ≠
        binShannonEntropy (1 / 2) := by
  have hzero : (1 / 2 : ℝ) * Real.log (1 / 2) - (1 - 1 / 2 : ℝ) * Real.log (1 - 1 / 2) = 0 := by
    ring_nf
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine ⟨hzero, binShannonEntropy_half, ?_⟩
  rw [hzero, binShannonEntropy_half]
  exact hlog.symm

/-- **Hard-disk connection function vanishing (Remark 5)**: when $g(r) = \mathbf{1}_{r \le x_0}$,
the conditional graph law is a Dirac mass and $H^T(\mathcal{G} \mid \mathcal{X}) = 0$ for all
$q > 0$. -/
theorem rcmCondTsallisEntropy_indicator_dist_le_eq_zero (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval) (x0 : ℝ)
    (hg : ∀ d : ℝ, (g d : ℝ) = if d ≤ x0 then 1 else 0) {q : ℝ} (hq : 0 < q) :
    rcmCondTsallisEntropy V ν g q = 0 := by
  classical
  have hpt : ∀ x : V → X, ensembleTsallisEntropy V q (rcmCondLaw V g x) = 0 := fun x ↦ by
    rw [ensembleTsallisEntropy_def, rcmCondLaw_indicator_dist_le V g x0 hg x]
    have hpmf : graphEnsemblePMF V (Measure.dirac (SimpleGraph.geometricGraph x x0)) =
        Pi.single (SimpleGraph.geometricGraph x x0) (1 : ℝ) := by
      ext G
      by_cases hG : G = SimpleGraph.geometricGraph x x0
      · subst hG; simp [measureReal_def]
      · simp [measureReal_def, Measure.dirac_apply' _ (SimpleGraph.measurableSet_singleton G), hG]
    rw [hpmf, tsallisEntropy_pi_single hq]
  simp [rcmCondTsallisEntropy_def, hpt]

/-- **Constant half-probability Shannon conditional entropy (Remark 5)**:
for $g \equiv 1/2$, $H^S(\mathcal{G} \mid \mathcal{X}) = c_n \log 2$. -/
theorem rcmCondShannonEntropy_half (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    let gHalf : ℝ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    rcmCondShannonEntropy V ν gHalf = edgeCount (Fintype.card V) * Real.log 2 := by
  intro gHalf
  have hpt : ∀ x : V → X,
      ensembleShannonEntropy V (rcmCondLaw V gHalf x) =
        edgeCount (Fintype.card V) * Real.log 2 := fun x ↦ by
    rw [rcmCondLaw_const, ensembleShannonEntropy_binomialRandom, binShannonEntropy_half]
  simp [rcmCondShannonEntropy_def, hpt]

/-- **Constant half-probability Tsallis conditional entropy (Remark 5)**:
for $g \equiv 1/2$, $H^T(\mathcal{G} \mid \mathcal{X})$ coincides with the Erdős–Rényi ensemble
Tsallis entropy $H^T(\mathcal{G}_{n, 1/2})$. -/
theorem rcmCondTsallisEntropy_half (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (q : ℝ) :
    let gHalf : ℝ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    rcmCondTsallisEntropy V ν gHalf q =
      ensembleTsallisEntropy V q (SimpleGraph.binomialRandom V (gHalf 0)) := by
  intro gHalf
  have hpt : ∀ x : V → X,
      ensembleTsallisEntropy V q (rcmCondLaw V gHalf x) =
        ensembleTsallisEntropy V q (SimpleGraph.binomialRandom V (gHalf 0)) := fun x ↦ by
    rw [rcmCondLaw_const]
  simp [rcmCondTsallisEntropy_def, hpt]

/-- Concrete counterexample to the additive formula in Remark 5, Eq. (16) (`manu.tex:269`):
on $V = \mathrm{Fin}\,3$ ($c_3 = 3$) and $q = 2$, $H^T(\mathcal{G} \mid \mathcal{X}) = 7/8 \ne
3/2 = \frac{c_3}{1 - q}[(1/2)^{q - 1} - 1]$. -/
theorem rcmCondTsallisEntropy_half_finThree_counterexample {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    let gHalf : ℝ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    rcmCondTsallisEntropy (Fin 3) ν gHalf 2 = 7 / 8 ∧
      edgeCount (Fintype.card (Fin 3)) / (1 - 2) * ((1 / 2 : ℝ) ^ ((2 : ℝ) - 1) - 1) = 3 / 2 := by
  intro gHalf
  rw [rcmCondTsallisEntropy_half]
  refine ⟨?_, ?_⟩
  · simpa [gHalf] using ensembleTsallisEntropy_binomialRandom_finThree_half.1
  · rw [edgeCount_def]
    norm_num

/-- $q$-th connection moment $\mu_q = \int_0^D f(x) g(x)^q\,dx$ (Eq. (21)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def connectionMoment (f g : ℝ → ℝ) (D q : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..D, f r * (g r) ^ q

/-- Definitional unfolding of `connectionMoment`. -/
lemma connectionMoment_def (f g : ℝ → ℝ) (D q : ℝ) :
    connectionMoment f g D q = ∫ r in (0 : ℝ)..D, f r * (g r) ^ q :=
  rfl

/-- **Integral quadratic lower bound on Shannon conditional entropy (Theorem 7, Eq. (22))**:
for $D \ge 0$, $f \ge 0$ on $[0, D]$, and $g(r) \in [0, 1]$,
$2 c_n (\mu_1 - \mu_2) \le c_n \int_0^D f(r) H_2^S(g(r))\,dr$. -/
theorem shannonCondIntegral_ge_moment_diff {cN D : ℝ} (hcN : 0 ≤ cN) (hD : 0 ≤ D)
    {f g : ℝ → ℝ} (hf : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hg0 : ∀ r ∈ Set.Icc 0 D, 0 ≤ g r) (hg1 : ∀ r ∈ Set.Icc 0 D, g r ≤ 1)
    (hint1 : IntervalIntegrable (fun r ↦ f r * g r ^ (1 : ℝ)) volume 0 D)
    (hint2 : IntervalIntegrable (fun r ↦ f r * g r ^ (2 : ℝ)) volume 0 D)
    (hintH : IntervalIntegrable (fun r ↦ f r * binShannonEntropy (g r)) volume 0 D) :
    2 * cN * (connectionMoment f g D 1 - connectionMoment f g D 2) ≤
      cN * ∫ r in (0 : ℝ)..D, f r * binShannonEntropy (g r) := by
  have hint_lhs : IntervalIntegrable (fun r ↦ f r * (2 * g r * (1 - g r))) volume 0 D := by
    have heq : (fun r ↦ f r * (2 * g r * (1 - g r))) =
        fun r ↦ 2 * (f r * g r ^ (1 : ℝ) - f r * g r ^ (2 : ℝ)) := by
      ext r
      rw [Real.rpow_one, Real.rpow_two]
      ring
    rw [heq]
    exact (hint1.sub hint2).const_mul 2
  have hmono : ∫ r in (0 : ℝ)..D, f r * (2 * g r * (1 - g r)) ≤
      ∫ r in (0 : ℝ)..D, f r * binShannonEntropy (g r) := by
    refine intervalIntegral.integral_mono_on hD hint_lhs hintH fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (two_mul_self_mul_one_sub_le_binShannonEntropy (hg0 r hr) (hg1 r hr)) (hf r hr)
  have hmom : ∫ r in (0 : ℝ)..D, f r * (2 * g r * (1 - g r)) =
      2 * (connectionMoment f g D 1 - connectionMoment f g D 2) := by
    have heq : (fun r ↦ f r * (2 * g r * (1 - g r))) =
        fun r ↦ 2 * (f r * g r ^ (1 : ℝ) - f r * g r ^ (2 : ℝ)) := by
      ext r
      rw [Real.rpow_one, Real.rpow_two]
      ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      connectionMoment_def, connectionMoment_def]
  rw [hmom] at hmono
  calc 2 * cN * (connectionMoment f g D 1 - connectionMoment f g D 2)
      = cN * (2 * (connectionMoment f g D 1 - connectionMoment f g D 2)) := by ring
    _ ≤ cN * ∫ r in (0 : ℝ)..D, f r * binShannonEntropy (g r) :=
        mul_le_mul_of_nonneg_left hmono hcN

/-- **Shannon conditional entropy quadratic moment lower bound (Theorem 7, Eq. (22))**:
$n (n - 1) (\mu_1 - \mu_2) \le H^S(\mathcal{G} \mid \mathcal{X})$. -/
theorem edgeCount_mul_moment_diff_le_rcmCondShannonEntropy (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf_meas : Measurable f) (hf_nonneg : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r)))
    (hint1 : IntervalIntegrable (fun r ↦ f r * (g r : ℝ) ^ (1 : ℝ)) volume 0 D)
    (hint2 : IntervalIntegrable (fun r ↦ f r * (g r : ℝ) ^ (2 : ℝ)) volume 0 D)
    (hintH : IntervalIntegrable (fun r ↦ f r * binShannonEntropy (g r : ℝ)) volume 0 D) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (connectionMoment f (fun r ↦ (g r : ℝ)) D 1 -
          connectionMoment f (fun r ↦ (g r : ℝ)) D 2) ≤
      rcmCondShannonEntropy V ν g := by
  rw [rcmCondShannonEntropy_eq_edgeCount_integral V hg hD hf_meas hf_nonneg hmap]
  have h2c : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
      2 * edgeCount (Fintype.card V) := by
    rw [edgeCount_def]; ring
  rw [h2c]
  exact shannonCondIntegral_ge_moment_diff (edgeCount_nonneg _) hD hf_nonneg
    (fun r _ ↦ (g r).2.1) (fun r _ ↦ (g r).2.2) hint1 hint2 hintH

/-- **Integral uniform upper bound on conditional Tsallis entropy (Theorem 7, Eq. (23))**:
for $q > 0$, $D \ge 0$, density $f \ge 0$ with $\int_0^D f(r)\,dr \le 1$, and $g(r) \in [0, 1]$,
$c_n \int_0^D f(r) H_2^T(g(r))\,dr \le c_n$. -/
theorem tsallisCondIntegral_le_edgeCount {cN D q : ℝ} (hcN : 0 ≤ cN) (hD : 0 ≤ D) (hq : 0 < q)
    {f g : ℝ → ℝ} (hf : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hg0 : ∀ r ∈ Set.Icc 0 D, 0 ≤ g r) (hg1 : ∀ r ∈ Set.Icc 0 D, g r ≤ 1)
    (hint_f : IntervalIntegrable f volume 0 D)
    (hint_H : IntervalIntegrable (fun r ↦ f r * binTsallisEntropy q (g r)) volume 0 D)
    (hf_int : ∫ r in (0 : ℝ)..D, f r ≤ 1) :
    cN * ∫ r in (0 : ℝ)..D, f r * binTsallisEntropy q (g r) ≤ cN := by
  have hmono : ∫ r in (0 : ℝ)..D, f r * binTsallisEntropy q (g r) ≤ ∫ r in (0 : ℝ)..D, f r := by
    refine intervalIntegral.integral_mono_on hD hint_H hint_f fun r hr ↦ ?_
    exact mul_le_of_le_one_right (hf r hr) (binTsallisEntropy_le_one hq (hg0 r hr) (hg1 r hr))
  calc cN * ∫ r in (0 : ℝ)..D, f r * binTsallisEntropy q (g r)
      ≤ cN * ∫ r in (0 : ℝ)..D, f r := mul_le_mul_of_nonneg_left hmono hcN
    _ ≤ cN * 1 := mul_le_mul_of_nonneg_left hf_int hcN
    _ = cN := mul_one cN

/-- **Uniform upper bound on Tsallis conditional entropy (Theorem 7, Eq. (23))**:
for every $q \ge 1$, probability measure $\nu$, and measurable connection function $g$,
$H^T(\mathcal{G} \mid \mathcal{X}) \le c_n$. -/
theorem rcmCondTsallisEntropy_le_edgeCount (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {q : ℝ} (hq : 1 ≤ q) :
    rcmCondTsallisEntropy V ν g q ≤ edgeCount (Fintype.card V) := by
  obtain ⟨_, h2⟩ := rcmCondTsallisEntropy_le_and_le_edgeCount V (ν := ν) hg hq
  have hbin : edgeCount (Fintype.card V) * binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ) ≤
      edgeCount (Fintype.card V) := by
    calc edgeCount (Fintype.card V) * binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ)
        ≤ edgeCount (Fintype.card V) * 1 :=
          mul_le_mul_of_nonneg_left
            (binTsallisEntropy_le_one (by linarith) (rcmAvgEdgeProb ν g).2.1
              (rcmAvgEdgeProb ν g).2.2)
            (edgeCount_nonneg _)
      _ = edgeCount (Fintype.card V) := mul_one _
  linarith

end RemarksAndMoments

end Papers.arxiv_2502_13225
