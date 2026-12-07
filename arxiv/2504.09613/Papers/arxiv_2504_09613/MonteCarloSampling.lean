module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.AlgorithmProof
public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Monte Carlo SLLN, Rejection Sampling, Step-2 Gamma Law, and `momtrop` Jacobian

Formalizes Section 2.1 Eq. (7), Section 2.3 Step 2, Section 2.5 rejection sampling, and
Section 3.1 `momtrop` uniform-dimension and Jacobian theorems of `feynsamp.tex`
(`arXiv:2504.09613v2`) under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2504.09613».tendsto_mc_weightedFeynmanMeasure`
- `Papers.«arxiv-2504.09613».isAERejectionEnvelope_weightedFeynmanMeasure`,
  `Papers.«arxiv-2504.09613».rejectionTargetMeasure_weightedFeynmanMeasure_map_fst`,
  `Papers.«arxiv-2504.09613».rejectionAcceptedLaw_weightedFeynmanMeasure_map_fst`,
  `Papers.«arxiv-2504.09613».rejectionAcceptProb_weightedFeynmanMeasure`
- `Papers.«arxiv-2504.09613».map_neg_log_uniformMeasure_zero_one`,
  `Papers.«arxiv-2504.09613».map_sum_neg_log_uniformMeasure`,
  `Papers.«arxiv-2504.09613».momtropUniformDim`,
  `Papers.«arxiv-2504.09613».momtropUniformDim_breakdown`,
  `Papers.«arxiv-2504.09613».momtropJacobian`,
  `Papers.«arxiv-2504.09613».unnormalized_feynmanIntegral_eq_momtropJacobian`,
  `Papers.«arxiv-2504.09613».exists_weightedFeynmanMeasure_banana`,
  `Papers.«arxiv-2504.09613».exists_weightedFeynmanMeasure_massless_banana`.

## Source correspondence

- Eq. (7) (`\label{eq:mc}`, `feynsamp.tex:116`): strong law of large numbers for Monte Carlo.
- Section 2.3 Step 2 (`feynsamp.tex:173`): Gamma law from negative log uniforms.
- Section 2.5 (`feynsamp.tex:231-248`): rejection-sampling envelope, target law, and acceptance.
- Section 3.1 (`feynsamp.tex:491, 518-520`): `momtrop` uniform variable count and Jacobian.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Graph ENNReal Topology

section MonteCarloAndRejection

variable {α β : Type*}

private lemma secondSymanzikMvPoly_support_nonempty_of_not_mms {G : Graph α β} [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ} (hne : ¬ IsMassMomentumSpanning G P m ∅) :
    (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty := by
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  let π : Fin (Fintype.card E(G)) ≃ E(G) := (Fintype.equivFin E(G)).symm
  obtain ⟨r, hr, _⟩ := exists_twoForest_or_massive_eq_tropAlgU_mul_tropAlgV hG hP hne π (fun _ ↦ 1)
  rcases hr with ⟨F, ⟨hF, hfl⟩, _⟩ | ⟨T, hT, e, he, hm, _⟩
  · exact ⟨_, (support_secondSymanzikMvPoly G D P m).mpr (Or.inl ⟨F, hF, hfl, rfl⟩)⟩
  · exact ⟨_, (support_secondSymanzikMvPoly G D P m).mpr (Or.inr ⟨T, hT, e, he, hm, rfl⟩)⟩

/-- **Eq. (7) (`\label{eq:mc}`, `feynsamp.tex:116`) — Strong Law of Large Numbers**:
i.i.d. empirical averages `(Z_G / N) ∑_{i < N} W_i f(k^(i))` converge a.s. to `I_{G,f}`. -/
theorem tendsto_mc_weightedFeynmanMeasure {G : Graph α β} [Fintype V(G)] [Fintype E(G)] {ι : Type*}
    [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι] (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun k ↦ f k * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume)) :
    ∀ᵐ xs ∂(Measure.infinitePi fun _ : ℕ ↦ weightedFeynmanMeasure G hE M p mE P m ν),
      Tendsto (fun N : ℕ ↦ (feynmanPrefactor G D ν P m / (N : ℝ)) *
          ∑ i ∈ Finset.range N, (xs i).2 * f (xs i).1)
        atTop (𝓝 (feynmanIntegral D M p mE νE f)) := by
  let muW := weightedFeynmanMeasure G hE M p mE P m ν
  have _ := isProbabilityMeasure_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω
  have hmuW_int := integrable_mul_weightedFeynmanMeasure_of_integrable hG hE hM hP hp hmE hνE hν
    hω₀ hne hω hf hf_int
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi muW hmuW_int
  filter_upwards [hslln] with xs hxs
  have hmul := hxs.const_mul (feynmanPrefactor G D ν P m)
  rw [← feynmanIntegral_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω hf
    hf_int] at hmul
  refine hmul.congr fun N ↦ ?_
  rw [smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- Section 2.5 (`feynsamp.tex:231-248`): `W_max` is an a.e. rejection envelope for
`weightedFeynmanMeasure`. -/
theorem isAERejectionEnvelope_weightedFeynmanMeasure {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ) (p : E(G) → EuclideanSpace ℝ (Fin D))
    (mE : E(G) → ℝ) {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m ν : β → ℝ}
    (hω₀ : 0 < superficialDeg G D ν) (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    IsAERejectionEnvelope (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd
      (weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
        (superficialDeg G D ν)) := by
  have hsupp := secondSymanzikMvPoly_support_nonempty_of_not_mms hG hP hne
  rw [isAERejectionEnvelope_iff]
  refine ⟨weightBound_pos hG.spanningTreeCount_pos (secondSymanzikMinScale_pos hsupp) D _, ?_⟩
  filter_upwards [ae_mem_Icc_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω] with z
    hz
  rw [abs_of_nonneg hz.1]; exact hz.2

/-- Section 2.5 (`feynsamp.tex:237-245`): pushing `rejectionTargetMeasure` under `Prod.fst`
recovers `feynmanMeasure`. -/
theorem rejectionTargetMeasure_weightedFeynmanMeasure_map_fst {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    (rejectionTargetMeasure (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd).map Prod.fst =
      feynmanMeasure D M p mE νE := by
  let muW := weightedFeynmanMeasure G hE M p mE P m ν
  have _ := isProbabilityMeasure_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω
  have hZ := feynmanPrefactor_pos G D ν P m hω₀
    (fun b hb ↦ by simpa only [hνE] using hν ⟨b, hb⟩) hω
  have hpi_pos : 0 < Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  have hint := integrable_feynmanIntegrand_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  have hnorm := feynmanNormConst_pos_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  have hI_pos : 0 < ∫ k : ι → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand M p mE νE k ∂(Measure.pi fun _ ↦ volume) := by
    rw [feynmanNormConst_def, feynmanIntegral_def] at hnorm
    exact pos_of_mul_pos_right (by simpa only [one_mul] using hnorm) hpi_pos.le
  have hI_lt : ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
      ENNReal.ofReal (feynmanIntegrand M p mE νE k) ∂(Measure.pi fun _ ↦ volume) ≠ ⊤ := by
    have hnn : 0 ≤ᵐ[Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))]
        feynmanIntegrand M p mE νE :=
      Filter.Eventually.of_forall (feynmanIntegrand_nonneg M p mE νE)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]; exact ENNReal.ofReal_ne_top
  have hI_eq : ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
      ENNReal.ofReal (feynmanIntegrand M p mE νE k) ∂(Measure.pi fun _ ↦ volume) =
      ENNReal.ofReal (∫ k, feynmanIntegrand M p mE νE k ∂(Measure.pi fun _ ↦ volume)) := by
    have hnn : 0 ≤ᵐ[Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))]
        feynmanIntegrand M p mE νE :=
      Filter.Eventually.of_forall (feynmanIntegrand_nonneg M p mE νE)
    exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  have hset (A : Set (ι → EuclideanSpace ℝ (Fin D))) (hA : MeasurableSet A) :
      ENNReal.ofReal (feynmanPrefactor G D ν P m) *
          ∫⁻ z in Prod.fst ⁻¹' A, ENNReal.ofReal |z.2| ∂muW =
        ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2))) *
          ∫⁻ k in A, ENNReal.ofReal (feynmanIntegrand M p mE νE k)
            ∂(Measure.pi fun _ ↦ volume) := by
    have hL : ∫⁻ z in Prod.fst ⁻¹' A, ENNReal.ofReal |z.2| ∂muW =
        ∫⁻ z, (A.indicator fun _ ↦ (1 : ℝ≥0∞)) z.1 * ENNReal.ofReal z.2 ∂muW := by
      rw [← lintegral_indicator (hA.preimage measurable_fst)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mem_Icc_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω]
        with z hz
      by_cases hza : z.1 ∈ A <;> simp [hza, abs_of_nonneg hz.1]
    have hR : ∫⁻ k in A, ENNReal.ofReal (feynmanIntegrand M p mE νE k)
          ∂(Measure.pi fun _ ↦ volume) =
        ∫⁻ k, (A.indicator fun _ ↦ (1 : ℝ≥0∞)) k *
            ENNReal.ofReal (feynmanIntegrand M p mE νE k)
          ∂(Measure.pi fun _ ↦ volume) := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      by_cases hka : k ∈ A <;> simp [hka]
    dsimp only [muW] at hL
    rw [hL, ← feynmanIntegralENNReal_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne
        hω (measurable_indicator_const_iff 1 |>.mpr hA), feynmanIntegralENNReal_def, hR]
  have hZ_pos : ENNReal.ofReal (feynmanPrefactor G D ν P m) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hZ).ne'
  have hZ_top : ENNReal.ofReal (feynmanPrefactor G D ν P m) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hden : ∫⁻ z, ENNReal.ofReal |z.2| ∂muW ≠ 0 := fun h0 ↦ by
    have hu := hset Set.univ MeasurableSet.univ
    rw [Set.preimage_univ, Measure.restrict_univ, h0, mul_zero, Measure.restrict_univ] at hu
    have hnz : ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2))) *
        ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal (feynmanIntegrand M p mE νE k) ∂(Measure.pi fun _ ↦ volume) ≠ 0 := by
      rw [hI_eq]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr hpi_pos).ne' (ENNReal.ofReal_pos.mpr hI_pos).ne'
    exact hnz hu.symm
  have hden_top : ∫⁻ z, ENNReal.ofReal |z.2| ∂muW ≠ ⊤ := by
    have hu := hset Set.univ MeasurableSet.univ
    rw [Set.preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at hu
    have hlt := ENNReal.mul_lt_top
      (ENNReal.ofReal_lt_top (r := Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)))) hI_lt.lt_top
    rw [← hu] at hlt
    exact fun htop ↦ by simp [htop, ENNReal.mul_top hZ_pos] at hlt
  ext A hA
  rw [Measure.map_apply measurable_fst hA,
    rejectionTargetMeasure_apply muW Prod.snd (hA.preimage measurable_fst),
    feynmanMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hA]
  have hnum := hset A hA
  have htot := hset Set.univ MeasurableSet.univ
  rw [Set.preimage_univ, Measure.restrict_univ, Measure.restrict_univ, hI_eq] at htot
  let cZ := ENNReal.ofReal (feynmanPrefactor G D ν P m)
  let cPi := ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)))
  let cI := ENNReal.ofReal (∫ k, feynmanIntegrand M p mE νE k ∂(Measure.pi fun _ ↦ volume))
  have hcPi0 : cPi ≠ 0 := (ENNReal.ofReal_pos.mpr hpi_pos).ne'
  have hcPiT : cPi ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (∫⁻ z, ENNReal.ofReal |z.2| ∂muW)⁻¹ * ∫⁻ z in Prod.fst ⁻¹' A, ENNReal.ofReal |z.2| ∂muW
      = (cZ * ∫⁻ z, ENNReal.ofReal |z.2| ∂muW)⁻¹ *
          (cZ * ∫⁻ z in Prod.fst ⁻¹' A, ENNReal.ofReal |z.2| ∂muW) := by
          rw [ENNReal.mul_inv (Or.inl hZ_pos) (Or.inl hZ_top), mul_assoc, mul_left_comm cZ⁻¹ _ _,
            ← mul_assoc cZ⁻¹ cZ _, ENNReal.inv_mul_cancel hZ_pos hZ_top, one_mul]
    _ = (cPi * cI)⁻¹ * (cPi * ∫⁻ k in A, ENNReal.ofReal (feynmanIntegrand M p mE νE k)
          ∂(Measure.pi fun _ ↦ volume)) := by rw [htot, hnum]
    _ = cI⁻¹ * ∫⁻ k in A, ENNReal.ofReal (feynmanIntegrand M p mE νE k)
          ∂(Measure.pi fun _ ↦ volume) := by
          rw [ENNReal.mul_inv (Or.inl hcPi0) (Or.inl hcPiT), mul_assoc, mul_left_comm cPi⁻¹ _ _,
            ← mul_assoc cPi⁻¹ cPi _, ENNReal.inv_mul_cancel hcPi0 hcPiT, one_mul]

/-- **Section 2.5 Rejection-Sampling Exactness (`feynsamp.tex:237-245`)**:
accepted momentum proposals from `rejectionAcceptedLaw (weightedFeynmanMeasure ...) Prod.snd Wmax`
have exact marginal distribution `feynmanMeasure` (`μ_G`). -/
theorem rejectionAcceptedLaw_weightedFeynmanMeasure_map_fst {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    (rejectionAcceptedLaw (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd
        (weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
          (superficialDeg G D ν))).map Prod.fst =
      feynmanMeasure D M p mE νE := by
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure measurable_snd
    (isAERejectionEnvelope_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω)]
  exact rejectionTargetMeasure_weightedFeynmanMeasure_map_fst hG hE hM hP hp hmE hνE hν hω₀ hne
    hω

/-- Section 2.5 acceptance probability equals `I_G / (Z_G * W_max)` and satisfies `0 < p_acc ≤ 1`.
-/
theorem rejectionAcceptProb_weightedFeynmanMeasure {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι] (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    let Wmax := weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
      (superficialDeg G D ν)
    let pAcc := rejectionAcceptProb (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd Wmax
    pAcc = feynmanNormConst D M p mE νE / (feynmanPrefactor G D ν P m * Wmax) ∧
      0 < pAcc ∧ pAcc ≤ 1 := by
  intro Wmax pAcc
  let muW := weightedFeynmanMeasure G hE M p mE P m ν
  have _ := isProbabilityMeasure_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω
  have hsupp := secondSymanzikMvPoly_support_nonempty_of_not_mms hG hP hne
  have hWmax := weightBound_pos hG.spanningTreeCount_pos (secondSymanzikMinScale_pos hsupp) D
    (superficialDeg G D ν)
  have hZ := feynmanPrefactor_pos G D ν P m hω₀
    (fun b hb ↦ by simpa only [hνE] using hν ⟨b, hb⟩) hω
  have hnorm := feynmanNormConst_pos_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  have hp_eq : pAcc = Wmax⁻¹ * ∫ z, z.2 ∂muW := by
    rw [show pAcc = rejectionAcceptProb muW Prod.snd Wmax from rfl,
      rejectionAcceptProb_eq measurable_snd
        (isAERejectionEnvelope_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω)]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω]
      with z hz
    exact abs_of_nonneg hz.1
  have hEq : pAcc = feynmanNormConst D M p mE νE / (feynmanPrefactor G D ν P m * Wmax) := by
    rw [hp_eq, feynmanNormConst_eq_prefactor_mul_integral_weight hG hE hM hP hp hmE hνE hν hω₀
      hne hω]
    dsimp only [muW]
    field_simp [hZ.ne', hWmax.ne']
  refine ⟨hEq, hEq ▸ div_pos hnorm (mul_pos hZ hWmax),
    rejectionAcceptProb_le_one muW Prod.snd Wmax⟩

/-- Section 2.3 Step 2 (`feynsamp.tex:173`, `ω₀ = 1` case): `-log ξ` with `ξ ~ U(0,1)` has law
`gammaMeasure 1 1`. -/
theorem map_neg_log_uniformMeasure_zero_one :
    (uniformMeasure 0 1).map (fun ξ : ℝ ↦ -Real.log ξ) = gammaMeasure 1 1 := by
  have hml : Measurable fun ξ : ℝ ↦ -Real.log ξ := Real.measurable_log.neg
  ext s hs
  rw [Measure.map_apply hml hs, TauCeti.Probability.uniformMeasure_eq_smul,
    sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    Measure.restrict_apply (hml hs),
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_comm]
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u)
  have himg : Set.Ioo (0 : ℝ) 1 ∩ ((fun ξ : ℝ ↦ -Real.log ξ) ⁻¹' s) = f '' (s ∩ Set.Ioi 0) := by
    ext ξ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_image,
      Set.mem_Ioi, f]
    constructor
    · rintro ⟨⟨h0, h1⟩, hmem⟩
      refine ⟨-Real.log ξ, ⟨hmem, neg_pos.mpr (Real.log_neg h0 h1)⟩, ?_⟩
      rw [neg_neg, Real.exp_log h0]
    · rintro ⟨u, ⟨hus, hu⟩, rfl⟩
      exact ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩,
        by simpa [Real.log_exp] using hus⟩
  rw [himg, ← setLIntegral_one, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      (hs.inter measurableSet_Ioi)
      (fun u _ ↦ ((hasDerivAt_neg u).exp).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)) (fun _ ↦ 1)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun u hu ↦ ?_
  have h1 : |Real.exp (-u) * -1| = Real.exp (-u) := by
    rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [h1, mul_one, gammaPDF_of_nonneg hu.2.le, Real.one_rpow, Real.Gamma_one, div_one, sub_self,
    Real.rpow_zero, mul_one, one_mul, one_mul]

/-- Section 2.3 Step 2 (`feynsamp.tex:173`, integer `ω₀ = n ≥ 1`): `-∑ log ξ_k` for
`ξ_k ~ U(0,1)` i.i.d. has law `gammaMeasure n 1`. -/
theorem map_sum_neg_log_uniformMeasure {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map (fun ξ ↦ -∑ k : Fin n, Real.log (ξ k)) =
      gammaMeasure (n : ℝ) 1 := by
  have hneg : (fun ξ : Fin n → ℝ ↦ -∑ k : Fin n, Real.log (ξ k)) =
      (fun y : Fin n → ℝ ↦ ∑ k : Fin n, y k) ∘ (fun ξ k ↦ -Real.log (ξ k)) := by
    ext ξ; simp [Finset.sum_neg_distrib]
  have hml : Measurable fun ξ : ℝ ↦ -Real.log ξ := Real.measurable_log.neg
  have _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have _ : ∀ _ : Fin n, SigmaFinite ((uniformMeasure 0 1).map fun ξ ↦ -Real.log ξ) := fun _ ↦ by
    rw [map_neg_log_uniformMeasure_zero_one]; infer_instance
  have hm1 : Measurable fun y : Fin n → ℝ ↦ ∑ k : Fin n, y k :=
    Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hm2 : Measurable fun ξ : Fin n → ℝ ↦ fun k : Fin n ↦ -Real.log (ξ k) :=
    measurable_pi_iff.mpr fun k ↦ hml.comp (measurable_pi_apply k)
  rw [hneg, ← Measure.map_map hm1 hm2,
    Measure.pi_map_pi (f := fun (_ : Fin n) (ξ : ℝ) ↦ -Real.log ξ) fun _ ↦ hml.aemeasurable]
  simp_rw [map_neg_log_uniformMeasure_zero_one]
  rw [Measure.map_sum_pi_eq_convolutionPower, Fintype.card_fin]
  have hpow : ∀ m : ℕ,
      (gammaMeasure 1 1).convolutionPower (m + 1) = gammaMeasure ((m + 1 : ℕ) : ℝ) 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Measure.convolutionPower_succ, ih]
      push_cast
      exact TauCeti.Probability.gammaMeasure_conv_gammaMeasure (by positivity) one_pos one_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hpow m

/-- Section 3.1 (`feynsamp.tex:491`): total number of uniform `(0, 1)` random variables used by
`momtrop` for a graph with `E` edges, `L` loops, and dimension `D`. -/
def momtropUniformDim (E L D : ℕ) : ℕ := 2 * E - 1 + D * L + (D * L) % 2

/-- Unfolding characterization of `momtropUniformDim`. -/
theorem momtropUniformDim_def (E L D : ℕ) :
    momtropUniformDim E L D = 2 * E - 1 + D * L + (D * L) % 2 := by rw [momtropUniformDim]

/-- Breakdown of `momtropUniformDim`: `2E - 2` tropical uniforms, `1` gamma uniform, and even
Box–Müller count `DL + (DL mod 2)` (`feynsamp.tex:491`). -/
theorem momtropUniformDim_breakdown {E : ℕ} (hE : 1 ≤ E) (L D : ℕ) :
    (2 * E - 2) + 1 + (D * L + (D * L) % 2) = momtropUniformDim E L D ∧
      2 ∣ D * L + (D * L) % 2 := by
  rw [momtropUniformDim_def]; exact ⟨by omega, by omega⟩

/-- Section 3.1 `TropicalSamplingResult.jacobian` (`feynsamp.tex:518-520`): `Z_G * W * π^{DL/2}`.
-/
noncomputable def momtropJacobian (G : Graph α β) [Fintype E(G)] {ι : Type*} [Fintype ι]
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (W : ℝ) : ℝ :=
  feynmanPrefactor G D ν P m * W * Real.pi ^ ((D * Fintype.card ι : ℝ) / 2)

/-- Unfolding characterization of `momtropJacobian`. -/
theorem momtropJacobian_def (G : Graph α β) [Fintype E(G)] {ι : Type*} [Fintype ι] (D : ℕ)
    (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (W : ℝ) :
    momtropJacobian G (ι := ι) D ν P m W =
      feynmanPrefactor G D ν P m * W * Real.pi ^ ((D * Fintype.card ι : ℝ) / 2) := by
  rw [momtropJacobian]

/-- Section 3.1 (`feynsamp.tex:518-520`): unnormalized loop integral `∫ f(k) / ∏ D_e^{ν_e}`
equals the `weightedFeynmanMeasure` expectation of `momtropJacobian * f(k)`. -/
theorem unnormalized_feynmanIntegral_eq_momtropJacobian {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun k ↦ f k * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume)) :
    ∫ k : ι → EuclideanSpace ℝ (Fin D),
        f k * feynmanIntegrand M p mE νE k ∂(Measure.pi fun _ ↦ volume) =
      ∫ z, momtropJacobian G (ι := ι) D ν P m z.2 * f z.1
        ∂(weightedFeynmanMeasure G hE M p mE P m ν) := by
  have heq := feynmanIntegral_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω hf
    hf_int
  rw [feynmanIntegral_def] at heq
  have hmul := congrArg (Real.pi ^ ((D * Fintype.card ι : ℝ) / 2) * ·) heq
  rw [← mul_assoc, ← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  rw [hmul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [momtropJacobian_def]; ring

private lemma spanningTreeSets_banana_univ_fin2 :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)).spanningTreeSets = {{false}, {true}} := by
  let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
  have hV : V(G).ncard = 2 := by
    rw [show V(G) = {(0 : Fin 2), 1} from by ext x; simp [G], Set.ncard_pair (by decide)]
  ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1); cases e <;> simp
  · have htr (c : Bool) : G.restrict {c} = Graph.banana (0 : Fin 2) 1 {c} := by ext <;> simp [G]
    rcases h with rfl | rfl <;> exact ⟨by simp [G], htr _ ▸ Graph.componentCount_eq_one_iff.mp
      (Graph.componentCount_banana (Set.singleton_nonempty _)), by rw [Set.ncard_singleton, hV]⟩

/-- Joint non-vacuity witness on the 2-edge banana multigraph (`D = 2`, `ν ≡ 1`, `m ≡ 1`, nonzero
conserved external momentum `P`): all standing and convergence hypotheses hold simultaneously,
instantiating `IsProbabilityMeasure (feynmanMeasure ...)`, `0 < feynmanNormConst ...`,
`feynmanIntegral_eq_weightedFeynmanMeasure`, `tendsto_mc_weightedFeynmanMeasure`,
`rejectionAcceptedLaw_weightedFeynmanMeasure_map_fst`, and
`rejectionAcceptProb_weightedFeynmanMeasure`. -/
theorem exists_weightedFeynmanMeasure_banana :
    let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
    ∃ (_ : Fintype V(G)) (_ : Fintype E(G)) (hE : 1 ≤ Fintype.card E(G))
      (o : G.Orientation) (v₀ : V(G)) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (_ : LinearOrder ι) (M : Matrix E(G) ι ℝ) (P : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (p : E(G) → EuclideanSpace ℝ (Fin 2)) (m ν : Bool → ℝ) (mE νE : E(G) → ℝ),
      G.Connected ∧ o.IsUnimodularCycleBasis v₀ M ∧ ∑ᶠ v ∈ V(G), P v = 0 ∧ P ≠ 0 ∧
        (∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) ∧
        (∀ e : E(G), mE e = m e.1) ∧ (∀ e : E(G), νE e = ν e.1) ∧
        (∀ e k, 0 < propagator M p mE e k) ∧ (∀ e, 0 < νE e) ∧
        0 < superficialDeg G 2 ν ∧ ¬ IsMassMomentumSpanning G P m ∅ ∧
        (∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
          0 < genDeg G 2 ν P m (Subtype.val '' (γ : Set E(G)))) ∧
        Integrable (fun k ↦ (1 : ℝ) * feynmanIntegrand M p mE νE k)
          (Measure.pi fun _ ↦ volume) ∧
        IsProbabilityMeasure (feynmanMeasure 2 M p mE νE) ∧
        0 < feynmanNormConst 2 M p mE νE ∧
        (feynmanIntegral 2 M p mE νE (fun _ ↦ 1) =
          feynmanPrefactor G 2 ν P m *
            ∫ z, z.2 * (1 : ℝ) ∂(weightedFeynmanMeasure G hE M p mE P m ν)) ∧
        (rejectionAcceptedLaw (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd
            (weightBound G.spanningTreeCount (secondSymanzikMinScale G 2 P m) 2
              (superficialDeg G 2 ν))).map Prod.fst = feynmanMeasure 2 M p mE νE ∧
        0 < rejectionAcceptProb (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd
          (weightBound G.spanningTreeCount (secondSymanzikMinScale G 2 P m) 2
            (superficialDeg G 2 ν)) ∧
        (∀ᵐ xs ∂(Measure.infinitePi fun _ : ℕ ↦ weightedFeynmanMeasure G hE M p mE P m ν),
          Tendsto (fun N : ℕ ↦ (feynmanPrefactor G 2 ν P m / (N : ℝ)) *
              ∑ i ∈ Finset.range N, (xs i).2 * (1 : ℝ))
            atTop (𝓝 (feynmanIntegral 2 M p mE νE (fun _ ↦ 1)))) := by
  classical
  intro G
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hE_set : E(G) = Set.univ := by ext b; simp [G]
  have hV_set : V(G) = {(0 : Fin 2), 1} := by ext v; simp [G]
  have hcardE : Fintype.card E(G) = 2 := by
    rw [Fintype.card_of_subtype (s := Finset.univ) (fun b ↦ by simp [G]), Finset.card_univ,
      Fintype.card_bool]
  have hE : 1 ≤ Fintype.card E(G) := by omega
  have hG : G.Connected :=
    Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana Set.univ_nonempty)
  let o : G.Orientation :=
    { tail := fun _ ↦ ⟨0, by simp [G]⟩, head := fun _ ↦ ⟨1, by simp [G]⟩
      isLink := fun e ↦ by simp [G] }
  let v₀ : V(G) := ⟨0, by simp [G]⟩
  let T₀ : Set Bool := {false}
  have hT₀ : T₀ ∈ G.spanningTreeSets := by rw [spanningTreeSets_banana_univ_fin2]; simp [T₀]
  let ι := {e : E(G) // e.1 ∉ T₀}
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (fun x : ι ↦ x.1.1) fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  let M : Matrix E(G) ι ℝ := (o.fundamentalCycleMatrix hT₀).map (Int.castRingHom ℝ)
  have hM : o.IsUnimodularCycleBasis v₀ M :=
    o.isUnimodularCycleBasis_map_fundamentalCycleMatrix v₀ hT₀ ℝ
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun v ↦ if v = 0 then q₀ else -q₀
  let p : E(G) → EuclideanSpace ℝ (Fin 2) := fun e ↦ if e.1 = false then q₀ else 0
  let m : Bool → ℝ := fun _ ↦ 1
  let ν : Bool → ℝ := fun _ ↦ 1
  let mE : E(G) → ℝ := fun e ↦ m e.1
  let νE : E(G) → ℝ := fun e ↦ ν e.1
  have hP0 : P ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ (f 0).ofLp 0) h
    simp [P, q₀] at h0
  have hP : ∑ᶠ v ∈ V(G), P v = 0 := by
    rw [hV_set, finsum_mem_pair (by decide : (0 : Fin 2) ≠ 1)]; simp [P]
  have hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1 := by
    intro ⟨v, hv⟩
    let eBool : E(G) ≃ Bool := ⟨Subtype.val, fun b ↦ ⟨b, by simp [G]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv eBool
        (fun e : E(G) ↦ (o.incidenceMatrix ℝ ⟨v, hv⟩ e : ℝ) • p e)
        (fun b : Bool ↦ (o.incidenceMatrix ℝ ⟨v, hv⟩ ⟨b, by simp [G]⟩ : ℝ) •
          p ⟨b, by simp [G]⟩) (fun _ ↦ rfl), Fintype.sum_bool]
    fin_cases v <;> simp [o, Graph.Orientation.incidenceMatrix_apply, P, p]
  have hmE : ∀ e : E(G), mE e = m e.1 := fun _ ↦ rfl
  have hνE : ∀ e : E(G), νE e = ν e.1 := fun _ ↦ rfl
  have hD : ∀ e k, 0 < propagator M p mE e k :=
    fun e k ↦ propagator_pos_of_mass_ne_zero M p (by norm_num [mE, m]) k
  have hν : ∀ e, 0 < νE e := fun _ ↦ by norm_num [νE, ν]
  have hcyc : G.cyclomaticNumber = 1 := by
    rw [Graph.cyclomaticNumber_def, hV_set, hE_set, Graph.componentCount_banana Set.univ_nonempty,
      Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  have hω₀_eq : superficialDeg G 2 ν = 1 := by
    rw [superficialDeg_def, hE_set, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ, hcyc]
    norm_num [ν]
  have hω₀ : 0 < superficialDeg G 2 ν := by rw [hω₀_eq]; norm_num
  have hne : ¬ IsMassMomentumSpanning G P m ∅ := fun h ↦ by
    have := (isMassMomentumSpanning_iff G P m ∅).mp h |>.2.1 false (by simp [G]) (by norm_num [m])
    simp at this
  have hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G 2 ν P m (Subtype.val '' (γ : Set E(G))) := by
    intro γ hγ_ne hγ_nu
    have hlt : γ.card < 2 := by
      have hss := γ.ssubset_univ_iff.mpr hγ_nu
      simpa [hcardE] using Finset.card_lt_card hss
    have hcard1 : γ.card = 1 := by have := hγ_ne.card_pos; omega
    obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hS : Subtype.val '' (({e₀} : Finset E(G)) : Set E(G)) = {e₀.1} := by simp
    have hres : G.restrict ({e₀.1} : Set Bool) = Graph.banana 0 1 {e₀.1} := by ext <;> simp [G]
    have hV_res : V(G.restrict ({e₀.1} : Set Bool)) = {(0 : Fin 2), 1} := by
      rw [Graph.vertexSet_restrict, hV_set]
    have hE_res : E(G.restrict ({e₀.1} : Set Bool)) = {e₀.1} := by
      rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr e₀.2)]
    have hcyc_res : loopCount G {e₀.1} = 0 := by
      rw [loopCount_def, Graph.cyclomaticNumber_def, hV_res, hE_res, hres,
        Graph.componentCount_banana (Set.singleton_nonempty _),
        Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1), Set.ncard_singleton]
    have hdmm : deltaMM G P m {e₀.1} = 0 := by
      rw [deltaMM_eq_zero_iff, isMassMomentumSpanning_iff]
      intro h
      have hmem := h.2.1 (!e₀.1) (by simp [G]) (by norm_num [m])
      rw [Set.mem_singleton_iff] at hmem
      exact (Bool.not_eq_self e₀.1).mp hmem
    rw [hS, genDeg_of_nonempty G 2 ν P m (Set.singleton_nonempty e₀.1),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr e₀.2),
      finsum_mem_singleton, hcyc_res, hdmm]
    norm_num [ν]
  have hf_int : Integrable (fun k ↦ (1 : ℝ) * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume) := by
    simpa only [one_mul] using
      integrable_feynmanIntegrand_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  exact ⟨inferInstance, inferInstance, hE, o, v₀, ι, inferInstance, inferInstance, inferInstance,
    M, P, p, m, ν, mE, νE, hG, hM, hP, hP0, hp, hmE, hνE, hD, hν, hω₀, hne, hω, hf_int,
    isProbabilityMeasure_feynmanMeasure_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω,
    feynmanNormConst_pos_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω,
    feynmanIntegral_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω
      measurable_const hf_int,
    rejectionAcceptedLaw_weightedFeynmanMeasure_map_fst hG hE hM hP hp hmE hνE hν hω₀ hne hω,
    (rejectionAcceptProb_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω).2.1,
    tendsto_mc_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω measurable_const
      hf_int⟩

/-- Joint non-vacuity witness on the massless 2-edge banana multigraph (`D = 3`, `ν ≡ 1`, `m ≡ 0`,
nonzero conserved external momentum `P`, `p_false = q₀`, `p_true = 0`): pointwise propagator
positivity fails (`∃ e k, propagator M p mE e k = 0`), every proper nonempty subgraph `γ` is
mass-momentum spanning (`deltaMM = 1`) with `genDeg G 3 ν P m γ = 1 / 2 > 0`, and all Hepp,
norm-constant, integral-bridge, rejection-sampling, and Monte Carlo SLLN conclusions hold without
requiring pointwise propagator positivity. -/
theorem exists_weightedFeynmanMeasure_massless_banana :
    let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
    ∃ (_ : Fintype V(G)) (_ : Fintype E(G)) (hE : 1 ≤ Fintype.card E(G))
      (o : G.Orientation) (v₀ : V(G)) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (_ : LinearOrder ι) (M : Matrix E(G) ι ℝ) (P : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (p : E(G) → EuclideanSpace ℝ (Fin 3)) (m ν : Bool → ℝ) (mE νE : E(G) → ℝ),
      G.Connected ∧ o.IsUnimodularCycleBasis v₀ M ∧ ∑ᶠ v ∈ V(G), P v = 0 ∧ P ≠ 0 ∧
        (∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) ∧
        (∀ e : E(G), mE e = m e.1) ∧ (∀ e : E(G), νE e = ν e.1) ∧
        m = 0 ∧ (∀ e, 0 < νE e) ∧ 0 < superficialDeg G 3 ν ∧
        ¬ IsMassMomentumSpanning G P m ∅ ∧
        (∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
          IsMassMomentumSpanning G P m (Subtype.val '' (γ : Set E(G))) ∧
            0 < genDeg G 3 ν P m (Subtype.val '' (γ : Set E(G)))) ∧
        (∃ e : E(G), ∃ k, propagator M p mE e k = 0) ∧
        Integrable (fun k ↦ (1 : ℝ) * feynmanIntegrand M p mE νE k)
          (Measure.pi fun _ ↦ volume) ∧
        IsProbabilityMeasure (feynmanMeasure 3 M p mE νE) ∧
        0 < feynmanNormConst 3 M p mE νE ∧
        (feynmanIntegral 3 M p mE νE (fun _ ↦ 1) =
          feynmanPrefactor G 3 ν P m *
            ∫ z, z.2 * (1 : ℝ) ∂(weightedFeynmanMeasure G hE M p mE P m ν)) ∧
        (rejectionAcceptedLaw (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd
            (weightBound G.spanningTreeCount (secondSymanzikMinScale G 3 P m) 3
              (superficialDeg G 3 ν))).map Prod.fst = feynmanMeasure 3 M p mE νE ∧
        0 < rejectionAcceptProb (weightedFeynmanMeasure G hE M p mE P m ν) Prod.snd
          (weightBound G.spanningTreeCount (secondSymanzikMinScale G 3 P m) 3
            (superficialDeg G 3 ν)) ∧
        (∀ᵐ xs ∂(Measure.infinitePi fun _ : ℕ ↦ weightedFeynmanMeasure G hE M p mE P m ν),
          Tendsto (fun N : ℕ ↦ (feynmanPrefactor G 3 ν P m / (N : ℝ)) *
              ∑ i ∈ Finset.range N, (xs i).2 * (1 : ℝ))
            atTop (𝓝 (feynmanIntegral 3 M p mE νE (fun _ ↦ 1)))) := by
  classical
  intro G
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hE_set : E(G) = Set.univ := by ext b; simp [G]
  have hV_set : V(G) = {(0 : Fin 2), 1} := by ext v; simp [G]
  have hcardE : Fintype.card E(G) = 2 := by
    rw [Fintype.card_of_subtype (s := Finset.univ) (fun b ↦ by simp [G]), Finset.card_univ,
      Fintype.card_bool]
  have hE : 1 ≤ Fintype.card E(G) := by omega
  have hG : G.Connected :=
    Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana Set.univ_nonempty)
  let o : G.Orientation :=
    { tail := fun _ ↦ ⟨0, by simp [G]⟩, head := fun _ ↦ ⟨1, by simp [G]⟩
      isLink := fun e ↦ by simp [G] }
  let v₀ : V(G) := ⟨0, by simp [G]⟩
  let T₀ : Set Bool := {false}
  have hT₀ : T₀ ∈ G.spanningTreeSets := by rw [spanningTreeSets_banana_univ_fin2]; simp [T₀]
  let ι := {e : E(G) // e.1 ∉ T₀}
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (fun x : ι ↦ x.1.1) fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  let M : Matrix E(G) ι ℝ := (o.fundamentalCycleMatrix hT₀).map (Int.castRingHom ℝ)
  have hM : o.IsUnimodularCycleBasis v₀ M :=
    o.isUnimodularCycleBasis_map_fundamentalCycleMatrix v₀ hT₀ ℝ
  let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let P : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun v ↦ if v = 0 then q₀ else -q₀
  let p : E(G) → EuclideanSpace ℝ (Fin 3) := fun e ↦ if e.1 = false then q₀ else 0
  let m : Bool → ℝ := fun _ ↦ 0
  let ν : Bool → ℝ := fun _ ↦ 1
  let mE : E(G) → ℝ := fun e ↦ m e.1
  let νE : E(G) → ℝ := fun e ↦ ν e.1
  have hP0 : P ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ (f 0).ofLp 0) h
    simp [P, q₀] at h0
  have hP : ∑ᶠ v ∈ V(G), P v = 0 := by
    rw [hV_set, finsum_mem_pair (by decide : (0 : Fin 2) ≠ 1)]; simp [P]
  have hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1 := by
    intro ⟨v, hv⟩
    let eBool : E(G) ≃ Bool := ⟨Subtype.val, fun b ↦ ⟨b, by simp [G]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv eBool
        (fun e : E(G) ↦ (o.incidenceMatrix ℝ ⟨v, hv⟩ e : ℝ) • p e)
        (fun b : Bool ↦ (o.incidenceMatrix ℝ ⟨v, hv⟩ ⟨b, by simp [G]⟩ : ℝ) •
          p ⟨b, by simp [G]⟩) (fun _ ↦ rfl), Fintype.sum_bool]
    fin_cases v <;> simp [o, Graph.Orientation.incidenceMatrix_apply, P, p]
  have hm0 : m = 0 := rfl
  have hmE : ∀ e : E(G), mE e = m e.1 := fun _ ↦ rfl
  have hνE : ∀ e : E(G), νE e = ν e.1 := fun _ ↦ rfl
  have hν : ∀ e, 0 < νE e := fun _ ↦ by norm_num [νE, ν]
  have hcyc : G.cyclomaticNumber = 1 := by
    rw [Graph.cyclomaticNumber_def, hV_set, hE_set, Graph.componentCount_banana Set.univ_nonempty,
      Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  have hω₀_eq : superficialDeg G 3 ν = 1 / 2 := by
    rw [superficialDeg_def, hE_set, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ, hcyc]
    norm_num [ν]
  have hω₀ : 0 < superficialDeg G 3 ν := by rw [hω₀_eq]; norm_num
  have hne : ¬ IsMassMomentumSpanning G P m ∅ := fun h ↦ by
    have hv0 : (0 : Fin 2) ∈ V(G.restrict (∅ : Set Bool)) := by simp [G]
    let C : (G.restrict (∅ : Set Bool)).ConnectedComponent :=
      (G.restrict (∅ : Set Bool)).connectedComponentOf 0 hv0
    have hV_C : V(C.1) = {(0 : Fin 2)} := by
      ext v
      rw [(G.restrict (∅ : Set Bool)).mem_vertexSet_connectedComponentOf_iff hv0,
        Set.mem_singleton_iff]
      refine ⟨fun hr ↦ ?_, fun h0 ↦ by rw [h0]; exact Graph.Reachable.refl hv0⟩
      obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr
      cases w with
      | nil => rfl
      | cons _ hlink _ => simp at hlink
    have hsum0 := (isMassMomentumSpanning_iff G P m ∅).mp h |>.2.2 C
    rw [hV_C, finsum_mem_singleton] at hsum0
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) hsum0
    simp [P, q₀] at h0
  have hω_both : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      IsMassMomentumSpanning G P m (Subtype.val '' (γ : Set E(G))) ∧
        0 < genDeg G 3 ν P m (Subtype.val '' (γ : Set E(G))) := by
    intro γ hγ_ne hγ_nu
    have hlt : γ.card < 2 := by
      have hss := γ.ssubset_univ_iff.mpr hγ_nu
      simpa [hcardE] using Finset.card_lt_card hss
    have hcard1 : γ.card = 1 := by have := hγ_ne.card_pos; omega
    obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hS : Subtype.val '' (({e₀} : Finset E(G)) : Set E(G)) = {e₀.1} := by simp
    have hres : G.restrict ({e₀.1} : Set Bool) = Graph.banana 0 1 {e₀.1} := by ext <;> simp [G]
    have hconn_res : (G.restrict ({e₀.1} : Set Bool)).Connected :=
      hres ▸ Graph.componentCount_eq_one_iff.mp
        (Graph.componentCount_banana (Set.singleton_nonempty _))
    have hmms : IsMassMomentumSpanning G P m {e₀.1} := by
      rw [isMassMomentumSpanning_iff]
      refine ⟨Set.singleton_subset_iff.mpr e₀.2, fun e _ hm ↦ absurd rfl hm, fun C ↦ ?_⟩
      obtain ⟨v₁, hv₁C⟩ := C.property.nonempty
      have hC_eq : C.1 = G.restrict ({e₀.1} : Set Bool) :=
        C.property.eq_of_mem_of_mem (Graph.connected_iff_isConnectedComponentOf_self.mp hconn_res)
          hv₁C (C.property.le.vertexSet_mono hv₁C)
      rw [hC_eq, Graph.vertexSet_restrict, hP]
    have hV_res : V(G.restrict ({e₀.1} : Set Bool)) = {(0 : Fin 2), 1} := by
      rw [Graph.vertexSet_restrict, hV_set]
    have hE_res : E(G.restrict ({e₀.1} : Set Bool)) = {e₀.1} := by
      rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr e₀.2)]
    have hcyc_res : loopCount G {e₀.1} = 0 := by
      rw [loopCount_def, Graph.cyclomaticNumber_def, hV_res, hE_res, hres,
        Graph.componentCount_banana (Set.singleton_nonempty _),
        Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1), Set.ncard_singleton]
    have hdmm : deltaMM G P m {e₀.1} = 1 := (deltaMM_eq_one_iff G P m {e₀.1}).mpr hmms
    refine ⟨hS ▸ hmms, ?_⟩
    rw [hS, genDeg_of_nonempty G 3 ν P m (Set.singleton_nonempty e₀.1),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr e₀.2),
      finsum_mem_singleton, hcyc_res, hdmm, hω₀_eq]
    norm_num [ν]
  have hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G 3 ν P m (Subtype.val '' (γ : Set E(G))) :=
    fun γ hγ_ne hγ_nu ↦ (hω_both γ hγ_ne hγ_nu).2
  have hprop0 : ∃ e : E(G), ∃ k, propagator M p mE e k = 0 :=
    ⟨⟨true, by simp [G]⟩, fun _ ↦ 0, by simp [propagator_apply, p, mE, m]⟩
  have hf_int : Integrable (fun k ↦ (1 : ℝ) * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume) := by
    simpa only [one_mul] using
      integrable_feynmanIntegrand_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  exact ⟨inferInstance, inferInstance, hE, o, v₀, ι, inferInstance, inferInstance, inferInstance,
    M, P, p, m, ν, mE, νE, hG, hM, hP, hP0, hp, hmE, hνE, hm0, hν, hω₀, hne, hω_both, hprop0,
    hf_int, isProbabilityMeasure_feynmanMeasure_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω,
    feynmanNormConst_pos_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω,
    feynmanIntegral_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω
      measurable_const hf_int,
    rejectionAcceptedLaw_weightedFeynmanMeasure_map_fst hG hE hM hP hp hmE hνE hν hω₀ hne hω,
    (rejectionAcceptProb_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω).2.1,
    tendsto_mc_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω measurable_const
      hf_int⟩

end MonteCarloAndRejection

end Papers.arxiv_2504_09613
