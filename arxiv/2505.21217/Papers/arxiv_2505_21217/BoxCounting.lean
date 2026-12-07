module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21217.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Box-Counting Dimension via Extremal Measures

Comparison bounds relating covering numbers, packing numbers, half-open lattice-cube counts, ball
correlation integrals, and Frostman-type suprema over probability measures supported on a set,
together with extremal-measure characterizations of lower and upper box-counting dimensions.

## Main declarations

- **Scale-ratio lattice identities**: `scaleLogRatio_iSup`, `scaleLogRatio_iInf`.
- **Sharp metric-space bounds & product identity**:
  `ballCorrelation_le_iSup_measure_closedBall`, `ballCorrelation_eq_prod_inter`,
  `iInf_ballCorrelation_eq_iInf_prod`, `inv_coveringNumber_le_iInf_ballCorrelation`,
  `iInf_ballCorrelation_le_inv_packingNumber`, `inv_coveringNumber_le_iInf_iSup_measure_closedBall`,
  `inv_coveringNumber_half_le_iInf_iSup_measure_closedBall`,
  `iInf_iSup_measure_closedBall_le_inv_packingNumber`.
- **Diameter-$r$ Euclidean lattice cubes & $\asymp$ equivalence**:
  `euclideanLatticeCube`, `euclideanLatticeCube_def`, `mem_euclideanLatticeCube_iff`,
  `measurableSet_euclideanLatticeCube`, `pairwiseDisjoint_euclideanLatticeCube`,
  `iUnion_euclideanLatticeCube_eq_univ`, `dist_le_of_mem_euclideanLatticeCube`, `latticeCubeCount`,
  `latticeCubeCount_def`, `latticeCubeCount_empty`, `coveringNumber_le_latticeCubeCount`,
  `latticeCubeCount_le_const_mul_coveringNumber`, `inv_latticeCubeCount_le_iInf_ballCorrelation`,
  `exists_const_iInf_ballCorrelation_asymp_coveringNumber`,
  `exists_const_iInf_iSup_measure_closedBall_asymp_coveringNumber`.
- **Box-counting characterizations (Proposition 2.3)**:
  `lowerBoxDim_eq_liminf_iInf_ballCorrelation`, `upperBoxDim_eq_limsup_iInf_ballCorrelation`,
  `lowerBoxDim_eq_liminf_iSup_iInf_scaleLogRatio`, `upperBoxDim_eq_limsup_iSup_iInf_scaleLogRatio`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, Section 2.2:
- Lemma `\label{boxcount}`, Eq. `\label{nre}` (lines 331–348).
- Proposition `\label{boxprop}`, Eqs. `\label{intdef1}`, `\label{intdef}`,
  `\label{lboxfrost}`, `\label{uboxfrost}` & minimax comparison (lines 350–368).
  On a general metric space, the upper bound uses $2r$-separation (`P_{2r}(E)`), which on
  $\mathbb{R}^d$ recovers the Euclidean $\asymp_d N_r(E)$ equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2505_21217


open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### 1. Scale-Ratio Lattice Identities and Discrete Uniform Measures -/


section ScaleLogRatioLattice

/-- `scaleLogRatio` reverses arbitrary suprema into infima for $0 < r < 1$. -/
theorem scaleLogRatio_iSup {ι : Sort*} (f : ι → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    scaleLogRatio (⨆ i, f i) r = ⨅ i, scaleLogRatio (f i) r := by
  refine le_antisymm (le_iInf fun i ↦ scaleLogRatio_anti_left (le_iSup f i) hr0 hr1) ?_
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hs_eq : ENNReal.ofReal (a.toNNReal : ℝ) = a := by
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt ha)]
  exact hs_eq ▸ ofReal_le_scaleLogRatio_of_le_rpow hr0 hr1 <| iSup_le fun i ↦
    (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1 (hs_eq.trans_lt (ha.trans_le (iInf_le _ i)))).le

/-- `scaleLogRatio` reverses arbitrary infima into suprema for $0 < r < 1$. -/
theorem scaleLogRatio_iInf {ι : Sort*} (f : ι → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    scaleLogRatio (⨅ i, f i) r = ⨆ i, scaleLogRatio (f i) r := by
  refine le_antisymm ?_ (iSup_le fun i ↦ scaleLogRatio_anti_left (iInf_le f i) hr0 hr1)
  refine le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hst, htb⟩
  have hinf : ENNReal.ofReal (r ^ (t : ℝ)) ≤ ⨅ i, f i :=
    le_iInf fun i ↦ (rpow_lt_of_scaleLogRatio_lt_ofReal hr0 hr1 <| by
      simpa only [ENNReal.ofReal_coe_nnreal] using (le_iSup _ i).trans_lt hst).le
  exact ((scaleLogRatio_le_ofReal_of_rpow_le hr0 hr1 hinf).trans_eq
    ENNReal.ofReal_coe_nnreal).trans_lt htb

private lemma scaleLogRatio_inv_natCast {N : ℕ} (hN : 0 < N) (r : ℝ) :
    scaleLogRatio ((N : ℝ≥0∞)⁻¹) r = ENNReal.ofReal (Real.log (N : ℝ) / (-Real.log r)) := by
  rw [scaleLogRatio_of_ne (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv, neg_div, div_neg]

private lemma eq_zero_of_forall_pos_le_inv_nat {a : ℝ≥0∞}
    (h : ∀ n : ℕ, 0 < n → a ≤ (n : ℝ≥0∞)⁻¹) : a = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
  obtain ⟨n, hn⟩ := exists_nat_gt (δ : ℝ)⁻¹
  have hn_pos : 0 < n := by exact_mod_cast (inv_pos.mpr (NNReal.coe_pos.mpr hδ)).trans hn
  refine (h n hn_pos).trans ?_
  rw [zero_add]
  have hinv_le : (n : ℝ≥0)⁻¹ ≤ δ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast]
    exact (inv_le_comm₀ (Nat.cast_pos.mpr hn_pos) (NNReal.coe_pos.mpr hδ)).mpr hn.le
  simpa only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hn_pos.ne'), ENNReal.coe_natCast] using
    ENNReal.coe_le_coe.mpr hinv_le

end ScaleLogRatioLattice

section UniformDiscreteMeasure

variable {X : Type*} [MeasurableSpace X]

private noncomputable def uniformFinsetMeasure (F : Finset X) : Measure X :=
  (F.card : ℝ≥0∞)⁻¹ • ∑ y ∈ F, Measure.dirac y

private lemma uniformFinsetMeasure_apply (F : Finset X) (s : Set X) :
    uniformFinsetMeasure F s = (F.card : ℝ≥0∞)⁻¹ * ∑ y ∈ F, Measure.dirac y s := by
  simp [uniformFinsetMeasure]

private lemma uniformFinsetMeasure_mem_probMeasuresOn [MeasurableSingletonClass X]
    {E : Set X} {F : Finset X} (hFne : F.Nonempty) (hFE : (F : Set X) ⊆ E) :
    uniformFinsetMeasure F ∈ probMeasuresOn E := by
  rw [mem_probMeasuresOn_iff]
  have hcard0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hFne.card_pos.ne'
  refine ⟨⟨?_⟩, ?_⟩
  · rw [uniformFinsetMeasure_apply]
    simp [ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top F.card)]
  · rw [uniformFinsetMeasure_apply, Finset.sum_eq_zero fun y hy ↦ by
      rw [Measure.dirac_apply]; simp [hFE hy], mul_zero]

private lemma inv_card_le_uniformFinsetMeasure_apply [MeasurableSingletonClass X]
    {F : Finset X} {s : Set X} {y : X} (hyF : y ∈ F) (hys : y ∈ s) :
    (F.card : ℝ≥0∞)⁻¹ ≤ uniformFinsetMeasure F s := by
  rw [uniformFinsetMeasure_apply]
  have hle : (1 : ℝ≥0∞) ≤ ∑ z ∈ F, Measure.dirac z s :=
    (by rw [Measure.dirac_apply]; simp [hys] : (1 : ℝ≥0∞) = Measure.dirac y s).trans_le
      (Finset.single_le_sum (f := fun z ↦ Measure.dirac z s) (fun _ _ ↦ zero_le) hyF)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle zero_le

end UniformDiscreteMeasure

/-! ### 2. Sharp Metric-Space Comparison Bounds and Product Representation -/

section MetricSpaceBounds

/-- Every probability measure supported on $E$ has ball correlation integral bounded above by
$\sup_{x \in E} \mu(\overline{B}(x, r))$. -/
theorem ballCorrelation_le_iSup_measure_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {E : Set X} {μ : Measure X} (hμ : μ ∈ probMeasuresOn E) (r : ℝ) :
    ballCorrelation μ r ≤ ⨆ x ∈ E, μ (Metric.closedBall x r) := by
  rcases mem_probMeasuresOn_iff.mp hμ with ⟨hprob, hcompl⟩
  rw [ballCorrelation_def]
  have hae : ∀ᵐ x ∂μ, μ (Metric.closedBall x r) ≤ ⨆ y ∈ E, μ (Metric.closedBall y r) := by
    filter_upwards [ae_iff.mpr hcompl] with x hx
    exact le_iSup₂ (f := fun y (_ : y ∈ E) ↦ μ (Metric.closedBall y r)) x hx
  exact (lintegral_mono_ae hae).trans_eq (by simp)

/-- For any $\mu \in \mathcal{P}(E)$ on a second-countable Borel pseudometric space, the ball
correlation integral equals $(\mu \times \mu)\{(x, y) \in E \times E : d(x, y) \le r\}$. -/
theorem ballCorrelation_eq_prod_inter {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {E : Set X} {μ : Measure X} (hμ : μ ∈ probMeasuresOn E) (r : ℝ) :
    ballCorrelation μ r = (μ.prod μ) {p : X × X | p.1 ∈ E ∧ p.2 ∈ E ∧ dist p.1 p.2 ≤ r} := by
  rcases mem_probMeasuresOn_iff.mp hμ with ⟨hprob, hcompl⟩
  rw [ballCorrelation_eq_prod μ r]
  let D : Set (X × X) := {p : X × X | dist p.1 p.2 ≤ r}
  let S : Set (X × X) := {p : X × X | p.1 ∈ E ∧ p.2 ∈ E ∧ dist p.1 p.2 ≤ r}
  have hcompl_null : (μ.prod μ) (E ×ˢ E)ᶜ = 0 := by
    have hcov : (E ×ˢ E)ᶜ ⊆ (Eᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Eᶜ) := fun p hp ↦ by
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
      exact hp.imp (fun h1 ↦ ⟨h1, trivial⟩) (fun h2 ↦ ⟨trivial, h2⟩)
    refine le_antisymm ((measure_mono hcov).trans ((measure_union_le _ _).trans_eq ?_)) zero_le
    rw [Measure.prod_prod, Measure.prod_prod]; simp [hcompl]
  have hD_sub : D ⊆ S ∪ (E ×ˢ E)ᶜ := fun p hp ↦ by
    by_cases hmem : p ∈ E ×ˢ E
    · exact Or.inl ⟨hmem.1, hmem.2, hp⟩
    · exact Or.inr hmem
  refine le_antisymm ?_ (measure_mono fun _ hp ↦ hp.2.2)
  calc (μ.prod μ) D ≤ (μ.prod μ) (S ∪ (E ×ˢ E)ᶜ) := measure_mono hD_sub
    _ ≤ (μ.prod μ) S + (μ.prod μ) (E ×ˢ E)ᶜ := measure_union_le _ _
    _ = (μ.prod μ) S := by rw [hcompl_null, add_zero]

/-- Infimum identity between ball correlation integrals and product-measure diagonal neighborhoods
restricted to $E \times E$. -/
theorem iInf_ballCorrelation_eq_iInf_prod {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (E : Set X) (r : ℝ) :
    (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) =
      ⨅ μ ∈ probMeasuresOn E, (μ.prod μ) {p : X × X | p.1 ∈ E ∧ p.2 ∈ E ∧ dist p.1 p.2 ≤ r} :=
  iInf_congr fun _ ↦ iInf_congr fun hμ ↦ ballCorrelation_eq_prod_inter hμ r

private lemma inv_card_le_ballCorrelation_of_disjoint_cover {X ι : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) {r : ℝ} {s : Finset ι} {A : ι → Set X}
    (hmeas : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hcov : E ⊆ ⋃ i ∈ s, A i) (hdiam : ∀ i ∈ s, ∀ x ∈ A i, A i ⊆ Metric.closedBall x r) :
    (s.card : ℝ≥0∞)⁻¹ ≤ ballCorrelation μ r := by
  rcases mem_probMeasuresOn_iff.mp hμ with ⟨hprob, _⟩
  have hsum_eq_one : ∑ i ∈ s, μ (A i) = 1 := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact le_antisymm prob_le_one
      ((measure_eq_one_of_mem_probMeasuresOn hμ).symm.trans_le (measure_mono hcov))
  have hs_ne : s.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum_eq_one; exact zero_ne_one hsum_eq_one
  have htoReal_sum : ∑ i ∈ s, (μ (A i)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ (A i)), hsum_eq_one, ENNReal.toReal_one]
  have hcs_enn : (1 : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, μ (A i) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ (μ (A i)).toReal)
    rw [htoReal_sum, one_pow] at hsq
    have h1 := ENNReal.ofReal_le_ofReal hsq
    rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg s.card), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h1
    refine h1.trans_eq (congrArg ((s.card : ℝ≥0∞) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ (A i))]
  have hsum_le_corr : ∑ i ∈ s, μ (A i) ^ 2 ≤ ballCorrelation μ r := calc
    ∑ i ∈ s, μ (A i) ^ 2 ≤ ∑ i ∈ s, ∫⁻ x in A i, μ (Metric.closedBall x r) ∂μ :=
      Finset.sum_le_sum fun i hi ↦ by
        rw [sq, ← setLIntegral_const]
        exact setLIntegral_mono' (hmeas i hi) fun x hx ↦ measure_mono (hdiam i hi x hx)
    _ = ∫⁻ x in ⋃ i ∈ s, A i, μ (Metric.closedBall x r) ∂μ :=
      (lintegral_biUnion_finset hdisj hmeas _).symm
    _ ≤ ballCorrelation μ r := setLIntegral_le_lintegral _ _
  have hmul := hcs_enn.trans (mul_le_mul_of_nonneg_left hsum_le_corr zero_le)
  calc (s.card : ℝ≥0∞)⁻¹ = (s.card : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (s.card : ℝ≥0∞)⁻¹ * ((s.card : ℝ≥0∞) * ballCorrelation μ r) :=
      mul_le_mul_of_nonneg_left hmul zero_le
    _ = ballCorrelation μ r := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs_ne)
        (ENNReal.natCast_ne_top s.card), one_mul]

/-- Sharp metric-space Cauchy--Schwarz lower bound: the infimal ball correlation integral at
scale $r \ge 0$ is at least the reciprocal of the internal $(r / 2)$-covering number of $E$. -/
theorem inv_coveringNumber_le_iInf_ballCorrelation {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) {r : ℝ} (hr : 0 ≤ r) :
    (Metric.coveringNumber (Real.toNNReal (r / 2)) E : ℝ≥0∞)⁻¹ ≤
      ⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r := by
  let ε : ℝ≥0 := Real.toNNReal (r / 2)
  have hε_coe : (ε : ℝ) = r / 2 := Real.coe_toNNReal _ (div_nonneg hr zero_le_two)
  by_cases htop : Metric.coveringNumber ε E = ⊤
  · change (Metric.coveringNumber ε E : ℝ≥0∞)⁻¹ ≤ _
    rw [htop, ENat.toENNReal_top, ENNReal.inv_top]; exact zero_le
  refine le_iInf₂ fun μ hμ ↦ ?_
  let F : Finset X := (Metric.finite_minimalCover (ε := ε) (A := E)).toFinset
  have hcard_eq : (F.card : ℝ≥0∞) = (Metric.coveringNumber ε E : ℝ≥0∞) := by
    have henc : (F.card : ℕ∞) = (Metric.minimalCover ε E).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [← Metric.encard_minimalCover htop, ← henc]; simp
  let e : Fin F.card ≃ F := F.equivFin.symm
  let B : ℕ → Set X := fun k ↦ if hk : k < F.card then Metric.closedBall (e ⟨k, hk⟩).1 (ε : ℝ)
    else ∅
  have hB_eq : ∀ i : Fin F.card, B i.1 = Metric.closedBall (e i).1 (ε : ℝ) := fun i ↦ by
    dsimp only [B]; split_ifs with h
    · rfl
    · exact absurd i.2 h
  have hB_empty : ∀ k, F.card ≤ k → B k = ∅ := fun k hk ↦ by
    dsimp only [B]; split_ifs with h
    · omega
    · rfl
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
    by_cases hk : k < F.card
    · rw [show B k = Metric.closedBall (e ⟨k, hk⟩).1 (ε : ℝ) from hB_eq ⟨k, hk⟩]
      exact Metric.isClosed_closedBall.measurableSet
    · rw [hB_empty k (not_lt.mp hk)]; exact MeasurableSet.empty
  let A : Fin F.card → Set X := fun i ↦ disjointed B i.1
  have hA_cov : E ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin F.card)), A i := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp
      (Metric.isCover_minimalCover htop) hx) with ⟨c, hc, hxc⟩
    let i₀ : Fin F.card := e.symm ⟨c, (Set.Finite.mem_toFinset _).mpr hc⟩
    have hxB : x ∈ ⋃ k, B k := Set.mem_iUnion.mpr ⟨i₀.1, by rw [hB_eq i₀]; simpa [i₀] using hxc⟩
    rw [← iUnion_disjointed] at hxB
    rcases Set.mem_iUnion.mp hxB with ⟨k, hxk⟩
    have hk : k < F.card := by
      by_contra! hge
      have hsub := disjointed_subset B k hxk
      rw [hB_empty k hge] at hsub; exact hsub
    exact Set.mem_iUnion₂.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hxk⟩
  have hA_diam : ∀ i ∈ (Finset.univ : Finset (Fin F.card)), ∀ x ∈ A i,
      A i ⊆ Metric.closedBall x r := fun i _ x hx y hy ↦ by
    have hxB : x ∈ Metric.closedBall (e i).1 (ε : ℝ) := hB_eq i ▸ disjointed_subset B i.1 hx
    have hyB : y ∈ Metric.closedBall (e i).1 (ε : ℝ) := hB_eq i ▸ disjointed_subset B i.1 hy
    rw [Metric.mem_closedBall] at hxB hyB ⊢; rw [hε_coe] at hxB hyB
    linarith [dist_triangle_right y x (e i).1]
  simpa [hcard_eq] using inv_card_le_ballCorrelation_of_disjoint_cover (A := A) hμ
    (fun i _ ↦ MeasurableSet.disjointed hB_meas i.1)
    (fun i _ j _ hij ↦ disjoint_disjointed B (Fin.val_ne_of_ne hij)) hA_cov hA_diam

private lemma exists_finset_isSeparated_of_packingNumber_eq_top {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {ε : ℝ≥0} (htop : Metric.packingNumber ε E = ⊤) (n : ℕ) :
    ∃ F : Finset X, (F : Set X) ⊆ E ∧ Metric.IsSeparated (ε : ℝ≥0∞) (F : Set X) ∧ F.card = n := by
  have hlt : (n : ℕ∞) < Metric.packingNumber ε E := htop ▸ ENat.natCast_lt_top n
  simp only [Metric.packingNumber, lt_iSup_iff] at hlt
  rcases hlt with ⟨C, hCE, hCsep, hCcard⟩
  obtain ⟨t, htC, hcard⟩ := Set.exists_subset_encard_eq hCcard.le
  have htfin : t.Finite := Set.finite_of_encard_eq_coe hcard
  exact ⟨htfin.toFinset, (Set.Finite.coe_toFinset htfin).symm ▸ htC.trans hCE,
    (Set.Finite.coe_toFinset htfin).symm ▸ hCsep.mono htC, Nat.cast_injective (R := ℕ∞) <| by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hcard]⟩

private lemma exists_finset_maximalSeparated {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (hEne : E.Nonempty) {ε : ℝ≥0} (hne : Metric.packingNumber ε E ≠ ⊤) :
    ∃ F : Finset X, F.Nonempty ∧ (F : Set X) ⊆ E ∧ Metric.IsSeparated (ε : ℝ≥0∞) (F : Set X) ∧
      (F.card : ℝ≥0∞) = (Metric.packingNumber ε E : ℝ≥0∞) := by
  have hfin : (Metric.maximalSeparatedSet ε E).Finite :=
    Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hne).trans_ne hne)
  refine ⟨hfin.toFinset, ?_,
    (Set.Finite.coe_toFinset hfin).symm ▸ Metric.maximalSeparatedSet_subset,
    (Set.Finite.coe_toFinset hfin).symm ▸ Metric.isSeparated_maximalSeparatedSet, ?_⟩
  · rw [← Finset.coe_nonempty, Set.Finite.coe_toFinset, ← Set.encard_pos,
      Metric.encard_maximalSeparatedSet hne, Metric.packingNumber_pos_iff]; exact hEne
  · have henc : (hfin.toFinset.card : ℕ∞) = (Metric.maximalSeparatedSet ε E).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [← Metric.encard_maximalSeparatedSet hne, ← henc]; simp

private lemma ballCorrelation_uniformFinsetMeasure_of_isSeparated {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {F : Finset X} (hFne : F.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (hsep : Metric.IsSeparated (Real.toNNReal r : ℝ≥0∞) (F : Set X)) :
    ballCorrelation (uniformFinsetMeasure F) r = (F.card : ℝ≥0∞)⁻¹ := by
  have hprob : IsProbabilityMeasure (uniformFinsetMeasure F) :=
    (mem_probMeasuresOn_iff.mp (uniformFinsetMeasure_mem_probMeasuresOn hFne subset_rfl)).1
  have hcard0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hFne.card_pos.ne'
  have hball : ∀ x ∈ F, uniformFinsetMeasure F (Metric.closedBall x r) = (F.card : ℝ≥0∞)⁻¹ := by
    intro x hxF; rw [uniformFinsetMeasure_apply]
    have hsum : ∑ y ∈ F, Measure.dirac y (Metric.closedBall x r) = 1 := by
      rw [Finset.sum_eq_single x]
      · exact Measure.dirac_apply_of_mem (Metric.mem_closedBall_self hr)
      · intro y hyF hyx
        have hgt : (Real.toNNReal r : ℝ≥0∞) < edist y x := hsep hyF hxF hyx
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr] at hgt
        rw [Measure.dirac_apply]; simp [Metric.mem_closedBall, not_le.mpr hgt]
      · intro hnot; exact absurd hxF hnot
    rw [hsum, mul_one]
  rw [ballCorrelation_def, uniformFinsetMeasure, lintegral_smul_measure,
    lintegral_finsetSum_measure]
  have hmeas := measurable_measure_closedBall (uniformFinsetMeasure F) r
  calc (F.card : ℝ≥0∞)⁻¹ * ∑ x ∈ F,
          ∫⁻ y, uniformFinsetMeasure F (Metric.closedBall y r) ∂.dirac x
      = (F.card : ℝ≥0∞)⁻¹ * ∑ x ∈ F, uniformFinsetMeasure F (Metric.closedBall x r) := by
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ lintegral_dirac' x hmeas
    _ = (F.card : ℝ≥0∞)⁻¹ * ((F.card : ℝ≥0∞) * (F.card : ℝ≥0∞)⁻¹) := by
        rw [Finset.sum_congr rfl hball, Finset.sum_const, nsmul_eq_mul]
    _ = (F.card : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hcard0 (ENNReal.natCast_ne_top F.card), mul_one]

/-- Shared packing-number upper bound dispatcher from finite `ε`-separated subsets. -/
private lemma le_inv_packingNumber_of_finset_bound {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {ε : ℝ≥0} {a : ℝ≥0∞}
    (hfin : ∀ F : Finset X, F.Nonempty → (F : Set X) ⊆ E →
      Metric.IsSeparated (ε : ℝ≥0∞) (F : Set X) → a ≤ (F.card : ℝ≥0∞)⁻¹) :
    a ≤ (Metric.packingNumber ε E : ℝ≥0∞)⁻¹ := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp [Metric.packingNumber_empty]
  by_cases htop : Metric.packingNumber ε E = ⊤
  · rw [htop, ENat.toENNReal_top, ENNReal.inv_top]
    refine (eq_zero_of_forall_pos_le_inv_nat fun n hn ↦ ?_).le
    obtain ⟨F, hFE, hFsep, hFcard⟩ := exists_finset_isSeparated_of_packingNumber_eq_top htop n
    exact hFcard ▸ hfin F (Finset.card_pos.mp (hFcard.symm ▸ hn)) hFE hFsep
  · obtain ⟨F, hFne, hFE, hFsep, hcard⟩ := exists_finset_maximalSeparated hEne htop
    exact hcard ▸ hfin F hFne hFE hFsep

/-- Sharp metric-space packing upper bound: the infimal ball correlation integral at scale
$r \ge 0$ is at most the reciprocal of the $r$-packing number of $E$. -/
theorem iInf_ballCorrelation_le_inv_packingNumber {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) {r : ℝ} (hr : 0 ≤ r) :
    (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) ≤
      (Metric.packingNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ :=
  le_inv_packingNumber_of_finset_bound fun _ hFne hFE hFsep ↦
    (iInf₂_le _ (uniformFinsetMeasure_mem_probMeasuresOn hFne hFE)).trans_eq
      (ballCorrelation_uniformFinsetMeasure_of_isSeparated hFne hr hFsep)

/-- Sharp minimax lower bound: for every $r \ge 0$,
$N_r(E)^{-1} \le \inf_{\mu \in \mathcal{P}(E)} \sup_{x \in E} \mu(\overline{B}(x, r))$. -/
theorem inv_coveringNumber_le_iInf_iSup_measure_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (E : Set X) {r : ℝ} (hr : 0 ≤ r) :
    (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ ≤
      ⨅ μ ∈ probMeasuresOn E, ⨆ x ∈ E, μ (Metric.closedBall x r) := by
  let ε : ℝ≥0 := Real.toNNReal r
  have hε_coe : (ε : ℝ) = r := Real.coe_toNNReal r hr
  by_cases htop : Metric.coveringNumber ε E = ⊤
  · change (Metric.coveringNumber ε E : ℝ≥0∞)⁻¹ ≤ _
    rw [htop, ENat.toENNReal_top, ENNReal.inv_top]; exact zero_le
  refine le_iInf₂ fun μ hμ ↦ ?_
  let F : Finset X := (Metric.finite_minimalCover (ε := ε) (A := E)).toFinset
  have hFE : (F : Set X) ⊆ E := by rw [Set.Finite.coe_toFinset]; exact Metric.minimalCover_subset
  have hcard_eq : (F.card : ℝ≥0∞) = (Metric.coveringNumber ε E : ℝ≥0∞) := by
    have henc : (F.card : ℕ∞) = (Metric.minimalCover ε E).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [← Metric.encard_minimalCover htop, ← henc]; simp
  have hcov : E ⊆ ⋃ c ∈ F, Metric.closedBall c r := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp
      (Metric.isCover_minimalCover htop) hx) with ⟨c, hc, hxc⟩
    exact Set.mem_iUnion₂.mpr ⟨c, (Set.Finite.mem_toFinset _).mpr hc, hε_coe ▸ hxc⟩
  have h1 : (1 : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) * ⨆ x ∈ E, μ (Metric.closedBall x r) := calc
    (1 : ℝ≥0∞) = μ E := (measure_eq_one_of_mem_probMeasuresOn hμ).symm
    _ ≤ μ (⋃ c ∈ F, Metric.closedBall c r) := measure_mono hcov
    _ ≤ ∑ c ∈ F, μ (Metric.closedBall c r) := measure_biUnion_finset_le F _
    _ ≤ ∑ _c ∈ F, ⨆ x ∈ E, μ (Metric.closedBall x r) := Finset.sum_le_sum fun c hc ↦
        le_iSup₂ (f := fun x (_ : x ∈ E) ↦ μ (Metric.closedBall x r)) c (hFE hc)
    _ = (F.card : ℝ≥0∞) * ⨆ x ∈ E, μ (Metric.closedBall x r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
  have hcard0 : (F.card : ℝ≥0∞) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h1; exact not_le_of_gt zero_lt_one h1
  rw [← hcard_eq]
  calc (F.card : ℝ≥0∞)⁻¹ = (F.card : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (F.card : ℝ≥0∞)⁻¹ * ((F.card : ℝ≥0∞) * ⨆ x ∈ E, μ (Metric.closedBall x r)) :=
      mul_le_mul_of_nonneg_left h1 zero_le
    _ = ⨆ x ∈ E, μ (Metric.closedBall x r) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top F.card), one_mul]

/-- Half-radius minimax lower bound: for every $r \ge 0$,
$N_{r/2}(E)^{-1} \le \inf_{\mu \in \mathcal{P}(E)} \sup_{x \in E} \mu(\overline{B}(x, r))$. -/
theorem inv_coveringNumber_half_le_iInf_iSup_measure_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) {r : ℝ} (hr : 0 ≤ r) :
    (Metric.coveringNumber (Real.toNNReal (r / 2)) E : ℝ≥0∞)⁻¹ ≤
      ⨅ μ ∈ probMeasuresOn E, ⨆ x ∈ E, μ (Metric.closedBall x r) :=
  (inv_coveringNumber_le_iInf_ballCorrelation E hr).trans
    (iInf₂_mono fun _ hμ ↦ ballCorrelation_le_iSup_measure_closedBall hμ r)

private lemma uniformFinsetMeasure_closedBall_le_of_isSeparated_two_mul {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {F : Finset X}
    {r : ℝ} (hr : 0 ≤ r) (hsep : Metric.IsSeparated (Real.toNNReal (2 * r) : ℝ≥0∞) (F : Set X))
    (x : X) :
    uniformFinsetMeasure F (Metric.closedBall x r) ≤ (F.card : ℝ≥0∞)⁻¹ := by
  rw [uniformFinsetMeasure_apply]
  have hsum_le : ∑ y ∈ F, Measure.dirac y (Metric.closedBall x r) ≤ 1 := by
    by_cases hex : ∃ y ∈ F, y ∈ Metric.closedBall x r
    · rcases hex with ⟨y₀, hy₀F, hy₀B⟩
      rw [Finset.sum_eq_single y₀]
      · exact (Measure.dirac_apply_of_mem hy₀B).le
      · intro y hyF hyy₀
        by_cases hyB : y ∈ Metric.closedBall x r
        · exfalso
          have hgt : (Real.toNNReal (2 * r) : ℝ≥0∞) < edist y y₀ := hsep hyF hy₀F hyy₀
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (2 * r) (by linarith),
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)] at hgt
          rw [Metric.mem_closedBall] at hyB hy₀B
          linarith [dist_triangle_right y y₀ x]
        · rw [Measure.dirac_apply]; simp [hyB]
      · intro hnot; exact absurd hy₀F hnot
    · push Not at hex
      rw [Finset.sum_eq_zero fun y hyF ↦ by rw [Measure.dirac_apply]; simp [hex y hyF]]
      exact zero_le_one
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum_le zero_le

/-- Sharp metric-space minimax upper bound: for every $r \ge 0$,
$\inf_{\mu \in \mathcal{P}(E)} \sup_{x \in E} \mu(\overline{B}(x, r)) \le P_{2r}(E)^{-1}$. -/
theorem iInf_iSup_measure_closedBall_le_inv_packingNumber {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) {r : ℝ} (hr : 0 ≤ r) :
    (⨅ μ ∈ probMeasuresOn E, ⨆ x ∈ E, μ (Metric.closedBall x r)) ≤
      (Metric.packingNumber (Real.toNNReal (2 * r)) E : ℝ≥0∞)⁻¹ :=
  le_inv_packingNumber_of_finset_bound fun _ hFne hFE hFsep ↦
    (iInf₂_le _ (uniformFinsetMeasure_mem_probMeasuresOn hFne hFE)).trans
      (iSup₂_le fun x _ ↦ uniformFinsetMeasure_closedBall_le_of_isSeparated_two_mul hr hFsep x)

end MetricSpaceBounds


/-! ### 3. Half-Open Diameter-$r$ Euclidean Lattice Cubes and $\asymp$ Equivalence -/


section EuclideanLatticeCubes

variable {d : ℕ}

/-- Half-open Euclidean lattice cube $\prod_{i=1}^d (j_i s, (j_i + 1) s]$ of side length
$s = r / \sqrt{d}$ (and diameter $r$ for $d \ge 1$) in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanLatticeCube (r : ℝ) (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d,
    x i ∈ Set.Ioc ((j i : ℝ) * (r / Real.sqrt d)) (((j i : ℝ) + 1) * (r / Real.sqrt d))}

theorem euclideanLatticeCube_def (r : ℝ) (j : Fin d → ℤ) :
    euclideanLatticeCube r j =
      {x | ∀ i : Fin d,
        x i ∈ Set.Ioc ((j i : ℝ) * (r / Real.sqrt d)) (((j i : ℝ) + 1) * (r / Real.sqrt d))} := rfl

@[simp, grind =] theorem mem_euclideanLatticeCube_iff {r : ℝ} {j : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanLatticeCube r j ↔
      ∀ i : Fin d,
        x i ∈ Set.Ioc ((j i : ℝ) * (r / Real.sqrt d)) (((j i : ℝ) + 1) * (r / Real.sqrt d)) :=
  Iff.rfl

/-- Every half-open Euclidean lattice cube is Borel measurable. -/
theorem measurableSet_euclideanLatticeCube (r : ℝ) (j : Fin d → ℤ) :
    MeasurableSet (euclideanLatticeCube (d := d) r j) := by
  have heq : euclideanLatticeCube r j = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹'
      Set.Ioc ((j i : ℝ) * (r / Real.sqrt d)) (((j i : ℝ) + 1) * (r / Real.sqrt d)) := by
    ext x; simp [euclideanLatticeCube_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable

/-- Distinct half-open Euclidean lattice cubes of side $r / \sqrt{d} > 0$ are pairwise disjoint. -/
theorem pairwiseDisjoint_euclideanLatticeCube (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    (Set.univ : Set (Fin d → ℤ)).PairwiseDisjoint (euclideanLatticeCube (d := d) r) := by
  have hs : 0 < r / Real.sqrt d := div_pos hr (Real.sqrt_pos.mpr (by exact_mod_cast hd))
  refine fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (funext fun i ↦ ?_)
  have hi1 : j₁ i < j₂ i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right ((hx₁ i).1.trans_le (hx₂ i).2) hs.le
  have hi2 : j₂ i < j₁ i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right ((hx₂ i).1.trans_le (hx₁ i).2) hs.le
  omega

/-- Half-open Euclidean lattice cubes of side $r / \sqrt{d} > 0$ partition $\mathbb{R}^d$. -/
theorem iUnion_euclideanLatticeCube_eq_univ (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    (⋃ j : Fin d → ℤ, euclideanLatticeCube (d := d) r j) = Set.univ := by
  have hs : 0 < r / Real.sqrt d := div_pos hr (Real.sqrt_pos.mpr (by exact_mod_cast hd))
  refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr
    ⟨fun i ↦ ⌈x i / (r / Real.sqrt d)⌉ - 1, fun i ↦ ?_⟩
  set s := r / Real.sqrt d
  set m : ℤ := ⌈x i / s⌉
  have h1 : (m : ℝ) - 1 < x i / s := by
    have : (m - 1 : ℤ) < ⌈x i / s⌉ := by omega
    exact_mod_cast Int.lt_ceil.mp this
  push_cast; rw [sub_add_cancel]
  exact ⟨(lt_div_iff₀ hs).mp h1, (div_le_iff₀ hs).mp (Int.le_ceil (x i / s))⟩

/-- Any two points in a half-open Euclidean lattice cube of side $r / \sqrt{d}$ lie at distance
at most $r$ ($d \ge 1$, $r \ge 0$). -/
theorem dist_le_of_mem_euclideanLatticeCube (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) {j : Fin d → ℤ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclideanLatticeCube r j)
    (hy : y ∈ euclideanLatticeCube r j) : dist x y ≤ r := by
  set s := r / Real.sqrt d
  have hcoord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ s ^ 2 := fun i ↦ by
    have habs : |x i - y i| ≤ s := abs_sub_le_iff.mpr
      ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hy i).2, (hx i).1]⟩
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [dist_eq_norm]
  refine le_of_sq_le_sq ?_ hr
  rw [EuclideanSpace.norm_sq_eq]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
      ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * (r ^ 2 / (Real.sqrt d) ^ 2) := by simp [s, div_pow]
    _ = r ^ 2 := by rw [Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']

/-- The number of half-open diameter-$r$ lattice cubes in $\mathbb{R}^d$ intersecting $E$. -/
noncomputable def latticeCubeCount (r : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℕ∞ :=
  {j : Fin d → ℤ | (euclideanLatticeCube r j ∩ E).Nonempty}.encard

theorem latticeCubeCount_def (r : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    latticeCubeCount r E = {j : Fin d → ℤ | (euclideanLatticeCube r j ∩ E).Nonempty}.encard := rfl

@[simp, grind =] theorem latticeCubeCount_empty (r : ℝ) :
    latticeCubeCount r (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [latticeCubeCount_def]

/-- The internal $r$-covering number of $E \subseteq \mathbb{R}^d$ ($d \ge 1$) is bounded above by
the diameter-$r$ lattice-cube count `latticeCubeCount r E`. -/
theorem coveringNumber_le_latticeCubeCount (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.coveringNumber (Real.toNNReal r) E ≤ latticeCubeCount r E := by
  classical
  let J : Set (Fin d → ℤ) := {j | (euclideanLatticeCube r j ∩ E).Nonempty}
  choose f hf using fun j : J ↦ j.2
  have hcov : Metric.IsCover (Real.toNNReal r) E (Set.range f) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hxE
    have hxU : x ∈ ⋃ j : Fin d → ℤ, euclideanLatticeCube (d := d) r j := by
      rw [iUnion_euclideanLatticeCube_eq_univ hd hr]; trivial
    rcases Set.mem_iUnion.mp hxU with ⟨j, hxj⟩
    let jJ : J := ⟨j, ⟨x, hxj, hxE⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨f jJ, Set.mem_range_self jJ, ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal r hr.le]
    exact dist_le_of_mem_euclideanLatticeCube hd hr.le hxj (hf jJ).1
  have henc : (Set.range f).encard ≤ J.encard := by
    have h2 : (Set.univ : Set J).encard = J.encard :=
      (Subtype.val_injective.injOn.encard_image).symm.trans (congrArg Set.encard (by simp))
    rw [← Set.image_univ]; exact (Set.encard_image_le f Set.univ).trans_eq h2
  exact (hcov.coveringNumber_le_encard (Set.range_subset_iff.mpr fun j ↦ (hf j).2)).trans henc

private lemma latticeCubeCount_closedBall_le (hd : 1 ≤ d) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    latticeCubeCount r (Metric.closedBall x (c * r)) ≤
      (((2 * ⌈c * Real.sqrt d⌉₊ + 2) ^ d : ℕ) : ℕ∞) := by
  set s := r / Real.sqrt d
  have hs_pos : 0 < s := div_pos hr (Real.sqrt_pos.mpr (by exact_mod_cast hd))
  have hcr_div : c * r / s = c * Real.sqrt d := by
    have hsq : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
    dsimp only [s]; field_simp [hr.ne', hsq]
  set M : ℕ := ⌈c * Real.sqrt d⌉₊
  have hM_ge : c * r / s ≤ (M : ℝ) := hcr_div.symm ▸ Nat.le_ceil _
  let k₀ : Fin d → ℤ := fun i ↦ ⌊x i / s⌋
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc (k₀ i - ((M : ℤ) + 1)) (k₀ i + (M : ℤ))
  have hsub : {j : Fin d → ℤ | (euclideanLatticeCube r j ∩ Metric.closedBall x (c * r)).Nonempty} ⊆
      (box : Set (Fin d → ℤ)) := by
    rintro j ⟨y, hycube, hyball⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    have hdist_i : |y i - x i| ≤ c * r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hyball
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x := y - x) i).trans hyball
    have hlo_y : (j i : ℝ) < y i / s := (lt_div_iff₀ hs_pos).mpr (hycube i).1
    have hhi_y : y i / s ≤ (j i : ℝ) + 1 := (div_le_iff₀ hs_pos).mpr (hycube i).2
    have hfl_le : (k₀ i : ℝ) ≤ x i / s := Int.floor_le (x i / s)
    have hfl_lt : x i / s < (k₀ i : ℝ) + 1 := Int.lt_floor_add_one (x i / s)
    have habs_div : |y i / s - x i / s| ≤ c * r / s := by
      rw [← sub_div, abs_div, abs_of_pos hs_pos]
      exact div_le_div_of_nonneg_right hdist_i hs_pos.le
    have hhi : j i < k₀ i + (M : ℤ) + 1 := by
      exact_mod_cast (by linarith [(abs_sub_le_iff.mp habs_div).1] :
        (j i : ℝ) < (k₀ i : ℝ) + (M : ℝ) + 1)
    have hlo : k₀ i - ((M : ℤ) + 1) ≤ j i := by
      exact_mod_cast (by linarith [(abs_sub_le_iff.mp habs_div).2] :
        (k₀ i : ℝ) - ((M : ℝ) + 1) ≤ (j i : ℝ))
    exact ⟨hlo, by omega⟩
  have hcard : box.card = (2 * M + 2) ^ d := by
    rw [Fintype.card_piFinset]
    have hlen : ∀ i : Fin d,
        (Finset.Icc (k₀ i - ((M : ℤ) + 1)) (k₀ i + (M : ℤ))).card = 2 * M + 2 := fun i ↦ by
      rw [Int.card_Icc]; omega
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [latticeCubeCount_def]
  exact (Set.encard_mono hsub).trans_eq (by rw [Set.encard_coe_eq_coe_finsetCard, hcard])

/-- Diameter-$r$ lattice-cube count comparison: for $d \ge 1$ and $c, r > 0$,
`latticeCubeCount r E ≤ (2 ⌈c √d⌉ + 2)^d * coveringNumber (c r) E`. -/
theorem latticeCubeCount_le_const_mul_coveringNumber (hd : 1 ≤ d) {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (E : Set (EuclideanSpace ℝ (Fin d))) :
    latticeCubeCount r E ≤
      (((2 * ⌈c * Real.sqrt d⌉₊ + 2) ^ d : ℕ) : ℕ∞) *
        Metric.coveringNumber (Real.toNNReal (c * r)) E := by
  let K : ℕ := (2 * ⌈c * Real.sqrt d⌉₊ + 2) ^ d
  let ε : ℝ≥0 := Real.toNNReal (c * r)
  have hε_coe : (ε : ℝ) = c * r := Real.coe_toNNReal _ (mul_pos hc hr).le
  by_cases htop : Metric.coveringNumber ε E = ⊤
  · change latticeCubeCount r E ≤ (K : ℕ∞) * Metric.coveringNumber ε E
    rw [htop, ENat.mul_top (by positivity)]; exact le_top
  let F : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Metric.finite_minimalCover (ε := ε) (A := E)).toFinset
  have hcard_eq : (F.card : ℕ∞) = Metric.coveringNumber ε E := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset,
      Metric.encard_minimalCover htop]
  have hsub : {j : Fin d → ℤ | (euclideanLatticeCube r j ∩ E).Nonempty} ⊆
      ⋃ x ∈ F, {j : Fin d → ℤ |
        (euclideanLatticeCube r j ∩ Metric.closedBall x (c * r)).Nonempty} := by
    rintro j ⟨y, hycube, hyE⟩
    rcases Set.mem_iUnion₂.mp
      (Metric.isCover_iff_subset_iUnion_closedBall.mp (Metric.isCover_minimalCover htop) hyE)
      with ⟨x, hx, hyx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hx, y, hycube, hε_coe ▸ hyx⟩
  calc latticeCubeCount r E
      ≤ (⋃ x ∈ F, {j : Fin d → ℤ |
          (euclideanLatticeCube r j ∩ Metric.closedBall x (c * r)).Nonempty}).encard :=
        Set.encard_mono hsub
    _ ≤ ∑ x ∈ F, latticeCubeCount r (Metric.closedBall x (c * r)) :=
        Finset.set_encard_biUnion_le F _
    _ ≤ ∑ _x ∈ F, (K : ℕ∞) := Finset.sum_le_sum fun x _ ↦ latticeCubeCount_closedBall_le hd hr hc x
    _ = (K : ℕ∞) * Metric.coveringNumber ε E := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hcard_eq]

end EuclideanLatticeCubes



section EuclideanAsymptoticEquivalence

/-- Half-open diameter-$r$ lattice-cube Cauchy--Schwarz lower bound on `EuclideanSpace ℝ (Fin d)`
($d \ge 1$, $r > 0$). -/
theorem inv_latticeCubeCount_le_iInf_ballCorrelation {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    (latticeCubeCount r E : ℝ≥0∞)⁻¹ ≤ ⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r := by
  by_cases htop : latticeCubeCount r E = ⊤
  · rw [htop, ENat.toENNReal_top, ENNReal.inv_top]; exact zero_le
  refine le_iInf₂ fun μ hμ ↦ ?_
  have hfin : {j : Fin d → ℤ | (euclideanLatticeCube r j ∩ E).Nonempty}.Finite :=
    Set.encard_ne_top_iff.mp htop
  let s : Finset (Fin d → ℤ) := hfin.toFinset
  have hcard_eq : (s.card : ℝ≥0∞) = (latticeCubeCount r E : ℝ≥0∞) := by
    have henc : (s.card : ℕ∞) = latticeCubeCount r E := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, latticeCubeCount_def]
    rw [← henc]; simp
  have hcov : E ⊆ ⋃ j ∈ s, euclideanLatticeCube r j := fun x hxE ↦ by
    have hxU : x ∈ ⋃ j : Fin d → ℤ, euclideanLatticeCube (d := d) r j := by
      rw [iUnion_euclideanLatticeCube_eq_univ hd hr]; trivial
    rcases Set.mem_iUnion.mp hxU with ⟨j, hxj⟩
    exact Set.mem_iUnion₂.mpr ⟨j, (Set.Finite.mem_toFinset _).mpr ⟨x, hxj, hxE⟩, hxj⟩
  rw [← hcard_eq]
  exact inv_card_le_ballCorrelation_of_disjoint_cover hμ
    (fun j _ ↦ measurableSet_euclideanLatticeCube r j)
    ((pairwiseDisjoint_euclideanLatticeCube hd hr).subset (Set.subset_univ _))
    hcov (fun j _ x hx y hy ↦ dist_le_of_mem_euclideanLatticeCube hd hr.le hy hx)

private lemma euclidean_coveringNumber_doubling (d : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (E : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ}, 0 < r →
      Metric.coveringNumber (Real.toNNReal r) E ≤
        (K : ℕ∞) * Metric.coveringNumber (Real.toNNReal (2 * r)) E := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun E r _ ↦ ?_⟩
    rcases E.eq_empty_or_nonempty with rfl | hEne
    · simp
    · have hed : Metric.ediam E ≤ 0 := Metric.ediam_le fun x _ y _ ↦ by
        rw [Subsingleton.elim x y, edist_self]
      rw [Metric.coveringNumber_eq_one_of_ediam_le hEne (hed.trans zero_le),
        Metric.coveringNumber_eq_one_of_ediam_le hEne (hed.trans zero_le)]; simp
  · refine ⟨(2 * ⌈(2 : ℝ) * Real.sqrt d⌉₊ + 2) ^ d, by positivity, fun E r hr ↦
      (coveringNumber_le_latticeCubeCount hd hr E).trans
        (latticeCubeCount_le_const_mul_coveringNumber hd hr two_pos E)⟩

/-- Euclidean $\asymp$ equivalence between reciprocal internal covering numbers and infimal ball
correlation integrals, with explicit positive constants depending only on $d$. -/
theorem exists_const_iInf_ballCorrelation_asymp_coveringNumber (d : ℕ) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (E : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ}, 0 < r →
        (c₁ : ℝ≥0∞) * (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ ≤
          (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) ∧
        (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) ≤
          (c₂ : ℝ≥0∞) * (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ := by
  obtain ⟨K, hK_pos, hdoub⟩ := euclidean_coveringNumber_doubling d
  refine ⟨(K : ℝ≥0)⁻¹, 1, inv_pos.mpr (Nat.cast_pos.mpr hK_pos), zero_lt_one, fun E r hr ↦ ?_⟩
  have hdoub' : Metric.coveringNumber (Real.toNNReal (r / 2)) E ≤
      (K : ℕ∞) * Metric.coveringNumber (Real.toNNReal r) E := by
    simpa [show (2 : ℝ) * (r / 2) = r by ring] using hdoub E (half_pos hr)
  refine ⟨?_, by
    rw [ENNReal.coe_one, one_mul]
    exact (iInf_ballCorrelation_le_inv_packingNumber E hr.le).trans
      (ENNReal.inv_le_inv.mpr (ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber _ E)))⟩
  have hinv : (((K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
      (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ ≤
      (Metric.coveringNumber (Real.toNNReal (r / 2)) E : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hK_pos.ne'), ENNReal.coe_natCast,
      ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hK_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top K))]
    exact ENNReal.inv_le_inv.mpr (by simpa [ENat.toENNReal_mul] using ENat.toENNReal_mono hdoub')
  exact hinv.trans (inv_coveringNumber_le_iInf_ballCorrelation E hr.le)

/-- Euclidean $\asymp$ equivalence between reciprocal internal covering numbers and the minimax
ball-mass functional $\inf_{\mu \in \mathcal{P}(E)} \sup_{x \in E} \mu(\overline{B}(x, r))$,
with explicit positive constants depending only on $d$. -/
theorem exists_const_iInf_iSup_measure_closedBall_asymp_coveringNumber (d : ℕ) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (E : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ}, 0 < r →
        (c₁ : ℝ≥0∞) * (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ ≤
          (⨅ μ ∈ probMeasuresOn E, ⨆ x ∈ E, μ (Metric.closedBall x r)) ∧
        (⨅ μ ∈ probMeasuresOn E, ⨆ x ∈ E, μ (Metric.closedBall x r)) ≤
          (c₂ : ℝ≥0∞) * (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ := by
  obtain ⟨K, hK_pos, hdoub⟩ := euclidean_coveringNumber_doubling d
  refine ⟨1, K, zero_lt_one, Nat.cast_pos.mpr hK_pos, fun E r hr ↦ ⟨by
    rw [ENNReal.coe_one, one_mul]; exact inv_coveringNumber_le_iInf_iSup_measure_closedBall E hr.le,
    ?_⟩⟩
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have hcov_le : Metric.coveringNumber (Real.toNNReal r) E ≤
      (K : ℕ∞) * Metric.packingNumber (Real.toNNReal (2 * r)) E :=
    (hdoub E hr).trans
      (mul_le_mul_of_nonneg_left (Metric.coveringNumber_le_packingNumber _ E) zero_le)
  refine (iInf_iSup_measure_closedBall_le_inv_packingNumber E hr.le).trans ?_
  have hinv : ((K : ℝ≥0∞) * (Metric.packingNumber (Real.toNNReal (2 * r)) E : ℝ≥0∞))⁻¹ ≤
      (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by simpa [ENat.toENNReal_mul] using ENat.toENNReal_mono hcov_le)
  rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl hKtop)] at hinv
  calc (Metric.packingNumber (Real.toNNReal (2 * r)) E : ℝ≥0∞)⁻¹
      = (K : ℝ≥0∞) * ((K : ℝ≥0∞)⁻¹ *
          (Metric.packingNumber (Real.toNNReal (2 * r)) E : ℝ≥0∞)⁻¹) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 hKtop, one_mul]
    _ ≤ ((K : ℝ≥0) : ℝ≥0∞) * (Metric.coveringNumber (Real.toNNReal r) E : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.coe_natCast]; exact mul_le_mul_of_nonneg_left hinv zero_le

end EuclideanAsymptoticEquivalence


/-! ### 4. Integral and Frostman-Type Box-Counting Characterizations -/


section BoxCountingCharacterizations

private lemma coveringNumber_ne_top_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : TotallyBounded E) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε E ≠ ⊤ := by
  obtain ⟨t, htE, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded hE (ε : ℝ) hε
  have hcov : Metric.IsCover ε E t := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    exact htcov.trans (Set.iUnion₂_mono fun y _ ↦ Metric.ball_subset_closedBall)
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr htfin) (hcov.coveringNumber_le_encard htE)

private lemma packingNumber_ne_top_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : TotallyBounded E) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε E ≠ ⊤ := by
  have hle : Metric.packingNumber ε E ≤ Metric.coveringNumber (ε / 2) E := calc
    Metric.packingNumber ε E = Metric.packingNumber (2 * (ε / 2)) E := by ring_nf
    _ ≤ Metric.externalCoveringNumber (ε / 2) E :=
      Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) E
    _ ≤ Metric.coveringNumber (ε / 2) E := Metric.externalCoveringNumber_le_coveringNumber _ E
  exact ne_top_of_le_ne_top (coveringNumber_ne_top_of_totallyBounded hE (half_pos hε)) hle

private lemma packingNumber_eq_top_of_not_isBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : ¬ Bornology.IsBounded E) {ε : ℝ≥0} :
    Metric.packingNumber ε E = ⊤ := by
  by_contra hne
  have hfin : (Metric.maximalSeparatedSet ε E).Finite :=
    Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hne).trans_ne hne)
  have hbdd : Bornology.IsBounded (⋃ x ∈ Metric.maximalSeparatedSet ε E,
      Metric.closedBall x (ε : ℝ)) :=
    (Bornology.isBounded_biUnion hfin).mpr fun _ _ ↦ Metric.isBounded_closedBall
  exact hE (hbdd.subset (Metric.isCover_iff_subset_iUnion_closedBall.mp
    (Metric.isCover_maximalSeparatedSet hne)))

private lemma boxDim_eq_scaleLogRatio_of_sandwiched {X : Type*} [MetricSpace X] [ProperSpace X]
    {E : Set X} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {F : ℝ → ℝ≥0∞}
    (h_lo : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (Metric.coveringNumber (Real.toNNReal (c₂ * r)) E : ℝ≥0∞)⁻¹ ≤ F r)
    (h_hi : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      F r ≤ (Metric.packingNumber (Real.toNNReal (c₁ * r)) E : ℝ≥0∞)⁻¹) :
    lowerBoxDim E = Filter.liminf (fun r ↦ scaleLogRatio (F r) r) (𝓝[>] 0) ∧
    upperBoxDim E = Filter.limsup (fun r ↦ scaleLogRatio (F r) r) (𝓝[>] 0) := by
  by_cases hbdd : Bornology.IsBounded E
  · rcases E.eq_empty_or_nonempty with rfl | hEne
    · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), scaleLogRatio (F r) r = 0 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        have htop : F r = ⊤ := top_unique (by simpa using h_lo r hr)
        rw [htop, scaleLogRatio_top]
      rw [lowerBoxDim_empty, upperBoxDim_empty, Filter.liminf_congr hev, Filter.limsup_congr hev,
        Filter.liminf_const, Filter.limsup_const]; exact ⟨rfl, rfl⟩
    · have htb : TotallyBounded E := hbdd.isCompact_closure.totallyBounded.subset subset_closure
      let N_lo : ℝ → ℕ := fun r ↦ (Metric.coveringNumber (Real.toNNReal (c₂ * r)) E).toNat
      let N_hi : ℝ → ℕ := fun r ↦ (Metric.packingNumber (Real.toNNReal (c₁ * r)) E).toNat
      have hN_lo_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          (N_lo r : ℕ∞) = Metric.coveringNumber (Real.toNNReal (c₂ * r)) E := fun r hr ↦
        ENat.natCast_toNat (coveringNumber_ne_top_of_totallyBounded htb
          (Real.toNNReal_pos.mpr (mul_pos hc₂ hr.1)))
      have hN_hi_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          (N_hi r : ℕ∞) = Metric.packingNumber (Real.toNNReal (c₁ * r)) E := fun r hr ↦
        ENat.natCast_toNat (packingNumber_ne_top_of_totallyBounded htb
          (Real.toNNReal_pos.mpr (mul_pos hc₁ hr.1)))
      have hsq_lo : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (Real.log (N_hi r : ℝ) / (-Real.log r)) ≤
            scaleLogRatio (F r) r := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        have hpos : 0 < N_hi r := by
          exact_mod_cast (show (0 : ℕ∞) < (N_hi r : ℕ∞) by
            rw [hN_hi_eq r hr, Metric.packingNumber_pos_iff]; exact hEne)
        rw [← scaleLogRatio_inv_natCast hpos r]
        have hcast : ((N_hi r : ℝ≥0∞)⁻¹) =
            (Metric.packingNumber (Real.toNNReal (c₁ * r)) E : ℝ≥0∞)⁻¹ := by
          rw [← hN_hi_eq r hr, ENat.toENNReal_coe]
        exact scaleLogRatio_anti_left (hcast ▸ h_hi r hr) hr.1 hr.2
      have hsq_hi : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          scaleLogRatio (F r) r ≤
            ENNReal.ofReal (Real.log (N_lo r : ℝ) / (-Real.log r)) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        have hpos : 0 < N_lo r := by
          exact_mod_cast (show (0 : ℕ∞) < (N_lo r : ℕ∞) by
            rw [hN_lo_eq r hr, Metric.coveringNumber_pos_iff]; exact hEne)
        rw [← scaleLogRatio_inv_natCast hpos r]
        have hcast : ((N_lo r : ℝ≥0∞)⁻¹) =
            (Metric.coveringNumber (Real.toNNReal (c₂ * r)) E : ℝ≥0∞)⁻¹ := by
          rw [← hN_lo_eq r hr, ENat.toENNReal_coe]
        exact scaleLogRatio_anti_left (hcast ▸ h_lo r hr) hr.1 hr.2
      have hlb_hi := lowerBoxDim_eq_liminf_log_div_neg_log hbdd hc₁ hc₁ zero_lt_one
        (fun r hr ↦ (hN_hi_eq r hr).symm ▸ Metric.coveringNumber_le_packingNumber _ E)
        (fun r hr ↦ (hN_hi_eq r hr).le)
      have hlb_lo := lowerBoxDim_eq_liminf_log_div_neg_log hbdd hc₂ hc₂ zero_lt_one
        (fun r hr ↦ (hN_lo_eq r hr).symm.le)
        (fun r hr ↦ (hN_lo_eq r hr).le.trans (Metric.coveringNumber_le_packingNumber _ E))
      have hub_hi := upperBoxDim_eq_limsup_log_div_neg_log hbdd hc₁ hc₁ zero_lt_one
        (fun r hr ↦ (hN_hi_eq r hr).symm ▸ Metric.coveringNumber_le_packingNumber _ E)
        (fun r hr ↦ (hN_hi_eq r hr).le)
      have hub_lo := upperBoxDim_eq_limsup_log_div_neg_log hbdd hc₂ hc₂ zero_lt_one
        (fun r hr ↦ (hN_lo_eq r hr).symm.le)
        (fun r hr ↦ (hN_lo_eq r hr).le.trans (Metric.coveringNumber_le_packingNumber _ E))
      exact ⟨le_antisymm (hlb_hi.le.trans (Filter.liminf_le_liminf hsq_lo))
          ((Filter.liminf_le_liminf hsq_hi).trans hlb_lo.symm.le),
        le_antisymm (hub_hi.le.trans (Filter.limsup_le_limsup hsq_lo))
          ((Filter.limsup_le_limsup hsq_hi).trans hub_lo.symm.le)⟩
  · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), scaleLogRatio (F r) r = ⊤ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have h0 : F r = 0 := le_antisymm
        ((h_hi r hr).trans_eq (by rw [packingNumber_eq_top_of_not_isBounded hbdd]; simp)) zero_le
      rw [h0, scaleLogRatio_zero]
    rw [lowerBoxDim_eq_top_of_not_isBounded hbdd, upperBoxDim_eq_top_of_not_isBounded hbdd,
      Filter.liminf_congr hev, Filter.limsup_congr hev, Filter.liminf_const, Filter.limsup_const]
    exact ⟨rfl, rfl⟩

/-- Integral characterization of lower box-counting dimension for every subset of a proper Borel
metric space (empty, bounded, or unbounded). -/
theorem lowerBoxDim_eq_liminf_iInf_ballCorrelation {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) :
    lowerBoxDim E = Filter.liminf
      (fun r ↦ scaleLogRatio
        (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) r) (𝓝[>] 0) :=
  (boxDim_eq_scaleLogRatio_of_sandwiched (c₁ := 1) (c₂ := 1 / 2) zero_lt_one (by norm_num)
    (fun r hr ↦ by simpa [one_div, inv_mul_eq_div] using
      inv_coveringNumber_le_iInf_ballCorrelation E hr.1.le)
    (fun r hr ↦ by simpa [one_mul] using
      iInf_ballCorrelation_le_inv_packingNumber E hr.1.le)).1

/-- Integral characterization of upper box-counting dimension for every subset of a proper Borel
metric space (empty, bounded, or unbounded). -/
theorem upperBoxDim_eq_limsup_iInf_ballCorrelation {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) :
    upperBoxDim E = Filter.limsup
      (fun r ↦ scaleLogRatio
        (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) r) (𝓝[>] 0) :=
  (boxDim_eq_scaleLogRatio_of_sandwiched (c₁ := 1) (c₂ := 1 / 2) zero_lt_one (by norm_num)
    (fun r hr ↦ by simpa [one_div, inv_mul_eq_div] using
      inv_coveringNumber_le_iInf_ballCorrelation E hr.1.le)
    (fun r hr ↦ by simpa [one_mul] using
      iInf_ballCorrelation_le_inv_packingNumber E hr.1.le)).2

private lemma scaleLogRatio_minimax_congr {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (E : Set X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      scaleLogRatio
          (⨅ μ ∈ probMeasuresOn E, ⨆ x ∈ E, μ (Metric.closedBall x r)) r =
        ⨆ μ ∈ probMeasuresOn E,
          ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [scaleLogRatio_iInf _ hr.1 hr.2]
  refine iSup_congr fun μ ↦ ?_
  rw [scaleLogRatio_iInf _ hr.1 hr.2]
  refine iSup_congr fun _ ↦ ?_
  rw [scaleLogRatio_iSup _ hr.1 hr.2]
  exact iInf_congr fun _ ↦ scaleLogRatio_iSup _ hr.1 hr.2

/-- Frostman-type minimax characterization of lower box-counting dimension for every subset of a
proper Borel metric space (empty, bounded, or unbounded). -/
theorem lowerBoxDim_eq_liminf_iSup_iInf_scaleLogRatio {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) :
    lowerBoxDim E = Filter.liminf
      (fun r ↦ ⨆ μ ∈ probMeasuresOn E,
        ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) := by
  rw [← Filter.liminf_congr (scaleLogRatio_minimax_congr E)]
  exact (boxDim_eq_scaleLogRatio_of_sandwiched (c₁ := 2) (c₂ := 1) two_pos zero_lt_one
    (fun r hr ↦ by simpa [one_mul] using
      inv_coveringNumber_le_iInf_iSup_measure_closedBall E hr.1.le)
    (fun r hr ↦
      iInf_iSup_measure_closedBall_le_inv_packingNumber E hr.1.le)).1

/-- Frostman-type minimax characterization of upper box-counting dimension for every subset of a
proper Borel metric space (empty, bounded, or unbounded). -/
theorem upperBoxDim_eq_limsup_iSup_iInf_scaleLogRatio {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) :
    upperBoxDim E = Filter.limsup
      (fun r ↦ ⨆ μ ∈ probMeasuresOn E,
        ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) := by
  rw [← Filter.limsup_congr (scaleLogRatio_minimax_congr E)]
  exact (boxDim_eq_scaleLogRatio_of_sandwiched (c₁ := 2) (c₂ := 1) two_pos zero_lt_one
    (fun r hr ↦ by simpa [one_mul] using
      inv_coveringNumber_le_iInf_iSup_measure_closedBall E hr.1.le)
    (fun r hr ↦
      iInf_iSup_measure_closedBall_le_inv_packingNumber E hr.1.le)).2

end BoxCountingCharacterizations

end Papers.arxiv_2505_21217
