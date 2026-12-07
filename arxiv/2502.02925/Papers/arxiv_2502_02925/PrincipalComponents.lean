module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02925.Defs
public import Papers.arxiv_2502_02925.KantorovichOptimization
import all Papers.arxiv_2502_02925.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Subspace PCA under Kantorovich Dominance (`arxiv:2502.02925`, Section 4.4)

Formalization of the subspace PCA portion of Section 4.4 of Joshua Zoen-Git Hiew, Tongseok Lim,
Brendan Pass, and Marcelo Cruz de Souza, *"Data denoising with self consistency, variance
maximization, and the Kantorovich dominance"* (`arXiv:2502.02925v2`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_02925.grassmannianSubspaces`,
  `Papers.arxiv_2502_02925.pcaFixedSubspaceDomain`,
  `Papers.arxiv_2502_02925.pcaSubspaceDomain`,
  `Papers.arxiv_2502_02925.orthogonalProjW2`:
  $m$-dimensional subspaces $V_m$, domains $\mathcal{D}_m^E$ and $\mathcal{D}_m$, and orthogonal
  projection pushforward ${p_E}_\# \nu$.
* `Papers.arxiv_2502_02925.relaxedOptSet_pcaFixedSubspaceDomain`,
  `Papers.arxiv_2502_02925.pcaSubspace_eq_orthogonalProjW2_of_mem_kdrOptSet`,
  `Papers.arxiv_2502_02925.mem_kdrOptSet_pcaSubspaceDomain_iff`: Lemma `PCAlemma` and equivalence
  with projected variance maximization.

## Source correspondence & errata

`KantorovichOrder-SIMODS-ver3.tex`, lines 1019–1035
(`arXiv:2502.02925v2`). Errata: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section SubspacePCA

/-- The family $V_m$ of $m$-dimensional linear subspaces of $\mathbb{R}^d$. -/
def grassmannianSubspaces (d m : ℕ) : Set (Submodule ℝ (Euc d)) := {E | Module.finrank ℝ E = m}

theorem grassmannianSubspaces_def (d m : ℕ) :
    grassmannianSubspaces d m = {E : Submodule ℝ (Euc d) | Module.finrank ℝ E = m} := by rfl

@[simp, grind =] theorem mem_grassmannianSubspaces_iff {d m : ℕ} {E : Submodule ℝ (Euc d)} :
    E ∈ grassmannianSubspaces d m ↔ Module.finrank ℝ E = m := by rfl

/-- Fixed-subspace centered domain $\mathcal{D}_m^E = \{\mu \in \mathcal{P}_{2,0}(\mathbb{R}^d)
\mid \mu(E) = 1\}$. -/
def pcaFixedSubspaceDomain {d : ℕ} (E : Submodule ℝ (Euc d)) : Set (W2Space d) :=
  {μ | isCentered μ ∧ isSupportedIn (E : Set (Euc d)) μ}

theorem pcaFixedSubspaceDomain_def {d : ℕ} (E : Submodule ℝ (Euc d)) :
    pcaFixedSubspaceDomain E = {μ | isCentered μ ∧ isSupportedIn (E : Set (Euc d)) μ} := by rfl

@[simp, grind =]
theorem mem_pcaFixedSubspaceDomain_iff {d : ℕ} {E : Submodule ℝ (Euc d)} {μ : W2Space d} :
    μ ∈ pcaFixedSubspaceDomain E ↔ isCentered μ ∧ isSupportedIn (E : Set (Euc d)) μ := by rfl

/-- Subspace PCA cone domain $\mathcal{D}_m = \{\mu \in \mathcal{P}_{2,0}(\mathbb{R}^d) \mid
\mu(E) = 1 \text{ for some } E \in V_m\}$. -/
def pcaSubspaceDomain (d m : ℕ) : Set (W2Space d) :=
  {μ | isCentered μ ∧ ∃ E ∈ grassmannianSubspaces d m, isSupportedIn (E : Set (Euc d)) μ}

theorem pcaSubspaceDomain_def (d m : ℕ) :
    pcaSubspaceDomain d m =
      {μ | isCentered μ ∧ ∃ E ∈ grassmannianSubspaces d m, isSupportedIn (E : Set (Euc d)) μ} :=
  by rfl

@[simp, grind =] theorem mem_pcaSubspaceDomain_iff {d m : ℕ} {μ : W2Space d} :
    μ ∈ pcaSubspaceDomain d m ↔
      isCentered μ ∧ ∃ E ∈ grassmannianSubspaces d m, isSupportedIn (E : Set (Euc d)) μ := by rfl

theorem pcaSubspaceDomain_eq_biUnion (d m : ℕ) :
    pcaSubspaceDomain d m = ⋃ E ∈ grassmannianSubspaces d m, pcaFixedSubspaceDomain E := by
  ext μ
  simp only [mem_pcaSubspaceDomain_iff, Set.mem_iUnion, mem_pcaFixedSubspaceDomain_iff]
  aesop

theorem grassmannianSubspaces_nonempty {d m : ℕ} (hmd : m ≤ d) :
    (grassmannianSubspaces d m).Nonempty := by
  have horth : Orthonormal ℝ
      (fun i : Fin m ↦ EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hmd i)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp _ (Fin.castLE_injective hmd)
  refine ⟨Submodule.span ℝ
    (Set.range fun i : Fin m ↦ EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hmd i)), ?_⟩
  rw [mem_grassmannianSubspaces_iff, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

theorem isCone_pcaSubspaceDomain (d m : ℕ) : IsCone (pcaSubspaceDomain d m) := by
  intro μ hμ c _hc
  obtain ⟨hcent, E, hE, hsupp⟩ := mem_pcaSubspaceDomain_iff.mp hμ
  refine mem_pcaSubspaceDomain_iff.mpr ⟨?_, E, hE, ?_⟩
  · rw [isCentered_iff, w2Mean_def, w2Measure_dilation, ProbabilityTheory.measureMean_map_smul,
      ← w2Mean_def, isCentered_iff.mp hcent, smul_zero]
  · rw [isSupportedIn_iff, w2Measure_dilation,
      Measure.map_apply (continuous_const_smul c).measurable
        E.isClosed_of_finiteDimensional.measurableSet]
    exact le_antisymm prob_le_one
      ((isSupportedIn_iff.mp hsupp).symm.trans_le (measure_mono fun x hx ↦ E.smul_mem c hx))

theorem diracW2_zero_mem_pcaSubspaceDomain {d m : ℕ} (hmd : m ≤ d) :
    diracW2 0 ∈ pcaSubspaceDomain d m := by
  obtain ⟨E, hE⟩ := grassmannianSubspaces_nonempty hmd
  refine mem_pcaSubspaceDomain_iff.mpr ⟨isCentered_diracW2_zero, E, hE, ?_⟩
  rw [isSupportedIn_iff, w2Measure_diracW2,
    Measure.dirac_apply' 0 E.isClosed_of_finiteDimensional.measurableSet,
    Set.indicator_of_mem (Submodule.zero_mem E), Pi.one_apply]

/-- Pushforward ${p_E}_\# \nu$ of $\nu \in \mathcal{P}_2(\mathbb{R}^d)$ under the orthogonal
projection $p_E : \mathbb{R}^d \to E \subseteq \mathbb{R}^d$. -/
def orthogonalProjW2 {d : ℕ} (E : Submodule ℝ (Euc d)) (ν : W2Space d) : W2Space d :=
  TauCeti.WassersteinSpace.map E.starProjection (fun _ ↦ measurable_edist_right)
    E.starProjection.continuous.measurable E.starProjection.lipschitzWith ν

theorem orthogonalProjW2_def {d : ℕ} (E : Submodule ℝ (Euc d)) (ν : W2Space d) :
    orthogonalProjW2 E ν =
      TauCeti.WassersteinSpace.map E.starProjection (fun _ ↦ measurable_edist_right)
        E.starProjection.continuous.measurable E.starProjection.lipschitzWith ν := by rfl

@[simp, grind =]
theorem w2Measure_orthogonalProjW2 {d : ℕ} (E : Submodule ℝ (Euc d)) (ν : W2Space d) :
    w2Measure (orthogonalProjW2 E ν) = (w2Measure ν).map E.starProjection := by
  rw [w2Measure_def, orthogonalProjW2_def]
  have h1 := congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_map (p := 2) E.starProjection (fun _ ↦ measurable_edist_right)
      E.starProjection.continuous.measurable E.starProjection.lipschitzWith ν)
  rwa [ProbabilityMeasure.toMeasure_map] at h1

theorem w2Mean_orthogonalProjW2 {d : ℕ} (E : Submodule ℝ (Euc d)) (ν : W2Space d) :
    w2Mean (orthogonalProjW2 E ν) = E.starProjection (w2Mean ν) := by
  rw [w2Mean_apply, w2Measure_orthogonalProjW2,
    integral_map (f := fun x : Euc d ↦ x) E.starProjection.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable]
  exact (E.starProjection.integral_comp_comm (w2Measure_integrable_id ν)).trans
    (by simp only [id_eq, ← w2Mean_apply])

theorem isCentered_orthogonalProjW2 {d : ℕ} (E : Submodule ℝ (Euc d)) {ν : W2Space d}
    (hν : isCentered ν) : isCentered (orthogonalProjW2 E ν) := by
  rw [isCentered_iff, w2Mean_orthogonalProjW2, isCentered_iff.mp hν, map_zero]

theorem isSupportedIn_orthogonalProjW2 {d : ℕ} (E : Submodule ℝ (Euc d)) (ν : W2Space d) :
    isSupportedIn (E : Set (Euc d)) (orthogonalProjW2 E ν) := by
  rw [isSupportedIn_iff, w2Measure_orthogonalProjW2,
    Measure.map_apply E.starProjection.continuous.measurable
      E.isClosed_of_finiteDimensional.measurableSet,
    show E.starProjection ⁻¹' (E : Set (Euc d)) = Set.univ from
      Set.eq_univ_of_forall fun y ↦ Submodule.starProjection_apply_mem E y,
    measure_univ]

theorem orthogonalProjW2_mem_pcaFixedSubspaceDomain {d : ℕ} (E : Submodule ℝ (Euc d))
    {ν : W2Space d} (hν : isCentered ν) : orthogonalProjW2 E ν ∈ pcaFixedSubspaceDomain E :=
  mem_pcaFixedSubspaceDomain_iff.mpr
    ⟨isCentered_orthogonalProjW2 E hν, isSupportedIn_orthogonalProjW2 E ν⟩

theorem orthogonalProjW2_mem_pcaSubspaceDomain {d m : ℕ} {E : Submodule ℝ (Euc d)}
    (hE : E ∈ grassmannianSubspaces d m) {ν : W2Space d} (hν : isCentered ν) :
    orthogonalProjW2 E ν ∈ pcaSubspaceDomain d m :=
  mem_pcaSubspaceDomain_iff.mpr
    ⟨isCentered_orthogonalProjW2 E hν, E, hE, isSupportedIn_orthogonalProjW2 E ν⟩

/-- Orthogonal decomposition of $\|x - y\|^2$ relative to a linear subspace $E$ for $x \in E$. -/
theorem norm_sub_sq_eq_starProjection_add {d : ℕ} (E : Submodule ℝ (Euc d)) {x : Euc d}
    (hx : x ∈ E) (y : Euc d) :
    ‖x - y‖ ^ 2 = ‖x - E.starProjection y‖ ^ 2 + ‖y - E.starProjection y‖ ^ 2 := by
  have horth : ⟪x - E.starProjection y, y - E.starProjection y⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero y (x - E.starProjection y)
      (E.sub_mem hx (Submodule.starProjection_apply_mem E y))
  rw [show x - y = (x - E.starProjection y) - (y - E.starProjection y) by abel, norm_sub_sq_real,
    horth, mul_zero, sub_zero]

/-- Pythagorean identity $\|y\|^2 = \|p_E(y)\|^2 + \|y - p_E(y)\|^2$. -/
theorem norm_sq_eq_starProjection_add {d : ℕ} (E : Submodule ℝ (Euc d)) (y : Euc d) :
    ‖y‖ ^ 2 = ‖E.starProjection y‖ ^ 2 + ‖y - E.starProjection y‖ ^ 2 := by
  simpa only [zero_sub, norm_neg] using
    norm_sub_sq_eq_starProjection_add E (Submodule.zero_mem E) y

/-- Integrability of the squared projection residual $\|y - p_E(y)\|^2$ under $\nu \in
\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem integrable_norm_sub_starProjection_sq {d : ℕ} (E : Submodule ℝ (Euc d))
    (ν : W2Space d) : Integrable (fun y : Euc d ↦ ‖y - E.starProjection y‖ ^ 2) (w2Measure ν) :=
  ((w2Measure_memLp_id ν).sub
    (E.starProjection.comp_memLp' (w2Measure_memLp_id ν))).integrable_norm_pow two_ne_zero

private lemma coupling_integral_pythagoras {d : ℕ} (E : Submodule ℝ (Euc d)) {μ ν : W2Space d}
    (hμE : isSupportedIn (E : Set (Euc d)) μ) {π : Measure (Euc d × Euc d)}
    (hπ : isCoupling π μ ν) :
    ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π =
      ∫ z : Euc d × Euc d, ‖z.1 - E.starProjection z.2‖ ^ 2 ∂π +
        ∫ y : Euc d, ‖y - E.starProjection y‖ ^ 2 ∂(w2Measure ν) := by
  have hπ' := isCoupling_iff.mp hπ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hae_μ : ∀ᵐ x ∂(w2Measure μ), x ∈ E := by
    rw [ae_iff]; exact (isSupportedIn_iff_compl_eq_zero
      E.isClosed_of_finiteDimensional.measurableSet).mp hμE
  have h1 : ∀ᵐ x ∂π.fst, x ∈ E := hπ'.fst_eq.symm ▸ hae_μ
  have hae_π : ∀ᵐ z : Euc d × Euc d ∂π, z.1 ∈ E := ae_of_ae_map measurable_fst.aemeasurable h1
  have hint1 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - E.starProjection z.2‖ ^ 2) π :=
    (((w2Measure_memLp_id μ).comp_measurePreserving hπ'.measurePreserving_fst).sub
      ((E.starProjection.comp_memLp' (w2Measure_memLp_id ν)).comp_measurePreserving
        hπ'.measurePreserving_snd)).integrable_norm_pow two_ne_zero
  have hint2_ν := integrable_norm_sub_starProjection_sq E ν
  rw [integral_congr_ae (hae_π.mono fun z hz ↦ norm_sub_sq_eq_starProjection_add E hz z.2),
    integral_add hint1 (hπ'.integrable_comp_snd hint2_ν),
    hπ'.integral_comp_snd hint2_ν.aestronglyMeasurable]

/-- Squared $\mathcal{W}_2$ distance between $\nu$ and its projection ${p_E}_\# \nu$. -/
theorem w2Sq_orthogonalProjW2_eq_integral {d : ℕ} (E : Submodule ℝ (Euc d)) (ν : W2Space d) :
    w2Sq (orthogonalProjW2 E ν) ν =
      ∫ y : Euc d, ‖y - E.starProjection y‖ ^ 2 ∂(w2Measure ν) := by
  refine le_antisymm ?_ ?_
  · let π₀ : Measure (Euc d × Euc d) :=
      (w2Measure ν).map (fun y : Euc d ↦ (E.starProjection y, y))
    have hπ₀' : TauCeti.IsCoupling π₀ (w2Measure (orthogonalProjW2 E ν)) (w2Measure ν) := by
      rw [w2Measure_orthogonalProjW2]
      exact TauCeti.isCoupling_map_prodMk_of_aemeasurable
        E.starProjection.continuous.measurable.aemeasurable aemeasurable_id rfl Measure.map_id
    have hπ₀ : isCoupling π₀ (orthogonalProjW2 E ν) ν := isCoupling_iff.mpr hπ₀'
    calc w2Sq (orthogonalProjW2 E ν) ν
        ≤ ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π₀ := w2Sq_le_integral hπ₀
      _ = ∫ y : Euc d, ‖E.starProjection y - y‖ ^ 2 ∂(w2Measure ν) :=
          integral_map (f := fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
            (E.starProjection.continuous.measurable.prodMk measurable_id).aemeasurable
            (integrable_norm_sq_coupling hπ₀).aestronglyMeasurable
      _ = ∫ y : Euc d, ‖y - E.starProjection y‖ ^ 2 ∂(w2Measure ν) :=
          integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [norm_sub_rev])
  · obtain ⟨π, hπ, hπeq⟩ := exists_optimal_coupling_w2Sq (orthogonalProjW2 E ν) ν
    rw [hπeq, coupling_integral_pythagoras E (isSupportedIn_orthogonalProjW2 E ν) hπ]
    linarith [integral_nonneg (μ := π) fun z : Euc d × Euc d ↦
      sq_nonneg ‖z.1 - E.starProjection z.2‖]

theorem w2SecondMoment_orthogonalProjW2_add_w2Sq {d : ℕ} (E : Submodule ℝ (Euc d))
    (ν : W2Space d) :
    w2SecondMoment (orthogonalProjW2 E ν) + w2Sq (orthogonalProjW2 E ν) ν = w2SecondMoment ν := by
  have hint_proj : Integrable (fun y : Euc d ↦ ‖E.starProjection y‖ ^ 2) (w2Measure ν) :=
    (E.starProjection.comp_memLp' (w2Measure_memLp_id ν)).integrable_norm_pow two_ne_zero
  rw [w2SecondMoment_apply (orthogonalProjW2 E ν), w2Measure_orthogonalProjW2,
    integral_map (f := fun x : Euc d ↦ ‖x‖ ^ 2)
      E.starProjection.continuous.measurable.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable,
    w2Sq_orthogonalProjW2_eq_integral,
    ← integral_add hint_proj (integrable_norm_sub_starProjection_sq E ν), w2SecondMoment_apply]
  exact integral_congr_ae (.of_forall fun y ↦ (norm_sq_eq_starProjection_add E y).symm)

/-- Among all measures in $\mathcal{P}_2(\mathbb{R}^d)$ supported in $E$, ${p_E}_\# \nu$ minimizes
$\mathcal{W}_2^2(\cdot, \nu)$. -/
theorem w2Sq_orthogonalProjW2_le_of_isSupportedIn {d : ℕ} {E : Submodule ℝ (Euc d)}
    {μ ν : W2Space d} (hμE : isSupportedIn (E : Set (Euc d)) μ) :
    w2Sq (orthogonalProjW2 E ν) ν ≤ w2Sq μ ν := by
  obtain ⟨π, hπ, hπeq⟩ := exists_optimal_coupling_w2Sq μ ν
  rw [hπeq, coupling_integral_pythagoras E hμE hπ, w2Sq_orthogonalProjW2_eq_integral]
  linarith [integral_nonneg (μ := π) fun z : Euc d × Euc d ↦
    sq_nonneg ‖z.1 - E.starProjection z.2‖]

/-- Uniqueness of the $\mathcal{W}_2^2$ projection onto $E$: if $\mu(E) = 1$ and
$\mathcal{W}_2^2(\mu, \nu) \le \mathcal{W}_2^2({p_E}_\# \nu, \nu)$, then $\mu = {p_E}_\# \nu$. -/
theorem eq_orthogonalProjW2_of_isSupportedIn_of_w2Sq_le {d : ℕ} {E : Submodule ℝ (Euc d)}
    {μ ν : W2Space d} (hμE : isSupportedIn (E : Set (Euc d)) μ)
    (hle : w2Sq μ ν ≤ w2Sq (orthogonalProjW2 E ν) ν) : μ = orthogonalProjW2 E ν := by
  obtain ⟨π, hπ, hπeq⟩ := exists_optimal_coupling_w2Sq μ ν
  have hπ' := isCoupling_iff.mp hπ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint1 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - E.starProjection z.2‖ ^ 2) π :=
    (((w2Measure_memLp_id μ).comp_measurePreserving hπ'.measurePreserving_fst).sub
      ((E.starProjection.comp_memLp' (w2Measure_memLp_id ν)).comp_measurePreserving
        hπ'.measurePreserving_snd)).integrable_norm_pow two_ne_zero
  have hint_zero : ∫ z : Euc d × Euc d, ‖z.1 - E.starProjection z.2‖ ^ 2 ∂π = 0 := by
    have hpyth := coupling_integral_pythagoras E hμE hπ
    rw [w2Sq_orthogonalProjW2_eq_integral, hπeq] at hle
    linarith [integral_nonneg (μ := π) fun z : Euc d × Euc d ↦
      sq_nonneg ‖z.1 - E.starProjection z.2‖]
  have hae_zero : (fun z : Euc d × Euc d ↦ ‖z.1 - E.starProjection z.2‖ ^ 2) =ᵐ[π] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint1).mp hint_zero
  have hae_eq : (fun z : Euc d × Euc d ↦ z.1) =ᵐ[π] fun z ↦ E.starProjection z.2 :=
    hae_zero.mono fun z hz ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  apply w2_ext
  calc w2Measure μ = π.map Prod.fst := hπ'.fst_eq.symm
    _ = π.map (fun z : Euc d × Euc d ↦ E.starProjection z.2) := Measure.map_congr hae_eq
    _ = (π.map Prod.snd).map E.starProjection :=
        (Measure.map_map E.starProjection.continuous.measurable measurable_snd).symm
    _ = w2Measure (orthogonalProjW2 E ν) := by
        rw [← Measure.snd, hπ'.snd_eq, w2Measure_orthogonalProjW2]

/-- For centered $\nu$, ${p_E}_\# \nu$ is the unique minimizer of $\min_{\mu \in \mathcal{D}_m^E}
\mathcal{W}_2^2(\mu, \nu)$ (Section 4.4, proof of Lemma `PCAlemma`). -/
theorem relaxedOptSet_pcaFixedSubspaceDomain {d : ℕ} (E : Submodule ℝ (Euc d)) {ν : W2Space d}
    (hν : isCentered ν) :
    relaxedOptSet (pcaFixedSubspaceDomain E) ν = {orthogonalProjW2 E ν} := by
  ext μ; rw [mem_relaxedOptSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hμD, hmin⟩ ↦ eq_orthogonalProjW2_of_isSupportedIn_of_w2Sq_le
      (mem_pcaFixedSubspaceDomain_iff.mp hμD).2
      (hmin _ (orthogonalProjW2_mem_pcaFixedSubspaceDomain E hν)),
    fun h ↦ h ▸ ⟨orthogonalProjW2_mem_pcaFixedSubspaceDomain E hν,
      fun _ hξ ↦ w2Sq_orthogonalProjW2_le_of_isSupportedIn
        (mem_pcaFixedSubspaceDomain_iff.mp hξ).2⟩⟩

theorem kdrOptSet_pcaSubspaceDomain_eq_relaxedOptSet {d m : ℕ} {ν : W2Space d}
    (hν : isCentered ν) :
    kdrOptSet (pcaSubspaceDomain d m) ν Set.univ = relaxedOptSet (pcaSubspaceDomain d m) ν :=
  kdrOptSet_eq_relaxedOptSet hν (isCone_pcaSubspaceDomain d m)
    (Or.inr fun _ h ↦ (mem_pcaSubspaceDomain_iff.mp h).1)

/-- **Subspace PCA under Kantorovich dominance** (Section 4.4, Lemma `PCAlemma`): any solution to
$\max_{\mu \in \mathcal{D}_m, \mu \preceq_{\mathrm{K}} \nu} \mathrm{Var}(\mu)$ for centered $\nu$
is the orthogonal projection ${p_E}_\# \nu$ onto some $m$-dimensional subspace $E \in V_m$. -/
theorem pcaSubspace_eq_orthogonalProjW2_of_mem_kdrOptSet {d m : ℕ} {ν μ : W2Space d}
    (hν : isCentered ν) (hμ : μ ∈ kdrOptSet (pcaSubspaceDomain d m) ν Set.univ) :
    ∃ E ∈ grassmannianSubspaces d m, μ = orthogonalProjW2 E ν := by
  rw [kdrOptSet_pcaSubspaceDomain_eq_relaxedOptSet hν, mem_relaxedOptSet_iff] at hμ
  obtain ⟨hμD, hmin⟩ := hμ
  obtain ⟨_, E, hE, hsupp⟩ := mem_pcaSubspaceDomain_iff.mp hμD
  exact ⟨E, hE, eq_orthogonalProjW2_of_isSupportedIn_of_w2Sq_le hsupp
    (hmin _ (orthogonalProjW2_mem_pcaSubspaceDomain hE hν))⟩

/-- Equivalence between solving the KDR variance maximization problem over $\mathcal{D}_m$ and
choosing an $m$-dimensional subspace $E \in V_m$ maximizing $\mathrm{Var}({p_E}_\# \nu)$
(Section 4.4, Lemma `PCAlemma` and principal-component discussion). -/
theorem mem_kdrOptSet_pcaSubspaceDomain_iff {d m : ℕ} {ν μ : W2Space d} (hν : isCentered ν) :
    μ ∈ kdrOptSet (pcaSubspaceDomain d m) ν Set.univ ↔
      ∃ E ∈ grassmannianSubspaces d m, μ = orthogonalProjW2 E ν ∧
        ∀ F ∈ grassmannianSubspaces d m,
          w2Variance (orthogonalProjW2 F ν) ≤ w2Variance (orthogonalProjW2 E ν) := by
  rw [kdrOptSet_pcaSubspaceDomain_eq_relaxedOptSet hν, mem_relaxedOptSet_iff]
  constructor
  · rintro ⟨hμD, hmin⟩
    obtain ⟨_, E, hE, hsupp⟩ := mem_pcaSubspaceDomain_iff.mp hμD
    have hμeq : μ = orthogonalProjW2 E ν :=
      eq_orthogonalProjW2_of_isSupportedIn_of_w2Sq_le hsupp
        (hmin _ (orthogonalProjW2_mem_pcaSubspaceDomain hE hν))
    refine ⟨E, hE, hμeq, fun F hF ↦ ?_⟩
    have hwle : w2Sq (orthogonalProjW2 E ν) ν ≤ w2Sq (orthogonalProjW2 F ν) ν :=
      hμeq ▸ hmin _ (orthogonalProjW2_mem_pcaSubspaceDomain hF hν)
    linarith [w2Variance_eq_secondMoment_of_centered (isCentered_orthogonalProjW2 E hν),
      w2Variance_eq_secondMoment_of_centered (isCentered_orthogonalProjW2 F hν),
      w2SecondMoment_orthogonalProjW2_add_w2Sq E ν,
      w2SecondMoment_orthogonalProjW2_add_w2Sq F ν]
  · rintro ⟨E, hE, rfl, hmax⟩
    refine ⟨orthogonalProjW2_mem_pcaSubspaceDomain hE hν, fun ξ hξ ↦ ?_⟩
    obtain ⟨_, F, hF, hξF⟩ := mem_pcaSubspaceDomain_iff.mp hξ
    have hwEF : w2Sq (orthogonalProjW2 E ν) ν ≤ w2Sq (orthogonalProjW2 F ν) ν := by
      linarith [hmax F hF,
        w2Variance_eq_secondMoment_of_centered (isCentered_orthogonalProjW2 E hν),
        w2Variance_eq_secondMoment_of_centered (isCentered_orthogonalProjW2 F hν),
        w2SecondMoment_orthogonalProjW2_add_w2Sq E ν,
        w2SecondMoment_orthogonalProjW2_add_w2Sq F ν]
    exact hwEF.trans (w2Sq_orthogonalProjW2_le_of_isSupportedIn hξF)

end SubspacePCA

end Papers.arxiv_2502_02925
