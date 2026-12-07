module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Vu, Konstantinos Slavakis, "Online
   reinforcement learning via sparse Gaussian mixture model Q-functions", arXiv:2509.14585 (v3),
   https://arxiv.org/abs/2509.14585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2509_14585.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Probability.Moments.Determinacy

/-!
# Universal Approximation in $L^2(\mathfrak{S} \times \mathfrak{A})$

This module formalizes the $L^2(\mathfrak{S} \times \mathfrak{A})$ membership and universal
approximation theory (Proposition 1) of Section II.B ("Sparse GMM-QFs") of
Minh Vu and Konstantinos Slavakis, *Online Reinforcement Learning via Sparse Gaussian Mixture Model
Q-Functions* (`arXiv:2509.14585v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14585.stateActionMeasure`,
  `Papers.arxiv_2509_14585.subtypeStateMeasure`, and
  `Papers.arxiv_2509_14585.subtypeStateActionMeasure`: Product state-action measures on
  $\mathbb{R}^{D_s} \times \mathfrak{A}$ (restricted to $\mathfrak{S}$) and on
  $\mathfrak{S} \times \mathfrak{A}$.
* `Papers.arxiv_2509_14585.exists_pos_le_mahalanobisQuad`: Uniform positive-definite quadratic
  coercivity for every $\boldsymbol{C} \in \mathbb{S}_{++}^{D_s}$.
* `Papers.arxiv_2509_14585.memLp_gaussianComponent_volume`,
  `Papers.arxiv_2509_14585.memLp_gaussianComponent_restrict`,
  `Papers.arxiv_2509_14585.memLp_evalSGMM`, and
  `Papers.arxiv_2509_14585.memLp_evalSGMMOn`: Unconditional
  $L^2(\mathfrak{S} \times \mathfrak{A})$ membership of Gaussian components and S-GMM-QFs.
* `Papers.arxiv_2509_14585.sgmmToLp`, `Papers.arxiv_2509_14585.sgmmOnToLp`,
  `Papers.arxiv_2509_14585.sgmmLpClass`, and `Papers.arxiv_2509_14585.sgmmSubtypeLpClass`:
  Canonical $L^2(\mathfrak{S} \times \mathfrak{A})$ embeddings and classes $\mathcal{Q}_K$.
* `Papers.arxiv_2509_14585.dense_iUnion_sgmmLpClass`,
  `Papers.arxiv_2509_14585.dense_iUnion_pnat_sgmmLpClass`,
  `Papers.arxiv_2509_14585.dense_iUnion_sgmmSubtypeLpClass`, and
  `Papers.arxiv_2509_14585.dense_iUnion_pnat_sgmmSubtypeLpClass`: Universal approximation
  theorems showing that $\bigcup_{K=1}^{\infty} \mathcal{Q}_K$ is dense in
  $L^2(\mathfrak{S} \times \mathfrak{A})$.

## Source correspondence

* Section II.B (`MV.tex`, lines 184–203): Equation (2) and Proposition 1, $L^2(\mathfrak{S}
  \times \mathfrak{A})$ membership and density of
  $\bigcup_{K=1}^{\infty} \mathcal{Q}_K$.
-/

public section

namespace Papers.arxiv_2509_14585

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Section II.B: State-Action Product Measures -/

/-- Product state-action measure $(\mathrm{volume}\rvert_{\mathfrak{S}}) \otimes \mathrm{count}$ on
$\mathbb{R}^{D_s} \times \mathfrak{A}$ restricted to $\mathfrak{S} \subseteq \mathbb{R}^{D_s}$. -/
noncomputable def stateActionMeasure {Ds : ℕ} (S : Set (StateVec Ds)) (A : Type*)
    [MeasurableSpace A] : Measure (StateVec Ds × A) :=
  (volume.restrict S).prod Measure.count

theorem stateActionMeasure_def {Ds : ℕ} (S : Set (StateVec Ds)) (A : Type*) [MeasurableSpace A] :
    stateActionMeasure S A = (volume.restrict S).prod Measure.count := by rfl

/-- Pullback Lebesgue measure $\mathrm{comap}(\mathrm{Subtype.val}, \mathrm{volume})$ on a state
subset $\mathfrak{S} \subseteq \mathbb{R}^{D_s}$. -/
noncomputable def subtypeStateMeasure {Ds : ℕ} (S : Set (StateVec Ds)) : Measure S :=
  Measure.comap Subtype.val volume

theorem subtypeStateMeasure_def {Ds : ℕ} (S : Set (StateVec Ds)) :
    subtypeStateMeasure S = Measure.comap Subtype.val volume := by rfl

/-- Product state-action measure on the subtype product $\mathfrak{S} \times \mathfrak{A}$. -/
noncomputable def subtypeStateActionMeasure {Ds : ℕ} (S : Set (StateVec Ds)) (A : Type*)
    [MeasurableSpace A] : Measure (S × A) :=
  (subtypeStateMeasure S).prod Measure.count

theorem subtypeStateActionMeasure_def {Ds : ℕ} (S : Set (StateVec Ds)) (A : Type*)
    [MeasurableSpace A] :
    subtypeStateActionMeasure S A = (subtypeStateMeasure S).prod Measure.count := by rfl

/-- Pushing forward `subtypeStateMeasure S` along $\mathfrak{S} \hookrightarrow \mathbb{R}^{D_s}$
is bounded above by $\mathrm{volume}\rvert_{\mathfrak{S}}$. -/
theorem map_subtypeStateMeasure_le_restrict {Ds : ℕ} (S : Set (StateVec Ds)) :
    (subtypeStateMeasure S).map Subtype.val ≤ volume.restrict S := by
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.map_apply measurable_subtype_coe hB, Measure.restrict_apply hB,
    subtypeStateMeasure_def]
  have hle : Measure.comap (Subtype.val : S → StateVec Ds) volume (Subtype.val ⁻¹' B) ≤
      volume (Subtype.val '' (Subtype.val ⁻¹' B : Set S)) :=
    Measure.comap_apply_le (Subtype.val : S → StateVec Ds) volume
      (measurable_subtype_coe hB).nullMeasurableSet
  rwa [image_preimage_eq_inter_range, Subtype.range_coe] at hle

/-- Pushing forward `subtypeStateMeasure S` along $\mathfrak{S} \hookrightarrow \mathbb{R}^{D_s}$
is bounded above by ambient $\mathrm{volume}$. -/
theorem map_subtypeStateMeasure_le_volume {Ds : ℕ} (S : Set (StateVec Ds)) :
    (subtypeStateMeasure S).map Subtype.val ≤ volume :=
  (map_subtypeStateMeasure_le_restrict S).trans Measure.restrict_le_self

/-- `subtypeStateMeasure S` is $\sigma$-finite for every
$\mathfrak{S} \subseteq \mathbb{R}^{D_s}$. -/
theorem sigmaFinite_subtypeStateMeasure {Ds : ℕ} (S : Set (StateVec Ds)) :
    SigmaFinite (subtypeStateMeasure S) :=
  ⟨⟨{ set := fun n ↦ Subtype.val ⁻¹' spanningSets (volume : Measure (StateVec Ds)) n
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun n ↦ by
        rw [← Measure.map_apply measurable_subtype_coe (measurableSet_spanningSets volume n)]
        exact ((map_subtypeStateMeasure_le_volume S) _).trans_lt
          (measure_spanningSets_lt_top volume n)
      spanning := by
        rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ] }⟩⟩

/-! ### Positive-Definite Coercivity and Isotropic Mahalanobis Form -/

/-- For $\boldsymbol{I}_{D_s} \in \mathbb{S}_{++}^{D_s}$, the Mahalanobis quadratic form reduces to
$\|\boldsymbol{s} - \boldsymbol{m}\|^2$. -/
@[simp]
theorem mahalanobisQuad_one {Ds : ℕ} (s m : StateVec Ds) :
    mahalanobisQuad s m (PDMatrix.one Ds) = ‖s - m‖ ^ 2 := by
  rw [mahalanobisQuad_def, PDMatrix.toMatrix_one, inv_one, Matrix.one_mulVec,
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- For $\boldsymbol{I}_{D_s} \in \mathbb{S}_{++}^{D_s}$, the Gaussian component is the isotropic
kernel $\exp(-\|\boldsymbol{s} - \boldsymbol{m}\|^2)$. -/
@[simp]
theorem gaussianComponent_one {Ds : ℕ} (m s : StateVec Ds) :
    gaussianComponent m (PDMatrix.one Ds) s = Real.exp (-‖s - m‖ ^ 2) := by
  simp [gaussianComponent_def]

private lemma dotProduct_inv_mulVec_smul {Ds : ℕ} (C : PDMatrix Ds) (a : ℝ) (v : StateVec Ds) :
    dotProduct (a • v).ofLp ((PDMatrix.toMatrix C)⁻¹ *ᵥ (a • v).ofLp) =
      a ^ 2 * dotProduct v.ofLp ((PDMatrix.toMatrix C)⁻¹ *ᵥ v.ofLp) := by
  change dotProduct (a • v.ofLp) ((PDMatrix.toMatrix C)⁻¹ *ᵥ (a • v.ofLp)) = _
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

private lemma continuous_dotProduct_mulVec {Ds : ℕ} (M : Matrix (Fin Ds) (Fin Ds) ℝ) :
    Continuous (fun v : StateVec Ds ↦ dotProduct v.ofLp (M *ᵥ v.ofLp)) := by
  simp only [dotProduct, mulVec]; fun_prop

/-- Uniform coercivity of $\boldsymbol{C}^{-1}$ for $\boldsymbol{C} \in \mathbb{S}_{++}^{D_s}$:
there exists $c > 0$ with $c \|\boldsymbol{v}\|^2 \le \boldsymbol{v}^{\intercal}\boldsymbol{C}^{-1}
\boldsymbol{v}$ for all $\boldsymbol{v} \in \mathbb{R}^{D_s}$. -/
theorem exists_pos_mul_norm_sq_le_dotProduct_inv_mulVec {Ds : ℕ} (C : PDMatrix Ds) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : StateVec Ds,
      c * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((PDMatrix.toMatrix C)⁻¹ *ᵥ v.ofLp) := by
  rcases isEmpty_or_nonempty (Fin Ds) with hE | hNE
  · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  · let q : StateVec Ds → ℝ := fun v ↦ dotProduct v.ofLp ((PDMatrix.toMatrix C)⁻¹ *ᵥ v.ofLp)
    let v₀ : StateVec Ds := WithLp.toLp 2 (fun _ : Fin Ds ↦ (1 : ℝ))
    have hv₀ : v₀ ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v₀] using congrArg (·.ofLp hNE.some) h0)
    have hne : (Metric.sphere (0 : StateVec Ds) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
    obtain ⟨u, hu_mem, hu_min⟩ := (isCompact_sphere (0 : StateVec Ds) 1).exists_isMinOn hne
      (continuous_dotProduct_mulVec (PDMatrix.toMatrix C)⁻¹).continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
    have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 := WithLp.ofLp_injective 2 h0; simp [hu0] at hu_norm
    refine ⟨q u, (PDMatrix.inv_posDef C).dotProduct_mulVec_pos hu_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [q, hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hmin : q u ≤ q (‖v‖⁻¹ • v) := hu_min (by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hv_pos.ne'])
      dsimp only [q] at hmin ⊢
      rw [dotProduct_inv_mulVec_smul] at hmin
      calc q u * ‖v‖ ^ 2
          ≤ ((‖v‖⁻¹) ^ 2 * dotProduct v.ofLp ((PDMatrix.toMatrix C)⁻¹ *ᵥ v.ofLp)) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
        _ = dotProduct v.ofLp ((PDMatrix.toMatrix C)⁻¹ *ᵥ v.ofLp) := by field_simp [hv_pos.ne']

/-- Uniform quadratic coercivity of the Mahalanobis form for every
$\boldsymbol{C} \in \mathbb{S}_{++}^{D_s}$. -/
theorem exists_pos_le_mahalanobisQuad {Ds : ℕ} (C : PDMatrix Ds) :
    ∃ c : ℝ, 0 < c ∧ ∀ s m : StateVec Ds, c * ‖s - m‖ ^ 2 ≤ mahalanobisQuad s m C := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_sq_le_dotProduct_inv_mulVec C
  exact ⟨c, hc, fun s m ↦ by rw [mahalanobisQuad_def]; exact hle (s - m)⟩

/-- Upper Gaussian decay bound $\mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}, \boldsymbol{C}) \le
\exp(-c \|\boldsymbol{s} - \boldsymbol{m}\|^2)$ with $c > 0$ depending only on $\boldsymbol{C}$. -/
theorem exists_pos_gaussianComponent_le_exp {Ds : ℕ} (C : PDMatrix Ds) :
    ∃ c : ℝ, 0 < c ∧ ∀ m s : StateVec Ds,
      gaussianComponent m C s ≤ Real.exp (-c * ‖s - m‖ ^ 2) := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_mahalanobisQuad C
  exact ⟨c, hc, fun m s ↦ by rw [gaussianComponent_def, Real.exp_le_exp]; linarith [hle s m]⟩

/-! ### Multivariate Gaussian Integrability and $L^2(\mathfrak{S} \times \mathfrak{A})$
Membership -/

/-- For $b > 0$ and $\boldsymbol{m} \in \mathbb{R}^{D_s}$, the isotropic Gaussian
$\boldsymbol{s} \mapsto \exp(-b \|\boldsymbol{s} - \boldsymbol{m}\|^2)$ is Lebesgue integrable. -/
theorem integrable_exp_neg_mul_norm_sub_sq {Ds : ℕ} {b : ℝ} (hb : 0 < b) (m : StateVec Ds) :
    Integrable (fun s : StateVec Ds ↦ Real.exp (-b * ‖s - m‖ ^ 2)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin Ds)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin Ds → ℝ)).measurableEmbedding]
  have hfun : ((fun s : StateVec Ds ↦ Real.exp (-b * ‖s - m‖ ^ 2)) ∘ WithLp.toLp 2) =
      fun x : Fin Ds → ℝ ↦ ∏ i : Fin Ds, Real.exp (-b * (x i - m.ofLp i) ^ 2) := by
    ext x
    change Real.exp (-b * ‖WithLp.toLp 2 x - m‖ ^ 2) = _
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Real.exp_sum]; rfl
  rw [hfun]
  exact Integrable.fintype_prod fun i ↦ (integrable_exp_neg_mul_sq hb).comp_sub_right (m.ofLp i)

/-- For $b > 0$ and $\boldsymbol{m} \in \mathbb{R}^{D_s}$, the isotropic Gaussian belongs to
$L^2(\mathbb{R}^{D_s}, \mathrm{volume})$. -/
theorem memLp_exp_neg_mul_norm_sub_sq_volume {Ds : ℕ} {b : ℝ} (hb : 0 < b) (m : StateVec Ds) :
    MemLp (fun s : StateVec Ds ↦ Real.exp (-b * ‖s - m‖ ^ 2)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun s : StateVec Ds ↦ Real.exp (-b * ‖s - m‖ ^ 2)) volume :=
    (by fun_prop : Continuous fun s : StateVec Ds ↦
      Real.exp (-b * ‖s - m‖ ^ 2)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun s : StateVec Ds ↦ (Real.exp (-b * ‖s - m‖ ^ 2)) ^ 2) =
      fun s : StateVec Ds ↦ Real.exp (-(2 * b) * ‖s - m‖ ^ 2) := by
    ext s; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]
  exact integrable_exp_neg_mul_norm_sub_sq (by positivity) m

/-- Every Gaussian component $\mathscr{G}(\cdot \mid \boldsymbol{m}, \boldsymbol{C})$ is Lebesgue
integrable over $\mathbb{R}^{D_s}$. -/
theorem integrable_gaussianComponent_volume {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) :
    Integrable (gaussianComponent m C) volume := by
  obtain ⟨c, hc, hle⟩ := exists_pos_gaussianComponent_le_exp C
  refine (integrable_exp_neg_mul_norm_sub_sq hc m).mono'
    (continuous_gaussianComponent m C).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gaussianComponent_pos m C s)]; exact hle m s

/-- Every Gaussian component is integrable with respect to
$\mathrm{volume}\rvert_{\mathfrak{S}}$. -/
theorem integrable_gaussianComponent_restrict {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (S : Set (StateVec Ds)) : Integrable (gaussianComponent m C) (volume.restrict S) :=
  (integrable_gaussianComponent_volume m C).restrict

/-- Every Gaussian component belongs to $L^2(\mathbb{R}^{D_s}, \mathrm{volume})$. -/
theorem memLp_gaussianComponent_volume {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) :
    MemLp (gaussianComponent m C) 2 volume := by
  obtain ⟨c, hc, hle⟩ := exists_pos_gaussianComponent_le_exp C
  refine (memLp_exp_neg_mul_norm_sub_sq_volume hc m).mono'
    (continuous_gaussianComponent m C).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gaussianComponent_pos m C s)]; exact hle m s

/-- Every Gaussian component belongs to $L^2(\mathfrak{S}, \mathrm{volume}\rvert_{\mathfrak{S}})$
for any (possibly unbounded) $\mathfrak{S} \subseteq \mathbb{R}^{D_s}$. -/
theorem memLp_gaussianComponent_restrict {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (S : Set (StateVec Ds)) : MemLp (gaussianComponent m C) 2 (volume.restrict S) :=
  (memLp_gaussianComponent_volume m C).restrict S

/-- Pullback of `memLp_gaussianComponent_volume` along any measurable map
$\varphi \colon X \to \mathbb{R}^{D_s}$ with $\mu \circ \varphi^{-1} \le \mathrm{volume}$. -/
theorem memLp_gaussianComponent_comp {Ds : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → StateVec Ds} (hφ : Measurable φ) (hμ : μ.map φ ≤ volume)
    (m : StateVec Ds) (C : PDMatrix Ds) :
    MemLp (fun x : X ↦ gaussianComponent m C (φ x)) 2 μ := by
  have hmap : MemLp (gaussianComponent m C) 2 (μ.map φ) :=
    (memLp_gaussianComponent_volume m C).mono_measure hμ
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable hφ.aemeasurable).mp hmap

/-- Restricted Gaussian components belong to
$L^2(\mathfrak{S}, \mathrm{subtypeStateMeasure}\,\mathfrak{S})$. -/
theorem memLp_gaussianComponent_subtype {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (S : Set (StateVec Ds)) :
    MemLp (fun s : S ↦ gaussianComponent m C s.1) 2 (subtypeStateMeasure S) :=
  memLp_gaussianComponent_comp measurable_subtype_coe (map_subtypeStateMeasure_le_volume S) m C

/-- Pullback $L^2(\mu \otimes \mathrm{count})$ membership for any S-GMM-QF evaluated along a
measurable map $\varphi \colon X \to \mathbb{R}^{D_s}$ with $\mu \circ \varphi^{-1} \le
\mathrm{volume}$. -/
theorem memLp_evalSGMM_comp {Ds K J : ℕ} {X A : Type*} [MeasurableSpace X]
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {μ : Measure X} {φ : X → StateVec Ds} (hφ : Measurable φ) (hμ : μ.map φ ≤ volume)
    (Ω : SGMMParams Ds K J A) :
    MemLp (fun xa : X × A ↦ evalSGMM Ω (φ xa.1) xa.2) 2 (μ.prod Measure.count) := by
  let _ : Fintype A := Fintype.ofFinite A
  have hsum : (fun xa : X × A ↦ evalSGMM Ω (φ xa.1) xa.2) =
      ∑ k : Fin K, fun xa : X × A ↦
        (∏ j : Fin J, Ω.upsilon j k xa.2) * gaussianComponent (Ω.means k) (Ω.covs k) (φ xa.1) := by
    ext xa; simp [evalSGMM_def]
  rw [hsum]
  refine memLp_finsetSum' _ fun k _ ↦ ?_
  have hg := (memLp_gaussianComponent_comp hφ hμ (Ω.means k) (Ω.covs k)).comp_fst
    (Measure.count : Measure A)
  have hmeas_w : Measurable (fun xa : X × A ↦ ∏ j : Fin J, Ω.upsilon j k xa.2) :=
    (Measurable.of_discrete (f := fun a : A ↦ ∏ j : Fin J, Ω.upsilon j k a)).comp measurable_snd
  refine (hg.const_mul (∑ a : A, |∏ j : Fin J, Ω.upsilon j k a|)).mono'
    (hmeas_w.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun xa ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianComponent_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun a _ ↦ abs_nonneg (∏ j : Fin J, Ω.upsilon j k a))
      (Finset.mem_univ xa.2))
    (gaussianComponent_nonneg _ _ _)

section LpEmbeddings

variable {Ds K J : ℕ} {A : Type*} [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Every S-GMM-QF $Q_{\boldsymbol{\Omega}}$ belongs to
$L^2(\mathfrak{S} \times \mathfrak{A}, \mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
theorem memLp_evalSGMM (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    MemLp (Function.uncurry (evalSGMM Ω)) 2 (stateActionMeasure S A) := by
  rw [stateActionMeasure_def]
  have hmap : (volume.restrict S).map (id : StateVec Ds → StateVec Ds) ≤ volume := by
    rw [Measure.map_id]; exact Measure.restrict_le_self
  exact memLp_evalSGMM_comp (φ := id) measurable_id hmap Ω

/-- Every restricted S-GMM-QF `evalSGMMOn S Ω` belongs to
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{subtypeStateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
theorem memLp_evalSGMMOn (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    MemLp (evalSGMMOn S Ω) 2 (subtypeStateActionMeasure S A) := by
  have hfun : evalSGMMOn S Ω = fun xa : S × A ↦ evalSGMM Ω xa.1.1 xa.2 :=
    funext (evalSGMMOn_apply S Ω)
  rw [subtypeStateActionMeasure_def, hfun]
  exact memLp_evalSGMM_comp measurable_subtype_coe (map_subtypeStateMeasure_le_volume S) Ω

/-- Canonical embedding of $Q_{\boldsymbol{\Omega}}$ into
$L^2(\mathfrak{S} \times \mathfrak{A}, \mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
noncomputable def sgmmToLp (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    Lp ℝ 2 (stateActionMeasure S A) :=
  (memLp_evalSGMM S Ω).toLp (Function.uncurry (evalSGMM Ω))

theorem sgmmToLp_def (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    sgmmToLp S Ω = (memLp_evalSGMM S Ω).toLp (Function.uncurry (evalSGMM Ω)) := by rfl

theorem coeFn_sgmmToLp (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    ⇑(sgmmToLp S Ω) =ᵐ[stateActionMeasure S A] Function.uncurry (evalSGMM Ω) :=
  (memLp_evalSGMM S Ω).coeFn_toLp

/-- Canonical embedding of `evalSGMMOn S Ω` into
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{subtypeStateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
noncomputable def sgmmOnToLp (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    Lp ℝ 2 (subtypeStateActionMeasure S A) :=
  (memLp_evalSGMMOn S Ω).toLp (evalSGMMOn S Ω)

theorem sgmmOnToLp_def (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    sgmmOnToLp S Ω = (memLp_evalSGMMOn S Ω).toLp (evalSGMMOn S Ω) := by rfl

theorem coeFn_sgmmOnToLp (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    ⇑(sgmmOnToLp S Ω) =ᵐ[subtypeStateActionMeasure S A] evalSGMMOn S Ω :=
  (memLp_evalSGMMOn S Ω).coeFn_toLp

end LpEmbeddings

/-- Functional class $\mathcal{Q}_K \subset
L^2(\mathfrak{S} \times \mathfrak{A}, \mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
noncomputable def sgmmLpClass {Ds : ℕ} (S : Set (StateVec Ds)) (K J : ℕ) (A : Type*)
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Set (Lp ℝ 2 (stateActionMeasure S A)) :=
  Set.range (sgmmToLp S (K := K) (J := J) (A := A))

theorem sgmmLpClass_def {Ds : ℕ} (S : Set (StateVec Ds)) (K J : ℕ) (A : Type*)
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    sgmmLpClass S K J A = Set.range (sgmmToLp S (K := K) (J := J) (A := A)) := by rfl

@[simp]
theorem mem_sgmmLpClass_iff {Ds : ℕ} {S : Set (StateVec Ds)} {K J : ℕ} {A : Type*}
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {Q : Lp ℝ 2 (stateActionMeasure S A)} :
    Q ∈ sgmmLpClass S K J A ↔ ∃ Ω : SGMMParams Ds K J A, sgmmToLp S Ω = Q := by rfl

/-- Functional class $\mathcal{Q}_K \subset
L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{subtypeStateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
noncomputable def sgmmSubtypeLpClass {Ds : ℕ} (S : Set (StateVec Ds)) (K J : ℕ) (A : Type*)
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Set (Lp ℝ 2 (subtypeStateActionMeasure S A)) :=
  Set.range (sgmmOnToLp S (K := K) (J := J) (A := A))

theorem sgmmSubtypeLpClass_def {Ds : ℕ} (S : Set (StateVec Ds)) (K J : ℕ) (A : Type*)
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    sgmmSubtypeLpClass S K J A = Set.range (sgmmOnToLp S (K := K) (J := J) (A := A)) := by rfl

@[simp]
theorem mem_sgmmSubtypeLpClass_iff {Ds : ℕ} {S : Set (StateVec Ds)} {K J : ℕ} {A : Type*}
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {Q : Lp ℝ 2 (subtypeStateActionMeasure S A)} :
    Q ∈ sgmmSubtypeLpClass S K J A ↔ ∃ Ω : SGMMParams Ds K J A, sgmmOnToLp S Ω = Q := by rfl

/-! ### Algebraic Closure Operations on S-GMM-QFs and Single-Component Isotropic Atoms -/

/-- Zero-weight S-GMM parameter tuple in $\mathfrak{M}_K$. -/
def zeroSGMMParams (Ds K J : ℕ) (A : Type*) : SGMMParams Ds K J A where
  upsilon := 0; means := 0; covs := fun _ ↦ PDMatrix.one Ds

@[simp]
theorem evalSGMM_zeroSGMMParams {Ds K J : ℕ} {A : Type*} (hJ : 0 < J) (s : StateVec Ds) (a : A) :
    evalSGMM (zeroSGMMParams Ds K J A) s a = 0 :=
  evalSGMM_zero_upsilon hJ 0 (fun _ ↦ PDMatrix.one Ds) s a

/-- Scaling an S-GMM parameter tuple by $c \in \mathbb{R}$ via its first Hadamard factor. -/
def scaleSGMMParams {Ds K J : ℕ} {A : Type*} (hJ : 0 < J) (c : ℝ)
    (Ω : SGMMParams Ds K J A) : SGMMParams Ds K J A where
  upsilon j k a := if j = ⟨0, hJ⟩ then c * Ω.upsilon j k a else Ω.upsilon j k a
  means := Ω.means; covs := Ω.covs

@[simp]
theorem evalSGMM_scaleSGMMParams {Ds K J : ℕ} {A : Type*} (hJ : 0 < J) (c : ℝ)
    (Ω : SGMMParams Ds K J A) (s : StateVec Ds) (a : A) :
    evalSGMM (scaleSGMMParams hJ c Ω) s a = c * evalSGMM Ω s a := by
  rw [evalSGMM_def, evalSGMM_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let j₀ : Fin J := ⟨0, hJ⟩
  have hprod : (∏ j : Fin J, (scaleSGMMParams hJ c Ω).upsilon j k a) =
      c * ∏ j : Fin J, Ω.upsilon j k a := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Ω.upsilon j k a) (Finset.mem_univ j₀)]
    change (if j₀ = j₀ then c * Ω.upsilon j₀ k a else Ω.upsilon j₀ k a) *
        ∏ j ∈ Finset.univ.erase j₀,
          (if j = j₀ then c * Ω.upsilon j k a else Ω.upsilon j k a) = _
    simp only [↓reduceIte, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  change (∏ j : Fin J, (scaleSGMMParams hJ c Ω).upsilon j k a) *
      gaussianComponent (Ω.means k) (Ω.covs k) s = _
  rw [hprod, mul_assoc]

/-- Concatenation of $K_1$- and $K_2$-component S-GMM parameter tuples. -/
def appendSGMMParams {Ds K₁ K₂ J : ℕ} {A : Type*}
    (Ω₁ : SGMMParams Ds K₁ J A) (Ω₂ : SGMMParams Ds K₂ J A) :
    SGMMParams Ds (K₁ + K₂) J A where
  upsilon j := Fin.addCases (Ω₁.upsilon j) (Ω₂.upsilon j)
  means := Fin.addCases Ω₁.means Ω₂.means
  covs := Fin.addCases Ω₁.covs Ω₂.covs

@[simp]
theorem evalSGMM_appendSGMMParams {Ds K₁ K₂ J : ℕ} {A : Type*}
    (Ω₁ : SGMMParams Ds K₁ J A) (Ω₂ : SGMMParams Ds K₂ J A) (s : StateVec Ds) (a : A) :
    evalSGMM (appendSGMMParams Ω₁ Ω₂) s a = evalSGMM Ω₁ s a + evalSGMM Ω₂ s a := by
  rw [evalSGMM_def, evalSGMM_def, evalSGMM_def, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    change (∏ j : Fin J, Fin.addCases (Ω₁.upsilon j) (Ω₂.upsilon j) (Fin.castAdd K₂ k₁) a) *
      gaussianComponent (Fin.addCases Ω₁.means Ω₂.means (Fin.castAdd K₂ k₁))
        (Fin.addCases Ω₁.covs Ω₂.covs (Fin.castAdd K₂ k₁)) s = _
    simp only [Fin.addCases_left]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ congrFun (Fin.addCases_left k₁) a
  · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    change (∏ j : Fin J, Fin.addCases (Ω₁.upsilon j) (Ω₂.upsilon j) (Fin.natAdd K₁ k₂) a) *
      gaussianComponent (Fin.addCases Ω₁.means Ω₂.means (Fin.natAdd K₁ k₂))
        (Fin.addCases Ω₁.covs Ω₂.covs (Fin.natAdd K₁ k₂)) s = _
    simp only [Fin.addCases_right]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ congrFun (Fin.addCases_right k₂) a

/-- Single-component isotropic S-GMM parameter tuple centered at $\boldsymbol{m}$ with covariance
$\boldsymbol{I}_{D_s}$ and unit weight isolated on action $a_0 \in \mathfrak{A}$. -/
def singleGaussianSGMMParams (Ds J : ℕ) (A : Type*) [DecidableEq A]
    (m : StateVec Ds) (a₀ : A) : SGMMParams Ds 1 J A where
  upsilon j _ a := if j.1 = 0 then (if a = a₀ then 1 else 0) else 1
  means _ := m; covs _ := PDMatrix.one Ds

@[simp]
theorem evalSGMM_singleGaussianSGMMParams {Ds J : ℕ} {A : Type*} [DecidableEq A]
    (hJ : 0 < J) (m : StateVec Ds) (a₀ : A) (s : StateVec Ds) (a : A) :
    evalSGMM (singleGaussianSGMMParams Ds J A m a₀) s a =
      (if a = a₀ then 1 else 0) * Real.exp (-‖s - m‖ ^ 2) := by
  rw [evalSGMM_def, Fin.sum_univ_one]
  change (∏ j : Fin J, (if j.1 = 0 then (if a = a₀ then (1 : ℝ) else 0) else 1)) *
      gaussianComponent m (PDMatrix.one Ds) s = _
  rw [gaussianComponent_one]; congr 1
  let j₀ : Fin J := ⟨0, hJ⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
  have hrest : (∏ j ∈ Finset.univ.erase j₀,
      (if j.1 = 0 then (if a = a₀ then (1 : ℝ) else 0) else 1)) = 1 :=
    Finset.prod_eq_one fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj (Fin.ext h))
  rw [hrest, mul_one]

/-! ### Proposition 1: Universal Approximation in
$L^2(\mathfrak{S} \times \mathfrak{A})$ -/

section LpAlgebra

variable {Ds K K₁ K₂ J : ℕ} {A : Type*} [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

@[simp]
theorem sgmmToLp_zeroSGMMParams (hJ : 0 < J) (S : Set (StateVec Ds)) :
    sgmmToLp S (zeroSGMMParams Ds K J A) = 0 := by
  rw [sgmmToLp_def, ← MemLp.toLp_zero]
  exact MemLp.toLp_congr (memLp_evalSGMM S _) MemLp.zero
    (ae_of_all _ fun sa ↦ evalSGMM_zeroSGMMParams hJ sa.1 sa.2)

@[simp]
theorem sgmmToLp_scaleSGMMParams (hJ : 0 < J) (S : Set (StateVec Ds)) (c : ℝ)
    (Ω : SGMMParams Ds K J A) : sgmmToLp S (scaleSGMMParams hJ c Ω) = c • sgmmToLp S Ω := by
  rw [sgmmToLp_def, sgmmToLp_def, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun sa ↦ by simp [Function.uncurry])

@[simp]
theorem sgmmToLp_appendSGMMParams (S : Set (StateVec Ds))
    (Ω₁ : SGMMParams Ds K₁ J A) (Ω₂ : SGMMParams Ds K₂ J A) :
    sgmmToLp S (appendSGMMParams Ω₁ Ω₂) = sgmmToLp S Ω₁ + sgmmToLp S Ω₂ := by
  rw [sgmmToLp_def, sgmmToLp_def, sgmmToLp_def, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun sa ↦ by simp [Function.uncurry])

@[simp]
theorem sgmmOnToLp_zeroSGMMParams (hJ : 0 < J) (S : Set (StateVec Ds)) :
    sgmmOnToLp S (zeroSGMMParams Ds K J A) = 0 := by
  rw [sgmmOnToLp_def, ← MemLp.toLp_zero]
  exact MemLp.toLp_congr (memLp_evalSGMMOn S _) MemLp.zero
    (ae_of_all _ fun sa ↦ by simp [evalSGMMOn_apply, evalSGMM_zeroSGMMParams hJ])

@[simp]
theorem sgmmOnToLp_scaleSGMMParams (hJ : 0 < J) (S : Set (StateVec Ds)) (c : ℝ)
    (Ω : SGMMParams Ds K J A) : sgmmOnToLp S (scaleSGMMParams hJ c Ω) = c • sgmmOnToLp S Ω := by
  rw [sgmmOnToLp_def, sgmmOnToLp_def, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun sa ↦ by simp)

@[simp]
theorem sgmmOnToLp_appendSGMMParams (S : Set (StateVec Ds))
    (Ω₁ : SGMMParams Ds K₁ J A) (Ω₂ : SGMMParams Ds K₂ J A) :
    sgmmOnToLp S (appendSGMMParams Ω₁ Ω₂) = sgmmOnToLp S Ω₁ + sgmmOnToLp S Ω₂ := by
  rw [sgmmOnToLp_def, sgmmOnToLp_def, sgmmOnToLp_def, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun sa ↦ by simp)

end LpAlgebra

/-- The union $\bigcup_{K=1}^\infty \mathcal{Q}_K$ in
$L^2(\mathfrak{S} \times \mathfrak{A}, \mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$
bundled as an $\mathbb{R}$-linear submodule for $J \ge 1$. -/
noncomputable def sgmmUnionSubmodule {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Submodule ℝ (Lp ℝ 2 (stateActionMeasure S A)) where
  carrier := ⋃ (K : ℕ) (_ : 0 < K), sgmmLpClass S K J A
  zero_mem' := by
    simp only [Set.mem_iUnion, mem_sgmmLpClass_iff]
    exact ⟨1, Nat.one_pos, zeroSGMMParams Ds 1 J A, sgmmToLp_zeroSGMMParams hJ S⟩
  add_mem' := by
    rintro _ _ hx hy; simp only [Set.mem_iUnion, mem_sgmmLpClass_iff] at hx hy ⊢
    rcases hx with ⟨K₁, hK₁, Ω₁, rfl⟩; rcases hy with ⟨K₂, _, Ω₂, rfl⟩
    exact ⟨K₁ + K₂, Nat.add_pos_left hK₁ K₂, appendSGMMParams Ω₁ Ω₂,
      sgmmToLp_appendSGMMParams S Ω₁ Ω₂⟩
  smul_mem' := by
    rintro c _ hx; simp only [Set.mem_iUnion, mem_sgmmLpClass_iff] at hx ⊢
    rcases hx with ⟨K, hK, Ω, rfl⟩
    exact ⟨K, hK, scaleSGMMParams hJ c Ω, sgmmToLp_scaleSGMMParams hJ S c Ω⟩

@[simp]
theorem coe_sgmmUnionSubmodule {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    (sgmmUnionSubmodule hJ S A : Set (Lp ℝ 2 (stateActionMeasure S A))) =
      ⋃ (K : ℕ) (_ : 0 < K), sgmmLpClass S K J A := by rfl

/-- The union $\bigcup_{K=1}^\infty \mathcal{Q}_K$ in
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{subtypeStateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$ bundled as an $\mathbb{R}$-linear
submodule for $J \ge 1$. -/
noncomputable def sgmmSubtypeUnionSubmodule {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Submodule ℝ (Lp ℝ 2 (subtypeStateActionMeasure S A)) where
  carrier := ⋃ (K : ℕ) (_ : 0 < K), sgmmSubtypeLpClass S K J A
  zero_mem' := by
    simp only [Set.mem_iUnion, mem_sgmmSubtypeLpClass_iff]
    exact ⟨1, Nat.one_pos, zeroSGMMParams Ds 1 J A, sgmmOnToLp_zeroSGMMParams hJ S⟩
  add_mem' := by
    rintro _ _ hx hy; simp only [Set.mem_iUnion, mem_sgmmSubtypeLpClass_iff] at hx hy ⊢
    rcases hx with ⟨K₁, hK₁, Ω₁, rfl⟩; rcases hy with ⟨K₂, _, Ω₂, rfl⟩
    exact ⟨K₁ + K₂, Nat.add_pos_left hK₁ K₂, appendSGMMParams Ω₁ Ω₂,
      sgmmOnToLp_appendSGMMParams S Ω₁ Ω₂⟩
  smul_mem' := by
    rintro c _ hx; simp only [Set.mem_iUnion, mem_sgmmSubtypeLpClass_iff] at hx ⊢
    rcases hx with ⟨K, hK, Ω, rfl⟩
    exact ⟨K, hK, scaleSGMMParams hJ c Ω, sgmmOnToLp_scaleSGMMParams hJ S c Ω⟩

@[simp]
theorem coe_sgmmSubtypeUnionSubmodule {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    (sgmmSubtypeUnionSubmodule hJ S A : Set (Lp ℝ 2 (subtypeStateActionMeasure S A))) =
      ⋃ (K : ℕ) (_ : 0 < K), sgmmSubtypeLpClass S K J A := by rfl

private lemma exp_neg_norm_sub_sq_eq {Ds : ℕ} (s w : StateVec Ds) :
    Real.exp ⟪w, s⟫ * Real.exp (-‖s‖ ^ 2) =
      Real.exp (‖(2⁻¹ : ℝ) • w‖ ^ 2) * Real.exp (-‖s - (2⁻¹ : ℝ) • w‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  have hns := norm_sub_sq_real s ((2⁻¹ : ℝ) • w)
  have hinner : 2 * ⟪s, (2⁻¹ : ℝ) • w⟫ = ⟪w, s⟫ := by rw [inner_smul_right, real_inner_comm]; ring
  linarith

private lemma memLp_exp_inner_sub_norm_sq_comp {Ds : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → StateVec Ds} (hφ : Measurable φ) (hμ : μ.map φ ≤ volume)
    (w : StateVec Ds) :
    MemLp (fun x : X ↦ Real.exp (⟪w, φ x⟫ - ‖φ x‖ ^ 2)) 2 μ := by
  let m : StateVec Ds := (2⁻¹ : ℝ) • w
  have hm : MemLp (fun x : X ↦ Real.exp (-‖φ x - m‖ ^ 2)) 2 μ := by
    have hmap : MemLp (fun s : StateVec Ds ↦ Real.exp (-‖s - m‖ ^ 2)) 2 (μ.map φ) := by
      simpa using (memLp_exp_neg_mul_norm_sub_sq_volume (b := 1) one_pos m).mono_measure hμ
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable hφ.aemeasurable).mp hmap
  have hfun : (fun x : X ↦ Real.exp (⟪w, φ x⟫ - ‖φ x‖ ^ 2)) =
      fun x : X ↦ Real.exp (‖m‖ ^ 2) * Real.exp (-‖φ x - m‖ ^ 2) := by
    ext x; rw [sub_eq_add_neg, Real.exp_add]; exact exp_neg_norm_sub_sq_eq (φ x) w
  rw [hfun]; exact hm.const_mul (Real.exp (‖m‖ ^ 2))

private theorem ae_eq_zero_of_forall_integral_gaussian_mul_eq_zero {Ds : ℕ}
    {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {φ : X → StateVec Ds}
    (hφ_comap : mX = MeasurableSpace.comap φ inferInstance) (hμ : μ.map φ ≤ volume)
    {g : X → ℝ} (hg : MemLp g 2 μ)
    (hgauss : ∀ m : StateVec Ds, ∫ x : X, Real.exp (-‖φ x - m‖ ^ 2) * g x ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  have hφ : Measurable φ := by rw [hφ_comap]; exact comap_measurable φ
  let f : X → ℝ := fun x ↦ Real.exp (-‖φ x‖ ^ 2) * g x
  have hint_abs : ∀ w : StateVec Ds,
      Integrable (fun x : X ↦ Real.exp ⟪w, φ x⟫ * |f x|) μ := fun w ↦ by
    refine ((memLp_exp_inner_sub_norm_sq_comp hφ hμ w).integrable_mul hg.abs).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [f, Pi.mul_apply, Pi.abs_apply]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hint_f : ∀ w : StateVec Ds,
      Integrable (fun x : X ↦ Real.exp ⟪w, φ x⟫ * f x) μ := fun w ↦ by
    refine ((memLp_exp_inner_sub_norm_sq_comp hφ hμ w).integrable_mul hg).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [f, Pi.mul_apply]; rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hf1 : Integrable f μ := by simpa [f] using hint_f 0
  have hlaplace : ∀ w : StateVec Ds, ∫ x : X, Real.exp ⟪w, φ x⟫ * f x ∂μ = 0 := fun w ↦ by
    let m : StateVec Ds := (2⁻¹ : ℝ) • w
    have hfun : (fun x : X ↦ Real.exp ⟪w, φ x⟫ * f x) =
        fun x : X ↦ Real.exp (‖m‖ ^ 2) * (Real.exp (-‖φ x - m‖ ^ 2) * g x) := by
      ext x; dsimp only [f, m]; rw [← mul_assoc, exp_neg_norm_sub_sq_eq (φ x) w, mul_assoc]
    rw [hfun, integral_const_mul, hgauss m, mul_zero]
  let νpX : Measure X := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  let νnX : Measure X := μ.withDensity fun x ↦ ENNReal.ofReal (-f x)
  have _ : IsFiniteMeasure νpX := isFiniteMeasure_withDensity_ofReal hf1.2
  have _ : IsFiniteMeasure νnX := isFiniteMeasure_withDensity_ofReal hf1.neg.2
  let νp : Measure (StateVec Ds) := νpX.map φ
  let νn : Measure (StateVec Ds) := νnX.map φ
  have _ : IsFiniteMeasure νp := Measure.isFiniteMeasure_map νpX φ
  have _ : IsFiniteMeasure νn := Measure.isFiniteMeasure_map νnX φ
  have hfm_p : AEMeasurable (fun x : X ↦ ENNReal.ofReal (f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf1.aestronglyMeasurable.aemeasurable
  have hfm_n : AEMeasurable (fun x : X ↦ ENNReal.ofReal (-f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf1.neg.aestronglyMeasurable.aemeasurable
  have hchar : charFunDual νp = charFunDual νn := by
    ext L; rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    let wL : StateVec Ds := (InnerProductSpace.toDual ℝ (StateVec Ds)).symm L
    have hL_eq : ∀ s : StateVec Ds, L s = ⟪wL, s⟫ :=
      fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
    have hL_meas : Measurable (L : StateVec Ds → ℝ) := L.continuous.measurable
    have hint_part : ∀ (h : X → ℝ), AEMeasurable (fun x ↦ ENNReal.ofReal (h x)) μ →
        (∀ x, |max (h x) 0| ≤ |f x|) → ∀ t : ℝ,
          Integrable (fun x : X ↦ (ENNReal.ofReal (h x)).toReal • Real.exp (t * L (φ x))) μ := by
      intro h hfm hle t
      refine (hint_abs (t • wL)).mono
        (hfm.ennreal_toReal.aestronglyMeasurable.smul
          ((Real.continuous_exp.comp (continuous_const.mul
            L.continuous)).measurable.comp hφ).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      have hinner : t * L (φ x) = ⟪t • wL, φ x⟫ := by
        rw [hL_eq, inner_smul_left, RCLike.conj_to_real]
      rw [smul_eq_mul, ENNReal.toReal_ofReal', Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_abs, hinner,
        mul_comm |max (h x) 0|]
      exact mul_le_mul_of_nonneg_left (hle x) (Real.exp_pos _).le
    have hint_p := hint_part f hfm_p (fun x ↦ by simpa using abs_max_sub_max_le_abs (f x) 0 0)
    have hint_n := hint_part (fun x ↦ -f x) hfm_n
      (fun x ↦ by simpa using abs_max_sub_max_le_abs (-f x) 0 0)
    have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id (νp.map L)) := by
      have huniv : integrableExpSet id (νp.map L) = Set.univ := by
        ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, Set.mem_univ, iff_true]
        have hcont_exp : Continuous (fun y : ℝ ↦ Real.exp (t * y)) := by fun_prop
        rw [Measure.map_map hL_meas hφ,
          integrable_map_measure hcont_exp.aestronglyMeasurable (hL_meas.comp hφ).aemeasurable,
          integrable_withDensity_iff_integrable_smul₀' hfm_p
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        exact hint_p t
      simp [huniv]
    have hmgf_eq : mgf id (νp.map L) = mgf id (νn.map L) := by
      ext t; have hcont_exp : Continuous (fun y : ℝ ↦ Real.exp (t * y)) := by fun_prop
      simp only [mgf, id_eq]
      rw [Measure.map_map hL_meas hφ, Measure.map_map hL_meas hφ,
        integral_map (hL_meas.comp hφ).aemeasurable hcont_exp.aestronglyMeasurable,
        integral_map (hL_meas.comp hφ).aemeasurable hcont_exp.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hfm_p
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul₀ hfm_n
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hsub : (fun x : X ↦ (ENNReal.ofReal (f x)).toReal • Real.exp (t * L (φ x)) -
            (ENNReal.ofReal (-f x)).toReal • Real.exp (t * L (φ x))) =
          fun x : X ↦ Real.exp ⟪t • wL, φ x⟫ * f x := by
        ext x
        have hinner : t * L (φ x) = ⟪t • wL, φ x⟫ := by
          rw [hL_eq, inner_smul_left, RCLike.conj_to_real]
        rw [smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ← sub_mul,
          max_zero_sub_max_neg_zero_eq_self, hinner, mul_comm]
      have hz := hlaplace (t • wL)
      rw [← hsub, integral_sub (hint_p t) (hint_n t)] at hz
      exact sub_eq_zero.mp hz
    rw [TauCeti.charFun_eq_of_mgf_eq h0_mem (Filter.EventuallyEq.of_eq hmgf_eq)]
  have hν_map_eq : νp = νn := Measure.ext_of_charFunDual hchar
  have hνX_eq : νpX = νnX := by
    ext A_set hA_set
    have hA' : MeasurableSet[MeasurableSpace.comap φ inferInstance] A_set := by rwa [← hφ_comap]
    rcases hA' with ⟨B, hB, rfl⟩
    rw [← Measure.map_apply hφ hB, ← Measure.map_apply hφ hB]
    change νp B = νn B; rw [hν_map_eq]
  have hf_ae : f =ᵐ[μ] 0 := by
    refine Integrable.ae_eq_of_withDensityᵥ_eq hf1 (integrable_zero _ _ _) ?_
    rw [withDensityᵥ_zero, withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf1,
      sub_eq_zero]
    ext A_set hA_set
    rw [Measure.toSignedMeasure_apply_measurable hA_set,
      Measure.toSignedMeasure_apply_measurable hA_set]
    exact congrArg (fun ρ : Measure X ↦ ρ.real A_set) hνX_eq
  filter_upwards [hf_ae] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)

private lemma memLp_slice_of_memLp_prod_count {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [Countable A] {μ : Measure X} [SFinite μ] {h : X × A → ℝ}
    (hh : MemLp h 2 (μ.prod Measure.count)) (a : A) :
    MemLp (fun x : X ↦ h (x, a)) 2 μ := by
  have hmeas_all := Measure.ae_count_iff.mp hh.aestronglyMeasurable.prodMk_right
  have hint_sq := (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  exact (memLp_two_iff_integrable_sq (hmeas_all a)).mpr
    (Measure.ae_count_iff.mp hint_sq.prod_left_ae a)

private theorem lp_eq_zero_of_forall_inner_singleGaussian_eq_zero {Ds J : ℕ}
    {X : Type*} [mX : MeasurableSpace X] (hJ : 0 < J) {μ : Measure X} [SFinite μ]
    {φ : X → StateVec Ds} (hφ_comap : mX = MeasurableSpace.comap φ inferInstance)
    (hφ : Measurable φ) (hμ : μ.map φ ≤ volume)
    {A : Type*} [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [DecidableEq A]
    {h : Lp ℝ 2 (μ.prod (Measure.count : Measure A))}
    (hh : ∀ (m : StateVec Ds) (a₀ : A),
      ⟪h, (memLp_evalSGMM_comp hφ hμ
        (singleGaussianSGMMParams Ds J A m a₀)).toLp
        (fun xa : X × A ↦ evalSGMM (singleGaussianSGMMParams Ds J A m a₀) (φ xa.1) xa.2)⟫ = 0) :
    h = 0 := by
  let _ : Fintype A := Fintype.ofFinite A
  have hslice_zero : ∀ a₀ : A, (fun x : X ↦ h (x, a₀)) =ᵐ[μ] 0 := fun a₀ ↦ by
    refine ae_eq_zero_of_forall_integral_gaussian_mul_eq_zero hφ_comap hμ
      (memLp_slice_of_memLp_prod_count (Lp.memLp h) a₀) fun m ↦ ?_
    let Ω₀ := singleGaussianSGMMParams Ds J A m a₀
    let ψ := (memLp_evalSGMM_comp hφ hμ Ω₀).toLp (fun xa : X × A ↦ evalSGMM Ω₀ (φ xa.1) xa.2)
    have hinner0 : ⟪h, ψ⟫ = 0 := hh m a₀
    rw [MeasureTheory.L2.inner_def] at hinner0
    have hae_eq : (fun xa : X × A ↦ inner ℝ (h xa) (ψ xa)) =ᵐ[μ.prod Measure.count]
        fun xa : X × A ↦
          ((if xa.2 = a₀ then (1 : ℝ) else 0) * Real.exp (-‖φ xa.1 - m‖ ^ 2)) * h xa := by
      filter_upwards [(memLp_evalSGMM_comp hφ hμ Ω₀).coeFn_toLp] with xa hxa
      rw [hxa, Real.inner_apply, evalSGMM_singleGaussianSGMMParams hJ, mul_comm]
    rw [integral_congr_ae hae_eq, integral_prod_symm _ ((L2.integrable_inner h ψ).congr hae_eq),
      integral_count] at hinner0
    have hsum : (∑ a : A, ∫ x : X,
          ((if a = a₀ then (1 : ℝ) else 0) * Real.exp (-‖φ x - m‖ ^ 2)) * h (x, a) ∂μ) =
        ∫ x : X, Real.exp (-‖φ x - m‖ ^ 2) * h (x, a₀) ∂μ := by
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro ha₀; exact False.elim (ha₀ (Finset.mem_univ a₀))
    rwa [hsum] at hinner0
  have hnorm0 : ⟪h, h⟫ = 0 := by
    rw [MeasureTheory.L2.inner_def, integral_prod_symm _ (L2.integrable_inner h h), integral_count]
    refine Finset.sum_eq_zero fun a _ ↦ integral_eq_zero_of_ae ?_
    filter_upwards [hslice_zero a] with x hx; dsimp only [Pi.zero_apply] at hx; simp [hx]
  exact inner_self_eq_zero.mp hnorm0

private lemma iUnion_pnat_eq {α : Type*} (f : ℕ → Set α) :
    (⋃ K : ℕ+, f (K : ℕ)) = ⋃ (K : ℕ) (_ : 0 < K), f K := by
  ext x; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨K.1, K.2, hK⟩, fun ⟨K, hK₀, hK⟩ ↦ ⟨⟨K, hK₀⟩, hK⟩⟩

/-- Orthogonal completeness of $\bigcup_{K=1}^\infty \mathcal{Q}_K$ in
$L^2(\mathfrak{S} \times \mathfrak{A}, \mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
theorem sgmmUnionSubmodule_orthogonal_eq_bot {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    (sgmmUnionSubmodule hJ S A)ᗮ = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro h hh; rw [Submodule.mem_orthogonal'] at hh
  have hmap : (volume.restrict S).map (id : StateVec Ds → StateVec Ds) ≤ volume := by
    rw [Measure.map_id]; exact Measure.restrict_le_self
  refine lp_eq_zero_of_forall_inner_singleGaussian_eq_zero hJ
    MeasurableSpace.comap_id.symm measurable_id hmap fun m a₀ ↦ ?_
  refine hh (sgmmToLp S (singleGaussianSGMMParams Ds J A m a₀)) ?_
  change sgmmToLp S (singleGaussianSGMMParams Ds J A m a₀) ∈
    ⋃ (K : ℕ) (_ : 0 < K), sgmmLpClass S K J A
  simp only [Set.mem_iUnion, mem_sgmmLpClass_iff]
  exact ⟨1, Nat.one_pos, singleGaussianSGMMParams Ds J A m a₀, rfl⟩

/-- The topological closure of $\bigcup_{K=1}^\infty \mathcal{Q}_K$ in
$L^2(\mathfrak{S} \times \mathfrak{A}, \mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$
is `⊤`. -/
theorem sgmmUnionSubmodule_topologicalClosure_eq_top {Ds J : ℕ} (hJ : 0 < J)
    (S : Set (StateVec Ds)) (A : Type*) [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] :
    (sgmmUnionSubmodule hJ S A).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr (sgmmUnionSubmodule_orthogonal_eq_bot hJ S A)

/-- Universal approximation theorem for sparse GMM Q-functions: for every $J \ge 1$, state space
$\mathfrak{S} \subseteq \mathbb{R}^{D_s}$, and finite discrete action space $\mathfrak{A}$, the
union $\bigcup_{K=1}^{\infty} \mathcal{Q}_K$ is dense in
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
theorem dense_iUnion_sgmmLpClass {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Dense (⋃ (K : ℕ) (_ : 0 < K), sgmmLpClass S K J A) := by
  rw [← coe_sgmmUnionSubmodule hJ S A, Submodule.dense_iff_topologicalClosure_eq_top]
  exact sgmmUnionSubmodule_topologicalClosure_eq_top hJ S A

/-- `ℕ+`-indexed formulation of universal approximation in
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{stateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
theorem dense_iUnion_pnat_sgmmLpClass {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Dense (⋃ K : ℕ+, sgmmLpClass S (K : ℕ) J A) := by
  rw [iUnion_pnat_eq (fun K ↦ sgmmLpClass S K J A)]
  exact dense_iUnion_sgmmLpClass hJ S A

/-- Orthogonal completeness of $\bigcup_{K=1}^\infty \mathcal{Q}_K$ in
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{subtypeStateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
theorem sgmmSubtypeUnionSubmodule_orthogonal_eq_bot {Ds J : ℕ} (hJ : 0 < J)
    (S : Set (StateVec Ds)) (A : Type*) [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] :
    (sgmmSubtypeUnionSubmodule hJ S A)ᗮ = ⊥ := by
  classical
  have _ : SigmaFinite (subtypeStateMeasure S) := sigmaFinite_subtypeStateMeasure S
  rw [Submodule.eq_bot_iff]
  intro h hh; rw [Submodule.mem_orthogonal'] at hh
  refine lp_eq_zero_of_forall_inner_singleGaussian_eq_zero hJ
    rfl measurable_subtype_coe (map_subtypeStateMeasure_le_volume S) fun m a₀ ↦ ?_
  have heq : (memLp_evalSGMM_comp measurable_subtype_coe (map_subtypeStateMeasure_le_volume S)
        (singleGaussianSGMMParams Ds J A m a₀)).toLp
        (fun xa : S × A ↦ evalSGMM (singleGaussianSGMMParams Ds J A m a₀) xa.1.1 xa.2) =
      sgmmOnToLp S (singleGaussianSGMMParams Ds J A m a₀) := by
    rw [sgmmOnToLp_def]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun sa ↦ (evalSGMMOn_apply S _ sa).symm)
  rw [heq]
  refine hh (sgmmOnToLp S (singleGaussianSGMMParams Ds J A m a₀)) ?_
  change sgmmOnToLp S (singleGaussianSGMMParams Ds J A m a₀) ∈
    ⋃ (K : ℕ) (_ : 0 < K), sgmmSubtypeLpClass S K J A
  simp only [Set.mem_iUnion, mem_sgmmSubtypeLpClass_iff]
  exact ⟨1, Nat.one_pos, singleGaussianSGMMParams Ds J A m a₀, rfl⟩

/-- The topological closure of $\bigcup_{K=1}^\infty \mathcal{Q}_K$ in
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{subtypeStateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$ is `⊤`. -/
theorem sgmmSubtypeUnionSubmodule_topologicalClosure_eq_top {Ds J : ℕ} (hJ : 0 < J)
    (S : Set (StateVec Ds)) (A : Type*) [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] :
    (sgmmSubtypeUnionSubmodule hJ S A).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr
    (sgmmSubtypeUnionSubmodule_orthogonal_eq_bot hJ S A)

/-- Universal approximation theorem for sparse GMM Q-functions on the subtype product
$\mathfrak{S} \times \mathfrak{A}$: for every $J \ge 1$, state space
$\mathfrak{S} \subseteq \mathbb{R}^{D_s}$, and finite discrete action space $\mathfrak{A}$, the
union $\bigcup_{K=1}^{\infty} \mathcal{Q}_K$ is dense in
$L^2(\mathfrak{S} \times \mathfrak{A},
\mathrm{subtypeStateActionMeasure}\,\mathfrak{S}\,\mathfrak{A})$. -/
theorem dense_iUnion_sgmmSubtypeLpClass {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Dense (⋃ (K : ℕ) (_ : 0 < K), sgmmSubtypeLpClass S K J A) := by
  rw [← coe_sgmmSubtypeUnionSubmodule hJ S A, Submodule.dense_iff_topologicalClosure_eq_top]
  exact sgmmSubtypeUnionSubmodule_topologicalClosure_eq_top hJ S A

/-- `ℕ+`-indexed formulation of universal approximation on the subtype product
$\mathfrak{S} \times \mathfrak{A}$. -/
theorem dense_iUnion_pnat_sgmmSubtypeLpClass {Ds J : ℕ} (hJ : 0 < J) (S : Set (StateVec Ds))
    (A : Type*) [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Dense (⋃ K : ℕ+, sgmmSubtypeLpClass S (K : ℕ) J A) := by
  rw [iUnion_pnat_eq (fun K ↦ sgmmSubtypeLpClass S K J A)]
  exact dense_iUnion_sgmmSubtypeLpClass hJ S A

/-- Non-vacuity witness for universal approximation in $L^2(\mathbb{R}^2 \times \mathrm{Fin}\,2)$
with Hadamard overparametrization depth $J = 3$. -/
theorem dense_iUnion_pnat_sgmmLpClass_example :
    Dense (⋃ K : ℕ+, sgmmLpClass (Set.univ : Set (StateVec 2)) (K : ℕ) 3 (Fin 2)) :=
  dense_iUnion_pnat_sgmmLpClass (by decide : 0 < 3) Set.univ (Fin 2)

end Papers.arxiv_2509_14585
