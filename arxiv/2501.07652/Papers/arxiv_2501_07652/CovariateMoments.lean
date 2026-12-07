module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07652.InputHypercontractivity
public import Papers.arxiv_2501_07652.CovariateFeatures
public import Papers.arxiv_2501_07652.ConcentrationTools

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Covariate Second and Fourth Moment Bounds (Lemma 4, `lemma:hyper_to_moment_cov`)

Formalizes Appendix B.2 (Lemma 4, `lemma:hyper_to_moment_cov`, `main.tex:1742-1983`) of
`arXiv:2501.07652v2` under standard Lean axioms, building on `InputHypercontractivity`.

## Main results

* `Papers.arxiv_2501_07652.memLp_covariateVec_four` and `memLp_inner_covariateVec_sq_two`:
  `L⁴`/`L²` integrability of `covariateVec` and quadratic forms `⟪v, covariateVec u L t⟫²`.
* `Papers.arxiv_2501_07652.integral_covariateVec_eq_zero` and
  `Papers.arxiv_2501_07652.integral_inner_covariateVec_sq`: zero mean and exact isotropy
  `𝔼[⟪v, \tilde{u}_t⟫²] = ‖v‖²`.
* `Papers.arxiv_2501_07652.integral_auxCovariateBlock_sq_mul_sq_le` and
  `Papers.arxiv_2501_07652.integral_auxCovariateBlock_pow_four_le`: inductive fourth-moment
  product and marginal bounds (`eq:forth_ind_tiltil`) for auxiliary Kronecker blocks.
* `Papers.arxiv_2501_07652.integral_inner_covariateVec_pow_four_le` and
  `Papers.arxiv_2501_07652.covariateVec_moment_bounds`: Lemma 4
  (`lemma:hyper_to_moment_cov`), giving `𝔼[⟪v, \tilde{u}_t⟫²] = 1` and
  `𝔼[⟪v, \tilde{u}_t⟫⁴] ≤ L * max 3 γ ^ (L + 1)` for `‖v‖ = 1` and `1 ≤ L ≤ t`.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open MeasureTheory ProbabilityTheory Metric
open TauCeti.Probability (blockSigma blockSigma_mono blockSigma_le measurable_blockSigma_of_mem
  indepFun_of_measurable_blockSigma)
open scoped InnerProductSpace RealInnerProductSpace Matrix ENNReal NNReal BigOperators

/-! ### Private `MemLp` Moment Helpers -/

section MomentHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

private theorem holder_four_thirds_four : ENNReal.HolderTriple (4 / 3 : ℝ≥0∞) 4 1 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> simp [ENNReal.toReal_div]; norm_num)

private theorem memLp_inner_of_memLp {u : Ω → EuclideanSpace ℝ (Fin p)} {q : ℝ≥0∞}
    (hu : MemLp u q μ) (x : EuclideanSpace ℝ (Fin p)) : MemLp (fun ω ↦ ⟪u ω, x⟫_ℝ) q μ :=
  ((innerSL ℝ x).comp_memLp' hu).ae_eq (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)

private theorem memLp_inner_left {α : Type*} [Fintype α] {u : Ω → EuclideanSpace ℝ α}
    {q : ℝ≥0∞} (hu : MemLp u q μ) (x : EuclideanSpace ℝ α) : MemLp (fun ω ↦ ⟪x, u ω⟫_ℝ) q μ :=
  (innerSL ℝ x).comp_memLp' hu

private theorem memLp_mul_four_four {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ :=
  let _ := ENNReal.HolderTriple.of_toReal (p := 4) (q := 4) (r := 2) (by constructor <;> norm_num)
  hf.mul hg

private theorem memLp_sq_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ f ω ^ 2) 2 μ :=
  (memLp_mul_four_four hf hf).ae_eq (Filter.Eventually.of_forall fun ω ↦ (sq (f ω)).symm)

private theorem memLp_mul_two_four {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) (4 / 3 : ℝ≥0∞) μ :=
  let _ := ENNReal.HolderTriple.of_toReal (p := 2) (q := 4) (r := (4 / 3 : ℝ≥0∞))
    (by constructor <;> simp [ENNReal.toReal_div]; norm_num)
  hf.mul hg

private theorem integrable_four_mul_two [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 2 μ) : Integrable (fun ω ↦ f ω * g ω) μ :=
  ((memLp_mul_two_four hg hf).ae_eq (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).integrable
    (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)) |>.mpr (by norm_num))

private theorem integrable_sq_of_memLp_two {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ f ω ^ 2) μ :=
  (hf.integrable_mul hf).congr (Filter.Eventually.of_forall fun ω ↦ (sq (f ω)).symm)

private theorem integrable_inner_sq {α : Type*} [Fintype α] [IsFiniteMeasure μ]
    {u : Ω → EuclideanSpace ℝ α} (hu : MemLp u 4 μ) (x : EuclideanSpace ℝ α) :
    Integrable (fun ω ↦ ⟪x, u ω⟫_ℝ ^ 2) μ :=
  integrable_sq_of_memLp_two (memLp_inner_left (hu.mono_exponent (by norm_num)) x)

end MomentHelpers

/-! ### Conditioning via Disjoint-Block Independence and Kronecker Slices -/

section ConditioningTools

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

omit [MeasurableSpace Ω] in
private theorem measurable_blockSigma_auxCovariateBlock {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (t k : ℕ) : Measurable[blockSigma u {s | t - k ≤ s ∧ s ≤ t - 1}]
      (fun ω ↦ auxCovariateBlock (fun s ↦ u s ω) t k) := by
  let _ : MeasurableSpace Ω := blockSigma u {s | t - k ≤ s ∧ s ≤ t - 1}
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun idx ↦ ?_)
  rw [show (fun ω ↦ (auxCovariateBlock (fun s ↦ u s ω) t k).ofLp idx) = fun ω ↦ ∏ r : Fin k,
      augmentedInput (u (t - 1 - r.1) ω) (idx r) from funext fun _ ↦ auxCovariateBlock_apply ..]
  exact Finset.measurable_prod Finset.univ fun r _ ↦ ((PiLp.continuous_apply 2 _
    (idx r)).measurable.comp measurable_augmentedInput).comp (measurable_blockSigma_of_mem
      (⟨by omega, Nat.sub_le _ _⟩ : t - 1 - r.1 ∈ {s | t - k ≤ s ∧ s ≤ t - 1}))

omit [MeasurableSpace Ω] in
private theorem measurable_blockSigma_covariateLagBlock {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (t ℓ : ℕ) : Measurable[blockSigma u {s | t - 1 - ℓ ≤ s ∧ s ≤ t - 1}]
      (fun ω ↦ covariateLagBlock (fun s ↦ u s ω) t ℓ) := by
  let _ : MeasurableSpace Ω := blockSigma u {s | t - 1 - ℓ ≤ s ∧ s ≤ t - 1}
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun ij ↦ ?_)
  rw [show (fun ω ↦ (covariateLagBlock (fun s ↦ u s ω) t ℓ).ofLp ij) = fun ω ↦
      auxCovariateBlock (fun s ↦ u s ω) t ℓ ij.1 * u (t - 1 - ℓ) ω ij.2 from
    funext fun _ ↦ covariateLagBlock_apply ..]
  have hm := blockSigma_mono (Z := u) (S := {s | t - ℓ ≤ s ∧ s ≤ t - 1})
    (T := {s | t - 1 - ℓ ≤ s ∧ s ≤ t - 1}) fun _ h ↦
      ⟨le_trans (Nat.sub_le_sub_right (Nat.sub_le t 1) ℓ) h.1, h.2⟩
  exact (((PiLp.continuous_apply 2 _ ij.1).measurable.comp
      (measurable_blockSigma_auxCovariateBlock t ℓ)).mono hm le_rfl).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) ij.2).measurable.comp
      (measurable_blockSigma_of_mem ⟨le_rfl, Nat.sub_le _ _⟩))

private theorem measurable_auxCovariateBlock {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu : ∀ s, Measurable (u s)) (t k : ℕ) :
    Measurable (fun ω ↦ auxCovariateBlock (fun s ↦ u s ω) t k) :=
  (measurable_blockSigma_auxCovariateBlock t k).mono (blockSigma_le _ fun i _ ↦ hu i) le_rfl

private theorem measurable_covariateLagBlock_eval {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu : ∀ s, Measurable (u s)) (t ℓ : ℕ) :
    Measurable (fun ω ↦ covariateLagBlock (fun s ↦ u s ω) t ℓ) :=
  (measurable_blockSigma_covariateLagBlock t ℓ).mono (blockSigma_le _ fun i _ ↦ hu i) le_rfl

private theorem indepFun_blockSigma_pair {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hind : iIndepFun u μ) (hmeas : ∀ s, Measurable (u s)) {S T : Set ℕ} (hST : Disjoint S T)
    {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] {X : Ω → γ} {Y : Ω → δ}
    (hX : Measurable[blockSigma u S] X) (hY : Measurable[blockSigma u T] Y) : IndepFun X Y μ :=
  indepFun_of_measurable_blockSigma (hind.precomp Subtype.val_injective) (fun i _ ↦ hmeas i) hST
    hX hY

private theorem indepFun_auxBlock_input {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hind : iIndepFun u μ) (hmeas : ∀ s, Measurable (u s)) {t k : ℕ} (hk : k + 1 ≤ t) :
    IndepFun (fun ω ↦ auxCovariateBlock (fun s ↦ u s ω) t k) (u (t - 1 - k)) μ :=
  indepFun_blockSigma_pair hind hmeas (Set.disjoint_singleton_right.mpr fun h ↦ by
    simp only [Set.mem_ofPred_eq] at h; omega) (measurable_blockSigma_auxCovariateBlock t k)
    (measurable_blockSigma_of_mem (Set.mem_singleton _))

private theorem indepFun_prod_swap_aux {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    [IsFiniteMeasure μ] {X : Ω → γ} {Y : Ω → δ} (hXY : IndepFun X Y μ) (hX : Measurable X)
    (hY : Measurable Y) {f : γ × δ → ℝ} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) μ) :
    Integrable f ((μ.map X).prod (μ.map Y)) ∧
      ∫ ω, f (X ω, Y ω) ∂μ = ∫ y, (∫ x, f (x, y) ∂(μ.map X)) ∂(μ.map Y) := by
  have hL := (indepFun_iff_hasLaw_prodMk_prod ⟨hX.aemeasurable, rfl⟩
    ⟨hY.aemeasurable, rfl⟩).mp hXY
  have hIp := hL.map_eq ▸ (integrable_map_measure hf.aestronglyMeasurable hL.aemeasurable).mpr
    hf_int
  exact ⟨hIp, by rw [show (fun ω ↦ f (X ω, Y ω)) = f ∘ fun ω ↦ (X ω, Y ω) from rfl,
    hL.integral_comp hf.aestronglyMeasurable, integral_prod_symm f hIp]⟩

private theorem integral_indepFun_eq_of_forall {γ δ : Type*} [MeasurableSpace γ]
    [MeasurableSpace δ] [IsFiniteMeasure μ] {X : Ω → γ} {Y : Ω → δ} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y) {f : γ × δ → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) μ) {g : δ → ℝ} (hg : Measurable g)
    (heq : ∀ y : δ, ∫ ω, f (X ω, y) ∂μ = g y) : ∫ ω, f (X ω, Y ω) ∂μ = ∫ ω, g (Y ω) ∂μ := by
  rw [(indepFun_prod_swap_aux hXY hX hY hf.stronglyMeasurable hf_int).2]
  simp_rw [show ∀ y : δ, ∫ x, f (x, y) ∂(μ.map X) = g y from fun y ↦ by
    rw [integral_map (f := fun x ↦ f (x, y)) hX.aemeasurable
      (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]; exact heq y]
  exact integral_map hY.aemeasurable hg.aestronglyMeasurable

private theorem integral_indepFun_le_of_forall {γ δ : Type*} [MeasurableSpace γ]
    [MeasurableSpace δ] [IsFiniteMeasure μ] {X : Ω → γ} {Y : Ω → δ} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y) {f : γ × δ → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) μ) {g : δ → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (Y ω)) μ) (hbound : ∀ y : δ, ∫ ω, f (X ω, y) ∂μ ≤ g y) :
    ∫ ω, f (X ω, Y ω) ∂μ ≤ ∫ ω, g (Y ω) ∂μ := by
  have _ := Measure.isFiniteMeasure_map μ X; have _ := Measure.isFiniteMeasure_map μ Y
  obtain ⟨hIp, hsw⟩ := indepFun_prod_swap_aux hXY hX hY hf.stronglyMeasurable hf_int
  rw [hsw, ← integral_map hY.aemeasurable hg.aestronglyMeasurable]
  refine integral_mono hIp.integral_prod_right
    ((integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).mpr hg_int) fun y ↦ ?_
  rw [integral_map (f := fun x ↦ f (x, y)) hX.aemeasurable
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]; exact hbound y

private def finSuccSlice {k : ℕ} (q : EuclideanSpace ℝ (Fin (k + 1) → Fin (p + 1)))
    (j : Fin (p + 1)) : EuclideanSpace ℝ (Fin k → Fin (p + 1)) :=
  WithLp.toLp 2 (fun idx₀ ↦ q ((finSuccFunEquiv k (p + 1)).symm (idx₀, j)))

private theorem norm_sq_finSuccSlice {k : ℕ} (q : EuclideanSpace ℝ (Fin (k + 1) → Fin (p + 1))) :
    ∑ j : Fin (p + 1), ‖finSuccSlice q j‖ ^ 2 = ‖q‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, finSuccSlice]
  rw [← Fintype.sum_prod_type_right'
    (f := fun idx₀ j ↦ q ((finSuccFunEquiv k (p + 1)).symm (idx₀, j)) ^ 2)]
  exact Fintype.sum_equiv (finSuccFunEquiv k (p + 1)).symm _ _ fun _ ↦ rfl

private theorem inner_auxCovariateBlock_succ_eq {k : ℕ}
    (q : EuclideanSpace ℝ (Fin (k + 1) → Fin (p + 1))) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) : ⟪q, auxCovariateBlock u t (k + 1)⟫_ℝ =
      ⟪∑ j : Fin (p + 1), augmentedInput (u (t - 1 - k)) j • finSuccSlice q j,
        auxCovariateBlock u t k⟫_ℝ := by
  rw [PiLp.inner_apply, sum_inner, Fintype.sum_equiv (finSuccFunEquiv k (p + 1)) _
      (fun pair ↦ q ((finSuccFunEquiv k (p + 1)).symm pair) *
        (auxCovariateBlock u t k pair.1 * augmentedInput (u (t - 1 - k)) pair.2)) fun idx ↦ by
      dsimp only; rw [← auxCovariateBlock_succ_symm_apply, Equiv.symm_apply_apply,
        RCLike.inner_apply, conj_trivial, mul_comm], Fintype.sum_prod_type_right' (f := fun idx₀ j ↦
      q ((finSuccFunEquiv k (p + 1)).symm (idx₀, j)) *
        (auxCovariateBlock u t k idx₀ * augmentedInput (u (t - 1 - k)) j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [finSuccSlice, RCLike.inner_apply, conj_trivial]; ring

private def lagSlice {ℓ : ℕ} (v : EuclideanSpace ℝ (CovariateLagIdx p ℓ)) (i : Fin p) :
    EuclideanSpace ℝ (Fin ℓ → Fin (p + 1)) := WithLp.toLp 2 (fun idx ↦ v (idx, i))

private theorem norm_sq_lagSlice {ℓ : ℕ} (v : EuclideanSpace ℝ (CovariateLagIdx p ℓ)) :
    ∑ i : Fin p, ‖lagSlice v i‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, lagSlice]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun idx i ↦ v (idx, i) ^ 2)]

private theorem inner_covariateLagBlock_eval {ℓ : ℕ} (v : EuclideanSpace ℝ (CovariateLagIdx p ℓ))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) : ⟪v, covariateLagBlock u t ℓ⟫_ℝ =
      ∑ i : Fin p, ⟪lagSlice v i, auxCovariateBlock u t ℓ⟫_ℝ * u (t - 1 - ℓ) i := by
  rw [PiLp.inner_apply, show (∑ ij : CovariateLagIdx p ℓ, ⟪v ij, covariateLagBlock u t ℓ ij⟫_ℝ) =
      ∑ i : Fin p, ∑ idx : Fin ℓ → Fin (p + 1),
        v (idx, i) * (auxCovariateBlock u t ℓ idx * u (t - 1 - ℓ) i) from by
    simp only [covariateLagBlock_apply, RCLike.inner_apply, conj_trivial]
    rw [Fintype.sum_prod_type_right' (f := fun idx i ↦
      (auxCovariateBlock u t ℓ idx * u (t - 1 - ℓ) i) * v (idx, i))]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [PiLp.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [lagSlice, RCLike.inner_apply, conj_trivial]; ring

private theorem inner_covariateLagBlock_eval' {ℓ : ℕ} (v : EuclideanSpace ℝ (CovariateLagIdx p ℓ))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) : ⟪v, covariateLagBlock u t ℓ⟫_ℝ =
      ⟪∑ i : Fin p, u (t - 1 - ℓ) i • lagSlice v i, auxCovariateBlock u t ℓ⟫_ℝ := by
  rw [inner_covariateLagBlock_eval, sum_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_smul_left, RCLike.conj_to_real, mul_comm]

end ConditioningTools

/-! ### 6. `MemLp` and Isotropy of `covariateVec` (`main.tex:1763-1782`) -/

section CovariateIsotropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem continuous_add_sum_smul {p : ℕ} {α : Type*} [Finite α]
    (w : EuclideanSpace ℝ α) (M : Fin p → EuclideanSpace ℝ α) :
    Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ w + ∑ i : Fin p, y i • M i) :=
  let _ := Fintype.ofFinite α; continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
    (PiLp.continuous_apply 2 _ i).smul continuous_const)

private theorem integral_coord_eq_zero {p : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin p)}
    (hY_lp : Integrable Y μ) (hY_mean : ∫ ω, Y ω ∂μ = 0) (i : Fin p) : ∫ ω, Y ω i ∂μ = 0 := by
  change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) i) (Y ω) ∂μ = 0
  rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hY_lp, hY_mean, map_zero]

private theorem integral_inner_eq_zero {p : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin p)}
    (hY_lp : Integrable Y μ) (hY_mean : ∫ ω, Y ω ∂μ = 0) (x : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪Y ω, x⟫_ℝ ∂μ = 0 := by
  rw [show (fun ω ↦ ⟪Y ω, x⟫_ℝ) = fun ω ↦ (innerSL ℝ x) (Y ω) from
      funext fun _ ↦ real_inner_comm _ _,
    (innerSL ℝ x).integral_comp_comm hY_lp, hY_mean, map_zero]

private theorem memLp_augmentedInput_four {p : ℕ} {u : Ω → EuclideanSpace ℝ (Fin p)}
    [IsFiniteMeasure μ] (hu_meas : Measurable u) (hu_lp : MemLp u 4 μ) :
    MemLp (fun ω ↦ augmentedInput (u ω)) 4 μ := by
  refine MemLp.of_le ((memLp_const (1 : ℝ)).add hu_lp.norm)
    (measurable_augmentedInput.comp hu_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsq : ‖augmentedInput (u ω)‖ ^ 2 ≤ (1 + ‖u ω‖) ^ 2 := by
    rw [norm_augmentedInput_sq]; nlinarith [norm_nonneg (u ω)]
  simpa [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖u ω‖)] using
    le_of_sq_le_sq hsq (by positivity)

private theorem memLp_four_of_norm_sq_eq {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace G] [BorelSpace E] [SecondCountableTopology E] [BorelSpace F] [BorelSpace G]
    {f : Ω → E} {X : Ω → F} {Y : Ω → G} (hf_m : Measurable f) (hXY : IndepFun X Y μ)
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hnorm : ∀ ω, ‖f ω‖ ^ 2 = ‖X ω‖ ^ 2 * ‖Y ω‖ ^ 2) :
    MemLp f 4 μ := by
  have h4 : Integrable (fun ω ↦ ‖f ω‖ ^ (4 : ℝ)) μ := by
    rw [show (fun ω ↦ ‖f ω‖ ^ (4 : ℝ)) = (fun ω ↦ ‖X ω‖ ^ 4) * (fun ω ↦ ‖Y ω‖ ^ 4) from
      funext fun ω ↦ by rw [Real.rpow_ofNat, Pi.mul_apply,
        show ∀ z : ℝ, z ^ 4 = (z ^ 2) ^ 2 by intro _; ring, hnorm]; ring]
    exact (hXY.comp (continuous_norm.pow 4).measurable
      (continuous_norm.pow 4).measurable).integrable_mul (hX.integrable_norm_pow (by norm_num))
      (hY.integrable_norm_pow (by norm_num))
  have hdiv : MemLp (fun ω ↦ ‖f ω‖ ^ (4 : ℝ)) 1 μ := memLp_one_iff_integrable.mpr h4
  rw [← ENNReal.div_self (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp),
    show (4 : ℝ) = (4 : ℝ≥0∞).toReal by norm_num] at hdiv
  exact (memLp_norm_rpow_iff hf_m.aestronglyMeasurable
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp : (4 : ℝ≥0∞) ≠ ∞)).mp hdiv

private theorem memLp_auxCovariateBlock_four {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hind : iIndepFun u μ) (hmeas : ∀ s, Measurable (u s))
    (hu_lp : ∀ s, MemLp (u s) 4 μ) {t k : ℕ} (hk : k ≤ t) :
    MemLp (fun ω ↦ auxCovariateBlock (fun s ↦ u s ω) t k) 4 μ := by
  have _ := hind.isProbabilityMeasure
  induction k with
  | zero =>
    exact (memLp_const (μ := μ)
      (WithLp.toLp 2 (fun _ : Fin 0 → Fin (p + 1) ↦ (1 : ℝ)))).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ by ext _; simp [auxCovariateBlock_apply])
  | succ k ih =>
    exact memLp_four_of_norm_sq_eq (measurable_auxCovariateBlock hmeas t (k + 1))
      ((indepFun_auxBlock_input hind hmeas hk).comp measurable_id measurable_augmentedInput)
      (ih (by omega)) (memLp_augmentedInput_four (hmeas (t - 1 - k)) (hu_lp (t - 1 - k)))
      fun ω ↦ by simp [norm_auxCovariateBlock_sq, Fin.prod_univ_castSucc]

private theorem memLp_covariateLagBlock_four {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hind : iIndepFun u μ) (hmeas : ∀ s, Measurable (u s))
    (hu_lp : ∀ s, MemLp (u s) 4 μ) {t ℓ : ℕ} (hℓ : ℓ + 1 ≤ t) :
    MemLp (fun ω ↦ covariateLagBlock (fun s ↦ u s ω) t ℓ) 4 μ :=
  memLp_four_of_norm_sq_eq (measurable_covariateLagBlock_eval hmeas t ℓ)
    (indepFun_auxBlock_input hind hmeas hℓ) (memLp_auxCovariateBlock_four hind hmeas hu_lp
      (by omega)) (hu_lp (t - 1 - ℓ)) fun _ ↦ norm_covariateLagBlock_sq _ t ℓ

/-- If `u` is independent, measurable, and in `L⁴(μ)`, then `covariateVec` is in `L⁴(μ)`. -/
theorem memLp_covariateVec_four {p : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hind : iIndepFun u μ) (hmeas : ∀ s, Measurable (u s)) (hu_lp : ∀ s, MemLp (u s) 4 μ)
    {L t : ℕ} (hLt : L ≤ t) : MemLp (fun ω ↦ covariateVec (fun s ↦ u s ω) L t) 4 μ := by
  have _ := hind.isProbabilityMeasure
  refine ((hu_lp t).norm.add (memLp_finsetSum (Finset.univ : Finset (Fin L)) fun ℓ _ ↦
    (memLp_covariateLagBlock_four hind hmeas hu_lp
      ((Nat.succ_le_of_lt ℓ.isLt).trans hLt)).norm)).of_le
      (measurable_covariateVec u hmeas L t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsq : ‖covariateVec (fun s ↦ u s ω) L t‖ ^ 2 ≤
      (‖u t ω‖ + ∑ ℓ : Fin L, ‖covariateLagBlock (fun s ↦ u s ω) t ℓ.1‖) ^ 2 := by
    rw [norm_covariateVec_sq]
    have hsum_sq := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin L)))
      (f := fun ℓ ↦ ‖covariateLagBlock (fun s ↦ u s ω) t ℓ.1‖) fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg (u t ω),
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin L)))
        fun ℓ _ ↦ norm_nonneg (covariateLagBlock (fun s ↦ u s ω) t ℓ.1)]
  simpa [Real.norm_of_nonneg (by positivity :
    0 ≤ ‖u t ω‖ + ∑ ℓ : Fin L, ‖covariateLagBlock (fun s ↦ u s ω) t ℓ.1‖)] using
    le_of_sq_le_sq hsq (by positivity)

/-- Under `HasInputDistPropsNonneg`, `ω ↦ ⟪v, covariateVec (fun s ↦ u s ω) L t⟫ ^ 2` is in
`L²(μ)` whenever `L ≤ t`. -/
theorem memLp_inner_covariateVec_sq_two {p : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ) {L t : ℕ} (hLt : L ≤ t)
    (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    MemLp (fun ω ↦ ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2) 2 μ :=
  memLp_sq_of_memLp_four ((innerSL ℝ v).comp_memLp'
    (memLp_covariateVec_four hu.iIndepFun hu.measurable hu.memLp_four hLt))

private theorem norm_add_sum_smul_sq {p : ℕ} {α : Type*} [Fintype α]
    (w : EuclideanSpace ℝ α) (M : Fin p → EuclideanSpace ℝ α) (y : EuclideanSpace ℝ (Fin p)) :
    ‖w + ∑ i : Fin p, y i • M i‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪y, WithLp.toLp 2 (fun i ↦ ⟪w, M i⟫_ℝ)⟫_ℝ +
      ∑ a : α, ⟪y, WithLp.toLp 2 (fun i ↦ M i a)⟫_ℝ ^ 2 := by
  rw [norm_add_sq_real]; congr 1
  · congr 1; rw [inner_sum, PiLp.inner_apply]; exact congrArg (2 * ·)
      (Finset.sum_congr rfl fun _ _ ↦ by
        rw [inner_smul_right, RCLike.inner_apply, conj_trivial, mul_comm])
  · simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem sum_norm_transpose_sq {p : ℕ} {α : Type*} [Fintype α]
    (M : Fin p → EuclideanSpace ℝ α) :
    ∑ a : α, ‖WithLp.toLp 2 (fun i ↦ M i a)‖ ^ 2 = ∑ i : Fin p, ‖M i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_comm

private theorem sum_augmentedInput_smul {p : ℕ} {α : Type*}
    (f : Fin (p + 1) → EuclideanSpace ℝ α) (y : EuclideanSpace ℝ (Fin p)) :
    ∑ j : Fin (p + 1), augmentedInput y j • f j = f 0 + ∑ i : Fin p, y i • f i.succ := by
  rw [Fin.sum_univ_succ, augmentedInput_zero, one_smul]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [augmentedInput_succ])

private theorem sum_fin_zero {α : Type*} [Fintype (Fin 0 → α)] (f : (Fin 0 → α) → ℝ) :
    ∑ x : Fin 0 → α, f x = f Fin.elim0 :=
  Finset.sum_eq_single Fin.elim0 (fun x _ hx ↦ absurd (Subsingleton.elim x Fin.elim0) hx)
    fun h ↦ absurd (Finset.mem_univ Fin.elim0) h

private theorem integral_add_sum_smul_norm_sq {p : ℕ} {α : Type*} [Fintype α]
    [IsProbabilityMeasure μ] {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY_lp : MemLp Y 2 μ)
    (hY_mean : ∫ ω, Y ω ∂μ = 0) (hY_iso : IsIsotropicVec Y μ)
    (w : EuclideanSpace ℝ α) (M : Fin p → EuclideanSpace ℝ α) :
    ∫ ω, ‖w + ∑ i : Fin p, Y ω i • M i‖ ^ 2 ∂μ = ‖w‖ ^ 2 + ∑ i : Fin p, ‖M i‖ ^ 2 := by
  let vM := WithLp.toLp 2 (fun i ↦ ⟪w, M i⟫_ℝ); let m (a : α) := WithLp.toLp 2 (fun i ↦ M i a)
  have hl := ((memLp_inner_of_memLp hY_lp vM).integrable (by norm_num)).const_mul 2
  have hq (a : α) := integrable_sq_of_memLp_two (memLp_inner_of_memLp hY_lp (m a))
  rw [show (fun ω ↦ ‖w + ∑ i : Fin p, Y ω i • M i‖ ^ 2) = fun ω ↦
      (‖w‖ ^ 2 + 2 * ⟪Y ω, vM⟫_ℝ) + ∑ a : α, ⟪Y ω, m a⟫_ℝ ^ 2 from
    funext fun ω ↦ norm_add_sum_smul_sq w M (Y ω),
    integral_add (f := fun ω ↦ ‖w‖ ^ 2 + 2 * ⟪Y ω, vM⟫_ℝ) ((integrable_const _).add hl)
      (integrable_finsetSum _ fun a _ ↦ hq a), integral_add (integrable_const _) hl,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_eq_zero (hY_lp.integrable (by norm_num)) hY_mean, mul_zero, add_zero,
    integral_finsetSum _ fun a _ ↦ hq a]
  simp_rw [hY_iso.integral_inner_sq (m _)]; exact congrArg (‖w‖ ^ 2 + ·) (sum_norm_transpose_sq M)

private theorem integral_indep_inner_add_sum_smul_sq {p : ℕ} {α : Type*} [Fintype α]
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {X : Ω → EuclideanSpace ℝ α} {k : ℕ} (hXY : IndepFun X (u k) μ) (hX : Measurable X)
    (w : EuclideanSpace ℝ α) (M : Fin p → EuclideanSpace ℝ α)
    (hint : Integrable (fun ω ↦ ⟪w + ∑ i : Fin p, u k ω i • M i, X ω⟫_ℝ ^ 2) μ)
    (heq : ∀ z : EuclideanSpace ℝ α, ∫ ω, ⟪z, X ω⟫_ℝ ^ 2 ∂μ = ‖z‖ ^ 2) :
    ∫ ω, ⟪w + ∑ i : Fin p, u k ω i • M i, X ω⟫_ℝ ^ 2 ∂μ = ‖w‖ ^ 2 + ∑ i : Fin p, ‖M i‖ ^ 2 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let f : EuclideanSpace ℝ α × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun xy ↦ ⟪w + ∑ i : Fin p, xy.2 i • M i, xy.1⟫_ℝ ^ 2
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ ‖w + ∑ i : Fin p, y i • M i‖ ^ 2
  have hf_m : Measurable f := (continuous_inner.comp (((continuous_add_sum_smul w M).comp
    continuous_snd).prodMk continuous_fst)).measurable.pow_const 2
  have hg_m : Measurable g := ((continuous_add_sum_smul w M).norm.pow 2).measurable
  rw [show (fun ω ↦ ⟪w + ∑ i : Fin p, u k ω i • M i, X ω⟫_ℝ ^ 2) = fun ω ↦ f (X ω, u k ω) from rfl,
    integral_indepFun_eq_of_forall hXY hX (hu.measurable k) hf_m hint hg_m
      fun y ↦ heq (w + ∑ i : Fin p, y i • M i)]
  exact integral_add_sum_smul_norm_sq ((hu.memLp_four k).mono_exponent (by norm_num))
    (hu.integral_eq_zero k) (hu.isIsotropicVec k) w M

private theorem integral_auxCovariateBlock_inner_sq {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t k : ℕ} (hk : k ≤ t) (q : EuclideanSpace ℝ (Fin k → Fin (p + 1))) :
    ∫ ω, ⟪q, auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 2 ∂μ = ‖q‖ ^ 2 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  induction k generalizing t with
  | zero =>
    have hc (ω) : ⟪q, auxCovariateBlock (fun s ↦ u s ω) t 0⟫_ℝ ^ 2 = (q Fin.elim0) ^ 2 := by
      rw [PiLp.inner_apply, sum_fin_zero, auxCovariateBlock_apply]; simp [conj_trivial]
    simp_rw [hc, integral_const, probReal_univ, one_smul, EuclideanSpace.real_norm_sq_eq,
      sum_fin_zero]
  | succ k ih =>
    have hev (ω) : ⟪q, auxCovariateBlock (fun s ↦ u s ω) t (k + 1)⟫_ℝ ^ 2 =
        ⟪finSuccSlice q 0 + ∑ i : Fin p, u (t - 1 - k) ω i • finSuccSlice q i.succ,
          auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 2 := by
      rw [inner_auxCovariateBlock_succ_eq q _ t, sum_augmentedInput_smul]
    have hint : Integrable (fun ω ↦ ⟪finSuccSlice q 0 + ∑ i : Fin p, u (t - 1 - k) ω i •
        finSuccSlice q i.succ, auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 2) μ := by
      simp_rw [← hev]
      exact integrable_inner_sq
        (memLp_auxCovariateBlock_four hu.iIndepFun hu.measurable hu.memLp_four hk) q
    simp_rw [hev]
    rw [integral_indep_inner_add_sum_smul_sq hu
      (indepFun_auxBlock_input hu.iIndepFun hu.measurable hk)
      (measurable_auxCovariateBlock hu.measurable t k) (finSuccSlice q 0)
      (fun i ↦ finSuccSlice q i.succ) hint (fun z ↦ ih (by omega) z)]
    simpa [Fin.sum_univ_succ] using norm_sq_finSuccSlice q

private theorem integral_block_mul_lag_eq_zero {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t ℓ : ℕ} (hℓ : ℓ + 1 ≤ t) {F : Ω → ℝ}
    (hF_m : Measurable[blockSigma u {s | t - ℓ ≤ s ∧ s ≤ t}] F)
    (hF_lp : MemLp F (4 / 3 : ℝ≥0∞) μ) (v : EuclideanSpace ℝ (CovariateLagIdx p ℓ)) :
    ∫ ω, F ω * ⟪v, covariateLagBlock (fun s ↦ u s ω) t ℓ⟫_ℝ ∂μ = 0 := by
  have _ := hu.iIndepFun.isProbabilityMeasure; have _ := holder_four_thirds_four
  have hm := blockSigma_mono (Z := u) (S := {s | t - ℓ ≤ s ∧ s ≤ t - 1})
    (T := {s | t - ℓ ≤ s ∧ s ≤ t}) fun _ h ↦ ⟨h.1, le_trans h.2 (Nat.sub_le t 1)⟩
  have hind := indepFun_blockSigma_pair hu.iIndepFun hu.measurable
    (Set.disjoint_singleton_right.mpr fun h ↦ by dsimp at h; omega)
    (hF_m.prodMk ((measurable_blockSigma_auxCovariateBlock t ℓ).mono hm le_rfl))
    (measurable_blockSigma_of_mem (Set.mem_singleton (t - 1 - ℓ)))
  have hF_std := hF_m.mono (blockSigma_le _ fun j _ ↦ hu.measurable j) le_rfl
  have hφ (i : Fin p) : Measurable (fun pfa : ℝ × EuclideanSpace ℝ (Fin ℓ → Fin (p + 1)) ↦
      pfa.1 * ⟪lagSlice v i, pfa.2⟫_ℝ) := continuous_fst.measurable.mul
    (continuous_inner.comp (continuous_const.prodMk continuous_snd)).measurable
  have hterm (i : Fin p) : Integrable (fun ω ↦
      (F ω * ⟪lagSlice v i, auxCovariateBlock (fun s ↦ u s ω) t ℓ⟫_ℝ) * u (t - 1 - ℓ) ω i) μ :=
    (hind.comp (hφ i) (PiLp.continuous_apply 2 _ i).measurable).integrable_mul
      (hF_lp.integrable_mul ((innerSL ℝ (lagSlice v i)).comp_memLp'
        (memLp_auxCovariateBlock_four hu.iIndepFun hu.measurable hu.memLp_four (by omega))))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hu.memLp_four _)).integrable (by norm_num))
  rw [show (fun ω ↦ F ω * ⟪v, covariateLagBlock (fun s ↦ u s ω) t ℓ⟫_ℝ) = fun ω ↦ ∑ i : Fin p,
      (F ω * ⟪lagSlice v i, auxCovariateBlock (fun s ↦ u s ω) t ℓ⟫_ℝ) * u (t - 1 - ℓ) ω i from
    funext fun ω ↦ by rw [inner_covariateLagBlock_eval v _ t, Finset.mul_sum]; exact
      Finset.sum_congr rfl fun _ _ ↦ by ring, integral_finsetSum _ fun i _ ↦ hterm i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hind.integral_fun_comp_mul_comp (f := fun pfa ↦ pfa.1 * ⟪lagSlice v i, pfa.2⟫_ℝ)
      (g := fun y ↦ y i)
      (hF_std.prodMk (measurable_auxCovariateBlock hu.measurable t ℓ)).aemeasurable
      (hu.measurable _).aemeasurable (hφ i).aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).measurable.aestronglyMeasurable,
    integral_coord_eq_zero ((hu.memLp_four _).integrable (by norm_num))
      (hu.integral_eq_zero _) i, mul_zero]

private theorem integral_covariateLagBlock_inner_sq {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t ℓ : ℕ} (hℓ : ℓ + 1 ≤ t) (v : EuclideanSpace ℝ (CovariateLagIdx p ℓ)) :
    ∫ ω, ⟪v, covariateLagBlock (fun s ↦ u s ω) t ℓ⟫_ℝ ^ 2 ∂μ = ‖v‖ ^ 2 := by
  have hev (ω) : ⟪v, covariateLagBlock (fun s ↦ u s ω) t ℓ⟫_ℝ ^ 2 =
      ⟪0 + ∑ i : Fin p, u (t - 1 - ℓ) ω i • lagSlice v i,
        auxCovariateBlock (fun s ↦ u s ω) t ℓ⟫_ℝ ^ 2 := by
    rw [zero_add, inner_covariateLagBlock_eval' v _ t]
  have hint : Integrable (fun ω ↦ ⟪0 + ∑ i : Fin p, u (t - 1 - ℓ) ω i • lagSlice v i,
        auxCovariateBlock (fun s ↦ u s ω) t ℓ⟫_ℝ ^ 2) μ := by
    have _ := hu.iIndepFun.isProbabilityMeasure; simp_rw [← hev]
    exact integrable_inner_sq
      (memLp_covariateLagBlock_four hu.iIndepFun hu.measurable hu.memLp_four hℓ) v
  simp_rw [hev]
  rw [integral_indep_inner_add_sum_smul_sq hu
    (indepFun_auxBlock_input hu.iIndepFun hu.measurable hℓ)
    (measurable_auxCovariateBlock hu.measurable t ℓ) 0 (lagSlice v) hint
    (fun z ↦ integral_auxCovariateBlock_inner_sq hu (by omega) z)]
  simp [norm_sq_lagSlice]

private def covariateTerm {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (i : Fin (L + 1)) (ω : Ω) : ℝ :=
  Fin.cases ⟪covariateProjZero v, u t ω⟫_ℝ
    (fun ℓ ↦ ⟪covariateProjLag v ℓ, covariateLagBlock (fun s ↦ u s ω) t ℓ.1⟫_ℝ) i

private def covariateProjNorm {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L))
    (i : Fin (L + 1)) : ℝ := Fin.cases ‖covariateProjZero v‖ (fun ℓ ↦ ‖covariateProjLag v ℓ‖) i

omit [MeasurableSpace Ω] in
private theorem inner_covariateVec_eq_sum_term {p L : ℕ}
    (v : EuclideanSpace ℝ (CovariateIdx p L)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (ω : Ω) : ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ =
      ∑ i : Fin (L + 1), covariateTerm v u t i ω := by
  rw [inner_covariateVec_eq_sum, Fin.sum_univ_succ]
  simp only [covariateTerm, Fin.cases_zero, Fin.cases_succ]

private theorem sum_covariateProjNorm_sq {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    ∑ i : Fin (L + 1), covariateProjNorm v i ^ 2 = ‖v‖ ^ 2 := by
  rw [Fin.sum_univ_succ]; simp only [covariateProjNorm, Fin.cases_zero, Fin.cases_succ]
  exact norm_covariateProj_sq_sum v

private theorem memLp_covariateTerm_four {p L : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hind : iIndepFun u μ) (hmeas : ∀ s, Measurable (u s)) (hu_lp : ∀ s, MemLp (u s) 4 μ)
    {t : ℕ} (hLt : L ≤ t) (v : EuclideanSpace ℝ (CovariateIdx p L)) (i : Fin (L + 1)) :
    MemLp (covariateTerm v u t i) 4 μ := by
  cases i using Fin.cases with
  | zero => exact (innerSL ℝ (covariateProjZero v)).comp_memLp' (hu_lp t)
  | succ ℓ =>
    exact (innerSL ℝ (covariateProjLag v ℓ)).comp_memLp'
      (memLp_covariateLagBlock_four hind hmeas hu_lp (by omega))

omit [MeasurableSpace Ω] in
private theorem measurable_blockSigma_covariateTerm {p L : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {t k : ℕ} (hk : k ≤ t)
    (v : EuclideanSpace ℝ (CovariateIdx p L)) {j : Fin (L + 1)} (hj : j.1 ≤ k) :
    Measurable[blockSigma u {s | t - k ≤ s ∧ s ≤ t}] (covariateTerm v u t j) := by
  cases j using Fin.cases with
  | zero =>
    exact (innerSL ℝ (covariateProjZero v)).continuous.measurable.comp
      (measurable_blockSigma_of_mem ⟨Nat.sub_le t k, le_rfl⟩)
  | succ ℓ =>
    have hj' : ℓ.1 + 1 ≤ k := by simpa using hj
    have hm := blockSigma_mono (Z := u) (S := {s | t - 1 - ℓ.1 ≤ s ∧ s ≤ t - 1})
      (T := {s | t - k ≤ s ∧ s ≤ t})
      fun s hs ↦ ⟨le_trans (by omega : t - k ≤ t - 1 - ℓ.1) hs.1, le_trans hs.2 (Nat.sub_le t 1)⟩
    exact ((innerSL ℝ (covariateProjLag v ℓ)).continuous.measurable.comp
      (measurable_blockSigma_covariateLagBlock t ℓ.1)).mono hm le_rfl

/-- Under `HasInputDistPropsNonneg`, `covariateVec` has zero mean for `L ≤ t`. -/
theorem integral_covariateVec_eq_zero {p : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ) {L t : ℕ} (hLt : L ≤ t) :
    ∫ ω, covariateVec (fun s ↦ u s ω) L t ∂μ = 0 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  have hint :=
    (memLp_covariateVec_four hu.iIndepFun hu.measurable hu.memLp_four hLt).integrable (by norm_num)
  ext idx; change (EuclideanSpace.proj (𝕜 := ℝ) idx) _ = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) idx).integral_comp_comm hint]
  cases idx with
  | inl i =>
    simpa using integral_coord_eq_zero ((hu.memLp_four t).integrable (by norm_num))
      (hu.integral_eq_zero t) i
  | inr s =>
    obtain ⟨ℓ, ij⟩ := s
    rw [show (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨ℓ, ij⟩))
        (covariateVec (fun s ↦ u s ω) L t)) = fun ω ↦ ⟪EuclideanSpace.single ij (1 : ℝ),
        covariateLagBlock (fun s ↦ u s ω) t ℓ.1⟫_ℝ from funext fun _ ↦ by
      simp [EuclideanSpace.inner_single_left]]
    simpa only [one_mul] using integral_block_mul_lag_eq_zero hu (by omega)
      (F := fun _ ↦ (1 : ℝ)) measurable_const (memLp_const 1) _

/-- Under `HasInputDistPropsNonneg`, `covariateVec` is isotropic for `L ≤ t`:
`∫ ω, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫ ^ 2 ∂μ = ‖v‖ ^ 2`. -/
theorem integral_inner_covariateVec_sq {p : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ) {L t : ℕ} (hLt : L ≤ t)
    (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    ∫ ω, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ∂μ = ‖v‖ ^ 2 := by
  have _ := hu.iIndepFun.isProbabilityMeasure; let W := covariateTerm v u t
  have hWi (i) := memLp_covariateTerm_four hu.iIndepFun hu.measurable hu.memLp_four hLt v i
  have hW_int (i j : Fin (L + 1)) : Integrable (fun ω ↦ W i ω * W j ω) μ :=
    ((hWi i).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
      ((hWi j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hdiag (i : Fin (L + 1)) : ∫ ω, W i ω * W i ω ∂μ = covariateProjNorm v i ^ 2 := by
    cases i using Fin.cases with
    | zero => simpa only [W, covariateTerm, covariateProjNorm, Fin.cases_zero, ← sq,
        real_inner_comm] using (hu.isIsotropicVec t).integral_inner_sq (covariateProjZero v)
    | succ ℓ => simpa only [W, covariateTerm, covariateProjNorm, Fin.cases_succ, ← sq] using
        integral_covariateLagBlock_inner_sq hu (by omega) (covariateProjLag v ℓ)
  have hoff {i j : Fin (L + 1)} (hij : i ≠ j) : ∫ ω, W i ω * W j ω ∂μ = 0 := by
    have hlt {a b : Fin (L + 1)} (hab : a < b) : ∫ ω, W a ω * W b ω ∂μ = 0 := by
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ ℓ =>
        exact integral_block_mul_lag_eq_zero hu (by omega)
          (measurable_blockSigma_covariateTerm (by omega) v (Nat.le_of_lt_succ hab))
          ((hWi a).mono_exponent (ENNReal.div_le_of_le_mul (by norm_num))) _
    rcases lt_or_gt_of_ne hij with h | h; exacts [hlt h, by simpa only [mul_comm] using hlt h]
  rw [show (fun ω ↦ ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2) =
      fun ω ↦ ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), W i ω * W j ω from funext fun ω ↦ by
    rw [inner_covariateVec_eq_sum_term, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hW_int i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hW_int _ j]
  rw [show (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), ∫ ω, W i ω * W j ω ∂μ) =
      ∑ i : Fin (L + 1), covariateProjNorm v i ^ 2 from Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ hoff hj.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag]]
  exact sum_covariateProjNorm_sq v

end CovariateIsotropy

/-! ### 7. Fourth-Moment Bounds for `covariateVec` (Appendix B.2, `main.tex:1785-1983`) -/

section FourthMomentCovariate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem memLp_add_sum_smul_four {p : ℕ} {α : Type*} [Fintype α] [IsFiniteMeasure μ]
    {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : MemLp Y 4 μ) (w : EuclideanSpace ℝ α)
    (M : Fin p → EuclideanSpace ℝ α) : MemLp (fun ω ↦ w + ∑ i : Fin p, Y ω i • M i) 4 μ :=
  let T := ∑ i : Fin p, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (M i)
  ((memLp_const w).add (T.comp_memLp' hY)).ae_eq (Filter.Eventually.of_forall fun _ ↦ by simp [T])

private theorem integrable_mul_norm_add_sum_smul_sq {p : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [IsFiniteMeasure μ] {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : MemLp Y 4 μ) (c : ℝ)
    (w : EuclideanSpace ℝ α) (M : Fin p → EuclideanSpace ℝ α) (w' : EuclideanSpace ℝ β)
    (N : Fin p → EuclideanSpace ℝ β) : Integrable (fun ω ↦
      c * ‖w + ∑ i : Fin p, Y ω i • M i‖ ^ 2 * ‖w' + ∑ i : Fin p, Y ω i • N i‖ ^ 2) μ :=
  (((memLp_sq_of_memLp_four (memLp_add_sum_smul_four hY w M).norm).integrable_mul
    (memLp_sq_of_memLp_four (memLp_add_sum_smul_four hY w' N).norm)).const_mul c).congr
    (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

private theorem integral_add_four {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ ω, (f₁ ω + f₂ ω) + (f₃ ω + f₄ ω) ∂μ =
      ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ + ∫ ω, f₄ ω ∂μ := by
  rw [integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (g := fun ω ↦ f₃ ω + f₄ ω)
    (h₁.add h₂) (h₃.add h₄), integral_add h₁ h₂, integral_add h₃ h₄]; ring

private theorem integral_add_five {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω ∂μ =
      ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ + ∫ ω, f₄ ω ∂μ + ∫ ω, f₅ ω ∂μ := by
  rw [integral_add (f := fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) (((h₁.add h₂).add h₃).add h₄) h₅,
    integral_add (f := fun ω ↦ f₁ ω + f₂ ω + f₃ ω) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (h₁.add h₂) h₃, integral_add h₁ h₂]

private theorem integral_cross_expand_bound {p : ℕ} [IsProbabilityMeasure μ]
    {γ c c' sM sN : ℝ} {vM vN : EuclideanSpace ℝ (Fin p)} {A B P Q : Ω → ℝ}
    (hA2 : MemLp A 2 μ) (hB2 : MemLp B 2 μ) (hP2 : MemLp P 2 μ) (hQ2 : MemLp Q 2 μ)
    (hA0 : ∫ ω, A ω ∂μ = 0) (hB0 : ∫ ω, B ω ∂μ = 0) (hP_int : ∫ ω, P ω ∂μ = sM)
    (hQ_int : ∫ ω, Q ω ∂μ = sN) (hAB : ∫ ω, A ω * B ω ∂μ = 4 * ⟪vM, vN⟫_ℝ)
    (hAQ : ∫ ω, A ω * Q ω ∂μ = 0) (hPB : ∫ ω, P ω * B ω ∂μ = 0)
    (hPQ : ∫ ω, P ω * Q ω ∂μ ≤ γ * sM * sN) (hvM : ‖vM‖ ^ 2 ≤ c * sM)
    (hvN : ‖vN‖ ^ 2 ≤ c' * sN) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hsM : 0 ≤ sM) (hsN : 0 ≤ sN) :
    ∫ ω, (c + A ω + P ω) * (c' + B ω + Q ω) ∂μ ≤ max 3 γ * (c + sM) * (c' + sN) := by
  have ic (x : ℝ) {f : Ω → ℝ} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ x * f ω) μ :=
    (hf.integrable (by norm_num)).const_mul x
  have im {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg
  have ia {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
      Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
  have hzero : ∫ ω, (c * B ω + c' * A ω) + (A ω * Q ω + P ω * B ω) ∂μ = 0 := by
    rw [integral_add_four (ic c hB2) (ic c' hA2) (im hA2 hQ2) (im hP2 hB2),
      integral_const_mul, integral_const_mul, hB0, hA0, hAQ, hPB]; ring
  have hint : ∫ ω, (c + A ω + P ω) * (c' + B ω + Q ω) ∂μ =
      c * c' + c * sN + c' * sM + 4 * ⟪vM, vN⟫_ℝ + ∫ ω, P ω * Q ω ∂μ := by
    rw [show (fun ω ↦ (c + A ω + P ω) * (c' + B ω + Q ω)) = fun ω ↦
        ((c * c' + c * Q ω) + (c' * P ω + (A ω * B ω + P ω * Q ω))) +
          ((c * B ω + c' * A ω) + (A ω * Q ω + P ω * B ω)) from funext fun _ ↦ by ring,
      integral_add (ia (ia (integrable_const _) (ic c hQ2))
          (ia (ic c' hP2) (ia (im hA2 hB2) (im hP2 hQ2))))
        (ia (ia (ic c hB2) (ic c' hA2)) (ia (im hA2 hQ2) (im hP2 hB2))), hzero, add_zero,
      integral_add_four (integrable_const _) (ic c hQ2) (ic c' hP2)
        (ia (im hA2 hB2) (im hP2 hQ2)),
      integral_add (im hA2 hB2) (im hP2 hQ2), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hQ_int, hP_int, hAB]; ring
  have h4 : 4 * ⟪vM, vN⟫_ℝ ≤ 2 * (c * sN + c' * sM) := by
    have hm : ‖vM‖ ^ 2 * ‖vN‖ ^ 2 ≤ (c * sM) * (c' * sN) :=
      mul_le_mul hvM hvN (sq_nonneg _) (by positivity)
    have hsq : (2 * (‖vM‖ * ‖vN‖)) ^ 2 ≤ (c * sN + c' * sM) ^ 2 := by
      nlinarith [hm, sq_nonneg (c * sN - c' * sM)]
    have hle : 2 * (‖vM‖ * ‖vN‖) ≤ c * sN + c' * sM := le_of_sq_le_sq hsq (by positivity)
    linarith [real_inner_le_norm vM vN, hle]
  calc ∫ ω, (c + A ω + P ω) * (c' + B ω + Q ω) ∂μ
      = c * c' + c * sN + c' * sM + 4 * ⟪vM, vN⟫_ℝ + ∫ ω, P ω * Q ω ∂μ := hint
    _ ≤ 1 * (c * c') + 3 * (c * sN) + 3 * (c' * sM) + γ * (sM * sN) := by linarith [h4, hPQ]
    _ ≤ max 3 γ * (c * c') + max 3 γ * (c * sN) + max 3 γ * (c' * sM) + max 3 γ * (sM * sN) := by
        gcongr <;> linarith [le_max_left 3 γ, le_max_right 3 γ]
    _ = max 3 γ * (c + sM) * (c' + sN) := by ring

private theorem norm_toLp_inner_sq_le {p : ℕ} {δ : Type*} [Fintype δ] (z : EuclideanSpace ℝ δ)
    (K : Fin p → EuclideanSpace ℝ δ) :
    ‖WithLp.toLp 2 (fun i ↦ ⟪z, K i⟫_ℝ)‖ ^ 2 ≤ ‖z‖ ^ 2 * ∑ i : Fin p, ‖K i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.toLp_apply, ← sq_abs ⟪z, K i⟫_ℝ, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z (K i)) 2

private theorem integral_sum_inner_sq {p : ℕ} {δ : Type*} [Fintype δ]
    {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY2 : MemLp Y 2 μ) (hY_iso : IsIsotropicVec Y μ)
    (k : δ → EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ∑ d : δ, ⟪Y ω, k d⟫_ℝ ^ 2 ∂μ = ∑ d : δ, ‖k d‖ ^ 2 := by
  rw [integral_finsetSum _ fun d _ ↦ integrable_sq_of_memLp_two (memLp_inner_of_memLp hY2 (k d))]
  simp_rw [hY_iso.integral_inner_sq (k _)]

private theorem integral_two_inner_mul_sum_inner_sq {p : ℕ} {δ : Type*} [Fintype δ]
    [IsFiniteMeasure μ] {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY_lp : MemLp Y 4 μ)
    (hY_3 : HasZeroThirdMomentMarginals Y μ) (v : EuclideanSpace ℝ (Fin p))
    (k : δ → EuclideanSpace ℝ (Fin p)) :
    ∫ ω, (2 * ⟪Y ω, v⟫_ℝ) * ∑ d : δ, ⟪Y ω, k d⟫_ℝ ^ 2 ∂μ = 0 := by
  rw [show (fun ω ↦ (2 * ⟪Y ω, v⟫_ℝ) * ∑ d : δ, ⟪Y ω, k d⟫_ℝ ^ 2) = fun ω ↦
      ∑ d : δ, 2 * (⟪Y ω, v⟫_ℝ * ⟪Y ω, k d⟫_ℝ ^ 2) from funext fun _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun d _ ↦ (integrable_four_mul_two (memLp_inner_of_memLp hY_lp v)
      (memLp_sq_of_memLp_four (memLp_inner_of_memLp hY_lp (k d)))).const_mul 2]
  exact Finset.sum_eq_zero fun d _ ↦ by
    rw [integral_const_mul, hY_3.integral_inner_mul_inner_sq hY_lp, mul_zero]

private theorem integral_add_sum_smul_norm_sq_mul_le {p : ℕ} {α β : Type*} [Fintype α]
    [Fintype β] [IsProbabilityMeasure μ] {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY_lp : MemLp Y 4 μ)
    (hY_mean : ∫ ω, Y ω ∂μ = 0) (hY_iso : IsIsotropicVec Y μ)
    (hY_3 : HasZeroThirdMomentMarginals Y μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hY_hc : IsHypercontractive Y γ μ) (w : EuclideanSpace ℝ α)
    (M : Fin p → EuclideanSpace ℝ α) (w' : EuclideanSpace ℝ β) (N : Fin p → EuclideanSpace ℝ β) :
    ∫ ω, ‖w + ∑ i : Fin p, Y ω i • M i‖ ^ 2 * ‖w' + ∑ i : Fin p, Y ω i • N i‖ ^ 2 ∂μ ≤
      max 3 γ * (‖w‖ ^ 2 + ∑ i : Fin p, ‖M i‖ ^ 2) * (‖w'‖ ^ 2 + ∑ i : Fin p, ‖N i‖ ^ 2) := by
  have hY2 : MemLp Y 2 μ := hY_lp.mono_exponent (by norm_num)
  let vM := WithLp.toLp 2 (fun i ↦ ⟪w, M i⟫_ℝ); let vN := WithLp.toLp 2 (fun i ↦ ⟪w', N i⟫_ℝ)
  let m (a : α) := WithLp.toLp 2 (fun i ↦ M i a); let n (b : β) := WithLp.toLp 2 (fun i ↦ N i b)
  have hl2 (v) : MemLp (fun ω ↦ 2 * ⟪Y ω, v⟫_ℝ) 2 μ := (memLp_inner_of_memLp hY2 v).const_mul 2
  have hlin (v) : ∫ ω, 2 * ⟪Y ω, v⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, integral_inner_eq_zero (hY_lp.integrable (by norm_num)) hY_mean,
      mul_zero]
  have hAB : ∫ ω, (2 * ⟪Y ω, vM⟫_ℝ) * (2 * ⟪Y ω, vN⟫_ℝ) ∂μ = 4 * ⟪vM, vN⟫_ℝ := by
    rw [show (fun ω ↦ (2 * ⟪Y ω, vM⟫_ℝ) * (2 * ⟪Y ω, vN⟫_ℝ)) = fun ω ↦
        4 * (⟪Y ω, vM⟫_ℝ * ⟪Y ω, vN⟫_ℝ) from funext fun _ ↦ by ring,
      integral_const_mul, hY_iso.integral_inner_mul_inner hY2]
  rw [show (fun ω ↦ ‖w + ∑ i : Fin p, Y ω i • M i‖ ^ 2 * ‖w' + ∑ i : Fin p, Y ω i • N i‖ ^ 2) =
      fun ω ↦ (‖w‖ ^ 2 + 2 * ⟪Y ω, vM⟫_ℝ + ∑ a : α, ⟪Y ω, m a⟫_ℝ ^ 2) *
        (‖w'‖ ^ 2 + 2 * ⟪Y ω, vN⟫_ℝ + ∑ b : β, ⟪Y ω, n b⟫_ℝ ^ 2) from
    funext fun ω ↦ by rw [norm_add_sum_smul_sq w M (Y ω), norm_add_sum_smul_sq w' N (Y ω)]]
  refine (integral_cross_expand_bound (hl2 vM) (hl2 vN)
    (memLp_finsetSum Finset.univ fun a _ ↦
      memLp_sq_of_memLp_four (memLp_inner_of_memLp hY_lp (m a)))
    (memLp_finsetSum Finset.univ fun b _ ↦
      memLp_sq_of_memLp_four (memLp_inner_of_memLp hY_lp (n b)))
    (hlin vM) (hlin vN) (integral_sum_inner_sq hY2 hY_iso m) (integral_sum_inner_sq hY2 hY_iso n)
    hAB (integral_two_inner_mul_sum_inner_sq hY_lp hY_3 vM n)
    (by simpa only [mul_comm] using integral_two_inner_mul_sum_inner_sq hY_lp hY_3 vN m)
    (integral_sum_inner_sq_mul_sum_inner_sq_le hγ hY_lp hY_iso hY_hc m n)
    ((norm_toLp_inner_sq_le w M).trans_eq (by rw [sum_norm_transpose_sq]))
    ((norm_toLp_inner_sq_le w' N).trans_eq (by rw [sum_norm_transpose_sq]))
    (sq_nonneg _) (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_
  rw [sum_norm_transpose_sq M, sum_norm_transpose_sq N]

private theorem integral_indep_inner_add_sum_smul_sq_mul_le {p : ℕ} {δ α β : Type*}
    [MeasurableSpace δ] [Fintype α] [Fintype β] {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    (hu : HasInputDistPropsNonneg u γ μ) {X : Ω → δ} {k : ℕ} (hXY : IndepFun X (u k) μ)
    (hX : Measurable X) (A : δ → EuclideanSpace ℝ α) (B : δ → EuclideanSpace ℝ β)
    (hA : Measurable A) (hB : Measurable B) (w₁ : EuclideanSpace ℝ α)
    (M₁ : Fin p → EuclideanSpace ℝ α) (w₂ : EuclideanSpace ℝ β) (M₂ : Fin p → EuclideanSpace ℝ β)
    {c : ℝ} (hc : 0 ≤ c) (hint : Integrable (fun ω ↦
      ⟪w₁ + ∑ i : Fin p, u k ω i • M₁ i, A (X ω)⟫_ℝ ^ 2 *
      ⟪w₂ + ∑ i : Fin p, u k ω i • M₂ i, B (X ω)⟫_ℝ ^ 2) μ)
    (hb : ∀ z₁ z₂, ∫ ω, ⟪z₁, A (X ω)⟫_ℝ ^ 2 * ⟪z₂, B (X ω)⟫_ℝ ^ 2 ∂μ ≤
      c * ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2) :
    ∫ ω, ⟪w₁ + ∑ i : Fin p, u k ω i • M₁ i, A (X ω)⟫_ℝ ^ 2 *
        ⟪w₂ + ∑ i : Fin p, u k ω i • M₂ i, B (X ω)⟫_ℝ ^ 2 ∂μ ≤
      c * max 3 γ * (‖w₁‖ ^ 2 + ∑ i : Fin p, ‖M₁ i‖ ^ 2) *
        (‖w₂‖ ^ 2 + ∑ i : Fin p, ‖M₂ i‖ ^ 2) := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let f : δ × EuclideanSpace ℝ (Fin p) → ℝ := fun xy ↦
    ⟪w₁ + ∑ i : Fin p, xy.2 i • M₁ i, A xy.1⟫_ℝ ^ 2 *
      ⟪w₂ + ∑ i : Fin p, xy.2 i • M₂ i, B xy.1⟫_ℝ ^ 2
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦
    c * ‖w₁ + ∑ i : Fin p, y i • M₁ i‖ ^ 2 * ‖w₂ + ∑ i : Fin p, y i • M₂ i‖ ^ 2
  have hf_m : Measurable f := ((continuous_inner.measurable.comp (((continuous_add_sum_smul w₁
    M₁).measurable.comp measurable_snd).prodMk (hA.comp measurable_fst))).pow_const 2).mul
    ((continuous_inner.measurable.comp (((continuous_add_sum_smul w₂ M₂).measurable.comp
      measurable_snd).prodMk (hB.comp measurable_fst))).pow_const 2)
  have hg_m : Measurable g := (measurable_const.mul ((continuous_add_sum_smul w₁
    M₁).measurable.norm.pow_const 2)).mul
    ((continuous_add_sum_smul w₂ M₂).measurable.norm.pow_const 2)
  refine (integral_indepFun_le_of_forall hXY hX (hu.measurable k) hf_m hint hg_m
    (integrable_mul_norm_add_sum_smul_sq (hu.memLp_four k) c w₁ M₁ w₂ M₂)
    fun y ↦ hb (w₁ + ∑ i : Fin p, y i • M₁ i) (w₂ + ∑ i : Fin p, y i • M₂ i)).trans ?_
  rw [show (fun ω ↦ g (u k ω)) = fun ω ↦ c * (‖w₁ + ∑ i : Fin p, u k ω i • M₁ i‖ ^ 2 *
      ‖w₂ + ∑ i : Fin p, u k ω i • M₂ i‖ ^ 2) from funext fun _ ↦ by dsimp only [g]; ring,
    integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_add_sum_smul_norm_sq_mul_le (hu.memLp_four k)
    (hu.integral_eq_zero k) (hu.isIsotropicVec k) (hu.hasZeroThirdMomentMarginals k)
    (by linarith [hu.one_le]) (hu.isHypercontractive k) w₁ M₁ w₂ M₂) hc).trans_eq (by ring)

/-- Fourth-moment cross bound for `auxCovariateBlock` (`\label{eq:forth_cross_tiltil}`,
`main.tex:1823`): `∫ ω, ⟪q, [\tilde{\tilde{u}}_t]_k⟫^2 * ⟪q', [\tilde{\tilde{u}}_t]_k⟫^2 ∂μ ≤`
`(max 3 γ)^k ‖q‖^2 ‖q'‖^2`. -/
theorem integral_auxCovariateBlock_sq_mul_sq_le {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t k : ℕ} (hk : k ≤ t) (q q' : EuclideanSpace ℝ (Fin k → Fin (p + 1))) :
    ∫ ω, ⟪q, auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 2 *
        ⟪q', auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 2 ∂μ ≤
      max 3 γ ^ k * ‖q‖ ^ 2 * ‖q'‖ ^ 2 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  induction k generalizing t with
  | zero =>
    have hc (v : EuclideanSpace ℝ (Fin 0 → Fin (p + 1))) (ω : Ω) :
        ⟪v, auxCovariateBlock (fun s ↦ u s ω) t 0⟫_ℝ ^ 2 = (v Fin.elim0) ^ 2 := by
      rw [PiLp.inner_apply, sum_fin_zero, auxCovariateBlock_apply]; simp [conj_trivial]
    simp_rw [hc q, hc q', integral_const, probReal_univ, one_smul, EuclideanSpace.real_norm_sq_eq,
      sum_fin_zero, pow_zero, one_mul, le_rfl]
  | succ k ih =>
    have hev (r : EuclideanSpace ℝ (Fin (k + 1) → Fin (p + 1))) (ω : Ω) :
        ⟪r, auxCovariateBlock (fun s ↦ u s ω) t (k + 1)⟫_ℝ = ⟪finSuccSlice r 0 +
          ∑ i : Fin p, u (t - 1 - k) ω i • finSuccSlice r i.succ,
            auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ := by
      rw [inner_auxCovariateBlock_succ_eq r _ t, sum_augmentedInput_smul]
    have hint : Integrable (fun ω ↦
        ⟪finSuccSlice q 0 + ∑ i : Fin p, u (t - 1 - k) ω i • finSuccSlice q i.succ,
          auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 2 *
        ⟪finSuccSlice q' 0 + ∑ i : Fin p, u (t - 1 - k) ω i • finSuccSlice q' i.succ,
          auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 2) μ := by
      simp_rw [← hev]
      have hlp := memLp_auxCovariateBlock_four hu.iIndepFun hu.measurable hu.memLp_four hk
      exact (memLp_sq_of_memLp_four (memLp_inner_left hlp q)).integrable_mul
        (memLp_sq_of_memLp_four (memLp_inner_left hlp q'))
    simp_rw [hev q, hev q']
    refine (integral_indep_inner_add_sum_smul_sq_mul_le hu
      (indepFun_auxBlock_input hu.iIndepFun hu.measurable hk)
      (measurable_auxCovariateBlock hu.measurable t k) id id measurable_id measurable_id
      (finSuccSlice q 0) (fun i ↦ finSuccSlice q i.succ)
      (finSuccSlice q' 0) (fun i ↦ finSuccSlice q' i.succ) (by positivity) hint
      fun z₁ z₂ ↦ ih (by omega) z₁ z₂).trans_eq ?_
    have hnq := norm_sq_finSuccSlice q; have hnq' := norm_sq_finSuccSlice q'
    rw [Fin.sum_univ_succ] at hnq hnq'; rw [hnq, hnq', pow_succ']; ring

/-- Fourth-moment bound for `auxCovariateBlock` (`\label{eq:forth_ind_tiltil}`,
`main.tex:1925`): `∫ ω, ⟪q, [\tilde{\tilde{u}}_t]_k⟫^4 ∂μ ≤ (max 3 γ)^k ‖q‖^4`. -/
theorem integral_auxCovariateBlock_pow_four_le {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t k : ℕ} (hk : k ≤ t) (q : EuclideanSpace ℝ (Fin k → Fin (p + 1))) :
    ∫ ω, ⟪q, auxCovariateBlock (fun s ↦ u s ω) t k⟫_ℝ ^ 4 ∂μ ≤ max 3 γ ^ k * ‖q‖ ^ 4 := by
  simpa only [show ∀ z : ℝ, z ^ 4 = z ^ 2 * z ^ 2 by intro; ring, mul_assoc,
    show ‖q‖ ^ 4 = ‖q‖ ^ 2 * ‖q‖ ^ 2 by ring] using
    integral_auxCovariateBlock_sq_mul_sq_le hu hk q q

private def lagHeadEquiv (p ℓ : ℕ) :
    CovariateLagIdx p (ℓ + 1) ≃ Fin (p + 1) × CovariateLagIdx p ℓ where
  toFun x := (x.1 0, Fin.tail x.1, x.2); invFun y := (Fin.cons y.1 y.2.1, y.2.2)
  left_inv x := Prod.ext (Fin.cons_self_tail x.1) rfl
  right_inv _ := Prod.ext (by simp) (Prod.ext (by simp) rfl)

private theorem covariateLagBlock_succ_apply {p ℓ : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (j : Fin (p + 1)) (idx : Fin ℓ → Fin (p + 1)) (i : Fin p) :
    covariateLagBlock u t (ℓ + 1) (Fin.cons j idx, i) =
      augmentedInput (u (t - 1)) j * covariateLagBlock u (t - 1) ℓ (idx, i) := by
  have hp (r : Fin ℓ) : t - 1 - (r.1 + 1) = t - 1 - 1 - r.1 := by omega
  simp only [covariateLagBlock_apply, auxCovariateBlock_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ, hp]
  rw [show t - 1 - (ℓ + 1) = t - 1 - 1 - ℓ by omega]; ring

private def lagHeadSlice {p ℓ : ℕ} (v : EuclideanSpace ℝ (CovariateLagIdx p (ℓ + 1)))
    (j : Fin (p + 1)) : EuclideanSpace ℝ (CovariateLagIdx p ℓ) :=
  WithLp.toLp 2 (fun idx_i ↦ v (Fin.cons j idx_i.1, idx_i.2))

private theorem norm_sq_lagHeadSlice {p ℓ : ℕ}
    (v : EuclideanSpace ℝ (CovariateLagIdx p (ℓ + 1))) :
    ∑ j : Fin (p + 1), ‖lagHeadSlice v j‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, lagHeadSlice]
  exact ((Fintype.sum_equiv (lagHeadEquiv p ℓ) _ (fun y ↦ v (Fin.cons y.1 y.2.1, y.2.2) ^ 2)
    fun x ↦ by dsimp [lagHeadEquiv]; rw [Fin.cons_self_tail]).trans
    (Fintype.sum_prod_type _)).symm

private theorem inner_covariateLagBlock_succ {p ℓ : ℕ}
    (v : EuclideanSpace ℝ (CovariateLagIdx p (ℓ + 1))) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) : ⟪v, covariateLagBlock u t (ℓ + 1)⟫_ℝ =
      ⟪lagHeadSlice v 0 + ∑ i : Fin p, u (t - 1) i • lagHeadSlice v i.succ,
        covariateLagBlock u (t - 1) ℓ⟫_ℝ := by
  rw [← sum_augmentedInput_smul (lagHeadSlice v) (u (t - 1)), sum_inner]
  simp only [inner_smul_left, PiLp.inner_apply, lagHeadSlice, RCLike.inner_apply, conj_trivial]
  refine (Fintype.sum_equiv (lagHeadEquiv p ℓ) _ (fun y ↦ v (Fin.cons y.1 y.2.1, y.2.2) *
    covariateLagBlock u t (ℓ + 1) (Fin.cons y.1 y.2.1, y.2.2)) fun x ↦ by
      dsimp [lagHeadEquiv]; rw [Fin.cons_self_tail, mul_comm]).trans ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨idx, i⟩ _ ↦ ?_
  rw [covariateLagBlock_succ_apply]; ring

private def lagZeroToFin {p : ℕ} (v : EuclideanSpace ℝ (CovariateLagIdx p 0)) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i ↦ v (Fin.elim0, i))

private theorem norm_lagZeroToFin_sq {p : ℕ} (v : EuclideanSpace ℝ (CovariateLagIdx p 0)) :
    ‖lagZeroToFin v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, lagZeroToFin]; rw [Fintype.sum_prod_type, sum_fin_zero]

private theorem inner_covariateLagBlock_zero {p : ℕ}
    (v : EuclideanSpace ℝ (CovariateLagIdx p 0)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    ⟪v, covariateLagBlock u t 0⟫_ℝ = ⟪u (t - 1), lagZeroToFin v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, lagZeroToFin]
  rw [Fintype.sum_prod_type, sum_fin_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [covariateLagBlock_apply, auxCovariateBlock_apply, mul_comm]

private theorem integrable_covariateLagBlock_sq_mul_sq {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hind : iIndepFun u μ) (hmeas : ∀ s, Measurable (u s))
    (hu_lp : ∀ s, MemLp (u s) 4 μ) {t k₁ k₂ : ℕ} (hk₁ : k₁ + 1 ≤ t) (hk₂ : k₂ + 1 ≤ t)
    (w₁ : EuclideanSpace ℝ (CovariateLagIdx p k₁))
    (w₂ : EuclideanSpace ℝ (CovariateLagIdx p k₂)) :
    Integrable (fun ω ↦ ⟪w₁, covariateLagBlock (fun s ↦ u s ω) t k₁⟫_ℝ ^ 2 *
      ⟪w₂, covariateLagBlock (fun s ↦ u s ω) t k₂⟫_ℝ ^ 2) μ :=
  (memLp_sq_of_memLp_four (memLp_inner_left (memLp_covariateLagBlock_four hind hmeas
    hu_lp hk₁) w₁)).integrable_mul (memLp_sq_of_memLp_four (memLp_inner_left
      (memLp_covariateLagBlock_four hind hmeas hu_lp hk₂) w₂))

private theorem integral_covariateLagBlock_sq_mul_sq_le {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (hℓ₂ : ℓ₂ + 1 ≤ t)
    (v₁ : EuclideanSpace ℝ (CovariateLagIdx p ℓ₁))
    (v₂ : EuclideanSpace ℝ (CovariateLagIdx p ℓ₂)) :
    ∫ ω, ⟪v₁, covariateLagBlock (fun s ↦ u s ω) t ℓ₁⟫_ℝ ^ 2 *
        ⟪v₂, covariateLagBlock (fun s ↦ u s ω) t ℓ₂⟫_ℝ ^ 2 ∂μ ≤
      max 3 γ ^ (ℓ₁ + 1) * ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
  have _ := hu.iIndepFun.isProbabilityMeasure; have hm := hu.measurable; have hlp := hu.memLp_four
  induction ℓ₁ generalizing t ℓ₂ with
  | zero =>
    cases ℓ₂ with
    | zero =>
      simpa only [inner_covariateLagBlock_zero, norm_lagZeroToFin_sq, Finset.univ_unique,
        Finset.sum_const, Finset.card_singleton, nsmul_eq_mul, Nat.cast_one, one_mul, zero_add,
        pow_one] using integral_sum_inner_sq_mul_sum_inner_sq_le (by positivity) (hlp (t - 1))
          (hu.isIsotropicVec (t - 1)) ((hu.isHypercontractive (t - 1)).mono (le_max_right 3 γ))
          (fun _ : Unit ↦ lagZeroToFin v₁) (fun _ : Unit ↦ lagZeroToFin v₂)
    | succ m =>
      let e₁ : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ ↦ 1
      let M₁ : Fin p → EuclideanSpace ℝ Unit := fun i ↦ WithLp.toLp 2 fun _ ↦ lagZeroToFin v₁ i
      have hM₁_sq : ∑ i : Fin p, ‖M₁ i‖ ^ 2 = ‖v₁‖ ^ 2 := by
        simpa [EuclideanSpace.real_norm_sq_eq, M₁] using norm_lagZeroToFin_sq v₁
      have hv₁_eq (ω : Ω) : ⟪v₁, covariateLagBlock (fun s ↦ u s ω) t 0⟫_ℝ =
          ⟪0 + ∑ i : Fin p, u (t - 1) ω i • M₁ i, e₁⟫_ℝ := by
        rw [inner_covariateLagBlock_zero, PiLp.inner_apply, PiLp.inner_apply]
        simp [RCLike.inner_apply, conj_trivial, M₁, e₁, lagZeroToFin, mul_comm]
      have hXY := indepFun_blockSigma_pair hu.iIndepFun hm
        (Set.disjoint_singleton_right.mpr fun h ↦ by dsimp at h; omega)
        (measurable_blockSigma_covariateLagBlock (t - 1) m)
        (measurable_blockSigma_of_mem (Set.mem_singleton (t - 1)))
      have hint : Integrable (fun ω ↦ ⟪0 + ∑ i : Fin p, u (t - 1) ω i • M₁ i, e₁⟫_ℝ ^ 2 *
          ⟪lagHeadSlice v₂ 0 + ∑ i : Fin p, u (t - 1) ω i • lagHeadSlice v₂ i.succ,
            covariateLagBlock (fun s ↦ u s ω) (t - 1) m⟫_ℝ ^ 2) μ :=
        (integrable_covariateLagBlock_sq_mul_sq hu.iIndepFun hm hlp (by omega) hℓ₂ v₁ v₂).congr
          (Filter.Eventually.of_forall fun ω ↦ by
            dsimp only; rw [hv₁_eq ω, inner_covariateLagBlock_succ v₂ _ t])
      have hb (z₁ : EuclideanSpace ℝ Unit) (z₂ : EuclideanSpace ℝ (CovariateLagIdx p m)) :
          ∫ ω, ⟪z₁, e₁⟫_ℝ ^ 2 * ⟪z₂, covariateLagBlock (fun s ↦ u s ω) (t - 1) m⟫_ℝ ^ 2 ∂μ ≤
            1 * ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 := by
        rw [integral_const_mul, show ⟪z₁, e₁⟫_ℝ ^ 2 = ‖z₁‖ ^ 2 by
          simp [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, e₁],
          integral_covariateLagBlock_inner_sq hu (by omega), one_mul]
      simp_rw [hv₁_eq, inner_covariateLagBlock_succ v₂ _ t]
      refine (integral_indep_inner_add_sum_smul_sq_mul_le hu hXY
        (measurable_covariateLagBlock_eval hm (t - 1) m) (fun _ ↦ e₁) id measurable_const
        measurable_id 0 M₁ (lagHeadSlice v₂ 0) (fun i ↦ lagHeadSlice v₂ i.succ)
        zero_le_one hint hb).trans_eq ?_
      have hn2 := norm_sq_lagHeadSlice v₂; rw [Fin.sum_univ_succ] at hn2
      rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, hM₁_sq, hn2, one_mul, pow_one]
  | succ ℓ₁ ih =>
    cases ℓ₂ with
    | zero => omega
    | succ ℓ₂ =>
      let X (ω : Ω) := (covariateLagBlock (fun s ↦ u s ω) (t - 1) ℓ₁,
        covariateLagBlock (fun s ↦ u s ω) (t - 1) ℓ₂)
      have hm_sub (k : ℕ) := blockSigma_mono (Z := u) (S := {s | (t - 1) - 1 - k ≤ s ∧
        s ≤ (t - 1) - 1}) (T := {s | s ≤ t - 2}) fun s hs ↦ by dsimp at hs ⊢; omega
      have hXY : IndepFun X (u (t - 1)) μ := indepFun_blockSigma_pair hu.iIndepFun hm
        (Set.disjoint_singleton_right.mpr fun h ↦ by dsimp at h; omega)
        (((measurable_blockSigma_covariateLagBlock (t - 1) ℓ₁).mono (hm_sub ℓ₁) le_rfl).prodMk
          ((measurable_blockSigma_covariateLagBlock (t - 1) ℓ₂).mono (hm_sub ℓ₂) le_rfl))
        (measurable_blockSigma_of_mem (Set.mem_singleton (t - 1)))
      have hint : Integrable (fun ω ↦
          ⟪lagHeadSlice v₁ 0 + ∑ i : Fin p, u (t - 1) ω i • lagHeadSlice v₁ i.succ, (X ω).1⟫_ℝ ^ 2
          * ⟪lagHeadSlice v₂ 0 + ∑ i : Fin p, u (t - 1) ω i • lagHeadSlice v₂ i.succ,
            (X ω).2⟫_ℝ ^ 2) μ :=
        (integrable_covariateLagBlock_sq_mul_sq hu.iIndepFun hm hlp (by omega) hℓ₂ v₁ v₂).congr
          (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only [X]
            rw [inner_covariateLagBlock_succ v₁ _ t, inner_covariateLagBlock_succ v₂ _ t])
      simp_rw [inner_covariateLagBlock_succ v₁ _ t, inner_covariateLagBlock_succ v₂ _ t]
      refine (integral_indep_inner_add_sum_smul_sq_mul_le hu hXY
        ((measurable_covariateLagBlock_eval hm (t - 1) ℓ₁).prodMk
          (measurable_covariateLagBlock_eval hm (t - 1) ℓ₂)) Prod.fst Prod.snd measurable_fst
        measurable_snd (lagHeadSlice v₁ 0) (fun i ↦ lagHeadSlice v₁ i.succ)
        (lagHeadSlice v₂ 0) (fun i ↦ lagHeadSlice v₂ i.succ) (c := max 3 γ ^ (ℓ₁ + 1))
        (by positivity) hint fun z₁ z₂ ↦ ih (by omega) (by omega) z₁ z₂).trans_eq ?_
      have hn1 := norm_sq_lagHeadSlice v₁; have hn2 := norm_sq_lagHeadSlice v₂
      rw [Fin.sum_univ_succ] at hn1 hn2; rw [hn1, hn2, pow_succ']; ring

private theorem integral_covariateTerm_pow_four_le {p L : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t : ℕ} (hLt : L ≤ t) (v : EuclideanSpace ℝ (CovariateIdx p L)) (i : Fin (L + 1)) :
    ∫ ω, covariateTerm v u t i ω ^ 4 ∂μ ≤ max 3 γ ^ (max 1 i.1) * covariateProjNorm v i ^ 4 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  cases i using Fin.cases with
  | zero =>
    have h4 := (hu.isHypercontractive t).integral_inner_pow_four_le (covariateProjZero v)
    rw [(hu.isIsotropicVec t).integral_inner_sq (covariateProjZero v)] at h4
    simpa only [covariateTerm, covariateProjNorm, Fin.cases_zero, Fin.val_zero,
      show max 1 0 = 1 by norm_num, pow_one, real_inner_comm (covariateProjZero v),
      show ‖covariateProjZero v‖ ^ 4 = (‖covariateProjZero v‖ ^ 2) ^ 2 by ring] using
      h4.trans (mul_le_mul_of_nonneg_right (le_max_right 3 γ) (sq_nonneg _))
  | succ ℓ =>
    simpa only [covariateTerm, covariateProjNorm, Fin.cases_succ, Fin.val_succ,
      show max 1 (ℓ.1 + 1) = ℓ.1 + 1 by omega, show ∀ z : ℝ, z ^ 4 = z ^ 2 * z ^ 2 by intro; ring,
      show ‖covariateProjLag v ℓ‖ ^ 4 = ‖covariateProjLag v ℓ‖ ^ 2 * ‖covariateProjLag v ℓ‖ ^ 2
        by ring, mul_assoc] using integral_covariateLagBlock_sq_mul_sq_le hu le_rfl (by omega)
        (covariateProjLag v ℓ) (covariateProjLag v ℓ)

private theorem integral_covariateTerm_sq_mul_sq_le {p L : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t : ℕ} (hLt : L ≤ t) (v : EuclideanSpace ℝ (CovariateIdx p L))
    {i j : Fin (L + 1)} (hij : i ≠ j) :
    ∫ ω, covariateTerm v u t i ω ^ 2 * covariateTerm v u t j ω ^ 2 ∂μ ≤
      max 3 γ ^ (min i.1 j.1) * covariateProjNorm v i ^ 2 * covariateProjNorm v j ^ 2 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  have hlt {a b : Fin (L + 1)} (hab : a < b) :
      ∫ ω, covariateTerm v u t a ω ^ 2 * covariateTerm v u t b ω ^ 2 ∂μ ≤
        max 3 γ ^ a.1 * covariateProjNorm v a ^ 2 * covariateProjNorm v b ^ 2 := by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ ℓ =>
        have hind0 := indepFun_blockSigma_pair hu.iIndepFun hu.measurable
          (Set.disjoint_singleton_left.mpr fun h ↦ by dsimp at h; omega)
          (measurable_blockSigma_of_mem (Set.mem_singleton t))
          (measurable_blockSigma_covariateLagBlock t ℓ.1)
        simp only [covariateTerm, covariateProjNorm, Fin.cases_zero, Fin.cases_succ, Fin.val_zero,
          pow_zero, one_mul]
        rw [hind0.integral_fun_comp_mul_comp (f := fun y ↦ ⟪covariateProjZero v, y⟫_ℝ ^ 2)
            (g := fun z ↦ ⟪covariateProjLag v ℓ, z⟫_ℝ ^ 2) (hu.measurable t).aemeasurable
            (measurable_covariateLagBlock_eval hu.measurable t ℓ.1).aemeasurable
            ((innerSL ℝ (covariateProjZero v)).continuous.pow 2).measurable.aestronglyMeasurable
            ((innerSL ℝ (covariateProjLag v ℓ)).continuous.pow 2).measurable.aestronglyMeasurable,
          show ∫ ω, ⟪covariateProjZero v, u t ω⟫_ℝ ^ 2 ∂μ = ‖covariateProjZero v‖ ^ 2 by
            simpa only [real_inner_comm] using
              (hu.isIsotropicVec t).integral_inner_sq (covariateProjZero v),
          integral_covariateLagBlock_inner_sq hu (by omega) (covariateProjLag v ℓ)]
    | succ ℓ₁ => cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ ℓ₂ =>
        exact integral_covariateLagBlock_sq_mul_sq_le hu (Fin.succ_lt_succ_iff.mp hab).le
          (by omega) _ _
  rcases lt_or_gt_of_ne hij with h | h
  · simpa only [Nat.min_eq_left (Fin.le_of_lt h)] using hlt h
  · simpa only [mul_comm (covariateTerm v u t i _ ^ 2), Nat.min_eq_right (Fin.le_of_lt h),
      mul_assoc, mul_comm (covariateProjNorm v j ^ 2)] using hlt h

private theorem memLp_cube_four_thirds {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ f ω ^ 3) (4 / 3 : ℝ≥0∞) μ :=
  (memLp_mul_two_four (memLp_sq_of_memLp_four hf) hf).ae_eq
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

private theorem integrable_cube_mul_four {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    Integrable (fun ω ↦ f ω ^ 3 * g ω) μ :=
  let _ := holder_four_thirds_four; (memLp_cube_four_thirds hf).integrable_mul hg

private theorem integrable_pow_four {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    Integrable (fun ω ↦ f ω ^ 4) μ :=
  ((memLp_sq_of_memLp_four hf).integrable_mul (memLp_sq_of_memLp_four hf)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

private theorem integral_block_mul_covariateTerm_cube_eq_zero {p L : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t : ℕ} (hLt : L ≤ t) (v : EuclideanSpace ℝ (CovariateIdx p L)) (ℓ : Fin L) {F : Ω → ℝ}
    (hF_m : Measurable[blockSigma u {s | t - ℓ.1 ≤ s ∧ s ≤ t}] F) (hF_lp : MemLp F 4 μ) :
    ∫ ω, F ω * covariateTerm v u t ℓ.succ ω ^ 3 ∂μ = 0 := by
  have _ := hu.iIndepFun.isProbabilityMeasure; have _ := holder_four_thirds_four
  have hXZ := indepFun_blockSigma_pair hu.iIndepFun hu.measurable
    (Set.disjoint_singleton_left.mpr fun hm ↦ by have := ℓ.isLt; dsimp at hm; omega)
    (measurable_blockSigma_of_mem (Set.mem_singleton (t - 1 - ℓ.1)))
    (((measurable_blockSigma_auxCovariateBlock t ℓ.1).mono (blockSigma_mono (Z := u)
      (S := {s | t - ℓ.1 ≤ s ∧ s ≤ t - 1}) (T := {s | t - ℓ.1 ≤ s ∧ s ≤ t}) fun _ hs ↦
        ⟨hs.1, le_trans hs.2 (Nat.sub_le t 1)⟩) le_rfl).prodMk hF_m)
  let Lℓ := lagSlice (covariateProjLag v ℓ)
  let f : EuclideanSpace ℝ (Fin p) × (EuclideanSpace ℝ (Fin ℓ.1 → Fin (p + 1)) × ℝ) → ℝ :=
    fun xzw ↦ xzw.2.2 * ⟪0 + ∑ c : Fin p, xzw.1 c • Lℓ c, xzw.2.1⟫_ℝ ^ 3
  have hf_m : Measurable f := (continuous_snd.comp continuous_snd).measurable.mul
    ((continuous_inner.comp (((continuous_add_sum_smul 0 Lℓ).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).pow 3).measurable
  have hf_eval (ω) : F ω * covariateTerm v u t ℓ.succ ω ^ 3 =
      f (u (t - 1 - ℓ.1) ω, (auxCovariateBlock (fun s ↦ u s ω) t ℓ.1, F ω)) := by
    dsimp only [f, covariateTerm, Fin.cases_succ]; rw [zero_add, inner_covariateLagBlock_eval']
  have hf_int : Integrable (fun ω ↦ f (u (t - 1 - ℓ.1) ω,
      (auxCovariateBlock (fun s ↦ u s ω) t ℓ.1, F ω))) μ :=
    (hF_lp.integrable_mul (memLp_cube_four_thirds
      (memLp_covariateTerm_four hu.iIndepFun hu.measurable hu.memLp_four hLt v ℓ.succ))).congr
      (Filter.Eventually.of_forall hf_eval)
  have heq (zw : EuclideanSpace ℝ (Fin ℓ.1 → Fin (p + 1)) × ℝ) :
      ∫ ω, f (u (t - 1 - ℓ.1) ω, zw) ∂μ = 0 := by
    let y : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun c ↦ ⟪Lℓ c, zw.1⟫_ℝ)
    rw [show (fun ω ↦ f (u (t - 1 - ℓ.1) ω, zw)) = fun ω ↦ zw.2 * ⟪u (t - 1 - ℓ.1) ω, y⟫_ℝ ^ 3
      from funext fun ω ↦ by
        dsimp only [f]; rw [zero_add]; congr 2; rw [sum_inner, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun c _ ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, RCLike.inner_apply, conj_trivial]; ring,
      integral_const_mul,
      (hu.hasZeroThirdMomentMarginals (t - 1 - ℓ.1)).integral_inner_cube y, mul_zero]
  rw [show (fun ω ↦ F ω * covariateTerm v u t ℓ.succ ω ^ 3) = _ from funext hf_eval,
    integral_indepFun_eq_of_forall hXZ (hu.measurable _)
      ((measurable_auxCovariateBlock hu.measurable t ℓ.1).prodMk
        (hF_m.mono (blockSigma_le _ fun k _ ↦ hu.measurable k) le_rfl))
      hf_m hf_int measurable_const heq, integral_zero]

private theorem sum_ite_lt_succ {n : ℕ} (f : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    (∑ i : Fin n, if i.1 < m + 1 then f i else 0) =
      (∑ i : Fin n, if i.1 < m then f i else 0) + f ⟨m, hm⟩ := by
  let k : Fin n := ⟨m, hm⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ if i.1 < m + 1 then f i else 0)
      (Finset.mem_univ k), ← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ if i.1 < m then f i else 0) (Finset.mem_univ k)]
  simp only [k, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add, add_comm (f k)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  split_ifs <;> first | rfl | omega

private theorem integral_covariateTerm_sq_mul_mul_le {p L : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t : ℕ} (hL : 1 ≤ L) (hLt : L ≤ t) (v : EuclideanSpace ℝ (CovariateIdx p L))
    {k i j : Fin (L + 1)} (hi : i.1 < k.1) (hj : j.1 < k.1) :
    6 * ∫ ω, covariateTerm v u t k ω ^ 2 * covariateTerm v u t i ω *
        covariateTerm v u t j ω ∂μ ≤
      max 3 γ ^ L * covariateProjNorm v k ^ 2 *
        (covariateProjNorm v i ^ 2 + covariateProjNorm v j ^ 2) := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let W := covariateTerm v u t; let s (x : Fin (L + 1)) := covariateProjNorm v x ^ 2
  let M := max 3 γ; have hM3 : (3 : ℝ) ≤ M := le_max_left 3 γ
  have hM1 : (1 : ℝ) ≤ M := le_trans (by norm_num) hM3; have hs0 (x) : 0 ≤ s x := sq_nonneg _
  have hWx (x) := memLp_covariateTerm_four hu.iIndepFun hu.measurable hu.memLp_four hLt v x
  by_cases heq : i = j
  · subst heq
    have h3m : 3 * M ^ min i.1 k.1 ≤ M ^ L := (mul_le_mul hM3 (pow_le_pow_right₀ hM1
      (by omega : min i.1 k.1 ≤ L - 1)) (by positivity) (by positivity)).trans_eq
      (by rw [← pow_succ', show L - 1 + 1 = L by omega])
    have hsq2 : ∫ ω, W k ω ^ 2 * W i ω * W i ω ∂μ ≤ M ^ min i.1 k.1 * s i * s k := by
      rw [show (fun ω ↦ W k ω ^ 2 * W i ω * W i ω) = fun ω ↦ W i ω ^ 2 * W k ω ^ 2 by
        funext _; ring]
      exact integral_covariateTerm_sq_mul_sq_le hu hLt v (show i ≠ k by simp [Fin.ext_iff]; omega)
    calc 6 * ∫ ω, W k ω ^ 2 * W i ω * W i ω ∂μ
        ≤ 6 * (M ^ min i.1 k.1 * s i * s k) := by linarith [hsq2]
      _ = 2 * (3 * M ^ min i.1 k.1) * (s i * s k) := by ring
      _ ≤ 2 * M ^ L * (s i * s k) := by gcongr
      _ = M ^ L * s k * (s i + s i) := by ring
  · have hmin : min i.1 j.1 ≤ L - 2 := by have := Fin.val_ne_of_ne heq; omega
    have hL2 : 2 ≤ L := by have := Fin.val_ne_of_ne heq; omega
    have hk4 : ∫ ω, (W k ω ^ 2) ^ 2 ∂μ ≤ M ^ L * s k ^ 2 := by
      rw [show (fun ω ↦ (W k ω ^ 2) ^ 2) = fun ω ↦ W k ω ^ 4 by funext _; ring]
      refine (integral_covariateTerm_pow_four_le hu hLt v k).trans ?_
      rw [show covariateProjNorm v k ^ 4 = s k ^ 2 by dsimp [s]; ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hM1 (max_le hL (by omega))) (sq_nonneg _)
    have hij2 : ∫ ω, (W i ω * W j ω) ^ 2 ∂μ ≤ M ^ (L - 2) * s i * s j := by
      rw [show (fun ω ↦ (W i ω * W j ω) ^ 2) = fun ω ↦ W i ω ^ 2 * W j ω ^ 2 by funext _; ring]
      exact (integral_covariateTerm_sq_mul_sq_le hu hLt v heq).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hM1 hmin) (hs0 i)) (hs0 j))
    have hI : (∫ ω, W k ω ^ 2 * W i ω * W j ω ∂μ) ^ 2 ≤
        (M ^ L * s k ^ 2) * (M ^ (L - 2) * s i * s j) :=
      ((TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_sq_of_memLp_four (hWx k))
        (memLp_mul_four_four (hWx i) (hWx j))).trans_eq' (congrArg (· ^ 2)
        (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)))).trans
        (mul_le_mul hk4 hij2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
    have hpow2 : 9 * (M ^ L * M ^ (L - 2)) ≤ M ^ L * M ^ L :=
      (mul_le_mul_of_nonneg_right (by nlinarith : (9 : ℝ) ≤ M ^ 2) (by positivity)).trans_eq
        (by rw [mul_left_comm, ← pow_add, show 2 + (L - 2) = L by omega])
    have h4ij : 4 * (s i * s j) ≤ (s i + s j) ^ 2 := by nlinarith [sq_nonneg (s i - s j)]
    exact le_of_sq_le_sq (calc
      (6 * ∫ ω, W k ω ^ 2 * W i ω * W j ω ∂μ) ^ 2
          = 36 * (∫ ω, W k ω ^ 2 * W i ω * W j ω ∂μ) ^ 2 := by ring
      _ ≤ (9 * (M ^ L * M ^ (L - 2))) * (s k ^ 2 * (4 * (s i * s j))) := by nlinarith [hI]
      _ ≤ (M ^ L * M ^ L) * (s k ^ 2 * (s i + s j) ^ 2) := mul_le_mul hpow2
          (mul_le_mul_of_nonneg_left h4ij (sq_nonneg _)) (by positivity) (by positivity)
      _ = (M ^ L * s k * (s i + s j)) ^ 2 := by ring) (by positivity)

/-- Fourth-moment bound for `covariateVec` (`\label{lemma:hyper_to_moment_cov}`,
`main.tex:1745`): for `1 ≤ L ≤ t` under `HasInputDistPropsNonneg`,
`∫ ω, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫^4 ∂μ ≤ L * max 3 γ ^ (L + 1) * ‖v‖^4`. -/
theorem integral_inner_covariateVec_pow_four_le {p L : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    {t : ℕ} (hL : 1 ≤ L) (hLt : L ≤ t) (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    ∫ ω, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 4 ∂μ ≤
      (L : ℝ) * max 3 γ ^ (L + 1) * ‖v‖ ^ 4 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let W := covariateTerm v u t; let s (i : Fin (L + 1)) := covariateProjNorm v i ^ 2
  let M := max 3 γ; have hM3 : (3 : ℝ) ≤ M := le_max_left 3 γ
  have hM1 : (1 : ℝ) ≤ M := le_trans (by norm_num) hM3; have hs0 (i) : 0 ≤ s i := sq_nonneg _
  have hWi (i : Fin (L + 1)) :=
    memLp_covariateTerm_four hu.iIndepFun hu.measurable hu.memLp_four hLt v i
  let S (m : ℕ) (ω : Ω) : ℝ := ∑ i : Fin (L + 1), if i.1 < m then W i ω else 0
  let R (m : ℕ) : ℝ := ∑ i : Fin (L + 1), if i.1 < m then s i else 0
  have hR0 (m : ℕ) : 0 ≤ R m := Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hs0 i, le_rfl]
  have hSm_lp (m : ℕ) : MemLp (S m) 4 μ := memLp_finsetSum Finset.univ fun i _ ↦ by
    by_cases h : i.1 < m <;> [simpa [h] using hWi i; simp [h]]
  have hS_ind : ∀ m ≤ L + 1, ∫ ω, S m ω ^ 4 ∂μ ≤ (1 + (L : ℝ)) * M ^ L * R m ^ 2 := by
    intro m hm; induction m with
    | zero => simp [S, R]
    | succ m ih =>
      let k : Fin (L + 1) := ⟨m, hm⟩
      have hS_succ (ω) : S (m + 1) ω = S m ω + W k ω := sum_ite_lt_succ (fun i ↦ W i ω) hm
      have hR_succ : R (m + 1) = R m + s k := sum_ite_lt_succ s hm
      have hk4 : ∫ ω, W k ω ^ 4 ∂μ ≤ M ^ L * s k ^ 2 := by
        refine (integral_covariateTerm_pow_four_le hu hLt v k).trans ?_
        rw [show covariateProjNorm v k ^ 4 = s k ^ 2 by dsimp [s]; ring]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hM1 (max_le hL (by omega))) (sq_nonneg _)
      cases m with
      | zero =>
        simp_rw [hS_succ]; rw [hR_succ]
        simp only [S, R, not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_add]
        exact hk4.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
          (le_add_of_nonneg_right (Nat.cast_nonneg L))) (sq_nonneg _))
      | succ ℓ₀ =>
        let ℓ : Fin L := ⟨ℓ₀, by omega⟩; have hk_eq : k = ℓ.succ := rfl
        have hSm_m : Measurable[blockSigma u {s | t - ℓ.1 ≤ s ∧ s ≤ t}] (S (ℓ₀ + 1)) :=
          Finset.measurable_sum _ fun i _ ↦ by
            by_cases h : i.1 < ℓ₀ + 1
            · simpa [h] using measurable_blockSigma_covariateTerm (by omega) v (Nat.le_of_lt_succ h)
            · simp [h]
        have h31 : ∫ ω, S (ℓ₀ + 1) ω ^ 3 * W ℓ.succ ω ∂μ = 0 :=
          integral_block_mul_lag_eq_zero hu (by omega) (hSm_m.pow_const 3)
            (memLp_cube_four_thirds (hSm_lp (ℓ₀ + 1))) (covariateProjLag v ℓ)
        have h22_int : Integrable (fun ω ↦ S (ℓ₀ + 1) ω ^ 2 * W k ω ^ 2) μ :=
          (memLp_sq_of_memLp_four (hSm_lp (ℓ₀ + 1))).integrable_mul
            (memLp_sq_of_memLp_four (hWi k))
        simp_rw [hS_succ, show ∀ a b : ℝ, (a + b) ^ 4 =
            a ^ 4 + 4 * (a ^ 3 * b) + 6 * (a ^ 2 * b ^ 2) + 4 * (a * b ^ 3) + b ^ 4 by
          intro _ _; ring]
        rw [integral_add_five (integrable_pow_four (hSm_lp (ℓ₀ + 1)))
            ((integrable_cube_mul_four (hSm_lp (ℓ₀ + 1)) (hWi k)).const_mul 4)
            (h22_int.const_mul 6) (((integrable_cube_mul_four (hWi k) (hSm_lp (ℓ₀ + 1))).congr
              (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).const_mul 4)
            (integrable_pow_four (hWi k)), integral_const_mul, integral_const_mul,
          integral_const_mul, hk_eq, h31, integral_block_mul_covariateTerm_cube_eq_zero hu hLt v ℓ
            hSm_m (hSm_lp (ℓ₀ + 1)), mul_zero, add_zero, add_zero]
        have h22_bound : 6 * ∫ ω, S (ℓ₀ + 1) ω ^ 2 * W ℓ.succ ω ^ 2 ∂μ ≤
            (L : ℝ) * M ^ L * (2 * R (ℓ₀ + 1) * s k) := by
          have hiw_int (i j : Fin (L + 1)) : Integrable (fun ω ↦
              if i.1 < ℓ₀ + 1 ∧ j.1 < ℓ₀ + 1 then W ℓ.succ ω ^ 2 * W i ω * W j ω else 0) μ := by
            split_ifs
            · exact ((memLp_sq_of_memLp_four (hWi ℓ.succ)).integrable_mul
                (memLp_mul_four_four (hWi i) (hWi j))).congr
                (Filter.Eventually.of_forall fun _ ↦ by dsimp [Pi.mul_apply]; ring)
            · exact integrable_zero _ _ _
          have hexp : (fun ω ↦ S (ℓ₀ + 1) ω ^ 2 * W ℓ.succ ω ^ 2) = fun ω ↦
              ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), if i.1 < ℓ₀ + 1 ∧ j.1 < ℓ₀ + 1 then
                W ℓ.succ ω ^ 2 * W i ω * W j ω else 0 := by
            ext ω; simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hi : i.1 < ℓ₀ + 1 <;> by_cases hj : j.1 < ℓ₀ + 1 <;> simp [hi, hj]; ring
          rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hiw_int i j]
          simp_rw [integral_finsetSum _ fun j _ ↦ hiw_int _ j, Finset.mul_sum]
          have hpair (i j : Fin (L + 1)) : 6 * ∫ ω, (if i.1 < ℓ₀ + 1 ∧ j.1 < ℓ₀ + 1 then
                W ℓ.succ ω ^ 2 * W i ω * W j ω else 0) ∂μ ≤
              if i.1 < ℓ₀ + 1 ∧ j.1 < ℓ₀ + 1 then M ^ L * s k * (s i + s j) else 0 := by
            split_ifs with hij
            · exact integral_covariateTerm_sq_mul_mul_le hu hL hLt v (k := ℓ.succ) hij.1 hij.2
            · simp
          have hcnt : (∑ i : Fin (L + 1), if i.1 < ℓ₀ + 1 then (1 : ℝ) else 0) ≤ L := by
            rw [Fin.sum_univ_castSucc, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp; omega),
              add_zero]
            exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
              split_ifs <;> norm_num).trans_eq (by simp)
          calc ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), 6 * ∫ ω, (if i.1 < ℓ₀ + 1 ∧ j.1 < ℓ₀ + 1
                  then W ℓ.succ ω ^ 2 * W i ω * W j ω else 0) ∂μ
              ≤ ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), if i.1 < ℓ₀ + 1 ∧ j.1 < ℓ₀ + 1
                  then M ^ L * s k * (s i + s j) else 0 :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
            _ = M ^ L * s k * ((∑ i : Fin (L + 1), if i.1 < ℓ₀ + 1 then (1 : ℝ) else 0) *
                  R (ℓ₀ + 1) + R (ℓ₀ + 1) *
                  (∑ j : Fin (L + 1), if j.1 < ℓ₀ + 1 then (1 : ℝ) else 0)) := by
                simp only [R, mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hi : i.1 < ℓ₀ + 1 <;> by_cases hj : j.1 < ℓ₀ + 1 <;> simp [hi, hj]
            _ ≤ M ^ L * s k * (2 * (L : ℝ) * R (ℓ₀ + 1)) :=
                mul_le_mul_of_nonneg_left (by nlinarith [hcnt, hR0 (ℓ₀ + 1)]) (by positivity)
            _ = (L : ℝ) * M ^ L * (2 * R (ℓ₀ + 1) * s k) := by ring
        calc ∫ ω, S (ℓ₀ + 1) ω ^ 4 ∂μ + 6 * ∫ ω, S (ℓ₀ + 1) ω ^ 2 * W ℓ.succ ω ^ 2 ∂μ +
              ∫ ω, W ℓ.succ ω ^ 4 ∂μ
            ≤ (1 + (L : ℝ)) * M ^ L * R (ℓ₀ + 1) ^ 2 +
                (L : ℝ) * M ^ L * (2 * R (ℓ₀ + 1) * s k) + M ^ L * s k ^ 2 := by
              have h1 := ih (by omega); have h2 : ∫ ω, W ℓ.succ ω ^ 4 ∂μ ≤ M ^ L * s k ^ 2 := hk4
              linarith [h1, h2, h22_bound]
          _ ≤ (1 + (L : ℝ)) * M ^ L * R (ℓ₀ + 1) ^ 2 +
                (L : ℝ) * M ^ L * (2 * R (ℓ₀ + 1) * s k + s k ^ 2) +
                M ^ L * (2 * R (ℓ₀ + 1) * s k + s k ^ 2) := by
              linarith [show 0 ≤ (L : ℝ) * M ^ L * s k ^ 2 by positivity,
                mul_nonneg (show (0 : ℝ) ≤ M ^ L by positivity)
                  (show 0 ≤ 2 * R (ℓ₀ + 1) * s k by nlinarith [hR0 (ℓ₀ + 1), hs0 k])]
          _ = (1 + (L : ℝ)) * M ^ L * (R (ℓ₀ + 1) + s k) ^ 2 := by ring
          _ = (1 + (L : ℝ)) * M ^ L * R (ℓ₀ + 1 + 1) ^ 2 := by rw [← hR_succ]
  have hS_full (ω) : S (L + 1) ω = ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ := by
    rw [inner_covariateVec_eq_sum_term]
    exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hR_full : R (L + 1) = ‖v‖ ^ 2 := by
    rw [← sum_covariateProjNorm_sq v]
    exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcoef : (1 + (L : ℝ)) * M ^ L ≤ (L : ℝ) * M ^ (L + 1) :=
    (mul_le_mul_of_nonneg_right (show 1 + (L : ℝ) ≤ (L : ℝ) * M by nlinarith [hL1, hM3])
      (by positivity)).trans_eq (by rw [pow_succ']; ring)
  refine ((hS_ind (L + 1) le_rfl).trans_eq'
    (congrArg (fun f ↦ ∫ ω, f ω ^ 4 ∂μ) (funext hS_full))).trans ?_
  rw [hR_full, show (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 by ring]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Covariate isotropy and fourth-moment bound (`\label{lemma:hyper_to_moment_cov}`,
`main.tex:1742-1748`): under `HasInputDistProps u γ μ`, for `1 ≤ L ≤ t` and any unit vector
`‖v‖ = 1`, `𝔼[⟪v, \tilde{u}_t⟫^2] = 1` and `𝔼[⟪v, \tilde{u}_t⟫^4] ≤ L (3 ∨ γ)^{L + 1}`. -/
theorem covariateVec_moment_bounds {p L : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    (hu : HasInputDistProps u γ μ) {t : ℕ} (hL : 1 ≤ L) (hLt : L ≤ t)
    {v : EuclideanSpace ℝ (CovariateIdx p L)} (hv : ‖v‖ = 1) :
    ∫ ω, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ∂μ = 1 ∧
      ∫ ω, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 4 ∂μ ≤ (L : ℝ) * max 3 γ ^ (L + 1) :=
  ⟨by rw [integral_inner_covariateVec_sq hu.toNonneg hLt v, hv, one_pow],
   by simpa only [hv, one_pow, mul_one] using
     integral_inner_covariateVec_pow_four_le hu.toNonneg hL hLt v⟩

end FourthMomentCovariate

end Papers.arxiv_2501_07652
