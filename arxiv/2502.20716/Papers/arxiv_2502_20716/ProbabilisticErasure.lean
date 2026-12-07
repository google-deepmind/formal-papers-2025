module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Animesh Bhandari, "Study
   of weaving frames in Krein spaces", arXiv:2502.20716v1, https://arxiv.org/abs/2502.20716, DOI:
   https://doi.org/10.4153/S0008439525101264. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeavingFrame
public import PaperLib.Probability.Concentration.RademacherRankOne

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Probabilistic Erasure with Krein Weaving Frames (Section 3)

Formalization of Section 3 ("Application to Probabilistic Erasure") of Avinash Bhardwaj and
Animesh Bhandari, *Study of weaving frames in Krein spaces* (`arXiv:2502.20716v1`):

1. **Rank-one Krein tensor operators and erasure error operator** (`kreinRankOneOp`,
   `erasureErrorOp`, `erasureErrorOp_apply`, `hasSum_erasureErrorOp_weaveFamily`,
   `erasureErrorOp_eq_tsum_weaveFamily_apply`, `erasureErrorOp_one_self_apply`,
   `erasureErrorOp_nat_witness`):
   defines the rank-one Krein operator `(u ⊗ v) x = [x, v]_J u` and the woven erasure error
   operator `E = ∑_{i ∈ σ} δ_i (z_i ⊗ S₁⁻¹ z_i) + ∑_{i ∉ σ} δ_i (z'_i ⊗ S₂⁻¹ z'_i)` on arbitrary
   (including countably infinite `ℕ`) index types via bounded-weight synthesis/analysis
   operators, proving strong series convergence and exact recovery when `δ ≡ 1`.
2. **Krein-adjusted vs. unadjusted probabilistic erasure reconstruction** (`kHatKrein`,
   `kHatUnadjusted`, `kHatKrein_sub_eq`, `isKreinFrame_tight_const_eq_card`): establishes the tight
   Krein frame identity `∑ i, [k, w_i]_J w_i = m • J k`, the exact Rademacher error decomposition
   `kHatKrein J z z' σ δ k - k = (1 / m) • J (∑ i, (2 * δ_i - 1) [k, w_i]_J w_i)`, and that
   uniform norm `‖w_i‖ = √n` (`0 < n`) forces tight constant `m`.
3. **Probabilistic erasure error bound (Theorem 3.1)** (`theorem_3_1`,
   `theorem_3_1_positive_definite`): proves `𝔼 ‖kHatKrein J z z' σ δ k - k‖ ≤ 17 * ε * ‖k‖`
   for uniform tight Krein weaving frames of norm `√n` in `ℝ^n` (`2 ≤ n`, `0 < m`) under
   independent `Bernoulli(1/2)` erasure indicators when `(n / m) * log n ≤ ε²`, recovering the
   paper's unadjusted formula `kHatUnadjusted` when `J = id`.
4. **Indefinite signature-`(1, 1)` and `n = 1` counterexamples and joint non-vacuity witness**
   (`theorem_3_1_counterexample_indefinite_unadjusted`, `theorem_3_1_counterexample_dim_one`,
   `theorem_3_1_nonvacuity_indefinite_witness`): demonstrates on `(ℝ², diag(1, -1))` that omitting
   `J` in `kHatUnadjusted` leaves a systematic `O(1)` bias violating Theorem 3.1 for every
   `M > 0`, shows that `n = 1` renders `(n / m) * log n ≤ ε²` vacuous and the bound false even for
   `J = id`, and constructs a joint witness for `theorem_3_1` on an indefinite Krein space.

## Standard Lean axioms

All declarations are proved from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2502_20716

/-! ### 1. Rank-One Krein Tensor Operators and Erasure Error Operator -/

section ErasureOperator

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- Rank-one Krein tensor operator `(u ⊗ v) x = [x, v]_J • u` on `(K, J)`. -/
@[expose] def kreinRankOneOp (J : K →L[𝕜] K) (u v : K) : K →L[𝕜] K :=
  ({ toFun := fun x ↦ kreinInner J x v • u
     map_add' := fun x₁ x₂ ↦ by rw [kreinInner_add_left, add_smul]
     map_smul' := fun c x ↦ by rw [kreinInner_smul_left, mul_smul]; rfl } :
    K →ₗ[𝕜] K).mkContinuous (‖J v‖ * ‖u‖) fun x ↦ by
    change ‖kreinInner J x v • u‖ ≤ ‖J v‖ * ‖u‖ * ‖x‖
    rw [norm_smul, kreinInner_apply, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm (J v) x) (norm_nonneg u)

/-- Definitional unfolding of `kreinRankOneOp`. -/
theorem kreinRankOneOp_def (J : K →L[𝕜] K) (u v : K) :
    kreinRankOneOp J u v =
      ({ toFun := fun x ↦ kreinInner J x v • u
         map_add' := fun x₁ x₂ ↦ by rw [kreinInner_add_left, add_smul]
         map_smul' := fun c x ↦ by rw [kreinInner_smul_left, mul_smul]; rfl } :
        K →ₗ[𝕜] K).mkContinuous (‖J v‖ * ‖u‖) fun x ↦ by
        change ‖kreinInner J x v • u‖ ≤ ‖J v‖ * ‖u‖ * ‖x‖
        rw [norm_smul, kreinInner_apply, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm (J v) x) (norm_nonneg u) := rfl

@[simp, grind =]
theorem kreinRankOneOp_apply (J : K →L[𝕜] K) (u v x : K) :
    kreinRankOneOp J u v x = kreinInner J x v • u := rfl

section Complete

variable [CompleteSpace K]

/-- Bounded diagonal multiplication operator `(c i) ↦ d i * c i` on `lp (fun _ : ι ↦ 𝕜) 2`. -/
def lpDiagMul {ι : Type*} (d : ι → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  have hmem : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, Memℓp (fun i ↦ d i * (c : ι → 𝕜) i) 2 := fun c ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum_c : Summable (fun i : ι ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
    refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two]
    have hpt : ∀ i : ι, ‖d i * (c : ι → 𝕜) i‖ ^ 2 ≤ C ^ 2 * ‖(c : ι → 𝕜) i‖ ^ 2 := fun i ↦ by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hsum_c.const_smul (C ^ 2))
  ({ toFun := fun c ↦ ⟨fun i ↦ d i * (c : ι → 𝕜) i, hmem c⟩
     map_add' := fun c₁ c₂ ↦ by
       ext i
       change d i * ((c₁ + c₂ : lp _ 2) i) = d i * c₁ i + d i * c₂ i
       simp only [lp.coeFn_add, Pi.add_apply, mul_add]
     map_smul' := fun a c ↦ by
       ext i
       change d i * ((a • c : lp _ 2) i) = a • (d i * c i)
       simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring } :
    lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2).mkContinuous C fun c ↦ by
    refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hC (norm_nonneg c)) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    have hsum_c : Summable (fun i : ι ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
    have htsum_c : (∑' i : ι, ‖(c : ι → 𝕜) i‖ ^ 2) = ‖c‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    have hpt : ∀ i : ι, ‖d i * (c : ι → 𝕜) i‖ ^ 2 ≤ C ^ 2 * ‖(c : ι → 𝕜) i‖ ^ 2 := fun i ↦ by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
    have hsum_d : Summable (fun i : ι ↦ ‖d i * (c : ι → 𝕜) i‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hsum_c.const_smul (C ^ 2))
    calc (∑' i : ι, ‖d i * (c : ι → 𝕜) i‖ ^ 2)
        ≤ ∑' i : ι, C ^ 2 * ‖(c : ι → 𝕜) i‖ ^ 2 :=
            Summable.tsum_le_tsum hpt hsum_d (hsum_c.const_smul (C ^ 2))
      _ = C ^ 2 * ∑' i : ι, ‖(c : ι → 𝕜) i‖ ^ 2 := tsum_mul_left
      _ = (C * ‖c‖) ^ 2 := by rw [htsum_c, mul_pow]

@[simp]
private lemma lpDiagMul_apply {ι : Type*} (d : ι → 𝕜) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C)
    (c : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    (lpDiagMul d hC hd c : ι → 𝕜) i = d i * c i := rfl

/-- Single-branch weighted Krein erasure operator `∑_{i ∈ S} δ_i (z_i ⊗ S⁻¹ z_i)`. -/
def erasureBranchOp {ι : Type*} (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (δ : ι → ℝ)
    (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C) (S : Set ι) : K →L[𝕜] K :=
  let C : ℝ := max 0 hδ.choose
  have hC : 0 ≤ C := le_max_left 0 _
  have hd : ∀ i : ι, ‖algebraMap ℝ 𝕜 (δ i)‖ ≤ C := fun i ↦ by
    rw [norm_algebraMap', Real.norm_eq_abs]
    exact (hδ.choose_spec i).trans (le_max_right 0 _)
  (hf.isBesselFamily hJ).synthesisCLM.comp
    ((lpDiagMul (fun i ↦ algebraMap ℝ 𝕜 (δ i)) hC hd).comp
      ((lpIndicatorProj 𝕜 S).comp
        ((hf.isBesselFamily hJ).analysisCLM.comp
          (J.comp ((hf.kreinFrameEquiv hJ).symm : K →L[𝕜] K)))))

private lemma hasSum_erasureBranchOp {ι : Type*} (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (δ : ι → ℝ)
    (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C) (S : Set ι) (x : K) :
    HasSum
      (S.indicator fun i ↦
        (algebraMap ℝ 𝕜 (δ i)) • kreinRankOneOp J (z i) ((hf.kreinFrameEquiv hJ).symm (z i)) x)
      (erasureBranchOp J hJ hf δ hδ S x) := by
  let hz := hf.isBesselFamily hJ
  let c₀ : lp (fun _ : ι ↦ 𝕜) 2 := hz.analysisCLM (J ((hf.kreinFrameEquiv hJ).symm x))
  let c := (lpDiagMul (fun i ↦ algebraMap ℝ 𝕜 (δ i)) (le_max_left 0 hδ.choose) (fun i ↦ by
    rw [norm_algebraMap', Real.norm_eq_abs]
    exact (hδ.choose_spec i).trans (le_max_right 0 _)))
      ((lpIndicatorProj 𝕜 S) c₀)
  have hhas : HasSum (fun i : ι ↦ (c : ι → 𝕜) i • z i) (erasureBranchOp J hJ hf δ hδ S x) :=
    hz.hasSum_synthesisCLM c
  refine hhas.congr_fun fun i ↦ ?_
  by_cases hi : i ∈ S
  · have hc_i : (c : ι → 𝕜) i =
        algebraMap ℝ 𝕜 (δ i) * ⟪z i, J ((hf.kreinFrameEquiv hJ).symm x)⟫_𝕜 := by
      simp only [c, lpDiagMul_apply, lpIndicatorProj_apply_of_mem 𝕜 c₀ hi,
        c₀, IsBesselFamily.analysisCLM_apply]
    rw [Set.indicator_of_mem hi, hc_i]
    have hkin : ⟪z i, J ((hf.kreinFrameEquiv hJ).symm x)⟫_𝕜 =
        kreinInner J x ((hf.kreinFrameEquiv hJ).symm (z i)) := by
      rw [← hJ.inner_left, ← kreinInner_apply,
        hf.kreinInner_kreinFrameEquiv_symm_left hJ x (z i)]
    rw [hkin, kreinRankOneOp_apply, smul_smul]
  · have hc_i : (c : ι → 𝕜) i = 0 := by
      simp only [c, lpDiagMul_apply, lpIndicatorProj_apply_of_notMem 𝕜 c₀ hi, mul_zero]
    rw [Set.indicator_of_notMem hi, hc_i, zero_smul]

/-- Erasure error operator associated with Krein frames `z, z' : ι → K`, bounded erasure weights
`δ : ι → ℝ`, and weaving selection `σ ⊆ ι` on an arbitrary (possibly countably infinite) index
type `ι`:
`E = ∑_{i ∈ σ} δ_i (z_i ⊗ S₁⁻¹ z_i) + ∑_{i ∉ σ} δ_i (z'_i ⊗ S₂⁻¹ z'_i)`,
converging strongly in norm on `K`. -/
@[expose] def erasureErrorOp {ι : Type*} (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ} (hf₁ : IsKreinFrame J z α₁ β₁)
    (hf₂ : IsKreinFrame J z' α₂ β₂) (δ : ι → ℝ) (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C)
    (σ : Set ι) : K →L[𝕜] K :=
  erasureBranchOp J hJ hf₁ δ hδ σ + erasureBranchOp J hJ hf₂ δ hδ σᶜ

/-- Definitional decomposition of `erasureErrorOp` into its `σ` and `σᶜ` branches. -/
theorem erasureErrorOp_def {ι : Type*} (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ} (hf₁ : IsKreinFrame J z α₁ β₁)
    (hf₂ : IsKreinFrame J z' α₂ β₂) (δ : ι → ℝ) (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C)
    (σ : Set ι) :
    erasureErrorOp J hJ hf₁ hf₂ δ hδ σ =
      erasureBranchOp J hJ hf₁ δ hδ σ + erasureBranchOp J hJ hf₂ δ hδ σᶜ := rfl

/-- Strong series convergence of the split representation of `erasureErrorOp` at every `x : K`. -/
theorem hasSum_erasureErrorOp_branches {ι : Type*} (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ} (hf₁ : IsKreinFrame J z α₁ β₁)
    (hf₂ : IsKreinFrame J z' α₂ β₂) (δ : ι → ℝ) (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C)
    (σ : Set ι) (x : K) :
    HasSum
        (fun i : ↑σ ↦
          (algebraMap ℝ 𝕜 (δ i)) •
            kreinRankOneOp J (z i) ((hf₁.kreinFrameEquiv hJ).symm (z i)) x)
        (erasureBranchOp J hJ hf₁ δ hδ σ x) ∧
      HasSum
        (fun i : ↑σᶜ ↦
          (algebraMap ℝ 𝕜 (δ i)) •
            kreinRankOneOp J (z' i) ((hf₂.kreinFrameEquiv hJ).symm (z' i)) x)
        (erasureBranchOp J hJ hf₂ δ hδ σᶜ x) :=
  ⟨hasSum_subtype_iff_indicator.mpr (hasSum_erasureBranchOp J hJ hf₁ δ hδ σ x),
   hasSum_subtype_iff_indicator.mpr (hasSum_erasureBranchOp J hJ hf₂ δ hδ σᶜ x)⟩

/-- Pointwise series formula for `erasureErrorOp` on an arbitrary index set `ι`:
`E x = ∑'_{i ∈ σ} δ_i (z_i ⊗ S₁⁻¹ z_i) x + ∑'_{i ∉ σ} δ_i (z'_i ⊗ S₂⁻¹ z'_i) x`. -/
theorem erasureErrorOp_apply {ι : Type*} (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ} (hf₁ : IsKreinFrame J z α₁ β₁)
    (hf₂ : IsKreinFrame J z' α₂ β₂) (δ : ι → ℝ) (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C)
    (σ : Set ι) (x : K) :
    erasureErrorOp J hJ hf₁ hf₂ δ hδ σ x =
      (∑' i : ↑σ, (algebraMap ℝ 𝕜 (δ i)) •
          kreinRankOneOp J (z i) ((hf₁.kreinFrameEquiv hJ).symm (z i)) x) +
        (∑' i : ↑σᶜ, (algebraMap ℝ 𝕜 (δ i)) •
          kreinRankOneOp J (z' i) ((hf₂.kreinFrameEquiv hJ).symm (z' i)) x) := by
  obtain ⟨h1, h2⟩ := hasSum_erasureErrorOp_branches J hJ hf₁ hf₂ δ hδ σ x
  rw [erasureErrorOp_def, add_apply, h1.tsum_eq, h2.tsum_eq]

/-- Strong series convergence of the unified woven representation of `erasureErrorOp` over all
indices `i : ι`. -/
theorem hasSum_erasureErrorOp_weaveFamily {ι : Type*} (J : K →L[𝕜] K)
    (hJ : IsFundamentalSymmetry J) {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ}
    (hf₁ : IsKreinFrame J z α₁ β₁) (hf₂ : IsKreinFrame J z' α₂ β₂)
    (δ : ι → ℝ) (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C) (σ : Set ι) (x : K) :
    HasSum
      (fun i : ι ↦ (algebraMap ℝ 𝕜 (δ i)) • kreinRankOneOp J (weaveFamily σ z z' i)
        (weaveFamily σ (fun j ↦ (hf₁.kreinFrameEquiv hJ).symm (z j))
          (fun j ↦ (hf₂.kreinFrameEquiv hJ).symm (z' j)) i) x)
      (erasureErrorOp J hJ hf₁ hf₂ δ hδ σ x) := by
  have h1 := hasSum_erasureBranchOp J hJ hf₁ δ hδ σ x
  have h2 := hasSum_erasureBranchOp J hJ hf₂ δ hδ σᶜ x
  refine (h1.add h2).congr_fun fun i ↦ ?_
  by_cases hi : i ∈ σ
  · have hni : i ∉ σᶜ := Set.notMem_compl_iff.mpr hi
    simp [Set.indicator_of_mem hi, Set.indicator_of_notMem hni, weaveFamily_apply_of_mem _ _ hi]
  · have hci : i ∈ σᶜ := hi
    simp [Set.indicator_of_notMem hi, Set.indicator_of_mem hci, weaveFamily_apply_of_notMem _ _ hi]

/-- Unified woven `tsum` representation of `erasureErrorOp` over all indices `i : ι`. -/
theorem erasureErrorOp_eq_tsum_weaveFamily_apply {ι : Type*} (J : K →L[𝕜] K)
    (hJ : IsFundamentalSymmetry J) {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ}
    (hf₁ : IsKreinFrame J z α₁ β₁) (hf₂ : IsKreinFrame J z' α₂ β₂)
    (δ : ι → ℝ) (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C) (σ : Set ι) (x : K) :
    erasureErrorOp J hJ hf₁ hf₂ δ hδ σ x =
      ∑' i : ι, (algebraMap ℝ 𝕜 (δ i)) • kreinRankOneOp J (weaveFamily σ z z' i)
        (weaveFamily σ (fun j ↦ (hf₁.kreinFrameEquiv hJ).symm (z j))
          (fun j ↦ (hf₂.kreinFrameEquiv hJ).symm (z' j)) i) x :=
  (hasSum_erasureErrorOp_weaveFamily J hJ hf₁ hf₂ δ hδ σ x).tsum_eq.symm

/-- Finite-index specialization of `erasureErrorOp_eq_tsum_weaveFamily_apply`. -/
theorem erasureErrorOp_eq_sum_weaveFamily {ι : Type*} [Fintype ι]
    (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ} (hf₁ : IsKreinFrame J z α₁ β₁)
    (hf₂ : IsKreinFrame J z' α₂ β₂) (δ : ι → ℝ) (hδ : ∃ C : ℝ, ∀ i, |δ i| ≤ C)
    (σ : Set ι) :
    erasureErrorOp J hJ hf₁ hf₂ δ hδ σ =
      ∑ i : ι, (algebraMap ℝ 𝕜 (δ i)) • kreinRankOneOp J (weaveFamily σ z z' i)
        (weaveFamily σ (fun j ↦ (hf₁.kreinFrameEquiv hJ).symm (z j))
          (fun j ↦ (hf₂.kreinFrameEquiv hJ).symm (z' j)) i) := by
  ext x
  rw [erasureErrorOp_eq_tsum_weaveFamily_apply, tsum_fintype, sum_apply]
  rfl

/-- When `z' = z` and no erasure occurs (`δ ≡ 1`), `erasureErrorOp` acts as the identity on any
index type `ι` (finite or countably infinite). -/
theorem erasureErrorOp_one_self_apply {ι : Type*} (J : K →L[𝕜] K) (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (σ : Set ι) (x : K) :
    erasureErrorOp J hJ hf hf (fun _ ↦ 1) ⟨1, fun _ ↦ by norm_num⟩ σ x = x := by
  have h1 := hasSum_erasureErrorOp_weaveFamily J hJ hf hf (fun _ ↦ 1)
    ⟨1, fun _ ↦ by norm_num⟩ σ x
  have h2 : HasSum
      (fun i : ι ↦ (algebraMap ℝ 𝕜 (1 : ℝ)) • kreinRankOneOp J (weaveFamily σ z z i)
        (weaveFamily σ (fun j ↦ (hf.kreinFrameEquiv hJ).symm (z j))
          (fun j ↦ (hf.kreinFrameEquiv hJ).symm (z j)) i) x) x := by
    simpa only [weaveFamily_self, map_one, one_smul, kreinRankOneOp_apply] using
      hf.hasSum_kreinFrameEquiv_symm_right hJ x
  exact h1.unique h2

end Complete

end ErasureOperator

/-! ### 2. Krein-Adjusted Probabilistic Erasure Estimator and Algebraic Decomposition -/

section EstimatorAndAlgebra

/-- Krein-adjusted probabilistic erasure estimator `k̂_J` incorporating the fundamental symmetry `J`
to invert the tight Krein frame operator `S_{J, W_σ(z, z')} = m • J`:
`k̂_J = (2 / m) • J (∑_{i : Fin m} δ_i [k, w_i]_J w_i)`. -/
@[expose] def kHatKrein {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z z' : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Set (Fin m)) (δ : Fin m → ℝ)
    (k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 / (m : ℝ)) • J (∑ i : Fin m,
    δ i • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i))

/-- Definitional unfolding of `kHatKrein`. -/
theorem kHatKrein_def {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z z' : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Set (Fin m)) (δ : Fin m → ℝ)
    (k : EuclideanSpace ℝ (Fin n)) :
    kHatKrein J z z' σ δ k =
      (2 / (m : ℝ)) • J (∑ i : Fin m,
        δ i • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)) := rfl

/-- Unadjusted probabilistic erasure estimator (`Bhardwaj_Bhandari.tex`, lines 718–721), omitting
the outer fundamental symmetry `J`:
`k̂ = (2 / m) • (∑_{i : Fin m} δ_i [k, w_i]_J w_i)`. -/
@[expose] def kHatUnadjusted {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z z' : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Set (Fin m)) (δ : Fin m → ℝ)
    (k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 / (m : ℝ)) • (∑ i : Fin m,
    δ i • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i))

/-- Definitional unfolding of `kHatUnadjusted`. -/
theorem kHatUnadjusted_def {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z z' : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Set (Fin m)) (δ : Fin m → ℝ)
    (k : EuclideanSpace ℝ (Fin n)) :
    kHatUnadjusted J z z' σ δ k =
      (2 / (m : ℝ)) • (∑ i : Fin m,
        δ i • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)) := rfl

theorem kHatKrein_eq_map_kHatUnadjusted {n m : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z z' : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Set (Fin m)) (δ : Fin m → ℝ)
    (k : EuclideanSpace ℝ (Fin n)) :
    kHatKrein J z z' σ δ k = J (kHatUnadjusted J z z' σ δ k) := by
  rw [kHatKrein_def, kHatUnadjusted_def, map_smul]

/-- Tight Krein frame reconstruction identity on a finite index type: if `w` is an `(A, A)`-Krein
frame with respect to a fundamental symmetry `J`, then `∑ i, [k, w_i]_J w_i = A • J k`. -/
theorem sum_kreinInner_smul_eq_smul_J {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] [Fintype ι]
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {w : ι → K} {A : ℝ}
    (hw : IsKreinFrame J w A A) (k : K) :
    ∑ i : ι, kreinInner J k (w i) • w i = (A : 𝕜) • J k := by
  have hwh : IsHilbertFrame 𝕜 w A A := hJ.isKreinFrame_iff_isHilbertFrame.mp hw
  let S : K →L[𝕜] K := hwh.isBesselFamily.frameCLM
  have hsum_eq : ∑ i : ι, kreinInner J k (w i) • w i = S (J k) := by
    have hs := (hJ.hasSum_kreinFrameCLM (hw.isBesselFamily hJ) k).tsum_eq.symm
    rw [tsum_fintype, IsBesselFamily.kreinFrameCLM_apply] at hs
    exact hs.symm
  have hquad : ∀ y : K, ⟪S y, y⟫_𝕜 = ⟪(A : 𝕜) • y, y⟫_𝕜 := fun y ↦ by
    have hlow := ((isHilbertFrame_iff.mp hwh).2.2 y).2.1
    have hup := ((isHilbertFrame_iff.mp hwh).2.2 y).2.2
    have htsum : (∑' i : ι, ‖⟪w i, y⟫_𝕜‖ ^ 2) = A * ‖y‖ ^ 2 := le_antisymm hup hlow
    rw [hwh.isBesselFamily.inner_frameCLM_self y, htsum, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_mul, RCLike.ofReal_pow]
  let T : K →L[𝕜] K := S - (A : 𝕜) • ContinuousLinearMap.id 𝕜 K
  have hT_symm : (T : K →ₗ[𝕜] K).IsSymmetric := by
    intro x y
    have hS_symm : (S : K →ₗ[𝕜] K).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hwh.isBesselFamily.isSelfAdjoint_frameCLM
    simp only [T, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    rw [hS_symm x y]
  have hT_zero : ∀ y : K, ⟪T y, y⟫_𝕜 = 0 := fun y ↦ by
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, hquad y,
      sub_self]
  have hTy : T (J k) = 0 := DFunLike.congr_fun (hT_symm.inner_map_self_eq_zero.mp hT_zero) (J k)
  rw [hsum_eq]
  exact sub_eq_zero.mp hTy

/-- Exact Rademacher error decomposition for `kHatKrein` when `weaveFamily σ z z'` is a tight
Krein frame with constant `m > 0`. -/
theorem kHatKrein_sub_eq {n m : ℕ} (hm : 0 < m)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : IsFundamentalSymmetry J) {z z' : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Set (Fin m)} (hw : IsKreinFrame J (weaveFamily σ z z') m m)
    (δ : Fin m → ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    kHatKrein J z z' σ δ k - k =
      (1 / (m : ℝ)) • J (∑ i : Fin m,
        (2 * δ i - 1) • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have htight := sum_kreinInner_smul_eq_smul_J hJ hw k
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htight
  have hk_eq :
      k = (1 / (m : ℝ)) • J (∑ i : Fin m,
        kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i) := by
    rw [htight, map_smul, hJ.involutive k, smul_smul, one_div_mul_cancel hm_ne, one_smul]
  have hest_eq :
      kHatKrein J z z' σ δ k =
        (1 / (m : ℝ)) • J (∑ i : Fin m,
          (2 * δ i) • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)) := by
    rw [kHatKrein_def, show (2 / (m : ℝ)) = (1 / (m : ℝ)) * 2 by ring, mul_smul, ← map_smul,
      Finset.smul_sum]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  calc kHatKrein J z z' σ δ k - k
      = (1 / (m : ℝ)) • J (∑ i : Fin m,
          (2 * δ i) • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)) -
        (1 / (m : ℝ)) • J (∑ i : Fin m,
          kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i) := by
        rw [hest_eq]; congr 1
    _ = (1 / (m : ℝ)) • J (∑ i : Fin m,
          (2 * δ i - 1) • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)) := by
        rw [← smul_sub, ← map_sub, ← Finset.sum_sub_distrib]
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_smul, one_smul]

end EstimatorAndAlgebra

/-! ### 3. Probabilistic Erasure Error Bound (Theorem 3.1) -/

section Theorem31

private lemma sum_rankOneMatrix_eq_smul_one {n m : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : IsFundamentalSymmetry J) {w : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw : IsKreinFrame J w m m) :
    ∑ i : Fin m, EuclideanSpace.rankOneMatrix (J (w i)) =
      (m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.toEuclideanLin.injective
  ext x j
  have htight := sum_kreinInner_smul_eq_smul_J hJ hw x
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htight
  have hlin :
      Matrix.toEuclideanLin (∑ i : Fin m, EuclideanSpace.rankOneMatrix (J (w i))) x =
        (m : ℝ) • x := by
    rw [map_sum, LinearMap.sum_apply]
    have hterm : ∀ i : Fin m,
        Matrix.toEuclideanLin (EuclideanSpace.rankOneMatrix (J (w i))) x =
          J (kreinInner J x (w i) • w i) := fun i ↦ by
      rw [EuclideanSpace.toEuclideanLin_rankOneMatrix_apply, map_smul, kreinInner_apply]
    simp_rw [hterm, ← map_sum, htight, map_smul, hJ.involutive]
  have hrhs :
      Matrix.toEuclideanLin ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) x = (m : ℝ) • x := by
    rw [map_smul, LinearMap.smul_apply]
    congr 1; ext l
    simp [Matrix.toEuclideanLin]
  rw [hlin, hrhs]

private lemma norm_sum_rankOneMatrix_le {n m : ℕ} (hn : 2 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : IsFundamentalSymmetry J) {w : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw : IsKreinFrame J w m m) :
    ‖∑ i : Fin m, EuclideanSpace.rankOneMatrix (J (w i))‖ ≤ (m : ℝ) := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hclm_one :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext x l
    simp [Matrix.toEuclideanCLM]
  rw [sum_rankOneMatrix_eq_smul_one hJ hw, EuclideanSpace.l2_opNorm_eq_opNorm_toEuclideanCLM,
    map_smul, hclm_one, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m),
    ContinuousLinearMap.norm_id, mul_one]

private lemma norm_kHatKrein_sub_le_rademacher_opNorm {n m : ℕ} (hm : 0 < m)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : IsFundamentalSymmetry J) {z z' : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Set (Fin m)} (hw : IsKreinFrame J (weaveFamily σ z z') m m)
    (δ : Fin m → ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    ‖kHatKrein J z z' σ δ k - k‖ ≤
      (1 / (m : ℝ)) *
        ‖∑ i : Fin m, (2 * δ i - 1) • EuclideanSpace.rankOneMatrix (J (weaveFamily σ z z' i))‖ *
        ‖k‖ := by
  rw [kHatKrein_sub_eq hm hJ hw δ k, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m))]
  have hvec :
      J (∑ i : Fin m,
          (2 * δ i - 1) • (kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)) =
        Matrix.toEuclideanLin
          (∑ i : Fin m, (2 * δ i - 1) • EuclideanSpace.rankOneMatrix (J (weaveFamily σ z z' i)))
          k := by
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply,
      EuclideanSpace.toEuclideanLin_rankOneMatrix_apply, kreinInner_apply]
  rw [hvec, mul_assoc]
  exact mul_le_mul_of_nonneg_left (EuclideanSpace.norm_toEuclideanLin_apply_le _ k)
    (one_div_nonneg.mpr (Nat.cast_nonneg m))

private lemma norm_kHatKrein_sub_le_norm_of_signs {n m : ℕ} (hm : 0 < m)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : IsFundamentalSymmetry J) {z z' : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Set (Fin m)} (hw : IsKreinFrame J (weaveFamily σ z z') m m)
    {δ : Fin m → ℝ} (hδ : ∀ i : Fin m, δ i = 0 ∨ δ i = 1)
    (k : EuclideanSpace ℝ (Fin n)) :
    ‖kHatKrein J z z' σ δ k - k‖ ≤ ‖k‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let w : Fin m → EuclideanSpace ℝ (Fin n) := weaveFamily σ z z'
  let y : EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin m, (2 * δ i - 1) • (kreinInner J k (w i) • w i)
  have hwh : IsHilbertFrame ℝ w m m := hJ.isKreinFrame_iff_isHilbertFrame.mp hw
  have hsum_k : ∑ i : Fin m, kreinInner J k (w i) ^ 2 = (m : ℝ) * ‖k‖ ^ 2 := by
    have hlow := ((isKreinFrame_iff.mp hw).2.2 k).2.1
    have hup := ((isKreinFrame_iff.mp hw).2.2 k).2.2
    rw [tsum_fintype] at hlow hup
    simpa only [Real.norm_eq_abs, sq_abs] using le_antisymm hup hlow
  have hsum_y : ∑ i : Fin m, ⟪w i, y⟫_ℝ ^ 2 = (m : ℝ) * ‖y‖ ^ 2 := by
    have hlow := ((isHilbertFrame_iff.mp hwh).2.2 y).2.1
    have hup := ((isHilbertFrame_iff.mp hwh).2.2 y).2.2
    rw [tsum_fintype] at hlow hup
    simpa only [Real.norm_eq_abs, sq_abs] using le_antisymm hup hlow
  have hy_sq : ‖y‖ ^ 2 ≤ (m : ℝ) * ‖k‖ * ‖y‖ := by
    have hinner_y : ‖y‖ ^ 2 = ∑ i : Fin m, (2 * δ i - 1) * kreinInner J k (w i) * ⟪w i, y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq y]
      change ⟪∑ i : Fin m, (2 * δ i - 1) • (kreinInner J k (w i) • w i), y⟫_ℝ = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [inner_smul_left, mul_assoc]
    have habs_le :
        ∑ i : Fin m, (2 * δ i - 1) * kreinInner J k (w i) * ⟪w i, y⟫_ℝ ≤
          ∑ i : Fin m, |kreinInner J k (w i)| * |⟪w i, y⟫_ℝ| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsign : |2 * δ i - 1| = 1 := by
        rcases hδ i with h0 | h1
        · simp [h0]
        · simp [h1]; norm_num
      calc (2 * δ i - 1) * kreinInner J k (w i) * ⟪w i, y⟫_ℝ
          ≤ |(2 * δ i - 1) * kreinInner J k (w i) * ⟪w i, y⟫_ℝ| := le_abs_self _
        _ = |2 * δ i - 1| * |kreinInner J k (w i)| * |⟪w i, y⟫_ℝ| := by
            rw [abs_mul, abs_mul]
        _ = |kreinInner J k (w i)| * |⟪w i, y⟫_ℝ| := by rw [hsign, one_mul]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
      (fun i ↦ |kreinInner J k (w i)|) (fun i ↦ |⟪w i, y⟫_ℝ|)
    simp only [sq_abs] at hcs
    rw [hsum_k, hsum_y, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_mul (Nat.cast_nonneg m),
      Real.sqrt_sq (norm_nonneg k), Real.sqrt_sq (norm_nonneg y)] at hcs
    have hprod :
        Real.sqrt (m : ℝ) * ‖k‖ * (Real.sqrt (m : ℝ) * ‖y‖) = (m : ℝ) * ‖k‖ * ‖y‖ := by
      calc Real.sqrt (m : ℝ) * ‖k‖ * (Real.sqrt (m : ℝ) * ‖y‖)
          = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * ‖k‖ * ‖y‖ := by ring
        _ = (m : ℝ) * ‖k‖ * ‖y‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
    linarith [hinner_y, habs_le, hcs, hprod]
  have hy_le : ‖y‖ ≤ (m : ℝ) * ‖k‖ := by
    rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
    · rw [← hy0]; positivity
    · exact le_of_mul_le_mul_right (by linarith [show ‖y‖ ^ 2 = ‖y‖ * ‖y‖ by ring]) hy_pos
  rw [kHatKrein_sub_eq hm hJ hw δ k, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m)), hJ.norm_map]
  calc (1 / (m : ℝ)) * ‖y‖ ≤ (1 / (m : ℝ)) * ((m : ℝ) * ‖k‖) :=
        mul_le_mul_of_nonneg_left hy_le (one_div_nonneg.mpr (Nat.cast_nonneg m))
    _ = ‖k‖ := by field_simp [hm_pos.ne']

private lemma aemeasurable_norm_kHatKrein_sub {n m : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z z' : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Set (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {δ : Fin m → Ω → ℝ} (hδ_meas : ∀ i : Fin m, AEMeasurable (δ i) μ)
    (k : EuclideanSpace ℝ (Fin n)) :
    AEMeasurable (fun ω ↦ ‖kHatKrein J z z' σ (fun i ↦ δ i ω) k - k‖) μ := by
  let Φ : (Fin m → ℝ) → ℝ := fun d ↦ ‖kHatKrein J z z' σ d k - k‖
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ, kHatKrein]
    fun_prop
  exact hΦ_cont.measurable.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hδ_meas i)

/-- **Theorem 3.1** (Bhardwaj and Bhandari, `arXiv:2502.20716v1`, Section 3):
Let `z, z' : Fin m → EuclideanSpace ℝ (Fin n)` (`2 ≤ n`, `0 < m`) be uniform tight Krein weaving
frames with constant `m` and uniform norms `‖z_i‖ = ‖z'_i‖ = √n` with respect to a fundamental
symmetry `J`. For mutually independent `Bernoulli(1/2)` erasure indicators `δ_i` and any `ε > 0`
satisfying `(n / m) * log n ≤ ε²`, the Krein-adjusted estimator `kHatKrein` satisfies
`𝔼 ‖kHatKrein J z z' σ δ k - k‖ ≤ 17 * ε * ‖k‖`. -/
theorem theorem_3_1 {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : IsFundamentalSymmetry J) {z z' : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ σ : Set (Fin m), IsKreinFrame J (weaveFamily σ z z') m m)
    (hnorm : ∀ i : Fin m, ‖z i‖ = Real.sqrt n ∧ ‖z' i‖ = Real.sqrt n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : Fin m → Ω → ℝ} (hδ_ind : ProbabilityTheory.iIndepFun δ μ)
    (hδ_meas : ∀ i : Fin m, AEMeasurable (δ i) μ)
    (hδ_bernoulli : ∀ i : Fin m, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1)
    (hδ_mean : ∀ i : Fin m, ∫ ω, δ i ω ∂μ = 1 / 2)
    (σ : Set (Fin m)) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_cond : (n : ℝ) / (m : ℝ) * Real.log n ≤ ε ^ 2)
    (k : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, ‖kHatKrein J z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ ≤ 17 * ε * ‖k‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hae_bernoulli : ∀ᵐ ω ∂μ, ∀ i : Fin m, δ i ω = 0 ∨ δ i ω = 1 := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m)).countable_toSet).mpr
      fun i _ ↦ hδ_bernoulli i] with ω hω i
    exact hω i (Finset.mem_univ i)
  have hErr_int :
      Integrable (fun ω ↦ ‖kHatKrein J z z' σ (fun i ↦ δ i ω) k - k‖) μ :=
    Integrable.of_bound (aemeasurable_norm_kHatKrein_sub J z z' σ hδ_meas k).aestronglyMeasurable
      ‖k‖ (by
        filter_upwards [hae_bernoulli] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_kHatKrein_sub_le_norm_of_signs hm hJ (hw σ) hω k)
  by_cases hε_gt : 1 < ε
  · calc ∫ ω, ‖kHatKrein J z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ
        ≤ ∫ _ω, ‖k‖ ∂μ := by
          refine integral_mono_ae hErr_int (integrable_const ‖k‖) ?_
          filter_upwards [hae_bernoulli] with ω hω
          exact norm_kHatKrein_sub_le_norm_of_signs hm hJ (hw σ) hω k
      _ = ‖k‖ := by simp
      _ ≤ 17 * ε * ‖k‖ := by nlinarith [norm_nonneg k]
  · push Not at hε_gt
    let ε_rad : Fin m → Ω → ℝ := fun i ω ↦ 2 * δ i ω - 1
    let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ J (weaveFamily σ z z' i)
    have hε_ind : ProbabilityTheory.iIndepFun ε_rad μ :=
      hδ_ind.comp (fun _ r ↦ 2 * r - 1) (fun _ ↦ by fun_prop)
    have hε_meas : ∀ i : Fin m, AEMeasurable (ε_rad i) μ := fun i ↦
      ((hδ_meas i).const_mul 2).sub_const 1
    have hε_sign : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂μ, ε_rad i ω = 1 ∨ ε_rad i ω = -1 :=
      fun i _ ↦ by
        filter_upwards [hδ_bernoulli i] with ω hω
        rcases hω with h0 | h1
        · right; simp [ε_rad, h0]
        · left; simp [ε_rad, h1]; norm_num
    have hε_mean : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, ε_rad i ω ∂μ = 0 := fun i _ ↦ by
      have hδ_int : Integrable (δ i) μ :=
        Integrable.of_bound (hδ_meas i).aestronglyMeasurable 1 (by
          filter_upwards [hδ_bernoulli i] with ω hω
          rcases hω with h0 | h1
          · simp [h0]
          · simp [h1])
      have hsub : ∫ ω, (2 * δ i ω - 1) ∂μ = (∫ ω, 2 * δ i ω ∂μ) - ∫ _ω, (1 : ℝ) ∂μ :=
        integral_sub (hδ_int.const_mul 2) (integrable_const 1)
      change ∫ ω, (2 * δ i ω - 1) ∂μ = 0
      rw [hsub, integral_const_mul, hδ_mean i]
      simp
    have hv_sq : ∀ i ∈ (Finset.univ : Finset (Fin m)), ‖v i‖ ^ 2 ≤ (n : ℝ) := fun i _ ↦ by
      have hvi : ‖v i‖ = Real.sqrt n := by
        rw [hJ.norm_map]
        by_cases hi : i ∈ σ
        · rw [weaveFamily_apply_of_mem z z' hi]; exact (hnorm i).1
        · rw [weaveFamily_apply_of_notMem z z' hi]; exact (hnorm i).2
      rw [hvi, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hsum_v : ‖∑ i ∈ (Finset.univ : Finset (Fin m)), EuclideanSpace.rankOneMatrix (v i)‖ ≤
        (m : ℝ) := norm_sum_rankOneMatrix_le hn hJ (hw σ)
    have hreg : (n : ℝ) * Real.log (Fintype.card (Fin n)) ≤ (m : ℝ) := by
      rw [Fintype.card_fin]
      have hε_sq_le : ε ^ 2 ≤ 1 := by nlinarith
      have hdiv_le : (n : ℝ) / (m : ℝ) * Real.log n ≤ 1 := hε_cond.trans hε_sq_le
      have hmul := mul_le_mul_of_nonneg_right hdiv_le hm_pos.le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hm_pos.ne', one_mul] at hmul
    have hrud := EuclideanSpace.integral_norm_rademacher_rankOne_sum_le_sqrt
      (by simpa [Fintype.card_fin] using hn) (Finset.univ : Finset (Fin m))
      hε_ind hε_meas hε_sign hε_mean v (Nat.cast_nonneg n) hm_pos hv_sq hsum_v hreg
    rw [Fintype.card_fin] at hrud
    have hOp_meas :
        AEMeasurable (fun ω ↦ ‖∑ i : Fin m, ε_rad i ω • EuclideanSpace.rankOneMatrix (v i)‖) μ := by
      refine continuous_norm.measurable.comp_aemeasurable ?_
      refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact (hε_meas i).smul_const _
    have hOp_int :
        Integrable (fun ω ↦ ‖∑ i : Fin m, ε_rad i ω • EuclideanSpace.rankOneMatrix (v i)‖) μ :=
      Integrable.of_bound hOp_meas.aestronglyMeasurable ((m : ℝ) * (n : ℝ)) (by
        filter_upwards [hae_bernoulli] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
        have habs : |ε_rad i ω| = 1 := by
          rcases hω i with h0 | h1
          · simp [ε_rad, h0]
          · simp [ε_rad, h1]; norm_num
        rw [norm_smul, Real.norm_eq_abs, habs, one_mul, EuclideanSpace.norm_rankOneMatrix]
        exact hv_sq i (Finset.mem_univ i))
    have hint_le :
        ∫ ω, ‖kHatKrein J z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ ≤
          ((1 / (m : ℝ)) * ‖k‖) *
            ∫ ω, ‖∑ i : Fin m, ε_rad i ω • EuclideanSpace.rankOneMatrix (v i)‖ ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono hErr_int (hOp_int.const_mul _) fun ω ↦ ?_
      calc ‖kHatKrein J z z' σ (fun i ↦ δ i ω) k - k‖
          ≤ (1 / (m : ℝ)) *
              ‖∑ i : Fin m, ε_rad i ω • EuclideanSpace.rankOneMatrix (v i)‖ * ‖k‖ :=
            norm_kHatKrein_sub_le_rademacher_opNorm hm hJ (hw σ) (fun i ↦ δ i ω) k
        _ = (1 / (m : ℝ)) * ‖k‖ *
              ‖∑ i : Fin m, ε_rad i ω • EuclideanSpace.rankOneMatrix (v i)‖ := by ring
    have hsqrt_bound :
        (1 / (m : ℝ)) * (17 * Real.sqrt ((n : ℝ) * Real.log n) * Real.sqrt (m : ℝ)) ≤ 17 * ε := by
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hsqrt_div :
          (1 / (m : ℝ)) * (Real.sqrt ((n : ℝ) * Real.log n) * Real.sqrt (m : ℝ)) =
            Real.sqrt ((n : ℝ) / (m : ℝ) * Real.log n) := by
        rw [show (n : ℝ) / (m : ℝ) * Real.log n = ((n : ℝ) * Real.log n) / (m : ℝ) by ring,
          Real.sqrt_div (mul_nonneg (Nat.cast_nonneg n) hlog_nn),
          eq_div_iff (Real.sqrt_pos.mpr hm_pos).ne']
        calc (1 / (m : ℝ)) * (Real.sqrt ((n : ℝ) * Real.log n) * Real.sqrt (m : ℝ)) *
              Real.sqrt (m : ℝ)
            = (1 / (m : ℝ)) * Real.sqrt ((n : ℝ) * Real.log n) *
                (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
          _ = (1 / (m : ℝ)) * Real.sqrt ((n : ℝ) * Real.log n) * (m : ℝ) := by
                rw [Real.mul_self_sqrt hm_pos.le]
          _ = Real.sqrt ((n : ℝ) * Real.log n) := by field_simp [hm_pos.ne']
      calc (1 / (m : ℝ)) * (17 * Real.sqrt ((n : ℝ) * Real.log n) * Real.sqrt (m : ℝ))
          = 17 * ((1 / (m : ℝ)) * (Real.sqrt ((n : ℝ) * Real.log n) * Real.sqrt (m : ℝ))) := by
            ring
        _ = 17 * Real.sqrt ((n : ℝ) / (m : ℝ) * Real.log n) := by rw [hsqrt_div]
        _ ≤ 17 * Real.sqrt (ε ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε_cond) (by norm_num)
        _ = 17 * ε := by rw [Real.sqrt_sq hε_pos.le]
    calc ∫ ω, ‖kHatKrein J z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ
        ≤ ((1 / (m : ℝ)) * ‖k‖) *
            ∫ ω, ‖∑ i : Fin m, ε_rad i ω • EuclideanSpace.rankOneMatrix (v i)‖ ∂μ := hint_le
      _ ≤ ((1 / (m : ℝ)) * ‖k‖) *
            (17 * Real.sqrt ((n : ℝ) * Real.log n) * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hrud (by positivity)
      _ = ((1 / (m : ℝ)) * (17 * Real.sqrt ((n : ℝ) * Real.log n) * Real.sqrt (m : ℝ))) * ‖k‖ := by
          ring
      _ ≤ (17 * ε) * ‖k‖ := mul_le_mul_of_nonneg_right hsqrt_bound (norm_nonneg k)
      _ = 17 * ε * ‖k‖ := by ring

/-- Positive-definite specialization (`J = id`): when the fundamental symmetry is the identity
operator, the paper's unadjusted estimator `kHatUnadjusted` coincides with `kHatKrein` and
satisfies the Theorem 3.1 bound `𝔼 ‖kHatUnadjusted J z z' σ δ k - k‖ ≤ 17 * ε * ‖k‖`. -/
theorem theorem_3_1_positive_definite {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {z z' : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ σ : Set (Fin m),
      IsKreinFrame (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (weaveFamily σ z z') m m)
    (hnorm : ∀ i : Fin m, ‖z i‖ = Real.sqrt n ∧ ‖z' i‖ = Real.sqrt n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : Fin m → Ω → ℝ} (hδ_ind : ProbabilityTheory.iIndepFun δ μ)
    (hδ_meas : ∀ i : Fin m, AEMeasurable (δ i) μ)
    (hδ_bernoulli : ∀ i : Fin m, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1)
    (hδ_mean : ∀ i : Fin m, ∫ ω, δ i ω ∂μ = 1 / 2)
    (σ : Set (Fin m)) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_cond : (n : ℝ) / (m : ℝ) * Real.log n ≤ ε ^ 2)
    (k : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, ‖kHatUnadjusted (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ ≤ 17 * ε * ‖k‖ := by
  have hJid : IsFundamentalSymmetry (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl, by ext x; simp⟩
  have heq : ∀ ω,
      kHatUnadjusted (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        z z' σ (fun i ↦ δ i ω) k =
      kHatKrein (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        z z' σ (fun i ↦ δ i ω) k := fun ω ↦ by
    rw [kHatKrein_eq_map_kHatUnadjusted, ContinuousLinearMap.id_apply]
  simp_rw [heq]
  exact theorem_3_1 hn hm hJid hw hnorm hδ_ind hδ_meas hδ_bernoulli hδ_mean σ hε_pos hε_cond k

end Theorem31

/-! ### 4. Indefinite Signature-`(1, 1)` Counterexample and Joint Non-Vacuity Witness -/

section IndefiniteWitnesses

private def bernoulliHalfMeasureBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureBernoulliHalfBool :
    IsProbabilityMeasure bernoulliHalfMeasureBool where
  measure_univ := by
    rw [bernoulliHalfMeasureBool, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    norm_num [ENNReal.inv_mul_cancel]

private def bernoulliIndBool (b : Bool) : ℝ :=
  if b then 1 else 0

private def bernoulliProdMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi (fun _ : Fin m ↦ bernoulliHalfMeasureBool)

private instance instIsProbabilityMeasureBernoulliProd (m : ℕ) :
    IsProbabilityMeasure (bernoulliProdMeasure m) :=
  Measure.pi.instIsProbabilityMeasure _

private def bernoulliProdRV (m : ℕ) (i : Fin m) (ω : Fin m → Bool) : ℝ :=
  bernoulliIndBool (ω i)

private lemma bernoulliProd_iIndepFun (m : ℕ) :
    ProbabilityTheory.iIndepFun (bernoulliProdRV m) (bernoulliProdMeasure m) :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_finite bernoulliIndBool).aemeasurable

private lemma bernoulliProd_aemeasurable (m : ℕ) (i : Fin m) :
    AEMeasurable (bernoulliProdRV m i) (bernoulliProdMeasure m) :=
  (measurable_of_finite bernoulliIndBool).comp_aemeasurable (measurable_pi_apply i).aemeasurable

private lemma bernoulliProd_zero_or_one (m : ℕ) (i : Fin m) :
    ∀ᵐ ω ∂(bernoulliProdMeasure m), bernoulliProdRV m i ω = 0 ∨ bernoulliProdRV m i ω = 1 :=
  Filter.Eventually.of_forall fun ω ↦ by cases ω i <;> simp [bernoulliProdRV, bernoulliIndBool]

private lemma bernoulliProd_integral (m : ℕ) (i : Fin m) :
    ∫ ω, bernoulliProdRV m i ω ∂(bernoulliProdMeasure m) = 1 / 2 := by
  have hmp : MeasurePreserving (fun ω : Fin m → Bool ↦ ω i)
      (bernoulliProdMeasure m) bernoulliHalfMeasureBool :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ bernoulliHalfMeasureBool) i
  have hmap := integral_map (μ := bernoulliProdMeasure m)
    (measurable_pi_apply i).aemeasurable
    (measurable_of_finite bernoulliIndBool).aestronglyMeasurable
  rw [hmp.map_eq, integral_fintype Integrable.of_finite] at hmap
  simpa [bernoulliProdRV, bernoulliHalfMeasureBool, Fintype.sum_bool, bernoulliIndBool,
    Measure.real] using hmap.symm

private def altDiagFrameLeft (r : ℕ) (i : Fin (2 * r)) : EuclideanSpace ℝ (Fin 2) :=
  if Even i.val then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![1, -1]

private def altDiagFrameRight (r : ℕ) (i : Fin (2 * r)) : EuclideanSpace ℝ (Fin 2) :=
  -altDiagFrameLeft r i

private lemma norm_altDiagFrameLeft (r : ℕ) (i : Fin (2 * r)) :
    ‖altDiagFrameLeft r i‖ = Real.sqrt 2 := by
  simp only [altDiagFrameLeft]
  split_ifs <;>
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num

private lemma norm_altDiagFrameRight (r : ℕ) (i : Fin (2 * r)) :
    ‖altDiagFrameRight r i‖ = Real.sqrt 2 := by
  rw [altDiagFrameRight, norm_neg, norm_altDiagFrameLeft]

private lemma isKreinFrame_weave_altDiagFrame {r : ℕ} (hr : 0 < r) (σ : Set (Fin (2 * r))) :
    IsKreinFrame kreinDiagFinTwoReal
      (weaveFamily σ (altDiagFrameLeft r) (altDiagFrameRight r)) (2 * r) (2 * r) := by
  rw [isFundamentalSymmetry_kreinDiagFinTwoReal.isKreinFrame_iff_isHilbertFrame,
    isHilbertFrame_iff]
  have hm_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  refine ⟨hm_pos, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  have hterm : ∀ i : Fin (2 * r),
      ‖⟪weaveFamily σ (altDiagFrameLeft r) (altDiagFrameRight r) i, x⟫_ℝ‖ ^ 2 =
        ‖⟪altDiagFrameLeft r i, x⟫_ℝ‖ ^ 2 := fun i ↦ by
    by_cases hi : i ∈ σ
    · rw [weaveFamily_apply_of_mem _ _ hi]
    · rw [weaveFamily_apply_of_notMem _ _ hi, altDiagFrameRight, inner_neg_left, norm_neg]
  have hsum :
      (∑' i : Fin (2 * r),
        ‖⟪weaveFamily σ (altDiagFrameLeft r) (altDiagFrameRight r) i, x⟫_ℝ‖ ^ 2) =
        (2 * (r : ℝ)) * ‖x‖ ^ 2 := by
    rw [tsum_fintype]
    simp_rw [hterm]
    have hsplit :
        ∑ i : Fin (2 * r), ‖⟪altDiagFrameLeft r i, x⟫_ℝ‖ ^ 2 =
          ∑ j : Fin r,
            (‖⟪altDiagFrameLeft r ⟨2 * j.val, by have hj : j.val < r := j.isLt; omega⟩, x⟫_ℝ‖ ^ 2 +
              ‖⟪altDiagFrameLeft r ⟨2 * j.val + 1, by have hj : j.val < r := j.isLt; omega⟩, x⟫_ℝ‖ ^
                2) := by
      let e : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
        { toFun := Sum.elim (fun j ↦ ⟨2 * j.val, by have hj : j.val < r := j.isLt; omega⟩)
            (fun j ↦ ⟨2 * j.val + 1, by have hj : j.val < r := j.isLt; omega⟩)
          invFun := fun i ↦
            if Even i.val then Sum.inl ⟨i.val / 2, by have hi := i.isLt; omega⟩
            else Sum.inr ⟨i.val / 2, by have hi := i.isLt; omega⟩
          left_inv := fun s ↦ by
            rcases s with ⟨j, hj⟩ | ⟨j, hj⟩
            · simp
            · simp only [Sum.elim_inr, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j),
                ↓reduceIte, Sum.inr.injEq, Fin.mk.injEq]
              omega
          right_inv := fun ⟨i, hi⟩ ↦ by
            ext; dsimp only
            split_ifs with hev
            · exact Nat.two_mul_div_two_of_even hev
            · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
              dsimp only [Sum.elim]
              omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      rfl
    rw [hsplit]
    have hpair : ∀ j : Fin r,
        ‖⟪altDiagFrameLeft r ⟨2 * j.val, by have hj : j.val < r := j.isLt; omega⟩, x⟫_ℝ‖ ^ 2 +
          ‖⟪altDiagFrameLeft r ⟨2 * j.val + 1, by have hj : j.val < r := j.isLt; omega⟩, x⟫_ℝ‖ ^ 2 =
            2 * ‖x‖ ^ 2 := fun j ↦ by
      rcases j with ⟨j, hj⟩
      have hev : Even (2 * j) := even_two_mul j
      have hodd : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)
      simp only [altDiagFrameLeft, hev, hodd, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
        conj_trivial, mul_one, mul_neg, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
      ring
    simp_rw [hpair, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  exact ⟨hsum.ge, hsum.le⟩

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- **Indefinite signature-`(1, 1)` counterexample for the unadjusted estimator `kHatUnadjusted`**:
on `(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)` with `J = diag(1, -1)`, for every `M > 0`,
there exist uniform tight Krein weaving frames `z, z'` of norm `√2`, `ε > 0` with
`(2 / m) * log 2 ≤ ε²`, and `k = (0, 1) ≠ 0` such that the paper's unadjusted estimator
`kHatUnadjusted` (`Bhardwaj_Bhandari.tex`, lines 718–721) satisfies
`M * ε * ‖k‖ < 𝔼 ‖kHatUnadjusted J z z' σ δ k - k‖`.
Indeed, `kHatUnadjusted` converges to `J k = -k` rather than `k`, incurring a systematic
`O(1)` bias `‖J k - k‖ = 2` while `M * ε * ‖k‖ → 0` as `m → ∞`. -/
theorem theorem_3_1_counterexample_indefinite_unadjusted {M : ℝ} (hM : 0 < M) :
    ∃ (m : ℕ) (z z' : Fin m → EuclideanSpace ℝ (Fin 2)) (σ : Set (Fin m))
      (ε : ℝ) (k : EuclideanSpace ℝ (Fin 2))
      (μ : Measure (Fin m → Bool)) (δ : Fin m → (Fin m → Bool) → ℝ),
      0 < m ∧
      (∀ τ : Set (Fin m), IsKreinFrame kreinDiagFinTwoReal (weaveFamily τ z z') m m) ∧
      (∀ i : Fin m, ‖z i‖ = Real.sqrt 2 ∧ ‖z' i‖ = Real.sqrt 2) ∧
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun δ μ ∧
      (∀ i, AEMeasurable (δ i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) ∧
      (∀ i, ∫ ω, δ i ω ∂μ = 1 / 2) ∧
      0 < ε ∧
      (2 : ℝ) / (m : ℝ) * Real.log 2 ≤ ε ^ 2 ∧
      k ≠ 0 ∧
      M * ε * ‖k‖ <
        ∫ ω, ‖kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ := by
  let r : ℕ := max 290 (Nat.ceil (M ^ 2) + 1)
  have hr_pos : 0 < r := by positivity
  let m : ℕ := 2 * r
  have hm_pos : 0 < m := by omega
  let z : Fin m → EuclideanSpace ℝ (Fin 2) := altDiagFrameLeft r
  let z' : Fin m → EuclideanSpace ℝ (Fin 2) := altDiagFrameRight r
  let σ : Set (Fin m) := Set.univ
  let ε : ℝ := Real.sqrt ((2 : ℝ) / (m : ℝ) * Real.log 2)
  let k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let μ : Measure (Fin m → Bool) := bernoulliProdMeasure m
  let δ : Fin m → (Fin m → Bool) → ℝ := bernoulliProdRV m
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ 1 := log_two_le_one
  have hm_real : (m : ℝ) = 2 * (r : ℝ) := by simp [m]
  have hε_sq : ε ^ 2 = (2 : ℝ) / (m : ℝ) * Real.log 2 :=
    Real.sq_sqrt (by positivity)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hk_norm : ‖k‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [k]
  have hk_ne : k ≠ 0 := fun h0 ↦ by simp [h0] at hk_norm
  have hJk : kreinDiagFinTwoReal k = -k := by
    ext i; fin_cases i <;> simp [k]
  have hε_lt_17 : 17 * ε ≤ 1 := by
    have hr_ge : (290 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_max_left 290 _)
    have hdiv_lt : (2 : ℝ) / (m : ℝ) * Real.log 2 ≤ 1 / 289 := by
      rw [hm_real]
      have h1 : (2 : ℝ) / (2 * (r : ℝ)) * Real.log 2 = Real.log 2 / (r : ℝ) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hε_le : ε ≤ 1 / 17 := by
      calc ε ≤ Real.sqrt (1 / 289) := Real.sqrt_le_sqrt hdiv_lt
        _ = 1 / 17 := by
          rw [show (1 / 289 : ℝ) = (1 / 17) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hMε_lt_1 : M * ε < 1 := by
    have hr_ge : M ^ 2 + 1 ≤ (r : ℝ) := by
      have h1 : ((Nat.ceil (M ^ 2) + 1 : ℕ) : ℝ) ≤ (r : ℝ) :=
        Nat.cast_le.mpr (le_max_right 290 (Nat.ceil (M ^ 2) + 1))
      rw [Nat.cast_add, Nat.cast_one] at h1
      linarith [Nat.le_ceil (M ^ 2)]
    have hdiv_lt : (2 : ℝ) / (m : ℝ) * Real.log 2 < 1 / M ^ 2 := by
      rw [hm_real]
      have h1 : (2 : ℝ) / (2 * (r : ℝ)) * Real.log 2 = Real.log 2 / (r : ℝ) := by ring
      rw [h1, div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hM)]
      nlinarith [sq_nonneg M]
    have hε_lt : ε < 1 / M := by
      calc ε < Real.sqrt (1 / M ^ 2) := Real.sqrt_lt_sqrt (by positivity) hdiv_lt
        _ = 1 / M := by
          rw [show (1 / M ^ 2 : ℝ) = (1 / M) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    calc M * ε < M * (1 / M) := mul_lt_mul_of_pos_left hε_lt hM
      _ = 1 := mul_one_div_cancel hM.ne'
  have hw_frame : ∀ τ : Set (Fin m), IsKreinFrame kreinDiagFinTwoReal (weaveFamily τ z z') m m := by
    intro τ
    simpa [hm_real] using isKreinFrame_weave_altDiagFrame hr_pos τ
  have hkrein_exp :
      ∫ ω, ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ ≤ 17 * ε * ‖k‖ :=
    theorem_3_1 le_rfl hm_pos isFundamentalSymmetry_kreinDiagFinTwoReal hw_frame
      (fun i ↦ ⟨norm_altDiagFrameLeft r i, norm_altDiagFrameRight r i⟩)
      (bernoulliProd_iIndepFun m) (bernoulliProd_aemeasurable m)
      (bernoulliProd_zero_or_one m) (bernoulliProd_integral m)
      σ hε_pos hε_sq.ge k
  have hpointwise : ∀ ω : Fin m → Bool,
      2 - ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ≤
        ‖kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ := fun ω ↦ by
    let err : EuclideanSpace ℝ (Fin 2) :=
      kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k
    have hunadj :
        kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k =
          (-2 : ℝ) • k + kreinDiagFinTwoReal err := by
      have hJ_unadj :
          kreinDiagFinTwoReal (kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k) =
            k + err := by
        simp only [err, ← kHatKrein_eq_map_kHatUnadjusted, add_sub_cancel]
      have h2 :
          kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k =
            kreinDiagFinTwoReal (k + err) := by
        rw [← hJ_unadj, isFundamentalSymmetry_kreinDiagFinTwoReal.involutive]
      rw [h2, map_add, hJk, sub_eq_add_neg, add_right_comm]
      module
    have htri :
        ‖(-2 : ℝ) • k‖ ≤
          ‖kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ +
            ‖kreinDiagFinTwoReal err‖ := by
      have h1 : (-2 : ℝ) • k =
          (kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k) -
            kreinDiagFinTwoReal err := by
        rw [hunadj, add_sub_cancel_right]
      rw [h1]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num, hk_norm, mul_one,
      isFundamentalSymmetry_kreinDiagFinTwoReal.norm_map] at htri
    linarith
  have hae_bernoulli :
      ∀ᵐ ω ∂μ, ∀ i : Fin m, δ i ω = 0 ∨ δ i ω = 1 := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m)).countable_toSet).mpr
      fun i _ ↦ bernoulliProd_zero_or_one m i] with ω hω i
    exact hω i (Finset.mem_univ i)
  have hUnadj_meas :
      AEMeasurable
        (fun ω ↦ ‖kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖) μ := by
    let Φ : (Fin m → ℝ) → ℝ := fun d ↦ ‖kHatUnadjusted kreinDiagFinTwoReal z z' σ d k - k‖
    have hΦ_cont : Continuous Φ := by
      dsimp only [Φ, kHatUnadjusted]
      fun_prop
    exact hΦ_cont.measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ bernoulliProd_aemeasurable m i)
  have hUnadj_int :
      Integrable (fun ω ↦ ‖kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖) μ := by
    refine Integrable.of_bound hUnadj_meas.aestronglyMeasurable 3 ?_
    filter_upwards [hae_bernoulli] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have herr_le : ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ≤ 1 := by
      simpa [hk_norm] using norm_kHatKrein_sub_le_norm_of_signs hm_pos
        isFundamentalSymmetry_kreinDiagFinTwoReal (hw_frame σ) hω k
    have h1 :
        kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k =
          (-2 : ℝ) • k +
            kreinDiagFinTwoReal (kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k) := by
      have hJ_unadj :
          kreinDiagFinTwoReal (kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k) =
            k + (kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k) := by
        rw [← kHatKrein_eq_map_kHatUnadjusted, add_sub_cancel]
      have h2 :
          kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k =
            kreinDiagFinTwoReal
              (k + (kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k)) := by
        rw [← hJ_unadj, isFundamentalSymmetry_kreinDiagFinTwoReal.involutive]
      rw [h2, map_add, hJk, sub_eq_add_neg, add_right_comm]
      module
    rw [h1]
    calc ‖(-2 : ℝ) • k +
            kreinDiagFinTwoReal (kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k)‖
        ≤ ‖(-2 : ℝ) • k‖ +
            ‖kreinDiagFinTwoReal (kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k)‖ :=
          norm_add_le _ _
      _ = 2 + ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ := by
          rw [norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num, hk_norm, mul_one,
            isFundamentalSymmetry_kreinDiagFinTwoReal.norm_map]
      _ ≤ 3 := by linarith
  have hKrein_int :
      Integrable (fun ω ↦ ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖) μ := by
    refine Integrable.of_bound
      (aemeasurable_norm_kHatKrein_sub kreinDiagFinTwoReal z z' σ
        (bernoulliProd_aemeasurable m) k).aestronglyMeasurable 1 ?_
    filter_upwards [hae_bernoulli] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [hk_norm] using norm_kHatKrein_sub_le_norm_of_signs hm_pos
      isFundamentalSymmetry_kreinDiagFinTwoReal (hw_frame σ) hω k
  have hint_lower :
      2 - ∫ ω, ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ ≤
        ∫ ω, ‖kHatUnadjusted kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ := by
    have hsub_int :
        ∫ ω, (2 - ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖) ∂μ =
          2 - ∫ ω, ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ := by
      rw [integral_sub (integrable_const 2) hKrein_int]; simp
    rw [← hsub_int]
    exact integral_mono ((integrable_const 2).sub hKrein_int) hUnadj_int hpointwise
  refine ⟨m, z, z', σ, ε, k, μ, δ, hm_pos, hw_frame,
    fun i ↦ ⟨norm_altDiagFrameLeft r i, norm_altDiagFrameRight r i⟩,
    inferInstance, bernoulliProd_iIndepFun m, bernoulliProd_aemeasurable m,
    bernoulliProd_zero_or_one m, bernoulliProd_integral m,
    hε_pos, hε_sq.ge, hk_ne, ?_⟩
  rw [hk_norm, mul_one] at hkrein_exp ⊢
  linarith

/-- **Joint intended-domain non-vacuity witness for Theorem 3.1**: on the genuine indefinite Krein
space `(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)` of signature `(1, 1)` (having both strictly
positive and strictly negative vectors), with `n = 2`, `m = 8`, `ε = 1 / 2`, and the canonical
`Bernoulli(1/2)` product probability measure on `Fin 8 → Bool`, there exist uniform tight Krein
weaving frames `z, z'` of norm `√2` satisfying every hypothesis and conclusion of `theorem_3_1`. -/
theorem theorem_3_1_nonvacuity_indefinite_witness :
    ∃ (z z' : Fin 8 → EuclideanSpace ℝ (Fin 2))
      (μ : Measure (Fin 8 → Bool)) (δ : Fin 8 → (Fin 8 → Bool) → ℝ),
      IsFundamentalSymmetry kreinDiagFinTwoReal ∧
      (∃ xPos xNeg : EuclideanSpace ℝ (Fin 2),
        0 < kreinInner kreinDiagFinTwoReal xPos xPos ∧
        kreinInner kreinDiagFinTwoReal xNeg xNeg < 0) ∧
      (∀ σ : Set (Fin 8), IsKreinFrame kreinDiagFinTwoReal (weaveFamily σ z z') 8 8) ∧
      (∀ i : Fin 8, ‖z i‖ = Real.sqrt 2 ∧ ‖z' i‖ = Real.sqrt 2) ∧
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun δ μ ∧
      (∀ i, AEMeasurable (δ i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) ∧
      (∀ i, ∫ ω, δ i ω ∂μ = 1 / 2) ∧
      (0 : ℝ) < 1 / 2 ∧
      (2 : ℝ) / (8 : ℕ) * Real.log 2 ≤ (1 / 2 : ℝ) ^ 2 ∧
      ∀ (σ : Set (Fin 8)) (k : EuclideanSpace ℝ (Fin 2)),
        ∫ ω, ‖kHatKrein kreinDiagFinTwoReal z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ ≤
          17 * (1 / 2 : ℝ) * ‖k‖ := by
  let z : Fin 8 → EuclideanSpace ℝ (Fin 2) := altDiagFrameLeft 4
  let z' : Fin 8 → EuclideanSpace ℝ (Fin 2) := altDiagFrameRight 4
  let μ : Measure (Fin 8 → Bool) := bernoulliProdMeasure 8
  let δ : Fin 8 → (Fin 8 → Bool) → ℝ := bernoulliProdRV 8
  have hw : ∀ σ : Set (Fin 8), IsKreinFrame kreinDiagFinTwoReal (weaveFamily σ z z') 8 8 := by
    intro σ
    convert isKreinFrame_weave_altDiagFrame (by norm_num : 0 < 4) σ using 2 <;> norm_num
  have hnorm : ∀ i : Fin 8, ‖z i‖ = Real.sqrt 2 ∧ ‖z' i‖ = Real.sqrt 2 :=
    fun i ↦ ⟨norm_altDiagFrameLeft 4 i, norm_altDiagFrameRight 4 i⟩
  have hε_cond : (2 : ℝ) / (8 : ℕ) * Real.log 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hlog_le : Real.log 2 ≤ 1 := log_two_le_one
    norm_num; linarith
  have hsig : ∃ xPos xNeg : EuclideanSpace ℝ (Fin 2),
      0 < kreinInner kreinDiagFinTwoReal xPos xPos ∧
      kreinInner kreinDiagFinTwoReal xNeg xNeg < 0 := by
    refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], ?_, ?_⟩
    · rw [kreinInner_apply]; simp [PiLp.inner_apply]
    · rw [kreinInner_apply]; simp [PiLp.inner_apply]
  refine ⟨z, z', μ, δ, isFundamentalSymmetry_kreinDiagFinTwoReal, hsig, hw, hnorm,
    inferInstance, bernoulliProd_iIndepFun 8, bernoulliProd_aemeasurable 8,
    bernoulliProd_zero_or_one 8, bernoulliProd_integral 8, by norm_num, hε_cond, fun σ k ↦ ?_⟩
  exact theorem_3_1 le_rfl (by norm_num : 0 < 8) isFundamentalSymmetry_kreinDiagFinTwoReal
    hw hnorm (bernoulliProd_iIndepFun 8) (bernoulliProd_aemeasurable 8)
    (bernoulliProd_zero_or_one 8) (bernoulliProd_integral 8) σ (by norm_num) hε_cond k

/-- On `EuclideanSpace ℝ (Fin n)` (`0 < n`), any tight Krein frame
`w : Fin m → EuclideanSpace ℝ (Fin n)` with uniform norms `‖w i‖ = √n` necessarily has tight
frame constant `A = m`. -/
theorem isKreinFrame_tight_const_eq_card {n m : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : IsFundamentalSymmetry J) {w : Fin m → EuclideanSpace ℝ (Fin n)} {A : ℝ}
    (hw : IsKreinFrame J w A A) (hnorm : ∀ i : Fin m, ‖w i‖ = Real.sqrt n) :
    A = m := by
  have hframe := (isKreinFrame_iff.mp hw).2.2
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have he_norm : ∀ j : Fin n, ‖e j‖ ^ 2 = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
    · simp [e]
    · intro k _ hk; simp [e, hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have he_sum : ∀ j : Fin n,
      (∑ i : Fin m, (J (w i) j) ^ 2) = A := fun j ↦ by
    have hj := hframe (e j)
    have hlow := hj.2.1
    have hup := hj.2.2
    rw [he_norm j, mul_one] at hlow hup
    have hts : (∑' i : Fin m, ‖kreinInner J (e j) (w i)‖ ^ 2) = ∑ i : Fin m, (J (w i) j) ^ 2 := by
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : kreinInner J (e j) (w i) = J (w i) j := by
        rw [kreinInner_apply, real_inner_comm]
        simp [e, PiLp.inner_apply]
      rw [hinner, Real.norm_eq_abs, sq_abs]
    linarith
  have htotal : (∑ j : Fin n, A) = ∑ i : Fin m, ‖J (w i)‖ ^ 2 := by
    calc (∑ j : Fin n, A)
        = ∑ j : Fin n, ∑ i : Fin m, (J (w i) j) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ (he_sum j).symm
      _ = ∑ i : Fin m, ∑ j : Fin n, (J (w i) j) ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin m, ‖J (w i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs]
  have hJ_sum : (∑ i : Fin m, ‖J (w i)‖ ^ 2) = (m : ℝ) * (n : ℝ) := by
    calc (∑ i : Fin m, ‖J (w i)‖ ^ 2)
        = ∑ i : Fin m, ‖w i‖ ^ 2 := by simp_rw [hJ.norm_map]
      _ = ∑ i : Fin m, (n : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hnorm i, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (m : ℝ) * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hnA : (n : ℝ) * A = (m : ℝ) * (n : ℝ) := by
    have hsumA : (∑ _j : Fin n, A) = (n : ℝ) * A := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact mul_left_cancel₀ hn_ne (by linarith)

/-- **Dimension `n = 1` counterexample for Theorem 3.1**:
at `n = 1` (even for `J = id` and `m = 1`), `(n / m) * log n = 0 ≤ ε²` holds trivially for every
`ε > 0`, yet for every `M > 0` choosing `ε = 1 / (2 * M)` yields `M * ε * ‖k‖ = 1 / 2 < 1 =
𝔼 ‖kHatUnadjusted id z z' σ δ k - k‖`. Thus the dimension guard `2 ≤ n` is indispensable. -/
theorem theorem_3_1_counterexample_dim_one {M : ℝ} (hM : 0 < M) :
    ∃ (z z' : Fin 1 → EuclideanSpace ℝ (Fin 1)) (σ : Set (Fin 1))
      (ε : ℝ) (k : EuclideanSpace ℝ (Fin 1))
      (μ : Measure (Fin 1 → Bool)) (δ : Fin 1 → (Fin 1 → Bool) → ℝ),
      let J := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
      (∀ τ : Set (Fin 1), IsKreinFrame J (weaveFamily τ z z') 1 1) ∧
      (∀ i : Fin 1, ‖z i‖ = Real.sqrt 1 ∧ ‖z' i‖ = Real.sqrt 1) ∧
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun δ μ ∧
      (∀ i, AEMeasurable (δ i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) ∧
      (∀ i, ∫ ω, δ i ω ∂μ = 1 / 2) ∧
      0 < ε ∧
      (1 : ℝ) / (1 : ℕ) * Real.log 1 ≤ ε ^ 2 ∧
      k ≠ 0 ∧
      M * ε * ‖k‖ <
        ∫ ω, ‖kHatUnadjusted J z z' σ (fun i ↦ δ i ω) k - k‖ ∂μ := by
  let J := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let z : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let z' : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let σ : Set (Fin 1) := Set.univ
  let ε : ℝ := 1 / (2 * M)
  let μ : Measure (Fin 1 → Bool) := bernoulliProdMeasure 1
  let δ : Fin 1 → (Fin 1 → Bool) → ℝ := bernoulliProdRV 1
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₀]
  have hw : ∀ τ : Set (Fin 1), IsKreinFrame J (weaveFamily τ z z') 1 1 := fun τ ↦ by
    rw [isKreinFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩ <;>
    · rw [tsum_fintype, Fin.sum_univ_one]
      have hwe : weaveFamily τ z z' 0 = e₀ := by
        by_cases h : (0 : Fin 1) ∈ τ <;> simp [h, z, z']
      rw [hwe, kreinInner_apply, ContinuousLinearMap.id_apply, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      simp [e₀, PiLp.inner_apply]
  have hnorm : ∀ i : Fin 1, ‖z i‖ = Real.sqrt 1 ∧ ‖z' i‖ = Real.sqrt 1 := fun _ ↦ by
    simp [z, z', he₀_norm]
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_cond : (1 : ℝ) / (1 : ℕ) * Real.log 1 ≤ ε ^ 2 := by
    rw [Real.log_one, mul_zero]; exact sq_nonneg ε
  have hk_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hintegrand : ∀ ω : Fin 1 → Bool,
      ‖kHatUnadjusted J z z' σ (fun i ↦ δ i ω) e₀ - e₀‖ = 1 := fun ω ↦ by
    have hval : kHatUnadjusted J z z' σ (fun i ↦ δ i ω) e₀ - e₀ =
        (2 * δ 0 ω - 1) • e₀ := by
      rw [kHatUnadjusted_def]
      simp only [Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hw0 : weaveFamily σ z z' 0 = e₀ := weaveFamily_apply_of_mem z z' (Set.mem_univ 0)
      have hk0 : kreinInner J e₀ e₀ = 1 := by
        rw [kreinInner_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
          he₀_norm, one_pow]
      rw [hw0, hk0, one_smul, smul_smul]
      conv_rhs => rw [show (2 * δ 0 ω - 1) = (2 / (1 : ℝ) * δ 0 ω - 1) by ring]
      rw [sub_smul, one_smul]
    rw [hval, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    cases hω : ω 0 <;> simp [δ, bernoulliProdRV, bernoulliIndBool, hω]; norm_num
  refine ⟨z, z', σ, ε, e₀, μ, δ, hw, hnorm, inferInstance, bernoulliProd_iIndepFun 1,
    bernoulliProd_aemeasurable 1, bernoulliProd_zero_or_one 1, bernoulliProd_integral 1,
    hε_pos, hε_cond, hk_ne, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hintegrand), integral_const, smul_eq_mul,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul, he₀_norm, mul_one]
  dsimp [ε]
  have hhalf : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM.ne']
  linarith

/-- Complex `ℓ²(ℕ, ℂ)` space for the infinite-index `erasureErrorOp` witness. -/
abbrev EllTwoComplexErasure := lp (fun _ : ℕ ↦ ℂ) 2

/-- Alternating-sign fundamental symmetry `diag(-1, 1, -1, ...)` on `EllTwoComplexErasure`. -/
def erasureInfJ : EllTwoComplexErasure →L[ℂ] EllTwoComplexErasure :=
  have hmem : ∀ x : EllTwoComplexErasure,
      Memℓp (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) 2 := fun x ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  let f : EllTwoComplexErasure →ₗ[ℂ] EllTwoComplexErasure :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n, hmem x⟩
      map_add' := fun x y ↦ by
        ext n
        change (-1 : ℂ) ^ (n + 1) * ((x : ℕ → ℂ) n + (y : ℕ → ℂ) n) =
          (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n + (-1 : ℂ) ^ (n + 1) * (y : ℕ → ℂ) n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change (-1 : ℂ) ^ (n + 1) * (c * (x : ℕ → ℂ) n) =
          c * ((-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n)
        ring }
  f.mkContinuous 1 fun x ↦ by
    rw [one_mul]; refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    have htsum : (∑' n : ℕ, ‖(x : ℕ → ℂ) n‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    rw [← htsum]
    refine le_of_eq (tsum_congr fun n ↦ ?_)
    change ‖(-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n‖ ^ 2 = ‖(x : ℕ → ℂ) n‖ ^ 2
    simp

/-- `erasureInfJ` is a fundamental symmetry on `EllTwoComplexErasure`. -/
theorem isFundamentalSymmetry_erasureInfJ : IsFundamentalSymmetry erasureInfJ := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change (y : ℕ → ℂ) n * starRingEnd ℂ ((-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) =
      ((-1 : ℂ) ^ (n + 1) * (y : ℕ → ℂ) n) * starRingEnd ℂ ((x : ℕ → ℂ) n)
    simp only [map_mul, map_pow, map_neg, map_one]; ring
  · ext x n
    change (-1 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) = (x : ℕ → ℂ) n
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- **Countably infinite `ℕ`-indexed witness for `erasureErrorOp`**:
on `(ℓ²(ℕ, ℂ), erasureInfJ)`, the standard orthonormal basis `e_n` forms a `(1, 1)`-Krein frame,
and `erasureErrorOp` is well-defined over `σ = {n : ℕ | Even n}` and `σᶜ`, erasing coordinates
where `δ n = 0` (`n % 3 = 0`), preserving `δ n = 1` coordinates, and recovering `id` when `δ ≡ 1`.
-/
theorem erasureErrorOp_nat_witness :
    let e : ℕ → EllTwoComplexErasure := fun n ↦ lp.single 2 n (1 : ℂ)
    let δ : ℕ → ℝ := fun n ↦ if n % 3 = 0 then 0 else 1
    let σ : Set ℕ := {n : ℕ | Even n}
    ∃ (hf : IsKreinFrame erasureInfJ e 1 1) (hδ : ∃ C : ℝ, ∀ n, |δ n| ≤ C),
      erasureErrorOp erasureInfJ isFundamentalSymmetry_erasureInfJ hf hf δ hδ σ (e 0) = 0 ∧
      erasureErrorOp erasureInfJ isFundamentalSymmetry_erasureInfJ hf hf δ hδ σ (e 1) = e 1 ∧
      ∀ x : EllTwoComplexErasure,
        erasureErrorOp erasureInfJ isFundamentalSymmetry_erasureInfJ hf hf
          (fun _ ↦ 1) ⟨1, fun _ ↦ by norm_num⟩ σ x = x := by
  intro e δ σ
  have hf : IsKreinFrame erasureInfJ e 1 1 := by
    rw [isFundamentalSymmetry_erasureInfJ.isKreinFrame_iff_isHilbertFrame, isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun n : ℕ ↦ ‖⟪e n, x⟫_ℂ‖ ^ 2) := by
      have hx := (lp.memℓp x).summable (by rw [h2]; positivity)
      simpa [e, h2, Real.rpow_two, lp.inner_single_left] using hx
    have htsum : (∑' n : ℕ, ‖⟪e n, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn
      simpa [e, Real.rpow_two, lp.inner_single_left] using hn.symm
    exact ⟨hsum, by rw [htsum, one_mul], by rw [htsum, one_mul]⟩
  have hδ : ∃ C : ℝ, ∀ n, |δ n| ≤ C := ⟨1, fun n ↦ by dsimp [δ]; split_ifs <;> norm_num⟩
  have hS_inv : ∀ n : ℕ,
      (hf.kreinFrameEquiv isFundamentalSymmetry_erasureInfJ).symm (e n) = erasureInfJ (e n) :=
    fun n ↦ by
      apply (hf.kreinFrameEquiv isFundamentalSymmetry_erasureInfJ).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, IsKreinFrame.kreinFrameEquiv_apply,
        isFundamentalSymmetry_erasureInfJ.kreinFrameCLM_apply_eq_tsum]
      simp_rw [kreinInner_apply, isFundamentalSymmetry_erasureInfJ.inner_map_map]
      have hsingle : ∀ i : ℕ, i ≠ n → ⟪e i, e n⟫_ℂ • e i = 0 := fun i hi ↦ by
        have horth : ⟪e i, e n⟫_ℂ = 0 := by
          dsimp [e]; rw [lp.inner_single_left]; simp [lp.single_apply, hi.symm]
        rw [horth, zero_smul]
      rw [tsum_eq_single n hsingle]
      have hself : ⟪e n, e n⟫_ℂ = 1 := by
        dsimp [e]; rw [lp.inner_single_left]; simp [lp.single_apply]
      rw [hself, one_smul]
  have heval : ∀ (k : ℕ),
      erasureErrorOp erasureInfJ isFundamentalSymmetry_erasureInfJ hf hf δ hδ σ (e k) =
        (algebraMap ℝ ℂ (δ k)) • e k := fun k ↦ by
    rw [erasureErrorOp_eq_tsum_weaveFamily_apply]
    have hsingle : ∀ n : ℕ, n ≠ k →
        ((algebraMap ℝ ℂ (δ n)) • kreinRankOneOp erasureInfJ (weaveFamily σ e e n)
          (weaveFamily σ (fun j ↦ (hf.kreinFrameEquiv isFundamentalSymmetry_erasureInfJ).symm (e j))
            (fun j ↦ (hf.kreinFrameEquiv isFundamentalSymmetry_erasureInfJ).symm (e j)) n)
          (e k)) = 0 := fun n hn ↦ by
      simp only [weaveFamily_self, hS_inv, kreinRankOneOp_apply, kreinInner_apply,
        isFundamentalSymmetry_erasureInfJ.involutive]
      have horth : ⟪e n, e k⟫_ℂ = 0 := by
        dsimp [e]; rw [lp.inner_single_left]; simp [lp.single_apply, hn]
      rw [horth, zero_smul, smul_zero]
    rw [tsum_eq_single k hsingle]
    simp only [weaveFamily_self, hS_inv, kreinRankOneOp_apply, kreinInner_apply,
      isFundamentalSymmetry_erasureInfJ.involutive]
    have hself : ⟪e k, e k⟫_ℂ = 1 := by
      dsimp [e]; rw [lp.inner_single_left]; simp [lp.single_apply]
    rw [hself, one_smul]
  refine ⟨hf, hδ, ?_, ?_, ?_⟩
  · rw [heval 0]; simp [δ]
  · rw [heval 1]; simp [δ]
  · intro x
    exact erasureErrorOp_one_self_apply erasureInfJ isFundamentalSymmetry_erasureInfJ hf σ x

end IndefiniteWitnesses

end Papers.arxiv_2502_20716
