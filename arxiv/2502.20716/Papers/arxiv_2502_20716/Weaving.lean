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

/-!
# Weaving Frames in Krein Spaces (Section 2, Part 1)

Formalization of Definition 2.1, the weaving Krein frame operator, Examples 2.2, 2.4, 2.6, 2.8,
and 2.9, Theorem 2.3 (fundamental-symmetry characterization), and Propositions 2.5, 2.7, and 2.10
from Avinash Bhardwaj and Animesh Bhandari, *Study of weaving frames in Krein spaces*
(`arXiv:2502.20716v1`, *Can. Math. Bull.* 69 (2026), 456–471), proved under standard Lean axioms.

## Main declarations

- **Definition 2.1 & Weaving Frame Operator**: `weavingFrames_iff`, `weavingFrames_iff_split`,
  `weavingFrameOp`, `weavingFrameOp_apply`, `hasSum_weavingFrameOp`, `kreinAdjoint_weavingFrameOp`.
- **Example 2.2**: `example22PosZ₁`, `example22PosZ₂`, `example_2_2_positive`, `example22NegJ`,
  `isFundamentalSymmetry_example22NegJ`, `example22NegZ₁`, `example22NegZ₂`,
  `example_2_2_negative`.
- **Theorem 2.3**: `fundamentalSymmetry_sq_eq_id`, `fundamentalSymmetry_kreinSelfAdjoint`,
  `theorem_2_3`.
- **Example 2.4**: `EllTwoComplex`, `example24J`, `isFundamentalSymmetry_example24J`,
  `example24Z`, `example24Z'`, `example_2_4`.
- **Proposition 2.5 & Example 2.6**: `proposition_2_5_lower_bound`, `proposition_2_5`,
  `example26Z`, `example26Z'`, `example_2_6`.
- **Proposition 2.7 & Examples 2.8–2.9**: `proposition_2_7`, `example28K`, `example28U`,
  `example_2_8`, `example29K`, `example29U`, `example_2_9`.
- **Proposition 2.10**: `proposition_2_10`.
-/

public section
noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2502_20716

/-! ### Definition 2.1 and the weaving Krein frame operator -/

section Def21AndOperator

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- **Definition 2.1** (Bhardwaj–Bhandari): two families `z, z' : ι → K` in `(K, J)` are
*Krein weaving frames* if there exist uniform bounds `0 < α ≤ β` such that every woven family
`weaveFamily σ z z'` satisfies the `(α, β)`-Krein frame inequalities for all `k : K`. -/
theorem weavingFrames_iff {J : K →L[𝕜] K} {z z' : ι → K} :
    AreKreinWeavingFrames J z z' ↔
      ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ (σ : Set ι) (k : K),
        Summable (fun i ↦ ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ∧
        α * ‖k‖ ^ 2 ≤ (∑' i, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ∧
        (∑' i, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ≤ β * ‖k‖ ^ 2 := by
  simp only [areKreinWeavingFrames_iff, isKreinFrame_iff]
  exact ⟨fun ⟨α, β, hα, hαβ, h⟩ ↦ ⟨α, β, hα, hαβ, fun σ k ↦ (h σ).2.2 k⟩,
    fun ⟨α, β, hα, hαβ, h⟩ ↦ ⟨α, β, hα, hαβ, fun σ ↦ ⟨hα, hαβ, h σ⟩⟩⟩

/-- Splitting the woven energy `∑' i, ‖[k, weaveFamily σ z z' i]_J‖ ^ 2` into the sum over `σ`
and the sum over `σᶜ`, matching Equation (1) of Definition 2.1. -/
theorem tsum_weaveFamily_eq_add_compl {J : K →L[𝕜] K} {z z' : ι → K} {σ : Set ι} {k : K}
    (hsum : Summable (fun i ↦ ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2)) :
    (∑' i, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) =
      (∑' i : σ, ‖kreinInner J k (z i)‖ ^ 2) +
        (∑' i : (σᶜ : Set ι), ‖kreinInner J k (z' i)‖ ^ 2) := by
  have hsplit := (hsum.subtype (· ∈ σ)).tsum_add_tsum_compl (hsum.subtype (· ∈ σᶜ))
  have h1 : (∑' i : σ, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) =
      ∑' i : σ, ‖kreinInner J k (z i)‖ ^ 2 :=
    tsum_congr fun i ↦ by rw [weaveFamily_apply_of_mem z z' i.2]
  have h2 : (∑' i : (σᶜ : Set ι), ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) =
      ∑' i : (σᶜ : Set ι), ‖kreinInner J k (z' i)‖ ^ 2 :=
    tsum_congr fun i ↦ by rw [weaveFamily_apply_of_notMem z z' i.2]
  rw [← hsplit, h1, h2]

/-- Split-sum characterization of Krein weaving frames in the exact form of Equation (1) of
Definition 2.1. -/
theorem weavingFrames_iff_split {J : K →L[𝕜] K} {z z' : ι → K} :
    AreKreinWeavingFrames J z z' ↔
      ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ (σ : Set ι) (k : K),
        Summable (fun i ↦ ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ∧
        α * ‖k‖ ^ 2 ≤
          (∑' i : σ, ‖kreinInner J k (z i)‖ ^ 2) +
            (∑' i : (σᶜ : Set ι), ‖kreinInner J k (z' i)‖ ^ 2) ∧
        (∑' i : σ, ‖kreinInner J k (z i)‖ ^ 2) +
          (∑' i : (σᶜ : Set ι), ‖kreinInner J k (z' i)‖ ^ 2) ≤ β * ‖k‖ ^ 2 := by
  rw [weavingFrames_iff]
  refine exists_congr fun α ↦ exists_congr fun β ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun σ k ↦ and_congr_right fun hsum ↦ ?_
  rw [tsum_weaveFamily_eq_add_compl hsum]

variable [CompleteSpace K]

/-- The **weaving Krein frame operator** `S_σ : K →L[𝕜] K` associated with Bessel families
`z, z' : ι → K` and subset `σ : Set ι`, satisfying
`S_σ k = ∑' i, [k, weaveFamily σ z z' i]_J • weaveFamily σ z z' i`. -/
@[expose] def weavingFrameOp (J : K →L[𝕜] K) {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz₁ : IsBesselFamily 𝕜 z B₁) (hz₂ : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) : K →L[𝕜] K :=
  kreinWeavingFrameCLM J hz₁ hz₂ σ

@[simp] theorem weavingFrameOp_apply (J : K →L[𝕜] K) {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz₁ : IsBesselFamily 𝕜 z B₁) (hz₂ : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) (k : K) :
    weavingFrameOp J hz₁ hz₂ σ k = kreinWeavingFrameCLM J hz₁ hz₂ σ k := rfl

/-- Unconditional series expansion of `weavingFrameOp`. -/
theorem hasSum_weavingFrameOp {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {B₁ B₂ : ℝ} (hz₁ : IsBesselFamily 𝕜 z B₁) (hz₂ : IsBesselFamily 𝕜 z' B₂)
    (σ : Set ι) (k : K) :
    HasSum (fun i ↦ kreinInner J k (weaveFamily σ z z' i) • weaveFamily σ z z' i)
      (weavingFrameOp J hz₁ hz₂ σ k) :=
  hJ.hasSum_kreinWeavingFrameCLM hz₁ hz₂ σ k

/-- Krein self-adjointness of `weavingFrameOp`. -/
theorem kreinAdjoint_weavingFrameOp {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {B₁ B₂ : ℝ} (hz₁ : IsBesselFamily 𝕜 z B₁) (hz₂ : IsBesselFamily 𝕜 z' B₂)
    (σ : Set ι) :
    kreinAdjoint J (weavingFrameOp J hz₁ hz₂ σ) = weavingFrameOp J hz₁ hz₂ σ :=
  hJ.kreinAdjoint_kreinWeavingFrameCLM hz₁ hz₂ σ

end Def21AndOperator

/-! ### Example 2.2: Positive and negative examples in finite dimensions -/

section Example22

/-- First family `[(1, 1), (0, 1), (1, 0)]` in `EuclideanSpace ℂ (Fin 2)` from Example 2.2. -/
def example22PosZ₁ : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 0]

/-- Second family `[(-1, -1), (0, -1), (1, 0)]` in `EuclideanSpace ℂ (Fin 2)` from Example 2.2. -/
def example22PosZ₂ : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![-1, -1]
  | 1 => WithLp.toLp 2 ![0, -1]
  | 2 => WithLp.toLp 2 ![1, 0]

private lemma example22Pos_weave_sum (σ : Set (Fin 3)) (k : EuclideanSpace ℂ (Fin 2)) :
    (∑ i : Fin 3, ‖kreinInner kreinDiagFinTwoComplex k
        (weaveFamily σ example22PosZ₁ example22PosZ₂ i)‖ ^ 2) =
      ‖k 0 - k 1‖ ^ 2 + ‖k 1‖ ^ 2 + ‖k 0‖ ^ 2 := by
  rw [Fin.sum_univ_three]
  have h0 : ‖kreinInner kreinDiagFinTwoComplex k
      (weaveFamily σ example22PosZ₁ example22PosZ₂ 0)‖ ^ 2 = ‖k 0 - k 1‖ ^ 2 := by
    by_cases h : (0 : Fin 3) ∈ σ
    · simp [h, kreinInner_apply, example22PosZ₁, PiLp.inner_apply, Fin.sum_univ_two,
        sub_eq_add_neg]
    · have hinner : kreinInner kreinDiagFinTwoComplex k (example22PosZ₂ 0) = -(k 0 - k 1) := by
        simp [kreinInner_apply, example22PosZ₂, PiLp.inner_apply, Fin.sum_univ_two]; ring
      rw [weaveFamily_apply_of_notMem _ _ h, hinner, norm_neg]
  have h1 : ‖kreinInner kreinDiagFinTwoComplex k
      (weaveFamily σ example22PosZ₁ example22PosZ₂ 1)‖ ^ 2 = ‖k 1‖ ^ 2 := by
    by_cases h : (1 : Fin 3) ∈ σ <;>
      simp [h, kreinInner_apply, example22PosZ₁, example22PosZ₂, PiLp.inner_apply,
        Fin.sum_univ_two]
  have h2 : ‖kreinInner kreinDiagFinTwoComplex k
      (weaveFamily σ example22PosZ₁ example22PosZ₂ 2)‖ ^ 2 = ‖k 0‖ ^ 2 := by
    by_cases h : (2 : Fin 3) ∈ σ <;>
      simp [h, kreinInner_apply, example22PosZ₁, example22PosZ₂, PiLp.inner_apply]
  rw [h0, h1, h2]

private lemma norm_sub_sq_bounds_complex (a b : ℂ) :
    (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a - b‖ ^ 2 + ‖b‖ ^ 2 + ‖a‖ ^ 2 ∧
      ‖a - b‖ ^ 2 + ‖b‖ ^ 2 + ‖a‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hpara : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
  have htri : ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa using norm_add_le (a - b) b
    nlinarith [sq_nonneg (‖a - b‖ - ‖b‖), norm_nonneg a]
  refine ⟨by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖], ?_⟩
  nlinarith [sq_nonneg ‖a + b‖]

/-- **Example 2.2 (positive example)**: on `(EuclideanSpace ℂ (Fin 2), kreinDiagFinTwoComplex)`,
`[(1, 1), (0, 1), (1, 0)]` and `[(-1, -1), (0, -1), (1, 0)]` are `(1/2, 3)`-Krein frames and
form Krein weaving frames. -/
theorem example_2_2_positive :
    IsKreinFrame kreinDiagFinTwoComplex example22PosZ₁ (1 / 2) 3 ∧
      IsKreinFrame kreinDiagFinTwoComplex example22PosZ₂ (1 / 2) 3 ∧
      AreKreinWeavingFrames kreinDiagFinTwoComplex example22PosZ₁ example22PosZ₂ := by
  have hw_frame : ∀ σ : Set (Fin 3),
      IsKreinFrame kreinDiagFinTwoComplex (weaveFamily σ example22PosZ₁ example22PosZ₂) (1 / 2) 3 :=
    fun σ ↦ by
      rw [isKreinFrame_iff]
      refine ⟨by norm_num, by norm_num, fun k ↦ ⟨Summable.of_finite, ?_⟩⟩
      rw [tsum_fintype, example22Pos_weave_sum, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      exact norm_sub_sq_bounds_complex (k 0) (k 1)
  exact ⟨weaveFamily_univ example22PosZ₁ example22PosZ₂ ▸ hw_frame Set.univ,
    weaveFamily_empty example22PosZ₁ example22PosZ₂ ▸ hw_frame ∅,
    ⟨1 / 2, 3, by norm_num, by norm_num, hw_frame⟩⟩

/-- Signature-`(2, 1)` diagonal fundamental symmetry `diag(1, 1, -1)` on
`EuclideanSpace ℂ (Fin 3)` from Example 2.2. -/
def example22NegJ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  let f : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, -x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  f.mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    change ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖-x.ofLp 2‖ ^ 2 ≤
      ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2
    simp

@[simp] theorem example22NegJ_apply (x : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    example22NegJ x i = if i = 2 then -x 2 else x i := by
  change (WithLp.toLp 2 ![x 0, x 1, -x 2] : EuclideanSpace ℂ (Fin 3)) i = _; fin_cases i <;> rfl

/-- `example22NegJ` is a fundamental symmetry on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isFundamentalSymmetry_example22NegJ : IsFundamentalSymmetry example22NegJ := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
    change y.ofLp 0 * starRingEnd ℂ ((example22NegJ x).ofLp 0) +
        y.ofLp 1 * starRingEnd ℂ ((example22NegJ x).ofLp 1) +
        y.ofLp 2 * starRingEnd ℂ ((example22NegJ x).ofLp 2) =
      (example22NegJ y).ofLp 0 * starRingEnd ℂ (x.ofLp 0) +
        (example22NegJ y).ofLp 1 * starRingEnd ℂ (x.ofLp 1) +
        (example22NegJ y).ofLp 2 * starRingEnd ℂ (x.ofLp 2)
    have h : (example22NegJ x).ofLp 0 = x.ofLp 0 ∧
        (example22NegJ x).ofLp 1 = x.ofLp 1 ∧
        (example22NegJ x).ofLp 2 = -x.ofLp 2 ∧
        (example22NegJ y).ofLp 0 = y.ofLp 0 ∧
        (example22NegJ y).ofLp 1 = y.ofLp 1 ∧
        (example22NegJ y).ofLp 2 = -y.ofLp 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, map_neg]; ring
  · ext x i; fin_cases i <;> simp

/-- First family `[(1, 2, 0), (0, √2, 0), (0, 0, 1)]` in `EuclideanSpace ℂ (Fin 3)`. -/
def example22NegZ₁ : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 2, 0]
  | 1 => WithLp.toLp 2 ![0, (√2 : ℂ), 0]
  | 2 => WithLp.toLp 2 ![0, 0, 1]

/-- Second family `[(0, -√2, 0), (-2, 0, 0), (0, 0, 2)]` in `EuclideanSpace ℂ (Fin 3)`. -/
def example22NegZ₂ : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, -(√2 : ℂ), 0]
  | 1 => WithLp.toLp 2 ![-2, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 2]

/-- **Example 2.2 (negative example)**: on `(EuclideanSpace ℂ (Fin 3), diag(1, 1, -1))`,
`example22NegZ₁` and `example22NegZ₂` are Krein frames yet fail to weave at `σ = {1}` and
`k = (1, 0, 0)`. -/
theorem example_2_2_negative :
    IsKreinFrame example22NegJ example22NegZ₁ (1 / 5) 10 ∧
      IsKreinFrame example22NegJ example22NegZ₂ 2 4 ∧
      ¬ AreKreinWeavingFrames example22NegJ example22NegZ₁ example22NegZ₂ := by
  have hf₁ : IsKreinFrame example22NegJ example22NegZ₁ (1 / 5) 10 := by
    rw [isKreinFrame_iff]
    refine ⟨by norm_num, by norm_num, fun k ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖kreinInner example22NegJ k (example22NegZ₁ 0)‖ ^ 2 = ‖k 0 + 2 * k 1‖ ^ 2 := by
      simp [kreinInner_apply, example22NegZ₁, PiLp.inner_apply, Fin.sum_univ_three, map_ofNat,
        mul_comm]
    have h1 : ‖kreinInner example22NegJ k (example22NegZ₁ 1)‖ ^ 2 = 2 * ‖k 1‖ ^ 2 := by
      simp [kreinInner_apply, example22NegZ₁, PiLp.inner_apply, Fin.sum_univ_three, mul_pow,
        mul_comm]
    have h2 : ‖kreinInner example22NegJ k (example22NegZ₁ 2)‖ ^ 2 = ‖k 2‖ ^ 2 := by
      simp [kreinInner_apply, example22NegZ₁, PiLp.inner_apply, Fin.sum_univ_three]
    rw [h0, h1, h2]
    have hup : ‖k 0 + 2 * k 1‖ ^ 2 ≤ 2 * ‖k 0‖ ^ 2 + 8 * ‖k 1‖ ^ 2 := by
      have ht : ‖k 0 + 2 * k 1‖ ≤ ‖k 0‖ + 2 * ‖k 1‖ := by
        simpa [norm_mul] using norm_add_le (k 0) (2 * k 1)
      nlinarith [sq_nonneg (‖k 0‖ - 2 * ‖k 1‖), norm_nonneg (k 0 + 2 * k 1)]
    have hlow : ‖k 0‖ ^ 2 ≤ 2 * ‖k 0 + 2 * k 1‖ ^ 2 + 8 * ‖k 1‖ ^ 2 := by
      have ht : ‖k 0‖ ≤ ‖k 0 + 2 * k 1‖ + 2 * ‖k 1‖ := by
        calc ‖k 0‖ = ‖(k 0 + 2 * k 1) - 2 * k 1‖ := by ring_nf
          _ ≤ ‖k 0 + 2 * k 1‖ + ‖2 * k 1‖ := norm_sub_le _ _
          _ = ‖k 0 + 2 * k 1‖ + 2 * ‖k 1‖ := by simp
      nlinarith [sq_nonneg (‖k 0 + 2 * k 1‖ - 2 * ‖k 1‖), norm_nonneg (k 0)]
    refine ⟨by nlinarith [sq_nonneg ‖k 0‖, sq_nonneg ‖k 1‖, sq_nonneg ‖k 2‖],
      by nlinarith [sq_nonneg ‖k 0‖, sq_nonneg ‖k 1‖, sq_nonneg ‖k 2‖]⟩
  have hf₂ : IsKreinFrame example22NegJ example22NegZ₂ 2 4 := by
    rw [isKreinFrame_iff]
    refine ⟨by norm_num, by norm_num, fun k ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖kreinInner example22NegJ k (example22NegZ₂ 0)‖ ^ 2 = 2 * ‖k 1‖ ^ 2 := by
      simp [kreinInner_apply, example22NegZ₂, PiLp.inner_apply, Fin.sum_univ_three, mul_pow,
        mul_comm]
    have h1 : ‖kreinInner example22NegJ k (example22NegZ₂ 1)‖ ^ 2 = 4 * ‖k 0‖ ^ 2 := by
      simp [kreinInner_apply, example22NegZ₂, PiLp.inner_apply, Fin.sum_univ_three, map_ofNat,
        mul_pow, mul_comm]; norm_num
    have h2 : ‖kreinInner example22NegJ k (example22NegZ₂ 2)‖ ^ 2 = 4 * ‖k 2‖ ^ 2 := by
      simp [kreinInner_apply, example22NegZ₂, PiLp.inner_apply, Fin.sum_univ_three, map_ofNat,
        mul_pow, mul_comm]; norm_num
    rw [h0, h1, h2]
    refine ⟨by nlinarith [sq_nonneg ‖k 0‖, sq_nonneg ‖k 1‖, sq_nonneg ‖k 2‖],
      by nlinarith [sq_nonneg ‖k 0‖, sq_nonneg ‖k 1‖, sq_nonneg ‖k 2‖]⟩
  refine ⟨hf₁, hf₂, fun hw ↦ ?_⟩
  obtain ⟨α, β, hα, _, hσ⟩ := hw
  let k : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hk : ‖k‖ = 1 := by simp [k, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hlow := ((isKreinFrame_iff.mp (hσ ({1} : Set (Fin 3)))).2.2 k).2.1
  rw [hk, one_pow, mul_one, tsum_fintype, Fin.sum_univ_three] at hlow
  have hi0 : kreinInner example22NegJ k
      (weaveFamily ({1} : Set (Fin 3)) example22NegZ₁ example22NegZ₂ 0) = 0 := by
    simp [kreinInner_apply, k, example22NegZ₂, PiLp.inner_apply, Fin.sum_univ_three]
  have hi1 : kreinInner example22NegJ k
      (weaveFamily ({1} : Set (Fin 3)) example22NegZ₁ example22NegZ₂ 1) = 0 := by
    simp [kreinInner_apply, k, example22NegZ₁, PiLp.inner_apply, Fin.sum_univ_three]
  have hi2 : kreinInner example22NegJ k
      (weaveFamily ({1} : Set (Fin 3)) example22NegZ₁ example22NegZ₂ 2) = 0 := by
    simp [kreinInner_apply, k, example22NegZ₂, PiLp.inner_apply, Fin.sum_univ_three]
  rw [hi0, hi1, hi2] at hlow; norm_num at hlow; linarith

end Example22

/-! ### Theorem 2.3: Fundamental-symmetry characterization -/

section Theorem23

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Involutivity `J ∘ J = id` proved via the fundamental decomposition `J = P_+ - P_-`,
following the proof of Theorem 2.3 in Bhardwaj–Bhandari. -/
theorem fundamentalSymmetry_sq_eq_id {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) :
    J.comp J = ContinuousLinearMap.id 𝕜 K := by
  ext k
  have hdecomp : J k = kreinPosProj J k - kreinNegProj J k :=
    (kreinPosProj_sub_kreinNegProj_apply J k).symm
  calc (J.comp J) k
      = J (kreinPosProj J k - kreinNegProj J k) := by rw [comp_apply, hdecomp]
    _ = ContinuousLinearMap.id 𝕜 K k := by
        rw [map_sub, hJ.J_kreinPosProj, hJ.J_kreinNegProj, sub_neg_eq_add,
          kreinPosProj_add_kreinNegProj_apply, id_apply]

/-- Krein self-adjointness `J^{[*]} = J` proved via the fundamental decomposition `J = P_+ - P_-`,
following the proof of Theorem 2.3 in Bhardwaj–Bhandari. -/
theorem fundamentalSymmetry_kreinSelfAdjoint {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) :
    kreinAdjoint J J = J := by
  ext k
  have hdecomp : J k = kreinPosProj J k - kreinNegProj J k :=
    (kreinPosProj_sub_kreinNegProj_apply J k).symm
  calc kreinAdjoint J J k
      = J (J.adjoint (J k)) := rfl
    _ = J (J (J k)) := by rw [hJ.1.adjoint_eq]
    _ = J (J (kreinPosProj J k - kreinNegProj J k)) := by rw [hdecomp]
    _ = J k := by
        rw [map_sub, hJ.J_kreinPosProj, hJ.J_kreinNegProj, sub_neg_eq_add,
          kreinPosProj_add_kreinNegProj_apply]

/-- **Theorem 2.3**: for two Krein frames `z, z' : ι → K` in `(K, J)`, the four
conditions are equivalent:
1. `z` and `z'` are Krein weaving frames for `(K, J)`.
2. `(J z_i)` and `(J z'_i)` are Krein weaving frames for `(K, J)`.
3. `z` and `z'` are Hilbert weaving frames for `(K, ⟪·, ·⟫)`.
4. `(J z_i)` and `(J z'_i)` are Hilbert weaving frames for `(K, ⟪·, ·⟫)`. -/
theorem theorem_2_3 {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ}
    (hz₁ : IsKreinFrame J z α₁ β₁) (hz₂ : IsKreinFrame J z' α₂ β₂) :
    [AreKreinWeavingFrames J z z',
     AreKreinWeavingFrames J (fun i ↦ J (z i)) (fun i ↦ J (z' i)),
     AreHilbertWeavingFrames 𝕜 z z',
     AreHilbertWeavingFrames 𝕜 (fun i ↦ J (z i)) (fun i ↦ J (z' i))].TFAE := by
  have _frameBounds : 0 < α₁ ∧ α₁ ≤ β₁ ∧ 0 < α₂ ∧ α₂ ≤ β₂ :=
    ⟨hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1⟩
  tfae_have 1 ↔ 4 :=
    hJ.areKreinWeavingFrames_iff_areHilbertWeavingFrames_map_J
  tfae_have 2 ↔ 3 :=
    hJ.areKreinWeavingFrames_iff_map_J.symm.trans
      hJ.areKreinWeavingFrames_iff_areHilbertWeavingFrames
  tfae_have 3 ↔ 4 :=
    hJ.areKreinWeavingFrames_iff_areHilbertWeavingFrames.symm.trans
      hJ.areKreinWeavingFrames_iff_areHilbertWeavingFrames_map_J
  tfae_finish

end Theorem23

/-! ### Example 2.4: Infinite-dimensional alternating-sign Krein space on `ℓ²(ℕ, ℂ)` -/

section Example24

/-- The separable complex Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev EllTwoComplex := lp (fun _ : ℕ ↦ ℂ) 2

/-- Alternating-sign fundamental symmetry `(J x)_n = (-1)^(n+1) x_n` on 0-indexed `ℓ²(ℕ, ℂ)`
(matching `(-1)^n` on 1-indexed `ℕ`, i.e., `diag(-1, 1, -1, 1, ...)`) from Example 2.4. -/
@[expose] def example24J : EllTwoComplex →L[ℂ] EllTwoComplex :=
  have hmem : ∀ x : EllTwoComplex, Memℓp (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) 2 :=
    fun x ↦ by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  let f : EllTwoComplex →ₗ[ℂ] EllTwoComplex :=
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

@[simp] theorem example24J_apply (x : EllTwoComplex) (n : ℕ) :
    (example24J x : ℕ → ℂ) n = (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n := rfl

/-- `example24J` is a fundamental symmetry on `EllTwoComplex`. -/
theorem isFundamentalSymmetry_example24J : IsFundamentalSymmetry example24J := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change (y : ℕ → ℂ) n * starRingEnd ℂ ((-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) =
      ((-1 : ℂ) ^ (n + 1) * (y : ℕ → ℂ) n) * starRingEnd ℂ ((x : ℕ → ℂ) n)
    simp only [map_mul, map_pow, map_neg, map_one]; ring
  · ext x n
    simp only [comp_apply, example24J_apply, id_apply]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma lp_single_one_inner (m : ℕ) (x : EllTwoComplex) :
    ⟪lp.single 2 m (1 : ℂ), x⟫_ℂ = (x : ℕ → ℂ) m := by
  rw [lp.inner_single_left]; simp

private lemma lp_tsum_norm_sq_eq (x : EllTwoComplex) :
    Summable (fun m : ℕ ↦ ‖(x : ℕ → ℂ) m‖ ^ 2) ∧
      (∑' m : ℕ, ‖(x : ℕ → ℂ) m‖ ^ 2) = ‖x‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun m : ℕ ↦ ‖(x : ℕ → ℂ) m‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have htsum : (∑' m : ℕ, ‖(x : ℕ → ℂ) m‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  exact ⟨hsum, htsum⟩

private lemma summable_and_tsum_nat_even_odd {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
    (hpair : Summable (fun m : ℕ ↦ f (2 * m) + f (2 * m + 1))) :
    Summable f ∧ (∑' n : ℕ, f n) = ∑' m : ℕ, (f (2 * m) + f (2 * m + 1)) := by
  have heven : Summable (fun m : ℕ ↦ f (2 * m)) :=
    Summable.of_nonneg_of_le (fun m ↦ hf_nonneg (2 * m))
      (fun m ↦ le_add_of_nonneg_right (hf_nonneg (2 * m + 1))) hpair
  have hodd : Summable (fun m : ℕ ↦ f (2 * m + 1)) :=
    Summable.of_nonneg_of_le (fun m ↦ hf_nonneg (2 * m + 1))
      (fun m ↦ le_add_of_nonneg_left (hf_nonneg (2 * m))) hpair
  refine ⟨Summable.even_add_odd heven hodd, ?_⟩
  rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]

/-- Frame `z = (e_0, 0, e_1, e_1, e_2, e_2, ...)` in `EllTwoComplex` from Example 2.4. -/
def example24Z (n : ℕ) : EllTwoComplex :=
  if n = 1 then 0 else lp.single 2 (n / 2) 1

/-- Frame `z' = (e_0, e_0, e_1, e_1, e_2, e_2, ...)` in `EllTwoComplex` from Example 2.4. -/
def example24Z' (n : ℕ) : EllTwoComplex :=
  lp.single 2 (n / 2) 1

private lemma example24Z_two_mul (m : ℕ) : example24Z (2 * m) = lp.single 2 m 1 := by
  have hne : 2 * m ≠ 1 := by omega
  rw [example24Z, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.mul_div_right m (by norm_num)]

private lemma example24Z'_two_mul (m : ℕ) : example24Z' (2 * m) = lp.single 2 m 1 := by
  rw [example24Z', Nat.mul_div_right m (by norm_num)]

private lemma example24Z_two_mul_add_one {m : ℕ} (hm : m ≠ 0) :
    example24Z (2 * m + 1) = lp.single 2 m 1 := by
  have hne : 2 * m + 1 ≠ 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [example24Z, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hdiv]

private lemma example24Z'_two_mul_add_one (m : ℕ) :
    example24Z' (2 * m + 1) = lp.single 2 m 1 := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [example24Z', hdiv]

/-- **Example 2.4**: on `(EllTwoComplex, example24J)`, `example24Z` and `example24Z'` are Krein
weaving frames with uniform bounds `(1, 2)` and satisfy all four equivalent conditions of
`theorem_2_3`. -/
theorem example_2_4 :
    IsKreinFrame example24J example24Z 1 2 ∧
      IsKreinFrame example24J example24Z' 1 2 ∧
      AreKreinWeavingFrames example24J example24Z example24Z' ∧
      AreKreinWeavingFrames example24J
        (fun n ↦ example24J (example24Z n)) (fun n ↦ example24J (example24Z' n)) ∧
      AreHilbertWeavingFrames ℂ example24Z example24Z' ∧
      AreHilbertWeavingFrames ℂ
        (fun n ↦ example24J (example24Z n)) (fun n ↦ example24J (example24Z' n)) := by
  have hw_hilb_σ : ∀ σ : Set ℕ, IsHilbertFrame ℂ (weaveFamily σ example24Z example24Z') 1 2 := by
    intro σ
    rw [isHilbertFrame_iff]
    refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
    obtain ⟨hx_sum, hx_tsum⟩ := lp_tsum_norm_sq_eq x
    let g : ℕ → ℝ := fun n ↦ ‖⟪weaveFamily σ example24Z example24Z' n, x⟫_ℂ‖ ^ 2
    have hpair_bounds : ∀ m : ℕ,
        ‖(x : ℕ → ℂ) m‖ ^ 2 ≤ g (2 * m) + g (2 * m + 1) ∧
          g (2 * m) + g (2 * m + 1) ≤ 2 * ‖(x : ℕ → ℂ) m‖ ^ 2 := fun m ↦ by
      have heven : g (2 * m) = ‖(x : ℕ → ℂ) m‖ ^ 2 := by
        dsimp only [g]
        by_cases hm : 2 * m ∈ σ
        · rw [weaveFamily_apply_of_mem _ _ hm, example24Z_two_mul, lp_single_one_inner]
        · rw [weaveFamily_apply_of_notMem _ _ hm, example24Z'_two_mul, lp_single_one_inner]
      have hodd : 0 ≤ g (2 * m + 1) ∧ g (2 * m + 1) ≤ ‖(x : ℕ → ℂ) m‖ ^ 2 := by
        dsimp only [g]
        by_cases hm : 2 * m + 1 ∈ σ
        · rw [weaveFamily_apply_of_mem _ _ hm]
          by_cases hm0 : m = 0
          · subst hm0; have hz1 : example24Z 1 = 0 := rfl
            rw [mul_zero, zero_add, hz1, inner_zero_left, norm_zero]; norm_num
          · rw [example24Z_two_mul_add_one hm0, lp_single_one_inner]; exact ⟨sq_nonneg _, le_rfl⟩
        · rw [weaveFamily_apply_of_notMem _ _ hm, example24Z'_two_mul_add_one,
            lp_single_one_inner]
          exact ⟨sq_nonneg _, le_rfl⟩
      exact ⟨by linarith, by linarith⟩
    have hpair_sum : Summable (fun m : ℕ ↦ g (2 * m) + g (2 * m + 1)) :=
      Summable.of_nonneg_of_le (fun m ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun m ↦ (hpair_bounds m).2) (hx_sum.const_smul (2 : ℝ))
    obtain ⟨hg_sum, hg_tsum⟩ :=
      summable_and_tsum_nat_even_odd (f := g) (fun _ ↦ sq_nonneg _) hpair_sum
    refine ⟨hg_sum, ?_, ?_⟩
    · rw [hg_tsum, one_mul, ← hx_tsum]
      exact Summable.tsum_le_tsum (fun m ↦ (hpair_bounds m).1) hx_sum hpair_sum
    · rw [hg_tsum, ← hx_tsum, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun m ↦ (hpair_bounds m).2) hpair_sum
        (hx_sum.const_smul (2 : ℝ))
  have hw_hilb : AreHilbertWeavingFrames ℂ example24Z example24Z' :=
    ⟨1, 2, zero_lt_one, by norm_num, hw_hilb_σ⟩
  have hw_krein : AreKreinWeavingFrames example24J example24Z example24Z' :=
    isFundamentalSymmetry_example24J.areKreinWeavingFrames_iff_areHilbertWeavingFrames.mpr hw_hilb
  have hf₁ : IsKreinFrame example24J example24Z 1 2 := by
    rw [isFundamentalSymmetry_example24J.isKreinFrame_iff_isHilbertFrame,
      ← weaveFamily_univ example24Z example24Z']
    exact hw_hilb_σ Set.univ
  have hf₂ : IsKreinFrame example24J example24Z' 1 2 := by
    rw [isFundamentalSymmetry_example24J.isKreinFrame_iff_isHilbertFrame,
      ← weaveFamily_empty example24Z example24Z']
    exact hw_hilb_σ ∅
  exact ⟨hf₁, hf₂, hw_krein,
    isFundamentalSymmetry_example24J.areKreinWeavingFrames_iff_map_J.mp hw_krein,
    hw_hilb,
    isFundamentalSymmetry_example24J.areKreinWeavingFrames_iff_areHilbertWeavingFrames_map_J.mp
      hw_krein⟩

end Example24

/-! ### Proposition 2.5 and Example 2.6: Operator lower-bound characterization -/

section Proposition25AndExample26

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Explicit lower frame bound `α ^ 2 / (β₁ + β₂)` from the `(2 → 1)` direction of
Proposition 2.5 in Bhardwaj–Bhandari. -/
theorem proposition_2_5_lower_bound {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ α : ℝ}
    (hz₁ : IsKreinFrame J z α₁ β₁) (hz₂ : IsKreinFrame J z' α₂ β₂)
    (hα : 0 < α)
    (hS : ∀ (σ : Set ι) (k : K),
      α * ‖k‖ ≤ ‖kreinWeavingFrameCLM J (hz₁.isBesselFamily hJ) (hz₂.isBesselFamily hJ) σ k‖)
    (σ : Set ι) (k : K) :
    (α ^ 2 / (β₁ + β₂)) * ‖k‖ ^ 2 ≤
      ∑' i, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2 := by
  let hb₁ := hz₁.isBesselFamily hJ
  let hb₂ := hz₂.isBesselFamily hJ
  let hbw := hb₁.weaveFamily hb₂ σ
  have hβ_pos : 0 < β₁ + β₂ := by linarith [hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1]
  have hSk : ‖kreinWeavingFrameCLM J hb₁ hb₂ σ k‖ ≤ √(β₁ + β₂) * ‖hbw.analysisCLM (J k)‖ := by
    rw [kreinWeavingFrameCLM_apply, IsBesselFamily.kreinFrameCLM_apply,
      IsBesselFamily.frameCLM_apply]
    exact (hbw.synthesisCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hbw.norm_synthesisCLM_le (norm_nonneg _))
  have hlin : α * ‖k‖ ≤ √(β₁ + β₂) * ‖hbw.analysisCLM (J k)‖ := (hS σ k).trans hSk
  have hsq : (α * ‖k‖) ^ 2 ≤ (√(β₁ + β₂) * ‖hbw.analysisCLM (J k)‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg k)) hlin 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hβ_pos.le, hbw.norm_analysisCLM_apply_sq] at hsq
  have hnorm : ∀ i : ι, ‖⟪weaveFamily σ z z' i, J k⟫_𝕜‖ ^ 2 =
      ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2 := fun i ↦ by
    rw [kreinInner_apply, hJ.inner_left]
  simp_rw [hnorm] at hsq
  rwa [div_mul_eq_mul_div, div_le_iff₀ hβ_pos, mul_comm _ (β₁ + β₂)]

/-- **Proposition 2.5**: two Krein frames `z, z' : ι → K` with bounds `(α₁, β₁)` and `(α₂, β₂)`
are Krein weaving frames if and only if the weaving Krein frame operators `S_σ` are uniformly
bounded below (`∃ α > 0, ∀ σ k, α * ‖k‖ ≤ ‖S_σ k‖`). -/
theorem proposition_2_5 {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ : ℝ}
    (hz₁ : IsKreinFrame J z α₁ β₁) (hz₂ : IsKreinFrame J z' α₂ β₂) :
    AreKreinWeavingFrames J z z' ↔
      ∃ α > 0, ∀ (σ : Set ι) (k : K),
        α * ‖k‖ ≤
          ‖kreinWeavingFrameCLM J (hz₁.isBesselFamily hJ) (hz₂.isBesselFamily hJ) σ k‖ := by
  let hb₁ := hz₁.isBesselFamily hJ
  let hb₂ := hz₂.isBesselFamily hJ
  refine ⟨fun hw ↦ ?_, fun ⟨α, hα, hS⟩ ↦ ?_⟩
  · obtain ⟨α, β, hα, _, hσ⟩ := hw
    refine ⟨α, hα, fun σ k ↦ ?_⟩
    by_cases hk0 : k = 0
    · simp [hk0]
    have hlow := ((isKreinFrame_iff.mp (hσ σ)).2.2 k).2.1
    have hinner := hJ.kreinInner_kreinFrameCLM_self (hb₁.weaveFamily hb₂ σ) k
    have hre : RCLike.re (kreinInner J (kreinWeavingFrameCLM J hb₁ hb₂ σ k) k) =
        ∑' i, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2 := by
      rw [kreinWeavingFrameCLM_apply, hinner, RCLike.ofReal_re]
    have hbound : α * ‖k‖ ^ 2 ≤ ‖kreinWeavingFrameCLM J hb₁ hb₂ σ k‖ * ‖k‖ := by
      calc α * ‖k‖ ^ 2 ≤ RCLike.re (kreinInner J (kreinWeavingFrameCLM J hb₁ hb₂ σ k) k) := by
            rwa [hre]
        _ ≤ ‖kreinInner J (kreinWeavingFrameCLM J hb₁ hb₂ σ k) k‖ := RCLike.re_le_norm _
        _ ≤ ‖kreinWeavingFrameCLM J hb₁ hb₂ σ k‖ * ‖k‖ := hJ.norm_kreinInner_le _ k
    have hmul : (α * ‖k‖) * ‖k‖ ≤ ‖kreinWeavingFrameCLM J hb₁ hb₂ σ k‖ * ‖k‖ := by
      linarith [sq ‖k‖]
    exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hk0)
  · have hβ_pos : 0 < β₁ + β₂ := by linarith [hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1]
    have hup : ∀ (σ : Set ι) (k : K),
        Summable (fun i ↦ ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ∧
          (∑' i, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ≤ (β₁ + β₂) * ‖k‖ ^ 2 :=
      fun σ k ↦ by
        have hbw := hb₁.weaveFamily hb₂ σ
        have hnorm : ∀ i : ι, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2 =
            ‖⟪weaveFamily σ z z' i, J k⟫_𝕜‖ ^ 2 := fun i ↦ by
          rw [kreinInner_apply, hJ.inner_left]
        simp_rw [hnorm]
        exact ⟨hbw.summable (J k), (hbw.tsum_le (J k)).trans_eq (by rw [hJ.norm_map])⟩
    by_cases hnt : Nontrivial K
    · obtain ⟨k₀, hk₀⟩ := exists_ne (0 : K)
      have hα_le_β : α ≤ β₁ + β₂ := by
        have h1 := hS Set.univ k₀
        have h2 := hJ.norm_kreinFrameCLM_le (hb₁.weaveFamily hb₂ Set.univ)
        have h3 : ‖kreinWeavingFrameCLM J hb₁ hb₂ Set.univ k₀‖ ≤ (β₁ + β₂) * ‖k₀‖ :=
          ((hb₁.weaveFamily hb₂ Set.univ).kreinFrameCLM J).le_opNorm k₀ |>.trans
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg k₀))
        exact le_of_mul_le_mul_right (h1.trans h3) (norm_pos_iff.mpr hk₀)
      have hlow_le : α ^ 2 / (β₁ + β₂) ≤ β₁ + β₂ := by
        rw [div_le_iff₀ hβ_pos]; nlinarith [sq_nonneg (β₁ + β₂ - α)]
      refine ⟨α ^ 2 / (β₁ + β₂), β₁ + β₂, div_pos (sq_pos_of_pos hα) hβ_pos, hlow_le, fun σ ↦ ?_⟩
      rw [isKreinFrame_iff]
      exact ⟨div_pos (sq_pos_of_pos hα) hβ_pos, hlow_le, fun k ↦
        ⟨(hup σ k).1, proposition_2_5_lower_bound hJ hz₁ hz₂ hα hS σ k, (hup σ k).2⟩⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨1, β₁ + β₂ + 1, zero_lt_one, by linarith, fun σ ↦ ?_⟩
      rw [isKreinFrame_iff]
      refine ⟨zero_lt_one, by linarith, fun k ↦ ?_⟩
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0; simp

/-- Frame `z = (e_0, e_1, e_0, e_1, e_2, e_2, ...)` in `EllTwoComplex` from Example 2.6. -/
def example26Z (n : ℕ) : EllTwoComplex :=
  if n = 1 then lp.single 2 1 1
  else if n = 2 then lp.single 2 0 1
  else lp.single 2 (n / 2) 1

/-- Frame `z' = (e_0, e_0, e_1, e_1, e_2, e_2, ...)` in `EllTwoComplex` from Example 2.6. -/
def example26Z' : ℕ → EllTwoComplex := example24Z'

private lemma example26Z_zero : example26Z 0 = lp.single 2 0 1 := rfl
private lemma example26Z_one : example26Z 1 = lp.single 2 1 1 := rfl
private lemma example26Z_two : example26Z 2 = lp.single 2 0 1 := rfl
private lemma example26Z_three : example26Z 3 = lp.single 2 1 1 := rfl

private lemma example26Z_two_mul {m : ℕ} (hm : 2 ≤ m) :
    example26Z (2 * m) = lp.single 2 m 1 := by
  have h1 : 2 * m ≠ 1 := by omega
  have h2 : 2 * m ≠ 2 := by omega
  rw [example26Z, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), Nat.mul_div_right m (by norm_num)]

private lemma example26Z_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    example26Z (2 * m + 1) = lp.single 2 m 1 := by
  have h1 : 2 * m + 1 ≠ 1 := by omega
  have h2 : 2 * m + 1 ≠ 2 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [example26Z, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), hdiv]

/-- **Example 2.6**: on `(EllTwoComplex, example24J)`, `example26Z` and `example26Z'` are Krein
weaving frames with uniform bounds `(1, 3)` and satisfy the operator lower-bound condition of
`proposition_2_5`. -/
theorem example_2_6 :
    ∃ (hf₁ : IsKreinFrame example24J example26Z 1 3)
      (hf₂ : IsKreinFrame example24J example26Z' 1 3),
      AreKreinWeavingFrames example24J example26Z example26Z' ∧
      ∃ α > 0, ∀ (σ : Set ℕ) (k : EllTwoComplex),
        α * ‖k‖ ≤
          ‖weavingFrameOp example24J
            (hf₁.isBesselFamily isFundamentalSymmetry_example24J)
            (hf₂.isBesselFamily isFundamentalSymmetry_example24J) σ k‖ := by
  have hw_hilb_σ : ∀ σ : Set ℕ, IsHilbertFrame ℂ (weaveFamily σ example26Z example26Z') 1 3 := by
    intro σ
    rw [isHilbertFrame_iff]
    refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
    obtain ⟨hx_sum, hx_tsum⟩ := lp_tsum_norm_sq_eq x
    let g : ℕ → ℝ := fun n ↦ ‖⟪weaveFamily σ example26Z example26Z' n, x⟫_ℂ‖ ^ 2
    have h0 : g 0 = ‖(x : ℕ → ℂ) 0‖ ^ 2 := by
      dsimp only [g]; by_cases h : (0 : ℕ) ∈ σ
      · rw [weaveFamily_apply_of_mem _ _ h, example26Z_zero, lp_single_one_inner]
      · rw [weaveFamily_apply_of_notMem _ _ h, example26Z', example24Z'_two_mul 0,
          lp_single_one_inner]
    have h3 : g 3 = ‖(x : ℕ → ℂ) 1‖ ^ 2 := by
      dsimp only [g]; by_cases h : (3 : ℕ) ∈ σ
      · rw [weaveFamily_apply_of_mem _ _ h, example26Z_three, lp_single_one_inner]
      · rw [weaveFamily_apply_of_notMem _ _ h, example26Z', example24Z'_two_mul_add_one 1,
          lp_single_one_inner]
    have h1 : 0 ≤ g 1 ∧ g 1 ≤ ‖(x : ℕ → ℂ) 0‖ ^ 2 + ‖(x : ℕ → ℂ) 1‖ ^ 2 := by
      dsimp only [g]; by_cases h : (1 : ℕ) ∈ σ
      · rw [weaveFamily_apply_of_mem _ _ h, example26Z_one, lp_single_one_inner]
        exact ⟨sq_nonneg _, le_add_of_nonneg_left (sq_nonneg _)⟩
      · rw [weaveFamily_apply_of_notMem _ _ h, example26Z', example24Z'_two_mul_add_one 0,
          lp_single_one_inner]
        exact ⟨sq_nonneg _, le_add_of_nonneg_right (sq_nonneg _)⟩
    have h2 : 0 ≤ g 2 ∧ g 2 ≤ ‖(x : ℕ → ℂ) 0‖ ^ 2 + ‖(x : ℕ → ℂ) 1‖ ^ 2 := by
      dsimp only [g]; by_cases h : (2 : ℕ) ∈ σ
      · rw [weaveFamily_apply_of_mem _ _ h, example26Z_two, lp_single_one_inner]
        exact ⟨sq_nonneg _, le_add_of_nonneg_right (sq_nonneg _)⟩
      · rw [weaveFamily_apply_of_notMem _ _ h, example26Z', example24Z'_two_mul 1,
          lp_single_one_inner]
        exact ⟨sq_nonneg _, le_add_of_nonneg_left (sq_nonneg _)⟩
    have hm_ge2 : ∀ m : ℕ, 2 ≤ m →
        g (2 * m) + g (2 * m + 1) = 2 * ‖(x : ℕ → ℂ) m‖ ^ 2 := fun m hm ↦ by
      have ha : g (2 * m) = ‖(x : ℕ → ℂ) m‖ ^ 2 := by
        dsimp only [g]; by_cases hs : 2 * m ∈ σ
        · rw [weaveFamily_apply_of_mem _ _ hs, example26Z_two_mul hm, lp_single_one_inner]
        · rw [weaveFamily_apply_of_notMem _ _ hs, example26Z', example24Z'_two_mul,
            lp_single_one_inner]
      have hb : g (2 * m + 1) = ‖(x : ℕ → ℂ) m‖ ^ 2 := by
        dsimp only [g]; by_cases hs : 2 * m + 1 ∈ σ
        · rw [weaveFamily_apply_of_mem _ _ hs, example26Z_two_mul_add_one hm, lp_single_one_inner]
        · rw [weaveFamily_apply_of_notMem _ _ hs, example26Z', example24Z'_two_mul_add_one,
            lp_single_one_inner]
      rw [ha, hb]; ring
    let u : ℕ → ℝ := fun m ↦
      if m = 0 then 2 * ‖(x : ℕ → ℂ) 0‖ ^ 2 + ‖(x : ℕ → ℂ) 1‖ ^ 2
      else if m = 1 then ‖(x : ℕ → ℂ) 0‖ ^ 2 + 2 * ‖(x : ℕ → ℂ) 1‖ ^ 2
      else 2 * ‖(x : ℕ → ℂ) m‖ ^ 2
    have hpair_le : ∀ m : ℕ, g (2 * m) + g (2 * m + 1) ≤ u m := fun m ↦ by
      rcases lt_or_ge m 2 with hm | hm
      · interval_cases m
        · dsimp only [u]; rw [ite_eq_left_iff.mpr (by omega)]; norm_num; rw [h0]; linarith [h1.2]
        · dsimp only [u]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          norm_num; rw [h3]; linarith [h2.2]
      · dsimp only [u]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        exact (hm_ge2 m hm).le
    have hu_tail : Summable (fun k : ℕ ↦ u (k + 2)) := by
      have heq : (fun k : ℕ ↦ u (k + 2)) = fun k : ℕ ↦ 2 * ‖(x : ℕ → ℂ) (k + 2)‖ ^ 2 := by
        ext k; dsimp only [u]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      rw [heq]; exact (hx_sum.comp_injective (add_left_injective 2)).const_smul (2 : ℝ)
    have hu_sum : Summable u := (summable_nat_add_iff 2).mp hu_tail
    have hpair_sum : Summable (fun m : ℕ ↦ g (2 * m) + g (2 * m + 1)) :=
      Summable.of_nonneg_of_le (fun m ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hpair_le hu_sum
    obtain ⟨hg_sum, hg_tsum⟩ :=
      summable_and_tsum_nat_even_odd (f := g) (fun _ ↦ sq_nonneg _) hpair_sum
    have hlow_pair :
        (∑' m : ℕ, ‖(x : ℕ → ℂ) m‖ ^ 2) ≤ ∑' m : ℕ, (g (2 * m) + g (2 * m + 1)) := by
      rw [← hx_sum.sum_add_tsum_nat_add 2, ← hpair_sum.sum_add_tsum_nat_add 2,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
      have htail : (∑' k : ℕ, ‖(x : ℕ → ℂ) (k + 2)‖ ^ 2) ≤
          ∑' k : ℕ, (g (2 * (k + 2)) + g (2 * (k + 2) + 1)) :=
        Summable.tsum_le_tsum
          (fun k ↦ by rw [hm_ge2 (k + 2) (by omega)]; linarith [sq_nonneg ‖(x : ℕ → ℂ) (k + 2)‖])
          (hx_sum.comp_injective (add_left_injective 2))
          (hpair_sum.comp_injective (add_left_injective 2))
      simp only [mul_zero, zero_add, mul_one]; linarith
    have hup_pair :
        (∑' m : ℕ, (g (2 * m) + g (2 * m + 1))) ≤ 3 * ∑' m : ℕ, ‖(x : ℕ → ℂ) m‖ ^ 2 := by
      refine (Summable.tsum_le_tsum hpair_le hpair_sum hu_sum).trans ?_
      rw [← hu_sum.sum_add_tsum_nat_add 2, ← hx_sum.sum_add_tsum_nat_add 2,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
      have hu0 : u 0 = 2 * ‖(x : ℕ → ℂ) 0‖ ^ 2 + ‖(x : ℕ → ℂ) 1‖ ^ 2 := rfl
      have hu1 : u 1 = ‖(x : ℕ → ℂ) 0‖ ^ 2 + 2 * ‖(x : ℕ → ℂ) 1‖ ^ 2 := rfl
      have htail : (∑' k : ℕ, u (k + 2)) ≤ 3 * ∑' k : ℕ, ‖(x : ℕ → ℂ) (k + 2)‖ ^ 2 := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hu_tail
          ((hx_sum.comp_injective (add_left_injective 2)).const_smul (3 : ℝ))
        dsimp only [u]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        linarith [sq_nonneg ‖(x : ℕ → ℂ) (k + 2)‖]
      rw [hu0, hu1]; linarith
    refine ⟨hg_sum, ?_, ?_⟩
    · rw [hg_tsum, one_mul, ← hx_tsum]; exact hlow_pair
    · rw [hg_tsum, ← hx_tsum]; exact hup_pair
  have hw_krein : AreKreinWeavingFrames example24J example26Z example26Z' :=
    isFundamentalSymmetry_example24J.areKreinWeavingFrames_iff_areHilbertWeavingFrames.mpr
      ⟨1, 3, zero_lt_one, by norm_num, hw_hilb_σ⟩
  have hf₁ : IsKreinFrame example24J example26Z 1 3 := by
    rw [isFundamentalSymmetry_example24J.isKreinFrame_iff_isHilbertFrame,
      ← weaveFamily_univ example26Z example26Z']
    exact hw_hilb_σ Set.univ
  have hf₂ : IsKreinFrame example24J example26Z' 1 3 := by
    rw [isFundamentalSymmetry_example24J.isKreinFrame_iff_isHilbertFrame,
      ← weaveFamily_empty example26Z example26Z']
    exact hw_hilb_σ ∅
  exact ⟨hf₁, hf₂, hw_krein,
    (proposition_2_5 isFundamentalSymmetry_example24J hf₁ hf₂).mp hw_krein⟩

end Proposition25AndExample26

/-! ### Proposition 2.7 and Examples 2.8–2.9: Bounded operator perturbations -/

section Proposition27AndExamples2829

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **Proposition 2.7**: if `z : ι → K` is an `(α, β)`-Krein frame for `(K, J)`
and `U : K →L[𝕜] K` satisfies `‖id - U‖ ^ 2 < α / β`, then `z` and `(U (z i))` are Krein weaving
frames with explicit uniform lower frame bound `(√α - √β * ‖id - U‖) ^ 2 > 0`. -/
theorem proposition_2_7 {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (U : K →L[𝕜] K)
    (hU : ‖ContinuousLinearMap.id 𝕜 K - U‖ ^ 2 < α / β) :
    AreKreinWeavingFrames J z (fun i ↦ U (z i)) ∧
      ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z (fun i ↦ U (z i)))
        ((√α - √β * ‖ContinuousLinearMap.id 𝕜 K - U‖) ^ 2) (β * (1 + ‖U‖ ^ 2)) := by
  refine ⟨hJ.areKreinWeavingFrames_map_of_opNorm_sub_lt hf U hU, fun σ ↦ ?_⟩
  have hβ : 0 < β := hf.1.trans_le hf.2.1
  let δ : ℝ := ‖ContinuousLinearMap.id 𝕜 K - U‖ ^ 2
  have hβδ : β * δ < α := (mul_comm β δ).trans_lt ((lt_div_iff₀ hβ).mp hU)
  have hsqrt_eq : √(β * δ) = √β * ‖ContinuousLinearMap.id 𝕜 K - U‖ := by
    rw [Real.sqrt_mul hβ.le, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_pos : 0 < √α - √β * ‖ContinuousLinearMap.id 𝕜 K - U‖ := by
    rw [← hsqrt_eq]; exact sub_pos.mpr (Real.sqrt_lt_sqrt (mul_nonneg hβ.le (sq_nonneg _)) hβδ)
  have hα'_pos : 0 < (√α - √β * ‖ContinuousLinearMap.id 𝕜 K - U‖) ^ 2 := sq_pos_of_pos hdiff_pos
  have hα'β' : (√α - √β * ‖ContinuousLinearMap.id 𝕜 K - U‖) ^ 2 ≤ β * (1 + ‖U‖ ^ 2) := by
    have h1 : (√α - √β * ‖ContinuousLinearMap.id 𝕜 K - U‖) ^ 2 ≤ α := by
      have hle : √α - √β * ‖ContinuousLinearMap.id 𝕜 K - U‖ ≤ √α :=
        sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      exact (pow_le_pow_left₀ hdiff_pos.le hle 2).trans_eq (Real.sq_sqrt hf.1.le)
    exact h1.trans (hf.2.1.trans
      (le_mul_of_one_le_right hβ.le (le_add_of_nonneg_right (sq_nonneg _))))
  rw [hJ.isKreinFrame_iff_isHilbertFrame, isHilbertFrame_iff]
  refine ⟨hα'_pos, hα'β', fun x ↦ ?_⟩
  have hfh := hJ.isKreinFrame_iff_isHilbertFrame.mp hf
  let w : ι → K := weaveFamily σ z (fun i ↦ U (z i))
  have hw_upper : Summable (fun i ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2) ≤ β * (1 + ‖U‖ ^ 2) * ‖x‖ ^ 2 := by
    have hpt : ∀ i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2 ≤ ‖⟪z i, x⟫_𝕜‖ ^ 2 + ‖⟪z i, U.adjoint x⟫_𝕜‖ ^ 2 :=
      fun i ↦ by
        by_cases hi : i ∈ σ
        · simp only [w, weaveFamily_apply_of_mem _ _ hi]; exact le_add_of_nonneg_right (sq_nonneg _)
        · simp only [w, weaveFamily_apply_of_notMem _ _ hi, U.adjoint_inner_right]
          exact le_add_of_nonneg_left (sq_nonneg _)
    have hsum1 := hfh.isBesselFamily.summable x
    have hsum2 := hfh.isBesselFamily.summable (U.adjoint x)
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hsum1.add hsum2)
    have hUadj : ‖U.adjoint x‖ ^ 2 ≤ (‖U‖ * ‖x‖) ^ 2 := by
      have hn : ‖U.adjoint x‖ ≤ ‖U‖ * ‖x‖ := by
        simpa [LinearIsometryEquiv.norm_map] using U.adjoint.le_opNorm x
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    refine ⟨hsum, ?_⟩
    calc (∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2)
        ≤ ∑' i, (‖⟪z i, x⟫_𝕜‖ ^ 2 + ‖⟪z i, U.adjoint x⟫_𝕜‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hsum (hsum1.add hsum2)
      _ = (∑' i, ‖⟪z i, x⟫_𝕜‖ ^ 2) + (∑' i, ‖⟪z i, U.adjoint x⟫_𝕜‖ ^ 2) := hsum1.tsum_add hsum2
      _ ≤ β * ‖x‖ ^ 2 + β * ‖U.adjoint x‖ ^ 2 :=
          add_le_add (hfh.isBesselFamily.tsum_le x) (hfh.isBesselFamily.tsum_le (U.adjoint x))
      _ ≤ β * ‖x‖ ^ 2 + β * (‖U‖ * ‖x‖) ^ 2 := by gcongr
      _ = β * (1 + ‖U‖ ^ 2) * ‖x‖ ^ 2 := by ring
  refine ⟨hw_upper.1, ?_, hw_upper.2⟩
  let T : K →L[𝕜] K := (ContinuousLinearMap.id 𝕜 K - U).adjoint
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let cw : lp (fun _ : ι ↦ 𝕜) 2 :=
    ⟨fun i ↦ ⟪w i, x⟫_𝕜, memℓp_gen (by simpa [h2, Real.rpow_two] using hw_upper.1)⟩
  let cz : lp (fun _ : ι ↦ 𝕜) 2 := hfh.isBesselFamily.analysisCLM x
  have hcw_sq : ‖cw‖ ^ 2 = ∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) cw
    rw [h2] at hn; simpa [Real.rpow_two] using hn
  have hdiff_sq : ‖cz - cw‖ ^ 2 ≤ β * δ * ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (cz - cw)
    rw [h2] at hn; simp only [Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] at hn
    have hpt : ∀ i : ι, ‖(cz : ι → 𝕜) i - (cw : ι → 𝕜) i‖ ^ 2 ≤ ‖⟪z i, T x⟫_𝕜‖ ^ 2 := fun i ↦ by
      by_cases hi : i ∈ σ
      · simp [cz, cw, w, weaveFamily_apply_of_mem _ _ hi]
      · have hsub : ⟪z i, x⟫_𝕜 - ⟪U (z i), x⟫_𝕜 = ⟪z i, T x⟫_𝕜 := by
          simp only [T, map_sub, ContinuousLinearMap.adjoint_id, sub_apply, id_apply,
            inner_sub_right, U.adjoint_inner_right]
        simp [cz, cw, w, weaveFamily_apply_of_notMem _ _ hi, hsub]
    have hsum_d :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hfh.isBesselFamily.summable (T x))
    have hTx : ‖T x‖ ^ 2 ≤ δ * ‖x‖ ^ 2 := by
      have hnT : ‖T x‖ ≤ ‖ContinuousLinearMap.id 𝕜 K - U‖ * ‖x‖ :=
        (T.le_opNorm x).trans_eq (by rw [LinearIsometryEquiv.norm_map])
      exact (pow_le_pow_left₀ (norm_nonneg _) hnT 2).trans_eq (mul_pow _ _ 2)
    calc ‖cz - cw‖ ^ 2
        = ∑' i, ‖(cz : ι → 𝕜) i - (cw : ι → 𝕜) i‖ ^ 2 := hn
      _ ≤ ∑' i, ‖⟪z i, T x⟫_𝕜‖ ^ 2 :=
          Summable.tsum_le_tsum hpt hsum_d (hfh.isBesselFamily.summable (T x))
      _ ≤ β * ‖T x‖ ^ 2 := hfh.isBesselFamily.tsum_le (T x)
      _ ≤ β * (δ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hTx hβ.le
      _ = β * δ * ‖x‖ ^ 2 := by ring
  have hcz_low : √α * ‖x‖ ≤ ‖cz‖ := by
    have hsq : (√α * ‖x‖) ^ 2 ≤ ‖cz‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf.1.le, hfh.isBesselFamily.norm_analysisCLM_apply_sq]
      exact ((isHilbertFrame_iff.mp hfh).2.2 x).2.1
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hdiff_up : ‖cz - cw‖ ≤ (√β * ‖ContinuousLinearMap.id 𝕜 K - U‖) * ‖x‖ := by
    rw [← hsqrt_eq]
    have hsq : ‖cz - cw‖ ^ 2 ≤ (√(β * δ) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ.le (sq_nonneg _))]; exact hdiff_sq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hcw_low : (√α - √β * ‖ContinuousLinearMap.id 𝕜 K - U‖) * ‖x‖ ≤ ‖cw‖ := by
    have htri : ‖cz‖ ≤ ‖cw‖ + ‖cz - cw‖ := by simpa using norm_add_le cw (cz - cw)
    nlinarith
  rw [← hcw_sq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcw_low 2

/-- Frame `k = [(1, 0), (0, 2)]` in `EuclideanSpace ℝ (Fin 2)` from Example 2.8. -/
def example28K : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

/-- Perturbation operator `U(x₁, x₂) = (x₁, (4 / 5) x₂)` on `EuclideanSpace ℝ (Fin 2)` from
Example 2.8. -/
def example28U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, (4 / 5 : ℝ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
  f.mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖x.ofLp 0‖ ^ 2 + ‖(4 / 5 : ℝ) * x.ofLp 1‖ ^ 2 ≤ ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg (x.ofLp 1)]

/-- **Example 2.8**: `example28K` is a `(1, 4)`-Krein frame in
`(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)` and `‖id - example28U‖ ^ 2 < 1 / 4`, so
`proposition_2_7` yields Krein weaving frames. -/
theorem example_2_8 :
    IsKreinFrame kreinDiagFinTwoReal example28K 1 4 ∧
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example28U‖ ^ 2 < 1 / 4 ∧
      AreKreinWeavingFrames kreinDiagFinTwoReal example28K (fun i ↦ example28U (example28K i)) := by
  have hf : IsKreinFrame kreinDiagFinTwoReal example28K 1 4 := by
    rw [isFundamentalSymmetry_kreinDiagFinTwoReal.isKreinFrame_iff_isHilbertFrame,
      isHilbertFrame_iff]
    refine ⟨zero_lt_one, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [example28K, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial,
      mul_one, mul_zero, add_zero, zero_add, Real.norm_eq_abs, sq_abs, mul_pow]
    refine ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 0)]⟩
  have hnorm_le :
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example28U‖ ≤ 1 / 5 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hc0 : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example28U) x) 0 = 0 := by
      simp [example28U]
    have hc1 : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example28U) x) 1 =
        (1 / 5 : ℝ) * x 1 := by
      simp [example28U]; ring
    simp only [hc0, hc1, Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hnorm_sq :
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example28U‖ ^ 2 < 1 / 4 := by
    calc ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example28U‖ ^ 2
        ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ < 1 / 4 := by norm_num
  exact ⟨hf, hnorm_sq,
    (proposition_2_7 isFundamentalSymmetry_kreinDiagFinTwoReal hf example28U hnorm_sq).1⟩

/-- Frame `k = [(1, 0), (0, 3)]` in `EuclideanSpace ℝ (Fin 2)` from Example 2.9. -/
def example29K : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 3]

/-- Operator `U(x₁, x₂) = (-x₁, x₂)` on `EuclideanSpace ℝ (Fin 2)` from Example 2.9. -/
def example29U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  f.mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖-x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 ≤ ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    simp

/-- **Example 2.9**: `example29K` is a `(1, 9)`-Krein frame in
`(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)` and `example29K`, `example29U ∘ example29K`
still form Krein weaving frames despite `‖id - example29U‖ ^ 2 ≥ 4 ≥ 1 / 9`. -/
theorem example_2_9 :
    IsKreinFrame kreinDiagFinTwoReal example29K 1 9 ∧
      (1 / 9 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example29U‖ ^ 2 ∧
      AreKreinWeavingFrames kreinDiagFinTwoReal example29K (fun i ↦ example29U (example29K i)) := by
  have hiff :
      AreKreinWeavingFrames kreinDiagFinTwoReal
        example29K (fun i ↦ example29U (example29K i)) ↔
      AreHilbertWeavingFrames ℝ
        example29K (fun i ↦ example29U (example29K i)) :=
    isFundamentalSymmetry_kreinDiagFinTwoReal.areKreinWeavingFrames_iff_areHilbertWeavingFrames
  have hw : AreKreinWeavingFrames kreinDiagFinTwoReal
      example29K (fun i ↦ example29U (example29K i)) := by
    refine hiff.mpr ⟨1, 9, zero_lt_one, by norm_num, fun σ ↦ ?_⟩
    rw [isHilbertFrame_iff]
    refine ⟨zero_lt_one, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖⟪weaveFamily σ example29K (fun i ↦ example29U (example29K i)) 0, x⟫_ℝ‖ ^ 2 =
        ‖x 0‖ ^ 2 := by
      by_cases h : (0 : Fin 2) ∈ σ <;>
        simp [h, example29K, example29U, PiLp.inner_apply, Fin.sum_univ_two]
    have h1 : ‖⟪weaveFamily σ example29K (fun i ↦ example29U (example29K i)) 1, x⟫_ℝ‖ ^ 2 =
        9 * ‖x 1‖ ^ 2 := by
      by_cases h : (1 : Fin 2) ∈ σ <;>
        · simp [h, example29K, example29U, PiLp.inner_apply, Fin.sum_univ_two, mul_pow]; ring
    rw [h0, h1]; refine ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 0)]⟩
  have hf : IsKreinFrame kreinDiagFinTwoReal example29K 1 9 := by
    rw [isFundamentalSymmetry_kreinDiagFinTwoReal.isKreinFrame_iff_isHilbertFrame,
      isHilbertFrame_iff]
    refine ⟨zero_lt_one, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [example29K, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial,
      mul_one, mul_zero, add_zero, zero_add, Real.norm_eq_abs, sq_abs, mul_pow]
    refine ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 0)]⟩
  have hnorm_ge :
      (1 / 9 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example29U‖ ^ 2 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h2 : 2 ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example29U‖ := by
      have hle := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example29U).le_opNorm e₀
      rw [he₀, mul_one] at hle
      have heval : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - example29U) e₀‖ = 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀, example29U]; norm_num
      linarith
    nlinarith
  exact ⟨hf, hnorm_ge, hw⟩

end Proposition27AndExamples2829

/-! ### Proposition 2.10: Weaving of canonical dual Krein frames -/

section Proposition210

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

private lemma proposition_2_10_left {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ α β : ℝ}
    (hf₁ : IsKreinFrame J z α₁ β₁) (hf₂ : IsKreinFrame J z' α₂ β₂)
    (hα : 0 < α) (hαβ : α ≤ β)
    (hw : ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β)
    (hnorm : ‖(hf₁.kreinFrameEquiv hJ : K →L[𝕜] K)‖ *
      ‖((hf₁.kreinFrameEquiv hJ).symm : K →L[𝕜] K) -
        ((hf₂.kreinFrameEquiv hJ).symm : K →L[𝕜] K)‖ < α / β) :
    AreKreinWeavingFrames J
      (fun i ↦ (hf₁.kreinFrameEquiv hJ).symm (z i))
      (fun i ↦ (hf₂.kreinFrameEquiv hJ).symm (z' i)) := by
  let S₁ : K ≃L[𝕜] K := hf₁.kreinFrameEquiv hJ
  let S₂ : K ≃L[𝕜] K := hf₂.kreinFrameEquiv hJ
  let S₁_op : K →L[𝕜] K := (S₁ : K →L[𝕜] K)
  let S₁_inv : K →L[𝕜] K := (S₁.symm : K →L[𝕜] K)
  let S₂_inv : K →L[𝕜] K := (S₂.symm : K →L[𝕜] K)
  let B_up : ℝ := β₁ * ‖S₁_inv‖ ^ 2 + β₂ * ‖S₂_inv‖ ^ 2 + 1
  have hβ₁_pos : 0 < β₁ := hf₁.1.trans_le hf₁.2.1
  have hβ₂_pos : 0 < β₂ := hf₂.1.trans_le hf₂.2.1
  have hβ_pos : 0 < β := hα.trans_le hαβ
  have hB_up_pos : 0 < B_up := by dsimp [B_up]; positivity
  have hupper : ∀ (σ : Set ι) (k : K),
      Summable (fun i ↦ ‖kreinInner J k
        (weaveFamily σ (fun j ↦ S₁.symm (z j)) (fun j ↦ S₂.symm (z' j)) i)‖ ^ 2) ∧
      (∑' i, ‖kreinInner J k
        (weaveFamily σ (fun j ↦ S₁.symm (z j)) (fun j ↦ S₂.symm (z' j)) i)‖ ^ 2) ≤
        B_up * ‖k‖ ^ 2 := fun σ k ↦ by
    let wd := weaveFamily σ (fun j ↦ S₁.symm (z j)) (fun j ↦ S₂.symm (z' j))
    have hpt : ∀ i : ι, ‖kreinInner J k (wd i)‖ ^ 2 ≤
        ‖kreinInner J (S₁.symm k) (z i)‖ ^ 2 + ‖kreinInner J (S₂.symm k) (z' i)‖ ^ 2 := fun i ↦ by
      by_cases hi : i ∈ σ
      · dsimp only [wd]
        rw [weaveFamily_apply_of_mem _ _ hi, hf₁.kreinInner_kreinFrameEquiv_symm_left hJ k (z i)]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · dsimp only [wd]
        rw [weaveFamily_apply_of_notMem _ _ hi,
          hf₂.kreinInner_kreinFrameEquiv_symm_left hJ k (z' i)]
        exact le_add_of_nonneg_left (sq_nonneg _)
    have hs1 := ((isKreinFrame_iff.mp hf₁).2.2 (S₁.symm k)).1
    have hs2 := ((isKreinFrame_iff.mp hf₂).2.2 (S₂.symm k)).1
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hs1.add hs2)
    have hS1k : ‖S₁.symm k‖ ^ 2 ≤ ‖S₁_inv‖ ^ 2 * ‖k‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (S₁_inv.le_opNorm k) 2).trans_eq (mul_pow _ _ 2)
    have hS2k : ‖S₂.symm k‖ ^ 2 ≤ ‖S₂_inv‖ ^ 2 * ‖k‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (S₂_inv.le_opNorm k) 2).trans_eq (mul_pow _ _ 2)
    refine ⟨hsum, ?_⟩
    calc (∑' i, ‖kreinInner J k (wd i)‖ ^ 2)
        ≤ ∑' i, (‖kreinInner J (S₁.symm k) (z i)‖ ^ 2 + ‖kreinInner J (S₂.symm k) (z' i)‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hsum (hs1.add hs2)
      _ = (∑' i, ‖kreinInner J (S₁.symm k) (z i)‖ ^ 2) +
            (∑' i, ‖kreinInner J (S₂.symm k) (z' i)‖ ^ 2) := hs1.tsum_add hs2
      _ ≤ β₁ * ‖S₁.symm k‖ ^ 2 + β₂ * ‖S₂.symm k‖ ^ 2 :=
          add_le_add ((isKreinFrame_iff.mp hf₁).2.2 (S₁.symm k)).2.2
            ((isKreinFrame_iff.mp hf₂).2.2 (S₂.symm k)).2.2
      _ ≤ β₁ * (‖S₁_inv‖ ^ 2 * ‖k‖ ^ 2) + β₂ * (‖S₂_inv‖ ^ 2 * ‖k‖ ^ 2) := by gcongr
      _ ≤ B_up * ‖k‖ ^ 2 := by dsimp [B_up]; nlinarith [sq_nonneg ‖k‖]
  by_cases hnt : Nontrivial K
  · obtain ⟨k₀, hk₀⟩ := exists_ne (0 : K)
    have hS1_pos : 0 < ‖S₁_op‖ := norm_pos_iff.mpr fun h0 ↦ hk₀ <| by
      have happ : S₁_op (S₁.symm k₀) = 0 := by rw [h0]; rfl
      simpa [S₁_op] using happ
    have hratio : √β * ‖S₁_inv - S₂_inv‖ < √α / ‖S₁_op‖ := by
      have h1 : ‖S₁_inv - S₂_inv‖ < (α / β) / ‖S₁_op‖ := (lt_div_iff₀' hS1_pos).mpr hnorm
      have hα_div : α / √β ≤ √α := by
        have hsq : (α / √β) ^ 2 ≤ (√α) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hβ_pos.le, Real.sq_sqrt hα.le, div_le_iff₀ hβ_pos]; nlinarith
        exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
      calc √β * ‖S₁_inv - S₂_inv‖
          < √β * ((α / β) / ‖S₁_op‖) := mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr hβ_pos)
        _ = (α / √β) / ‖S₁_op‖ := by
            have hβ_ne : √β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ_pos)
            have hS_ne : ‖S₁_op‖ ≠ 0 := ne_of_gt hS1_pos
            have hβ_sq : √β * √β = β := Real.mul_self_sqrt hβ_pos.le
            calc √β * ((α / β) / ‖S₁_op‖)
                = (√β * α) / ((√β * √β) * ‖S₁_op‖) := by rw [hβ_sq]; ring
              _ = (α / √β) / ‖S₁_op‖ := by field_simp [hβ_ne, hS_ne]
        _ ≤ √α / ‖S₁_op‖ := div_le_div_of_nonneg_right hα_div hS1_pos.le
    let c_low : ℝ := √α / ‖S₁_op‖ - √β * ‖S₁_inv - S₂_inv‖
    have hc_low_pos : 0 < c_low := sub_pos.mpr hratio
    let α_dual : ℝ := min (c_low ^ 2) B_up
    have hα_dual_pos : 0 < α_dual := lt_min (sq_pos_of_pos hc_low_pos) hB_up_pos
    refine ⟨α_dual, B_up, hα_dual_pos, min_le_right _ _, fun σ ↦ ?_⟩
    rw [isKreinFrame_iff]
    refine ⟨hα_dual_pos, min_le_right _ _, fun k ↦ ⟨(hupper σ k).1, ?_, (hupper σ k).2⟩⟩
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    let wd := weaveFamily σ (fun j ↦ S₁.symm (z j)) (fun j ↦ S₂.symm (z' j))
    let w := weaveFamily σ z z'
    let c₁ : lp (fun _ : ι ↦ 𝕜) 2 :=
      ⟨fun i ↦ kreinInner J (S₁.symm k) (w i),
        memℓp_gen (by simpa [h2, Real.rpow_two] using
          ((isKreinFrame_iff.mp (hw σ)).2.2 (S₁.symm k)).1)⟩
    let c₂ : lp (fun _ : ι ↦ 𝕜) 2 :=
      ⟨fun i ↦ kreinInner J k (wd i),
        memℓp_gen (by simpa [h2, Real.rpow_two] using (hupper σ k).1)⟩
    have hc1_sq : ‖c₁‖ ^ 2 = ∑' i, ‖kreinInner J (S₁.symm k) (w i)‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c₁
      rw [h2] at hn; simp only [Real.rpow_two] at hn; exact hn
    have hc2_sq : ‖c₂‖ ^ 2 = ∑' i, ‖kreinInner J k (wd i)‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c₂
      rw [h2] at hn; simp only [Real.rpow_two] at hn; exact hn
    have hdiff_sq : ‖c₁ - c₂‖ ^ 2 ≤ (√β * ‖S₁_inv - S₂_inv‖ * ‖k‖) ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (c₁ - c₂)
      rw [h2] at hn; simp only [Real.rpow_two] at hn
      have hpt : ∀ i : ι, ‖(c₁ - c₂ : lp (fun _ : ι ↦ 𝕜) 2) i‖ ^ 2 ≤
          ‖kreinInner J ((S₁_inv - S₂_inv) k) (w i)‖ ^ 2 := fun i ↦ by
        change ‖kreinInner J (S₁.symm k) (w i) - kreinInner J k (wd i)‖ ^ 2 ≤
          ‖kreinInner J ((S₁_inv - S₂_inv) k) (w i)‖ ^ 2
        by_cases hi : i ∈ σ
        · dsimp only [w, wd]
          rw [weaveFamily_apply_of_mem _ _ hi, weaveFamily_apply_of_mem _ _ hi,
            hf₁.kreinInner_kreinFrameEquiv_symm_left hJ k (z i), sub_self, norm_zero]
          norm_num
        · have hsub : kreinInner J (S₁.symm k) (z' i) - kreinInner J (S₂.symm k) (z' i) =
              kreinInner J ((S₁_inv - S₂_inv) k) (z' i) := by rw [← kreinInner_sub_left]; rfl
          have hsymm2 : kreinInner J k (S₂.symm (z' i)) = kreinInner J (S₂.symm k) (z' i) :=
            (hf₂.kreinInner_kreinFrameEquiv_symm_left hJ k (z' i)).symm
          dsimp only [w, wd]
          rw [weaveFamily_apply_of_notMem _ _ hi, weaveFamily_apply_of_notMem _ _ hi,
            hsymm2, hsub]
      have hsum_d := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
        (((isKreinFrame_iff.mp (hw σ)).2.2 ((S₁_inv - S₂_inv) k)).1)
      have hop : ‖(S₁_inv - S₂_inv) k‖ ^ 2 ≤ (‖S₁_inv - S₂_inv‖ * ‖k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((S₁_inv - S₂_inv).le_opNorm k) 2
      calc ‖c₁ - c₂‖ ^ 2
          = ∑' i, ‖(c₁ - c₂ : lp (fun _ : ι ↦ 𝕜) 2) i‖ ^ 2 := hn
        _ ≤ ∑' i, ‖kreinInner J ((S₁_inv - S₂_inv) k) (w i)‖ ^ 2 :=
            Summable.tsum_le_tsum hpt hsum_d
              (((isKreinFrame_iff.mp (hw σ)).2.2 ((S₁_inv - S₂_inv) k)).1)
        _ ≤ β * ‖(S₁_inv - S₂_inv) k‖ ^ 2 :=
            ((isKreinFrame_iff.mp (hw σ)).2.2 ((S₁_inv - S₂_inv) k)).2.2
        _ ≤ β * (‖S₁_inv - S₂_inv‖ * ‖k‖) ^ 2 := mul_le_mul_of_nonneg_left hop hβ_pos.le
        _ = (√β * ‖S₁_inv - S₂_inv‖ * ‖k‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ_pos.le]; ring
    have hdiff_up : ‖c₁ - c₂‖ ≤ √β * ‖S₁_inv - S₂_inv‖ * ‖k‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiff_sq
    have hk_S1 : ‖k‖ / ‖S₁_op‖ ≤ ‖S₁.symm k‖ := by
      rw [div_le_iff₀' hS1_pos]
      calc ‖k‖ = ‖S₁_op (S₁.symm k)‖ := by
            rw [show S₁_op (S₁.symm k) = k from S₁.apply_symm_apply k]
        _ ≤ ‖S₁_op‖ * ‖S₁.symm k‖ := S₁_op.le_opNorm (S₁.symm k)
    have hc1_low : (√α / ‖S₁_op‖) * ‖k‖ ≤ ‖c₁‖ := by
      have hsq1 : (√α * ‖S₁.symm k‖) ^ 2 ≤ ‖c₁‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hα.le, hc1_sq]
        exact ((isKreinFrame_iff.mp (hw σ)).2.2 (S₁.symm k)).2.1
      have hlin1 : √α * ‖S₁.symm k‖ ≤ ‖c₁‖ :=
        (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq1
      calc (√α / ‖S₁_op‖) * ‖k‖ = √α * (‖k‖ / ‖S₁_op‖) := by ring
        _ ≤ √α * ‖S₁.symm k‖ := mul_le_mul_of_nonneg_left hk_S1 (Real.sqrt_nonneg _)
        _ ≤ ‖c₁‖ := hlin1
    have hc2_low : c_low * ‖k‖ ≤ ‖c₂‖ := by
      have htri : ‖c₁‖ ≤ ‖c₂‖ + ‖c₁ - c₂‖ := by simpa using norm_add_le c₂ (c₁ - c₂)
      dsimp [c_low]; nlinarith
    have hlow_sq : c_low ^ 2 * ‖k‖ ^ 2 ≤ ∑' i, ‖kreinInner J k (wd i)‖ ^ 2 := by
      rw [← hc2_sq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hc2_low 2
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hlow_sq
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hB_ge : 1 ≤ B_up := by
      change 1 ≤ β₁ * ‖S₁_inv‖ ^ 2 + β₂ * ‖S₂_inv‖ ^ 2 + 1
      linarith [mul_nonneg hβ₁_pos.le (sq_nonneg ‖S₁_inv‖),
        mul_nonneg hβ₂_pos.le (sq_nonneg ‖S₂_inv‖)]
    refine ⟨1, B_up, zero_lt_one, hB_ge, fun σ ↦ ?_⟩
    rw [isKreinFrame_iff]; refine ⟨zero_lt_one, hB_ge, fun k ↦ ?_⟩
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0; simp

/-- **Proposition 2.10**: if `z, z' : ι → K` are Krein weaving frames with universal bounds
`α ≤ β` and Krein frame operators `S_K, S_K'` satisfying
`‖S_K‖ * ‖S_K⁻¹ - S_K'⁻¹‖ < α / β` (or with `‖S_K'‖`), then the canonical dual families
`S_K⁻¹ ∘ z` and `S_K'⁻¹ ∘ z'` are Krein weaving frames. -/
theorem proposition_2_10 {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α₁ β₁ α₂ β₂ α β : ℝ}
    (hf₁ : IsKreinFrame J z α₁ β₁) (hf₂ : IsKreinFrame J z' α₂ β₂)
    (hα : 0 < α) (hαβ : α ≤ β)
    (hw : ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β)
    (hnorm : ‖(hf₁.kreinFrameEquiv hJ : K →L[𝕜] K)‖ *
      ‖((hf₁.kreinFrameEquiv hJ).symm : K →L[𝕜] K) -
        ((hf₂.kreinFrameEquiv hJ).symm : K →L[𝕜] K)‖ < α / β ∨
      ‖(hf₂.kreinFrameEquiv hJ : K →L[𝕜] K)‖ *
        ‖((hf₁.kreinFrameEquiv hJ).symm : K →L[𝕜] K) -
          ((hf₂.kreinFrameEquiv hJ).symm : K →L[𝕜] K)‖ < α / β) :
    AreKreinWeavingFrames J
      (fun i ↦ (hf₁.kreinFrameEquiv hJ).symm (z i))
      (fun i ↦ (hf₂.kreinFrameEquiv hJ).symm (z' i)) := by
  rcases hnorm with hleft | hright
  · exact proposition_2_10_left hJ hf₁ hf₂ hα hαβ hw hleft
  · have hw' : ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z' z) α β := fun σ ↦
      weaveFamily_compl σ z z' ▸ hw σᶜ
    have hright' : ‖(hf₂.kreinFrameEquiv hJ : K →L[𝕜] K)‖ *
        ‖((hf₂.kreinFrameEquiv hJ).symm : K →L[𝕜] K) -
          ((hf₁.kreinFrameEquiv hJ).symm : K →L[𝕜] K)‖ < α / β := by
      rwa [norm_sub_rev]
    exact (proposition_2_10_left hJ hf₂ hf₁ hα hαβ hw' hright').symm

end Proposition210

end Papers.arxiv_2502_20716
