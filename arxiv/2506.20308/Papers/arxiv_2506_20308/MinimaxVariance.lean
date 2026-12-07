module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.MinibatchVariance
import Papers.arxiv_2506_20308.RandomDifference
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Minimax Galerkin Variance Analysis and Appendix B Counterexamples (`arXiv:2506.20308v2`)

This module formalizes the minimax Galerkin variance analysis (Eq. (168) in
Appendix B and Eq. (46) in Section 3.1) and continuous-density product-space
counterexamples certifying the two mini-batch variance discrepancies in Appendix B of
`arXiv:2506.20308v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_20308.minimaxMiniBatchSqEstimator_integral_eq`: unbiasedness of the
  split-sample minimax estimator `|\hat{L}(\hat{v}, \rho)|^2`.
- `Papers.arxiv_2506_20308.minimaxMiniBatchSqEstimator_variance_eq`,
  `minimaxMiniBatchSqEstimator_variance_eq_dim_one`,
  `minimaxMiniBatchSqEstimator_variance_le`: repaired exact variance formula, `r = 1`
  specialization, and asymptotic `\mathcal{O}(1 / (M K))` upper bound.
- `Papers.arxiv_2506_20308.not_eq_VarLrdm_final_literal`: product-space counterexample for
  Discrepancy 2 (Eq. (165) / Eq. (166)).
- `Papers.arxiv_2506_20308.not_eq_VarLrdm_minmax_literal`: product-space counterexample for
  Discrepancy 3 (Eq. (168)).

## Source correspondence

- Section 3.1, equation `(eq_VarhatL2)` (`manuscript_r1.tex:735-739`).
- Appendix B (`sec_variance`), equations `(eq_Evar)`, `(eq_VarLrdm_final)`, `(eq_hatL)`, and
  `(eq_VarLrdm_minmax)` (`manuscript_r1.tex:2102-2132`).

## Formalization Notes

In `manuscript_r1.tex:2102-2112` and `2128-2130`, both Eq. (166) and
Eq. (168) omit covariance cross-terms. `not_eq_VarLrdm_final_literal` and
`not_eq_VarLrdm_minmax_literal` exhibit explicit product-space counterexamples with uniform
Lebesgue density `(t_m, x_m)` on `[0, 1]^2` (`T = 2, h = 1`) and `threePointMeasure 1 1`
(`{±1}` symmetric RDM noise) satisfying all standing assumptions of the estimators; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

/-! ### 1. Minimax Galerkin Unbiasedness, Exact Variance, and Rate Bounds -/

section MinimaxAnalysis

private lemma inner_indep_ident_moments {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Euc r}
    (hA : Measurable A) (hB : Measurable B) (hInd : IndepFun A B P)
    (hId : IdentDistrib A B P P) (hMemA : MemLp A 2 P) :
    MemLp (fun ω ↦ inner ℝ (A ω) (B ω)) 2 P ∧
      Var[fun ω ↦ inner ℝ (A ω) (B ω); P] =
        2 * ∑ i : Fin r, ∑ j : Fin r,
            (∫ ω, A ω i ∂P) * cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] * (∫ ω, A ω j ∂P) +
          ∑ i : Fin r, ∑ j : Fin r, cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] ^ 2 := by
  have hMemB : MemLp B 2 P := hId.memLp_snd hMemA
  have hAi_m : ∀ i : Fin r, Measurable fun ω ↦ A ω i := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable.comp hA
  have hBi_m : ∀ i : Fin r, Measurable fun ω ↦ B ω i := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable.comp hB
  have hAi_mem : ∀ i : Fin r, MemLp (fun ω ↦ A ω i) 2 P := fun i ↦
    hMemA.mono (hAi_m i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (A ω) i)
  have hBi_mem : ∀ i : Fin r, MemLp (fun ω ↦ B ω i) 2 P := fun i ↦
    hMemB.mono (hBi_m i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (B ω) i)
  have hAB_mem : ∀ i : Fin r, MemLp (fun ω ↦ A ω i * B ω i) 2 P := fun i ↦ by
    refine (memLp_two_iff_integrable_sq
      (((hAi_m i).mul (hBi_m i) : Measurable fun ω ↦ A ω i * B ω i)).aestronglyMeasurable).mpr ?_
    have hsq_ind : IndepFun (fun ω ↦ (A ω i) ^ 2) (fun ω ↦ (B ω i) ^ 2) P :=
      (hInd.comp (EuclideanSpace.proj i).continuous.measurable
        (EuclideanSpace.proj i).continuous.measurable).comp
        (Measurable.pow_const measurable_id 2) (Measurable.pow_const measurable_id 2)
    have hsq_eq : (fun x ↦ ((fun ω ↦ A ω i) * fun ω ↦ B ω i) x ^ 2) =
        (fun ω ↦ (A ω i) ^ 2) * (fun ω ↦ (B ω i) ^ 2) := by
      ext ω; simp [mul_pow]
    rw [hsq_eq]
    exact hsq_ind.integrable_mul (hAi_mem i).integrable_sq (hBi_mem i).integrable_sq
  have hInn : (fun ω ↦ inner ℝ (A ω) (B ω)) = fun ω ↦ ∑ i : Fin r, A ω i * B ω i := by
    ext ω; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  refine ⟨by rw [hInn]; exact memLp_finsetSum Finset.univ fun i _ ↦ hAB_mem i, ?_⟩
  rw [hInn, variance_fun_sum hAB_mem]
  have hmean_prod : ∀ k : Fin r, ∫ ω, A ω k * B ω k ∂P = (∫ ω, A ω k ∂P) ^ 2 := fun k ↦ by
    have hInd_k : IndepFun (fun ω ↦ A ω k) (fun ω ↦ B ω k) P :=
      hInd.comp (EuclideanSpace.proj k).continuous.measurable
        (EuclideanSpace.proj k).continuous.measurable
    rw [hInd_k.integral_fun_mul_eq_mul_integral
      ((hAi_mem k).integrable one_le_two).aestronglyMeasurable
      ((hBi_mem k).integrable one_le_two).aestronglyMeasurable]
    have hBk : ∫ ω, B ω k ∂P = ∫ ω, A ω k ∂P := by
      simpa using (hId.comp (EuclideanSpace.proj k).continuous.measurable).integral_eq.symm
    change (∫ ω, A ω k ∂P) * (∫ ω, B ω k ∂P) = _; rw [hBk, sq]
  have hterm : ∀ i j : Fin r, cov[fun ω ↦ A ω i * B ω i, fun ω ↦ A ω j * B ω j; P] =
      2 * (∫ ω, A ω i ∂P) * cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] * (∫ ω, A ω j ∂P) +
        cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] ^ 2 := fun i j ↦ by
    rw [covariance_eq_sub (hAB_mem i) (hAB_mem j)]
    have hInd_ij : IndepFun (fun ω ↦ A ω i * A ω j) (fun ω ↦ B ω i * B ω j) P :=
      hInd.comp
        ((EuclideanSpace.proj i).continuous.measurable.mul
          (EuclideanSpace.proj j).continuous.measurable : Measurable fun v : Euc r ↦ v i * v j)
        ((EuclideanSpace.proj i).continuous.measurable.mul
          (EuclideanSpace.proj j).continuous.measurable : Measurable fun v : Euc r ↦ v i * v j)
    have hAA_int : Integrable (fun ω ↦ A ω i * A ω j) P := (hAi_mem i).integrable_mul (hAi_mem j)
    have hBB_int : Integrable (fun ω ↦ B ω i * B ω j) P := (hBi_mem i).integrable_mul (hBi_mem j)
    have hprod_eq : (fun ω ↦ ((fun ω ↦ A ω i * B ω i) * fun ω ↦ A ω j * B ω j) ω) =
        fun ω ↦ (A ω i * A ω j) * (B ω i * B ω j) := by
      ext ω; simp only [Pi.mul_apply]; ring
    have hBB_eq : ∫ ω, B ω i * B ω j ∂P = ∫ ω, A ω i * A ω j ∂P :=
      (hId.comp ((EuclideanSpace.proj i).continuous.measurable.mul
        (EuclideanSpace.proj j).continuous.measurable)).integral_eq.symm
    have hcov := covariance_eq_sub (hAi_mem i) (hAi_mem j)
    change cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] =
      (∫ ω, A ω i * A ω j ∂P) - (∫ ω, A ω i ∂P) * (∫ ω, A ω j ∂P) at hcov
    change (∫ ω, ((fun ω ↦ A ω i * B ω i) * fun ω ↦ A ω j * B ω j) ω ∂P) -
      (∫ ω, A ω i * B ω i ∂P) * (∫ ω, A ω j * B ω j ∂P) = _
    rw [hprod_eq, hInd_ij.integral_fun_mul_eq_mul_integral hAA_int.aestronglyMeasurable
      hBB_int.aestronglyMeasurable, hBB_eq, hmean_prod i, hmean_prod j]
    have hAA_sub : ∫ ω, A ω i * A ω j ∂P =
        cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] + (∫ ω, A ω i ∂P) * (∫ ω, A ω j ∂P) := by linarith
    rw [hAA_sub]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma minimaxHalfAvg_integral_eq {Ω : Type*} [MeasurableSpace Ω] {M K r : ℕ}
    {P : Measure Ω} {U : ℕ → Ω → Euc r}
    (hUid : ∀ m < 2 * (M * K), IdentDistrib (U m) (U 0) P P)
    (hInt : Integrable (U 0) P) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (∀ m < 2 * (M * K), Integrable (U m) P) ∧
      ∫ ω, (1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K), U m ω ∂P = ∫ ω, U 0 ω ∂P := by
  have hUint : ∀ m < 2 * (M * K), Integrable (U m) P := fun m hm ↦
    memLp_one_iff_integrable.mp ((hUid m hm).symm.memLp_snd (memLp_one_iff_integrable.mpr hInt))
  refine ⟨hUint, ?_⟩
  have hMK0 : (M : ℝ) * (K : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [integral_smul, integral_finsetSum (Finset.range (M * K)) fun m hm ↦
      hUint m (by have := Finset.mem_range.mp hm; omega),
    Finset.sum_congr rfl fun m hm ↦
      (hUid m (by have := Finset.mem_range.mp hm; omega)).integral_eq,
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ (M * K), smul_smul,
    show ((M * K : ℕ) : ℝ) = (M : ℝ) * (K : ℝ) by push_cast; rfl,
    one_div, inv_mul_cancel₀ hMK0, one_smul]

section MinimaxPublic

variable {Ω : Type*} [MeasurableSpace Ω] {d q M K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : ℝ → Euc d → ℝ → Euc d} {σ : ℝ → Euc d → ℝ → Mat d q}
  {f : ℝ → Euc d → ℝ → ℝ} {h : ℝ} {vHat : ℝ → Euc d → ℝ}
  {tSamp : ℕ → Ω → ℝ} {xSamp : ℕ → Ω → Euc d} {ξSamp : ℕ → ℕ → Ω → Euc q}
  (hT : ∀ m < 2 * (M * K), Measurable (tSamp m))
  (hX : ∀ m < 2 * (M * K), Measurable (xSamp m))
  (hξ : ∀ m < 2 * (M * K), Measurable (ξSamp m 0))
  (hR : Measurable fun p : (ℝ × Euc d) × Euc q ↦ rdmResidual μ σ f h vHat p.1.1 p.1.2 p.2)
  (hIndep : iIndepFun (minimaxSampleFamily tSamp xSamp ξSamp M K) P)
  (hId : ∀ m < 2 * (M * K),
    IdentDistrib (fun ω ↦ ((tSamp m ω, xSamp m ω), ξSamp m 0 ω))
      (fun ω ↦ ((tSamp 0 ω, xSamp 0 ω), ξSamp 0 0 ω)) P P)
  (hM : 1 ≤ M) (hK : 1 ≤ K)

omit [IsProbabilityMeasure P] in
include hT hX hξ hR hIndep hId in
private lemma minimax_split_setup {r : ℕ} {ρ : ℝ → Euc d → Euc r}
    (hρ : Measurable fun p : ℝ × Euc d ↦ ρ p.1 p.2) :
    let U := minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp
    let A : Ω → Euc r := fun ω ↦ (1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K), U m ω
    let B : Ω → Euc r := fun ω ↦
      (1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K), U (M * K + m) ω
    (∀ m < 2 * (M * K), Measurable (U m)) ∧
      (∀ m < 2 * (M * K), IdentDistrib (U m) (U 0) P P) ∧
      iIndepFun (fun m : Fin (2 * (M * K)) ↦ U m.1) P ∧
      Measurable A ∧ Measurable B ∧ IndepFun A B P ∧ IdentDistrib A B P P := by
  intro U A B
  let g : (ℝ × Euc d) × Euc q → Euc r := fun p ↦
    rdmResidual μ σ f h vHat p.1.1 p.1.2 p.2 • ρ p.1.1 p.1.2
  have hg : Measurable g := hR.smul (hρ.comp measurable_fst)
  have hUm : ∀ m < 2 * (M * K), Measurable (U m) := fun m hm ↦ by
    dsimp only [U]
    rw [minimaxSampleVec_def]
    exact hg.comp (((hT m hm).prodMk (hX m hm)).prodMk (hξ m hm))
  have hUid : ∀ m < 2 * (M * K), IdentDistrib (U m) (U 0) P P := fun m hm ↦ by
    dsimp only [U]
    simp_rw [minimaxSampleVec_def]
    exact (hId m hm).comp hg
  have hUind : iIndepFun (fun m : Fin (2 * (M * K)) ↦ U m.1) P := by
    have heq : (fun m : Fin (2 * (M * K)) ↦ U m.1) =
        fun m ↦ g ∘ minimaxSampleFamily tSamp xSamp ξSamp M K m := by
      funext m ω; simp [U, minimaxSampleVec_apply, minimaxSampleFamily_apply, g]
    rw [heq]
    exact hIndep.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hAm : Measurable A := (Finset.measurable_sum (Finset.range (M * K)) fun m hm ↦
    hUm m (by have := Finset.mem_range.mp hm; omega)).const_smul (1 / ((M : ℝ) * (K : ℝ)))
  have hBm : Measurable B := (Finset.measurable_sum (Finset.range (M * K)) fun m hm ↦
    hUm (M * K + m) (by have := Finset.mem_range.mp hm; omega)).const_smul
    (1 / ((M : ℝ) * (K : ℝ)))
  let S₁ : Finset (Fin (2 * (M * K))) :=
    Finset.image (fun m : Fin (M * K) ↦ ⟨m.1, by omega⟩) Finset.univ
  let S₂ : Finset (Fin (2 * (M * K))) :=
    Finset.image (fun m : Fin (M * K) ↦ ⟨M * K + m.1, by omega⟩) Finset.univ
  have hDisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hi1 hi2
    rcases hi1 with ⟨a, rfl⟩; rcases hi2 with ⟨b, hb⟩; have := Fin.mk.inj hb; omega
  have hSub := hUind.indepFun_finset S₁ S₂ hDisj (fun m ↦ hUm m.1 m.2)
  let φ₁ : (S₁ → Euc r) → Euc r := fun γ ↦ (1 / ((M : ℝ) * (K : ℝ))) • ∑ m : Fin (M * K),
    γ ⟨⟨m.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  let φ₂ : (S₂ → Euc r) → Euc r := fun γ ↦ (1 / ((M : ℝ) * (K : ℝ))) • ∑ m : Fin (M * K),
    γ ⟨⟨M * K + m.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  have hφ₁_sum : Measurable fun γ : S₁ → Euc r ↦ ∑ m : Fin (M * K),
      γ ⟨⟨m.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩ :=
    Finset.measurable_sum Finset.univ fun (m : Fin (M * K)) _ ↦
      measurable_pi_apply (⟨⟨m.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩ : S₁)
  have hφ₂_sum : Measurable fun γ : S₂ → Euc r ↦ ∑ m : Fin (M * K),
      γ ⟨⟨M * K + m.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩ :=
    Finset.measurable_sum Finset.univ fun (m : Fin (M * K)) _ ↦
      measurable_pi_apply
        (⟨⟨M * K + m.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩ : S₂)
  have hφ₁ : Measurable φ₁ := hφ₁_sum.const_smul (1 / ((M : ℝ) * (K : ℝ)))
  have hφ₂ : Measurable φ₂ := hφ₂_sum.const_smul (1 / ((M : ℝ) * (K : ℝ)))
  have hABind : IndepFun A B P := by
    convert hSub.comp hφ₁ hφ₂ using 1
    · ext ω; dsimp only [φ₁, A, Function.comp_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ U k ω) (M * K)]
    · ext ω; dsimp only [φ₂, B, Function.comp_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ U (M * K + k) ω) (M * K)]
  have hABid : IdentDistrib A B P P := by
    let f₁ : Fin (M * K) → Fin (2 * (M * K)) := fun m ↦ ⟨m.1, by omega⟩
    let f₂ : Fin (M * K) → Fin (2 * (M * K)) := fun m ↦ ⟨M * K + m.1, by omega⟩
    have hf₁ : Function.Injective f₁ := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    have hf₂ : Function.Injective f₂ := fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
    have hPi := IdentDistrib.pi (fun m : Fin (M * K) ↦
      (hUid m.1 (by omega)).trans (hUid (M * K + m.1) (by omega)).symm)
      (hUind.precomp hf₁) (hUind.precomp hf₂)
    have hψ_sum : Measurable fun v : Fin (M * K) → Euc r ↦ ∑ m : Fin (M * K), v m :=
      Finset.measurable_sum Finset.univ fun (m : Fin (M * K)) _ ↦ measurable_pi_apply m
    have hψ : Measurable fun v : Fin (M * K) → Euc r ↦
        (1 / ((M : ℝ) * (K : ℝ))) • ∑ m : Fin (M * K), v m :=
      hψ_sum.const_smul (1 / ((M : ℝ) * (K : ℝ)))
    convert hPi.comp hψ using 1
    · ext ω; dsimp only [A, Function.comp_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ U k ω) (M * K)]
    · ext ω; dsimp only [B, Function.comp_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ U (M * K + k) ω) (M * K)]
  exact ⟨hUm, hUid, hUind, hAm, hBm, hABind, hABid⟩

omit [IsProbabilityMeasure P] in
include hT hX hξ hR hIndep hId hM hK in
/-- Unbiasedness of the split-sample minimax estimator `|\hat{L}(\hat{v}, \rho)|^2`
(`\mathbb{E}[|\hat{L}(\hat{v}, \rho)|^2] = \|\mathbb{E}[U_0]\|^2`). -/
theorem minimaxMiniBatchSqEstimator_integral_eq {r : ℕ} {ρ : ℝ → Euc d → Euc r}
    (hρ : Measurable fun p : ℝ × Euc d ↦ ρ p.1 p.2)
    (hInt : Integrable (minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0) P) :
    ∫ ω, minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp M K ω ∂P =
      ‖∫ ω, minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω ∂P‖ ^ 2 := by
  obtain ⟨_, hUid, _, _, _, hABind, hABid⟩ := minimax_split_setup hT hX hξ hR hIndep hId hρ
  obtain ⟨hUint, hAeq⟩ := minimaxHalfAvg_integral_eq hUid hInt hM hK
  let U := minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp
  let A : Ω → Euc r := fun ω ↦ (1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K), U m ω
  let B : Ω → Euc r := fun ω ↦
    (1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K), U (M * K + m) ω
  have hAint : Integrable A P := (integrable_finsetSum (Finset.range (M * K)) fun m hm ↦
    hUint m (by have := Finset.mem_range.mp hm; omega)).smul (1 / ((M : ℝ) * (K : ℝ)))
  have hBint : Integrable B P := (integrable_finsetSum (Finset.range (M * K)) fun m hm ↦
    hUint (M * K + m) (by have := Finset.mem_range.mp hm; omega)).smul (1 / ((M : ℝ) * (K : ℝ)))
  have hBeq : ∫ ω, B ω ∂P = ∫ ω, U 0 ω ∂P := hABid.integral_eq.symm.trans hAeq
  rw [minimaxMiniBatchSqEstimator_def]
  change ∫ ω, inner ℝ (A ω) (B ω) ∂P = ‖∫ ω, U 0 ω ∂P‖ ^ 2
  have hbil := hABind.integral_bilin hAint hBint (innerSL ℝ)
  change ∫ ω, inner ℝ (A ω) (B ω) ∂P = inner ℝ (∫ ω, A ω ∂P) (∫ ω, B ω ∂P) at hbil
  rw [hbil, hAeq, hBeq, real_inner_self_eq_norm_sq]

include hT hX hξ hR hIndep hId hM hK in
/-- Repaired exact variance formula for `|\hat{L}(\hat{v}, \rho)|^2`
(Eq. (168)):
`\mathrm{Var}(|\hat{L}|^2) = \frac{2}{MK} \sum_{i,j} \mu_{U,i} \mathrm{Cov}(U_{0,i}, U_{0,j})
\mu_{U,j} + \frac{1}{(MK)^2} \sum_{i,j} \mathrm{Cov}(U_{0,i}, U_{0,j})^2`. -/
theorem minimaxMiniBatchSqEstimator_variance_eq {r : ℕ} {ρ : ℝ → Euc d → Euc r}
    (hρ : Measurable fun p : ℝ × Euc d ↦ ρ p.1 p.2)
    (hMem2 : MemLp (minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0) 2 P) :
    Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp M K; P] =
      (2 * ∑ i : Fin r, ∑ j : Fin r,
          (∫ ω, minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω i ∂P) *
            cov[fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω i,
                fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω j; P] *
            (∫ ω, minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω j ∂P)) /
          ((M : ℝ) * (K : ℝ)) +
        (∑ i : Fin r, ∑ j : Fin r,
          cov[fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω i,
              fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω j; P] ^ 2) /
          ((M : ℝ) * (K : ℝ)) ^ 2 := by
  obtain ⟨hUm, hUid, hUind, hAm, hBm, hABind, hABid⟩ :=
    minimax_split_setup hT hX hξ hR hIndep hId hρ
  obtain ⟨_, hAeq⟩ := minimaxHalfAvg_integral_eq hUid (hMem2.integrable one_le_two) hM hK
  let U := minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp
  let A : Ω → Euc r := fun ω ↦ (1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K), U m ω
  let B : Ω → Euc r := fun ω ↦
    (1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K), U (M * K + m) ω
  have hUmem : ∀ m < 2 * (M * K), MemLp (U m) 2 P := fun m hm ↦ (hUid m hm).symm.memLp_snd hMem2
  have hAmem : MemLp A 2 P := (memLp_finsetSum (Finset.range (M * K)) fun m hm ↦
    hUmem m (by have := Finset.mem_range.mp hm; omega)).const_smul (1 / ((M : ℝ) * (K : ℝ)))
  have hUmi_mem : ∀ m < 2 * (M * K), ∀ i : Fin r, MemLp (fun ω ↦ U m ω i) 2 P := fun m hm i ↦
    (hUmem m hm).mono ((EuclideanSpace.proj i).continuous.measurable.comp (hUm m hm)
      ).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (U m ω) i)
  have hMK0 : (M : ℝ) * (K : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hA_mean : ∀ i : Fin r, ∫ ω, A ω i ∂P = ∫ ω, U 0 ω i ∂P := fun i ↦ by
    change ∫ ω, (EuclideanSpace.proj i) (A ω) ∂P = ∫ ω, (EuclideanSpace.proj i) (U 0 ω) ∂P
    rw [ContinuousLinearMap.integral_comp_comm _ (hAmem.integrable one_le_two), hAeq,
      ContinuousLinearMap.integral_comp_comm _ (hMem2.integrable one_le_two)]
  have hAi_eq : ∀ i : Fin r, (fun ω ↦ A ω i) =
      fun ω ↦ (1 / ((M : ℝ) * (K : ℝ))) * ∑ m ∈ Finset.range (M * K), U m ω i := fun i ↦ by
    ext ω; change (EuclideanSpace.proj i) (A ω) = _
    dsimp only [A]; rw [map_smul, map_sum, smul_eq_mul]; rfl
  have hA_cov : ∀ i j : Fin r, cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] =
      cov[fun ω ↦ U 0 ω i, fun ω ↦ U 0 ω j; P] / ((M : ℝ) * (K : ℝ)) := fun i j ↦ by
    rw [hAi_eq i, hAi_eq j, covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum'
        (fun m hm ↦ hUmi_mem m (by have := Finset.mem_range.mp hm; omega) i)
        (fun n hn ↦ hUmi_mem n (by have := Finset.mem_range.mp hn; omega) j)]
    have hcov_mn : ∀ m ∈ Finset.range (M * K), ∀ n ∈ Finset.range (M * K),
        cov[fun ω ↦ U m ω i, fun ω ↦ U n ω j; P] =
          if m = n then cov[fun ω ↦ U 0 ω i, fun ω ↦ U 0 ω j; P] else 0 := fun m hm n hn ↦ by
      have hm2 := Finset.mem_range.mp hm; have hn2 := Finset.mem_range.mp hn
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]
        rw [covariance_eq_sub (hUmi_mem m (by omega) i) (hUmi_mem m (by omega) j),
          covariance_eq_sub (hUmi_mem 0 (by omega) i) (hUmi_mem 0 (by omega) j)]
        have hi_eq : ∫ ω, U m ω i ∂P = ∫ ω, U 0 ω i ∂P := by
          simpa [-minimaxSampleVec_apply] using
            ((hUid m (by omega)).comp (EuclideanSpace.proj i).continuous.measurable).integral_eq
        have hj_eq : ∫ ω, U m ω j ∂P = ∫ ω, U 0 ω j ∂P := by
          simpa [-minimaxSampleVec_apply] using
            ((hUid m (by omega)).comp (EuclideanSpace.proj j).continuous.measurable).integral_eq
        have hij_eq : ∫ ω, U m ω i * U m ω j ∂P = ∫ ω, U 0 ω i * U 0 ω j ∂P := by
          simpa [-minimaxSampleVec_apply] using
            ((hUid m (by omega)).comp ((EuclideanSpace.proj i).continuous.measurable.mul
              (EuclideanSpace.proj j).continuous.measurable)).integral_eq
        change (∫ ω, U m ω i * U m ω j ∂P) - (∫ ω, U m ω i ∂P) * (∫ ω, U m ω j ∂P) =
          (∫ ω, U 0 ω i * U 0 ω j ∂P) - (∫ ω, U 0 ω i ∂P) * (∫ ω, U 0 ω j ∂P)
        rw [hij_eq, hi_eq, hj_eq]
      · simp only [hmn, ↓reduceIte]
        have hind_mn := (hUind.indepFun (show (⟨m, by omega⟩ : Fin (2 * (M * K))) ≠
          ⟨n, by omega⟩ from fun h ↦ hmn (Fin.mk.inj h))).comp
          (EuclideanSpace.proj i).continuous.measurable
          (EuclideanSpace.proj j).continuous.measurable
        exact hind_mn.covariance_eq_zero (hUmi_mem m (by omega) i) (hUmi_mem n (by omega) j)
    rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hcov_mn m hm n hn]
    simp_rw [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl fun m hm ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hm) h,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp [hMK0]
  rw [minimaxMiniBatchSqEstimator_def]
  change Var[fun ω ↦ inner ℝ (A ω) (B ω); P] = _
  have hmom := (inner_indep_ident_moments hAm hBm hABind hABid hAmem).2
  change Var[fun ω ↦ inner ℝ (A ω) (B ω); P] =
    2 * ∑ i : Fin r, ∑ j : Fin r,
        (∫ ω, A ω i ∂P) * cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] * (∫ ω, A ω j ∂P) +
      ∑ i : Fin r, ∑ j : Fin r, cov[fun ω ↦ A ω i, fun ω ↦ A ω j; P] ^ 2 at hmom
  rw [hmom]
  simp_rw [hA_mean, hA_cov, div_pow]
  have h1 : 2 * ∑ i : Fin r, ∑ j : Fin r, (∫ ω, U 0 ω i ∂P) *
      (cov[fun ω ↦ U 0 ω i, fun ω ↦ U 0 ω j; P] / ((M : ℝ) * (K : ℝ))) *
      (∫ ω, U 0 ω j ∂P) = (2 * ∑ i : Fin r, ∑ j : Fin r, (∫ ω, U 0 ω i ∂P) *
        cov[fun ω ↦ U 0 ω i, fun ω ↦ U 0 ω j; P] * (∫ ω, U 0 ω j ∂P)) / ((M : ℝ) * (K : ℝ)) := by
    simp_rw [mul_div_assoc', div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc']
  have h2 : ∑ i : Fin r, ∑ j : Fin r,
      cov[fun ω ↦ U 0 ω i, fun ω ↦ U 0 ω j; P] ^ 2 / ((M : ℝ) * (K : ℝ)) ^ 2 =
      (∑ i : Fin r, ∑ j : Fin r, cov[fun ω ↦ U 0 ω i, fun ω ↦ U 0 ω j; P] ^ 2) /
        ((M : ℝ) * (K : ℝ)) ^ 2 := by
    simp_rw [← Finset.sum_div]
  rw [h1, h2]

include hT hX hξ hR hIndep hId hM hK in
/-- One-dimensional (`r = 1`) specialization of the minimax exact variance formula:
`\mathrm{Var}(|\hat{L}|^2) = 2 \mu_U^2 \sigma_U^2 / (M K) + \sigma_U^4 / (M K)^2`. -/
theorem minimaxMiniBatchSqEstimator_variance_eq_dim_one {ρ : ℝ → Euc d → Euc 1}
    (hρ : Measurable fun p : ℝ × Euc d ↦ ρ p.1 p.2)
    (hMem2 : MemLp (minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0) 2 P) :
    Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp M K; P] =
      (2 * (∫ ω, minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω 0 ∂P) ^ 2 *
          Var[fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω 0; P]) /
          ((M : ℝ) * (K : ℝ)) +
        Var[fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω 0; P] ^ 2 /
          ((M : ℝ) * (K : ℝ)) ^ 2 := by
  have h0 : 0 < 2 * (M * K) := by nlinarith
  have hm_eq : (fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω 0) =
      (EuclideanSpace.proj (0 : Fin 1)) ∘
        ((fun p : (ℝ × Euc d) × Euc q ↦
          rdmResidual μ σ f h vHat p.1.1 p.1.2 p.2 • ρ p.1.1 p.1.2) ∘
          fun ω ↦ ((tSamp 0 ω, xSamp 0 ω), ξSamp 0 0 ω)) := by
    ext ω; simp [minimaxSampleVec_apply]
  have hm : AEMeasurable
      (fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω 0) P := by
    rw [hm_eq]
    exact ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
      ((hR.smul (hρ.comp measurable_fst)).comp
        (((hT 0 h0).prodMk (hX 0 h0)).prodMk (hξ 0 h0)))).aemeasurable
  rw [minimaxMiniBatchSqEstimator_variance_eq hT hX hξ hR hIndep hId hM hK hρ hMem2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, covariance_self hm]
  ring

include hT hX hξ hR hIndep hId hM hK in
/-- Asymptotic `\mathcal{O}(1 / (M K))` variance upper bound (Eq. (46)) for
`1 ≤ M` and `1 ≤ K`. -/
theorem minimaxMiniBatchSqEstimator_variance_le {r : ℕ} {ρ : ℝ → Euc d → Euc r}
    (hρ : Measurable fun p : ℝ × Euc d ↦ ρ p.1 p.2)
    (hMem2 : MemLp (minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0) 2 P) :
    Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp M K; P] ≤
      (2 * ∑ i : Fin r, ∑ j : Fin r,
          (∫ ω, minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω i ∂P) *
            cov[fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω i,
                fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω j; P] *
            (∫ ω, minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω j ∂P) +
        ∑ i : Fin r, ∑ j : Fin r,
          cov[fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω i,
              fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω j; P] ^ 2) /
        ((M : ℝ) * (K : ℝ)) := by
  rw [minimaxMiniBatchSqEstimator_variance_eq hT hX hξ hR hIndep hId hM hK hρ hMem2, add_div]
  refine add_le_add_right ?_ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMK1 : (1 : ℝ) ≤ (M : ℝ) * (K : ℝ) := by nlinarith
  have hS2 : 0 ≤ ∑ i : Fin r, ∑ j : Fin r,
      cov[fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω i,
          fun ω ↦ minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0 ω j; P] ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sq, ← div_div]
  exact div_le_self (div_nonneg hS2 (by linarith)) hMK1

end MinimaxPublic

end MinimaxAnalysis

/-! ### 2. Product-Space Counterexamples for Discrepancies 2 and 3 -/

section Counterexamples

private lemma variance_const_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) : Var[fun _ : Ω ↦ c; P] = 0 := by
  rw [variance_eq_sub (memLp_const c)]; simp [probReal_univ]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mpr ?_
  simp only [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
  exact Measure.map_id

private lemma condExpGiven_const_of_indepFun {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → γ} {Z : Ω → ℝ}
    (hW : Measurable W) (hZ : Measurable Z) (hInd : IndepFun W Z P) :
    condExpGiven W Z P =ᵐ[P] fun _ ↦ ∫ ω, Z ω ∂P := by
  rw [condExpGiven_def]
  exact condExp_indep_eq hZ.comap_le hW.comap_le (comap_measurable Z).stronglyMeasurable
    ((IndepFun_iff_Indep Z W P).mp hInd.symm)

private lemma condExp_var_of_indepFun {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → γ} {Z : Ω → ℝ}
    (hW : Measurable W) (hZ : Measurable Z) (hZ_mem : MemLp Z 2 P) (hInd : IndepFun W Z P) :
    Var[condExpGiven W Z P; P] = 0 ∧ ∫ ω, condVarGiven W Z P ω ∂P = Var[Z; P] := by
  have hce1 := condExpGiven_const_of_indepFun hW hZ hInd
  have hce2 := condExpGiven_const_of_indepFun hW (hZ.pow_const 2)
    (hInd.comp measurable_id (measurable_id.pow_const 2))
  have hcv := condVar_ae_eq_condExp_sq_sub_sq_condExp hW.comap_le hZ_mem
  rw [← condVarGiven_def] at hcv
  have hce1' : condExpGiven W Z P =ᵐ[P] fun _ ↦ ∫ ω, Z ω ∂P := hce1
  rw [condExpGiven_def] at hce1 hce2
  have hce2' : P[Z ^ 2 | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun _ ↦ ∫ ω, Z ω ^ 2 ∂P := hce2
  have hcv_const : condVarGiven W Z P =ᵐ[P] fun _ ↦ Var[Z; P] := by
    rw [variance_eq_sub hZ_mem]
    filter_upwards [hcv, hce1, hce2'] with ω hω h1 h2
    simp only [Pi.sub_apply, Pi.pow_apply] at hω ⊢
    rw [hω, h1, h2]
  exact ⟨by rw [variance_congr hce1', variance_const_fun],
    by rw [integral_congr_ae hcv_const, integral_const, probReal_univ, one_smul]⟩

private noncomputable def ceUnifIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasureCeUnifIcc : IsProbabilityMeasure ceUnifIcc :=
  ⟨by rw [ceUnifIcc, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private noncomputable def ceUnif2 : Measure (ℝ × ℝ) := ceUnifIcc.prod ceUnifIcc

private instance instIsProbabilityMeasureCeUnif2 : IsProbabilityMeasure ceUnif2 := by
  dsimp only [ceUnif2]; infer_instance

private lemma ceUnif2_eq_withDensity :
    ceUnif2 = (volume : Measure (ℝ × ℝ)).withDensity
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator 1) := by
  rw [ceUnif2, ceUnifIcc, Measure.prod_restrict, ← Measure.volume_eq_prod,
    withDensity_indicator (measurableSet_Icc.prod measurableSet_Icc) 1, withDensity_one]

private noncomputable def ceLift1 (r : ℝ) : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ r

private noncomputable def ceLiftProd (p : ℝ × ℝ) : ℝ × Euc 1 := (p.1, ceLift1 p.2)

private lemma measurable_ceLift1 : Measurable ceLift1 :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)

private lemma measurable_ceLiftProd : Measurable ceLiftProd :=
  measurable_fst.prodMk (measurable_ceLift1.comp measurable_snd)

private lemma measurePreserving_ceLift1 : MeasurePreserving ceLift1 volume volume := by
  have heq : ceLift1 =
      (@WithLp.toLp 2 (Fin 1 → ℝ)) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext r i; simp [ceLift1]
  rw [heq]
  exact (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma measurePreserving_ceLiftProd : MeasurePreserving ceLiftProd volume volume := by
  have heq : ceLiftProd = Prod.map id ceLift1 := rfl
  rw [heq, Measure.volume_eq_prod ℝ ℝ, Measure.volume_eq_prod ℝ (Euc 1)]
  exact (MeasurePreserving.id volume).prod measurePreserving_ceLift1

private lemma hasPDF_liftProd_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ × ℝ} (hX : Measurable X) (hmap : P.map X = ceUnif2) :
    HasPDF (ceLiftProd ∘ X) P volume := by
  have hind_m : Measurable
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)
  have : HasPDF X P volume :=
    hasPDF_of_map_eq_withDensity hX.aemeasurable _ hind_m.aemeasurable
      (hmap.trans ceUnif2_eq_withDensity)
  exact MeasureTheory.pdf.quasiMeasurePreserving_hasPDF' X
    measurePreserving_ceLiftProd.quasiMeasurePreserving

private instance instIsProbabilityMeasureThreePointCoordOne :
    IsProbabilityMeasure (threePointCoordMeasure 1) := by
  refine ⟨?_⟩
  rw [threePointCoordMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have h0 : (1 : ℝ) - 1 / (1 : ℝ) ^ 2 = 0 := by norm_num
  have h12 : (1 : ℝ) / (2 * (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
  rw [h0, h12, ENNReal.ofReal_zero, add_zero,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma threePointCoordOne_integral (g : Fin 3 → ℝ) :
    ∫ k, g k ∂threePointCoordMeasure 1 = (g 0 + g 1) / 2 := by
  have : IsFiniteMeasure
      (ENNReal.ofReal (1 / (2 * (1 : ℝ) ^ 2)) • Measure.dirac (0 : Fin 3)) :=
    ⟨by simp⟩
  have : IsFiniteMeasure
      (ENNReal.ofReal (1 / (2 * (1 : ℝ) ^ 2)) • Measure.dirac (1 : Fin 3)) :=
    ⟨by simp⟩
  have : IsFiniteMeasure
      (ENNReal.ofReal (1 - 1 / (1 : ℝ) ^ 2) • Measure.dirac (2 : Fin 3)) :=
    ⟨by simp⟩
  have : IsFiniteMeasure
      (ENNReal.ofReal (1 / (2 * (1 : ℝ) ^ 2)) • Measure.dirac (0 : Fin 3) +
        ENNReal.ofReal (1 / (2 * (1 : ℝ) ^ 2)) • Measure.dirac (1 : Fin 3)) := inferInstance
  rw [threePointCoordMeasure_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num; ring

private lemma threePointCoordOne_var (g : Fin 3 → ℝ) :
    Var[g; threePointCoordMeasure 1] = ((g 0 - g 1) / 2) ^ 2 := by
  rw [variance_eq_sub (MemLp.of_discrete (μ := threePointCoordMeasure 1))]
  simp only [Pi.pow_apply]
  rw [threePointCoordOne_integral (fun k ↦ g k ^ 2), threePointCoordOne_integral g]
  ring

private lemma threePointVal_one_sq_01 :
    threePointVal 1 1 = -threePointVal 1 0 ∧ threePointVal 1 0 ^ 2 = 1 := by
  have hbase := isRdmNoise_threePoint 1 le_rfl
  let e : (Fin 1 → Fin 3) ≃ᵐ Fin 3 := MeasurableEquiv.funUnique (Fin 1) (Fin 3)
  have he_mp : MeasurePreserving (⇑e) (threePointMeasure 1 1) (threePointCoordMeasure 1) := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ threePointCoordMeasure 1) 0
    rwa [← threePointMeasure_def 1 1] at hmp
  have hm1 : ∫ k, threePointVal 1 k ∂threePointCoordMeasure 1 = 0 := by
    have h0 := hbase.mean_zero 0
    have heq : (fun z : Fin 1 → Fin 3 ↦ threePointNoise 1 z 0) =
        fun z ↦ threePointVal 1 (e z) := by
      ext z; rw [threePointNoise_apply]; rfl
    have heq' := integral_map he_mp.measurable.aemeasurable
      (by
        rw [he_mp.map_eq]
        exact (Measurable.of_discrete : Measurable (threePointVal 1)).aestronglyMeasurable)
    rw [he_mp.map_eq] at heq'
    rw [heq, ← heq'] at h0
    exact h0
  have hm2 : ∫ k, threePointVal 1 k * threePointVal 1 k ∂threePointCoordMeasure 1 = 1 := by
    have h0 := hbase.cov_kronecker 0 0
    simp only [↓reduceIte] at h0
    have heq : (fun z : Fin 1 → Fin 3 ↦ threePointNoise 1 z 0 * threePointNoise 1 z 0) =
        fun z ↦ (fun k ↦ threePointVal 1 k * threePointVal 1 k) (e z) := by
      ext z; rw [threePointNoise_apply]; rfl
    have heq' := integral_map he_mp.measurable.aemeasurable
      (by
        rw [he_mp.map_eq]
        exact (Measurable.of_discrete :
          Measurable fun k : Fin 3 ↦ threePointVal 1 k * threePointVal 1 k).aestronglyMeasurable)
    rw [he_mp.map_eq] at heq'
    rw [heq, ← heq'] at h0
    exact h0
  rw [threePointCoordOne_integral] at hm1 hm2
  have h1 : threePointVal 1 1 = -threePointVal 1 0 := by linarith
  have h2 : threePointVal 1 0 ^ 2 = 1 := by rw [h1] at hm2; linarith
  exact ⟨h1, h2⟩

private lemma threePointCoordOne_ae_abs_eq_one :
    ∀ᵐ k ∂threePointCoordMeasure 1, |threePointVal 1 k| = 1 := by
  have hnull : threePointCoordMeasure 1 {2} = 0 := by
    rw [threePointCoordMeasure_def]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      smul_eq_mul]
    have h0 : (1 : ℝ) - 1 / (1 : ℝ) ^ 2 = 0 := by norm_num
    have h02 : ¬ (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := by decide
    have h12 : ¬ (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := by decide
    rw [h0, ENNReal.ofReal_zero, Set.indicator_of_notMem h02,
      Set.indicator_of_notMem h12]
    norm_num
  have hae : ∀ᵐ k ∂threePointCoordMeasure 1, k = 0 ∨ k = 1 := by
    rw [ae_iff]
    refine measure_mono_null (fun k hk ↦ ?_) hnull
    fin_cases k <;> simp at hk ⊢
  obtain ⟨h1, h2⟩ := threePointVal_one_sq_01
  have habs0 : |threePointVal 1 0| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, h2, Real.sqrt_one]
  have habs1 : |threePointVal 1 1| = 1 := by
    rw [h1, abs_neg, habs0]
  filter_upwards [hae] with k hk
  rcases hk with rfl | rfl <;> assumption

private lemma map_funUnique_symm_threePointCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Fin 3} (hf : Measurable f) (hmap : P.map f = threePointCoordMeasure 1) :
    P.map (fun ω (_ : Fin 1) ↦ f ω) = threePointMeasure 1 1 := by
  let e : (Fin 1 → Fin 3) ≃ᵐ Fin 3 := MeasurableEquiv.funUnique (Fin 1) (Fin 3)
  have he_mp : MeasurePreserving (⇑e) (threePointMeasure 1 1) (threePointCoordMeasure 1) := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ threePointCoordMeasure 1) 0
    rwa [← threePointMeasure_def 1 1] at hmp
  have hes_mp :
      MeasurePreserving (⇑e.symm) (threePointCoordMeasure 1) (threePointMeasure 1 1) :=
    he_mp.symm e
  have hcomp : (fun ω (_ : Fin 1) ↦ f ω) = (⇑e.symm) ∘ f := rfl
  rw [hcomp, ← Measure.map_map e.symm.measurable hf, hmap, hes_mp.map_eq]

private lemma isRdmNoise_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Fin 3} (hf : Measurable f)
    (hmap : P.map f = threePointCoordMeasure 1) :
    IsRdmNoise P (fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 (f ω)) := by
  let ψ : Ω → Fin 1 → Fin 3 := fun ω _ ↦ f ω
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun _ ↦ hf
  have hψ_map : P.map ψ = threePointMeasure 1 1 := map_funUnique_symm_threePointCoord hf hmap
  have hbase := isRdmNoise_threePoint 1 le_rfl
  have hξ_eq : (fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 (f ω)) =
      threePointNoise 1 ∘ ψ := by
    ext ω i
    symm
    change threePointNoise 1 (ψ ω) i = threePointVal 1 (f ω)
    rw [threePointNoise_apply]
  rw [hξ_eq]
  have hint_pull : ∀ {g : Euc 1 → ℝ}, Measurable g →
      Integrable (g ∘ threePointNoise 1) (threePointMeasure 1 1) →
      Integrable (fun ω ↦ g (threePointNoise 1 (ψ ω))) P := fun hg hi ↦
    (integrable_map_measure (hg.comp hbase.measurable_ξ).aestronglyMeasurable
      hψ.aemeasurable).mp (hψ_map.symm ▸ hi)
  have hint_eq : ∀ {g : Euc 1 → ℝ}, Measurable g →
      ∫ ω, g (threePointNoise 1 (ψ ω)) ∂P =
        ∫ z, g (threePointNoise 1 z) ∂threePointMeasure 1 1 := fun hg ↦ by
    have h1 := integral_map hψ.aemeasurable
      (by rw [hψ_map]; exact (hg.comp hbase.measurable_ξ).aestronglyMeasurable)
    rw [hψ_map] at h1
    exact h1.symm
  have hcoord : ∀ i : Fin 1, Measurable fun z : Euc 1 ↦ z i := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable
  refine ⟨inferInstance, hbase.measurable_ξ.comp hψ,
    fun i ↦ hint_pull (hcoord i) (hbase.integrable_coord i),
    fun i ↦ (hint_eq (hcoord i)).trans (hbase.mean_zero i),
    fun i j ↦ hint_pull ((hcoord i).mul (hcoord j)) (hbase.integrable_pair i j),
    fun i j ↦ (hint_eq ((hcoord i).mul (hcoord j))).trans (hbase.cov_kronecker i j),
    fun i j k ↦ hint_pull (((hcoord i).mul (hcoord j)).mul (hcoord k))
      (hbase.integrable_triple i j k),
    fun i j k ↦ (hint_eq (((hcoord i).mul (hcoord j)).mul (hcoord k))).trans
      (hbase.third_moment_zero i j k),
    fun i j k l ↦ hint_pull ((((hcoord i).mul (hcoord j)).mul (hcoord k)).mul (hcoord l)).norm
      (hbase.integrable_fourth i j k l)⟩

private noncomputable def ceMu : ℝ → Euc 1 → ℝ → Euc 1 := fun _ _ _ ↦ 0
private noncomputable def ceSigma : ℝ → Euc 1 → ℝ → Mat 1 1 :=
  fun _ _ _ ↦ Matrix.of fun _ _ ↦ 1
private noncomputable def ceF (c₀ : ℝ) : ℝ → Euc 1 → ℝ → ℝ := fun _ _ _ ↦ c₀
private noncomputable def ceH : ℝ := 1
private noncomputable def ceT : ℝ := 2
private noncomputable def ceVHat : ℝ → Euc 1 → ℝ := fun _ x ↦ x 0
private noncomputable def ceRho : ℝ → Euc 1 → Euc 1 := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1

private lemma ceResidual_eq (c₀ : ℝ) :
    (fun p : (ℝ × Euc 1) × Euc 1 ↦
      rdmResidual ceMu ceSigma (ceF c₀) ceH ceVHat p.1.1 p.1.2 p.2) =
      fun p ↦ p.2 0 - c₀ := by
  ext ⟨⟨t, x⟩, z⟩
  simp only [rdmResidual_apply, rdmShift_apply, ceMu, ceSigma, ceF, ceH, ceVHat, PiLp.add_apply,
    PiLp.zero_apply, toEuclideanLin_coord, Matrix.of_apply, smul_eq_mul, PiLp.smul_apply,
    Real.sqrt_one, one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    div_one, zero_add]
  ring

private lemma measurable_ceResidual (c₀ : ℝ) :
    Measurable fun p : (ℝ × Euc 1) × Euc 1 ↦
      rdmResidual ceMu ceSigma (ceF c₀) ceH ceVHat p.1.1 p.1.2 p.2 := by
  rw [ceResidual_eq]
  exact ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_snd).sub
    measurable_const

private noncomputable def ceThreePoint4 : Measure (Fin 4 → Fin 3) :=
  Measure.pi fun _ : Fin 4 ↦ threePointCoordMeasure 1
private instance instIsProbabilityMeasureCeThreePoint4 : IsProbabilityMeasure ceThreePoint4 := by
  dsimp only [ceThreePoint4]; infer_instance
private noncomputable def ceProbSt : Measure ((ℝ × ℝ) × (Fin 4 → Fin 3)) :=
  ceUnif2.prod ceThreePoint4
private instance instIsProbabilityMeasureCeProbSt : IsProbabilityMeasure ceProbSt := by
  dsimp only [ceProbSt]; infer_instance
private noncomputable def ceTSampSt : ℕ → ((ℝ × ℝ) × (Fin 4 → Fin 3)) → ℝ := fun _ ω ↦ ω.1.1
private noncomputable def ceXSampSt : ℕ → ((ℝ × ℝ) × (Fin 4 → Fin 3)) → Euc 1 :=
  fun _ ω ↦ ceLift1 ω.1.2
private noncomputable def ceXiSampSt : ℕ → ℕ → ((ℝ × ℝ) × (Fin 4 → Fin 3)) → Euc 1 :=
  fun m k ω ↦ WithLp.toLp 2 fun _ ↦
    if hmk : m + k < 4 then threePointVal 1 (ω.2 ⟨m + k, hmk⟩) else 0
private noncomputable def ceXiRefSt : ((ℝ × ℝ) × (Fin 4 → Fin 3)) → Euc 1 :=
  fun ω ↦ WithLp.toLp 2 fun _ ↦ threePointVal 1 (ω.2 0)

private lemma iIndepFun_strongRdm_st :
    iIndepFun (strongRdmSampleFamily ceTSampSt ceXSampSt ceXiSampSt 1 2) ceProbSt := by
  have hpi : iIndep (fun k : Fin 4 ↦ MeasurableSpace.comap (fun y : Fin 4 → Fin 3 ↦ y k)
      inferInstance) ceThreePoint4 :=
    (iIndepFun_pi (μ := fun _ : Fin 4 ↦ threePointCoordMeasure 1) fun _ ↦ aemeasurable_id).iIndep
  rw [iIndep_iff] at hpi
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  intro s f' hf'
  let ψ₃ : Fin 3 → (ℝ × Euc 1) ⊕ Euc 1 :=
    fun x ↦ Sum.inr (WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 x)
  let sR : Finset (Fin 4) := Finset.univ.filter fun k ↦ Sum.inr ((0 : Fin 1), k) ∈ s
  have hR_all : ∀ k : Fin 4, ∃ B : Set (Fin 4 → Fin 3),
      MeasurableSet[MeasurableSpace.comap (fun y : Fin 4 → Fin 3 ↦ y k) inferInstance] B ∧
        (Sum.inr ((0 : Fin 1), k) ∈ s → f' (Sum.inr (0, k)) = Set.univ ×ˢ B) := fun k ↦ by
    by_cases hk : Sum.inr ((0 : Fin 1), k) ∈ s
    · rcases hf' (Sum.inr (0, k)) hk with ⟨V, hV, hVeq⟩
      refine ⟨(fun y : Fin 4 → Fin 3 ↦ y k) ⁻¹' (ψ₃ ⁻¹' V),
        ⟨ψ₃ ⁻¹' V, hV.preimage Measurable.of_discrete, rfl⟩, fun _ ↦ ?_⟩
      rw [← hVeq]
      ext ⟨p, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      rw [strongRdmSampleFamily_inr]
      have h0k : (0 : Fin 1).1 + (⟨k.1, by omega⟩ : Fin (2 * 2)).1 < 4 := by
        simp only [Fin.val_zero, zero_add]; exact k.isLt
      simp only [ceXiSampSt, h0k, ↓reduceDIte, ψ₃]
      have hidx : (⟨(0 : Fin 1).1 + (⟨k.1, by omega⟩ : Fin (2 * 2)).1, h0k⟩ : Fin 4) = k :=
        Fin.ext (by simp)
      rw [hidx]
    · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ absurd h hk⟩
  choose B hBm hBeq using hR_all
  let emb : Fin 4 ↪ Fin 1 ⊕ (Fin 1 × Fin 4) :=
    ⟨fun k ↦ Sum.inr (0, k), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hR_inter : (⋂ k ∈ sR, f' (Sum.inr (0, k))) = Set.univ ×ˢ (⋂ k ∈ sR, B k) := by
    ext ⟨p, y⟩
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, true_and]
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · have := h k hk
      rw [hBeq k (Finset.mem_filter.mp hk).2] at this
      exact this.2
    · rw [hBeq k (Finset.mem_filter.mp hk).2]
      exact ⟨trivial, h k hk⟩
  have hR_prod : (∏ k ∈ sR, ceProbSt (f' (Sum.inr (0, k)))) =
      ∏ k ∈ sR, ceThreePoint4 (B k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [hBeq k (Finset.mem_filter.mp hk).2, ceProbSt, Measure.prod_prod, measure_univ, one_mul]
  have hpi_sR : ceThreePoint4 (⋂ k ∈ sR, B k) = ∏ k ∈ sR, ceThreePoint4 (B k) :=
    hpi sR fun k _ ↦ hBm k
  by_cases hL : Sum.inl (0 : Fin 1) ∈ s
  · rcases hf' (Sum.inl 0) hL with ⟨U, hU, hUeq⟩
    let φL : ℝ × ℝ → (ℝ × Euc 1) ⊕ Euc 1 := fun p ↦ Sum.inl (ceLiftProd p)
    let A : Set (ℝ × ℝ) := φL ⁻¹' U
    have hA_eq : f' (Sum.inl 0) = A ×ˢ Set.univ := by
      rw [← hUeq]
      ext ⟨p, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A, φL]
      rw [strongRdmSampleFamily_inl]
      rfl
    have hs_eq : s = insert (Sum.inl 0) (sR.image emb) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, sR, Finset.mem_filter, Finset.mem_univ,
        true_and, emb]
      rcases x with m | ⟨m, k⟩
      · have hm0 : m = 0 := Subsingleton.elim m 0; subst hm0
        refine ⟨fun _ ↦ Or.inl rfl, ?_⟩
        rintro (_ | ⟨k, _, h⟩)
        · exact hL
        · cases h
      · have hm0 : m = 0 := Subsingleton.elim m 0; subst hm0
        refine ⟨fun hx ↦ Or.inr ⟨k, hx, rfl⟩, ?_⟩
        rintro (h | ⟨k', hk', heq⟩)
        · cases h
        · have hk_eq := (Prod.mk.inj (Sum.inr.inj heq)).2; subst hk_eq; exact hk'
    have hnotmem : Sum.inl (0 : Fin 1) ∉ sR.image emb := by
      simp only [Finset.mem_image, emb, not_exists, not_and]
      intro k _ h; cases h
    have hinter_all : (⋂ i ∈ s, f' i) = A ×ˢ (⋂ k ∈ sR, B k) := by
      ext ⟨p, y⟩
      simp only [Set.mem_iInter, Set.mem_prod]
      constructor
      · intro h
        have h1 := h (Sum.inl 0) hL
        rw [hA_eq] at h1
        refine ⟨h1.1, fun k hk ↦ ?_⟩
        have h2 := h (Sum.inr (0, k)) (Finset.mem_filter.mp hk).2
        rw [hBeq k (Finset.mem_filter.mp hk).2] at h2
        exact h2.2
      · rintro ⟨hp, hy⟩ i hi
        have hi' := hs_eq ▸ hi
        rcases Finset.mem_insert.mp hi' with rfl | him
        · rw [hA_eq]; exact ⟨hp, trivial⟩
        · rcases Finset.mem_image.mp him with ⟨k, hk, rfl⟩
          change (p, y) ∈ f' (Sum.inr (0, k))
          rw [hBeq k (Finset.mem_filter.mp hk).2]; exact ⟨trivial, hy k hk⟩
    have hprod_all : (∏ i ∈ s, ceProbSt (f' i)) =
        ceUnif2 A * ∏ k ∈ sR, ceThreePoint4 (B k) := by
      calc (∏ i ∈ s, ceProbSt (f' i))
          = ∏ i ∈ insert (Sum.inl 0) (sR.image emb), ceProbSt (f' i) := by rw [hs_eq]
        _ = ceProbSt (f' (Sum.inl 0)) * ∏ i ∈ sR.image emb, ceProbSt (f' i) :=
            Finset.prod_insert hnotmem
        _ = (ceUnif2 A * ceThreePoint4 Set.univ) * ∏ k ∈ sR, ceProbSt (f' (emb k)) := by
            rw [hA_eq, ceProbSt, Measure.prod_prod,
              Finset.prod_image (fun _ _ _ _ h ↦ emb.injective h)]
        _ = ceUnif2 A * ∏ k ∈ sR, ceThreePoint4 (B k) := by
            rw [measure_univ, mul_one]; exact congrArg (ceUnif2 A * ·) hR_prod
    have hLhs : ceProbSt (⋂ i ∈ s, f' i) = ceUnif2 A * ∏ k ∈ sR, ceThreePoint4 (B k) := by
      rw [hinter_all, ceProbSt, Measure.prod_prod, hpi_sR]
    exact hLhs.trans hprod_all.symm
  · have hs_eq : s = sR.image emb := by
      ext x
      simp only [Finset.mem_image, sR, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      rcases x with m | ⟨m, k⟩
      · have hm0 : m = 0 := Subsingleton.elim m 0; subst hm0
        exact ⟨fun h ↦ absurd h hL, fun ⟨_, _, h⟩ ↦ by cases h⟩
      · have hm0 : m = 0 := Subsingleton.elim m 0; subst hm0
        refine ⟨fun hx ↦ ⟨k, hx, rfl⟩, fun ⟨k', hk', heq⟩ ↦ ?_⟩
        have hk_eq := (Prod.mk.inj (Sum.inr.inj heq)).2; subst hk_eq; exact hk'
    have hinter_all : (⋂ i ∈ s, f' i) = Set.univ ×ˢ (⋂ k ∈ sR, B k) := by
      ext ⟨p, y⟩
      simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, true_and]
      constructor
      · intro h k hk
        have h2 := h (Sum.inr (0, k)) (Finset.mem_filter.mp hk).2
        rw [hBeq k (Finset.mem_filter.mp hk).2] at h2
        exact h2.2
      · intro hy i hi
        have hi' := hs_eq ▸ hi
        rcases Finset.mem_image.mp hi' with ⟨k, hk, rfl⟩
        change (p, y) ∈ f' (Sum.inr (0, k))
        rw [hBeq k (Finset.mem_filter.mp hk).2]; exact ⟨trivial, hy k hk⟩
    have hprod_all : (∏ i ∈ s, ceProbSt (f' i)) = ∏ k ∈ sR, ceThreePoint4 (B k) := by
      calc (∏ i ∈ s, ceProbSt (f' i))
          = ∏ i ∈ sR.image emb, ceProbSt (f' i) := by rw [hs_eq]
        _ = ∏ k ∈ sR, ceProbSt (f' (emb k)) :=
            Finset.prod_image (fun _ _ _ _ h ↦ emb.injective h)
        _ = ∏ k ∈ sR, ceThreePoint4 (B k) := hR_prod
    have hLhs : ceProbSt (⋂ i ∈ s, f' i) = ∏ k ∈ sR, ceThreePoint4 (B k) := by
      rw [hinter_all, ceProbSt, Measure.prod_prod, measure_univ, one_mul, hpi_sR]
    exact hLhs.trans hprod_all.symm

/-- Discrepancy 2 counterexample (Eq. (165) / Eq. (166)):
on the product probability space `ceUnif2 × (Fin 4 → Fin 3)` with `(t_1, x_1)` uniformly
distributed with Lebesgue density on `[0, 1] × [0, 1]` (`T = 2, h = 1`), symmetric two-point
`IsRdmNoise` noise `ξ ∈ {±1}` (`threePointMeasure 1 1`), `M = 1`, `K = 2`, `vHat(t, x) = x 0`,
and `f = -1` (giving `R_{1, k} ∈ {0, 2}` equally likely with `\mu = 1, \sigma^2 = 1`), all
standing assumptions hold; the true variance of `\hat{L}_{\mathrm{rdm}}(\hat{v})` is `5 / 4`,
whereas `(1 / M)(C_1 + C_2 / K^2)` equals `3 / 4 ≠ 5 / 4`. -/
theorem not_eq_VarLrdm_final_literal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : ℝ → Euc 1 → ℝ → Euc 1) (σ : ℝ → Euc 1 → ℝ → Mat 1 1)
      (f : ℝ → Euc 1 → ℝ → ℝ) (h T : ℝ) (vHat : ℝ → Euc 1 → ℝ)
      (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc 1)
      (ξSamp : ℕ → ℕ → Ω → Euc 1) (ξRef : Ω → Euc 1),
      0 < h ∧ h < T ∧ 0 < T - h ∧
      (∀ m < 1, Measurable (tSamp m)) ∧ (∀ m < 1, Measurable (xSamp m)) ∧
      (∀ m < 1, ∀ k < 2 * 2, Measurable (ξSamp m k)) ∧ Measurable ξRef ∧
      IsRdmNoise P ξRef ∧
      (Measurable fun p : (ℝ × Euc 1) × Euc 1 ↦ rdmResidual μ σ f h vHat p.1.1 p.1.2 p.2) ∧
      iIndepFun (strongRdmSampleFamily tSamp xSamp ξSamp 1 2) P ∧
      (∀ m < 1, IdentDistrib (fun ω ↦ (tSamp m ω, xSamp m ω))
        (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P P) ∧
      (∀ m < 1, ∀ k < 2 * 2, IdentDistrib (ξSamp m k) ξRef P P) ∧
      HasPDF (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P volume ∧
      (∀ᵐ ω ∂P, tSamp 0 ω ∈ Set.Icc 0 (T - h)) ∧
      MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P ∧
      Var[strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp 1 2; P] = (5 / 4 : ℝ) ∧
      (let W₀ : Ω → ℝ × Euc 1 := fun ω ↦ (tSamp 0 ω, xSamp 0 ω)
       let R₀₀ : Ω → ℝ := fun ω ↦
         rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)
       let R₀₁ : Ω → ℝ := fun ω ↦
         rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 1 ω)
       let C₁ : ℝ := Var[condExpGiven W₀ (fun ω ↦ R₀₀ ω * R₀₁ ω) P; P]
       let C₂ : ℝ := ∫ ω, condVarGiven W₀ (fun ω ↦ R₀₀ ω * R₀₁ ω) P ω ∂P
       (1 / (1 : ℝ)) * (C₁ + C₂ / (2 : ℝ) ^ 2) = (3 / 4 : ℝ) ∧
         Var[strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp 1 2; P] ≠
           (1 / (1 : ℝ)) * (C₁ + C₂ / (2 : ℝ) ^ 2)) := by
  have hT : ∀ m < 1, Measurable (ceTSampSt m) := fun _ _ ↦ measurable_fst.comp measurable_fst
  have hX : ∀ m < 1, Measurable (ceXSampSt m) := fun _ _ ↦
    measurable_ceLift1.comp (measurable_snd.comp measurable_fst)
  have hξ : ∀ m < 1, ∀ k < 2 * 2, Measurable (ceXiSampSt m k) := fun m hm k hk ↦ by
    have hmk : m + k < 4 := by omega
    have h_eq : ceXiSampSt m k = fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        threePointVal 1 (ω.2 ⟨m + k, hmk⟩) := by
      ext ω i; simp only [ceXiSampSt, hmk, ↓reduceDIte]
    rw [h_eq]
    exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun _ ↦
      Measurable.of_discrete.comp
        ((measurable_pi_apply (⟨m + k, hmk⟩ : Fin 4)).comp measurable_snd))
  have hξRef : Measurable ceXiRefSt :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun _ ↦
      Measurable.of_discrete.comp ((measurable_pi_apply 0).comp measurable_snd))
  have hmp_coord : ∀ k : Fin 4, MeasurePreserving (fun ω : (ℝ × ℝ) × (Fin 4 → Fin 3) ↦ ω.2 k)
      ceProbSt (threePointCoordMeasure 1) := fun k ↦
    (measurePreserving_eval (fun _ : Fin 4 ↦ threePointCoordMeasure 1) k).comp
      measurePreserving_snd
  have hRdm : IsRdmNoise ceProbSt ceXiRefSt :=
    isRdmNoise_of_map (hmp_coord 0).measurable (hmp_coord 0).map_eq
  have hR := measurable_ceResidual (-1)
  have hIndep := iIndepFun_strongRdm_st
  have hIdTX : ∀ m < 1, IdentDistrib (fun ω ↦ (ceTSampSt m ω, ceXSampSt m ω))
      (fun ω ↦ (ceTSampSt 0 ω, ceXSampSt 0 ω)) ceProbSt ceProbSt := fun m hm ↦ by
    have hm0 : m = 0 := by omega
    subst hm0
    exact IdentDistrib.refl ((hT 0 (by omega)).prodMk (hX 0 (by omega))).aemeasurable
  have hIdξ : ∀ m < 1, ∀ k < 2 * 2,
      IdentDistrib (ceXiSampSt m k) ceXiRefSt ceProbSt ceProbSt := fun m hm k hk ↦ by
    have hm0 : m = 0 := by omega
    subst hm0
    have hmk : 0 + k < 4 := by omega
    have hg : Measurable fun x : Fin 3 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 x :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete)
    have h1 : ceXiSampSt 0 k =
        (fun x : Fin 3 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 x) ∘
          (fun ω ↦ ω.2 ⟨0 + k, hmk⟩) := by
      ext ω i
      simp only [ceXiSampSt, Function.comp_apply, hmk, ↓reduceDIte]
    have h0 : ceXiRefSt =
        (fun x : Fin 3 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 x) ∘
          (fun ω ↦ ω.2 0) := rfl
    have hid_coord : IdentDistrib (fun ω ↦ ω.2 ⟨0 + k, hmk⟩) (fun ω ↦ ω.2 0)
        ceProbSt ceProbSt :=
      ⟨(hmp_coord ⟨0 + k, hmk⟩).measurable.aemeasurable, (hmp_coord 0).measurable.aemeasurable,
        (hmp_coord ⟨0 + k, hmk⟩).map_eq.trans (hmp_coord 0).map_eq.symm⟩
    rw [h1, h0]
    exact hid_coord.comp hg
  have hPDF : HasPDF (fun ω ↦ (ceTSampSt 0 ω, ceXSampSt 0 ω)) ceProbSt volume := by
    have heq : (fun ω ↦ (ceTSampSt 0 ω, ceXSampSt 0 ω)) = ceLiftProd ∘ Prod.fst := rfl
    rw [heq]
    exact hasPDF_liftProd_of_map_eq measurable_fst measurePreserving_fst.map_eq
  have hSupp : ∀ᵐ ω ∂ceProbSt, ceTSampSt 0 ω ∈ Set.Icc 0 (ceT - ceH) := by
    have hmp_t : MeasurePreserving (ceTSampSt 0) ceProbSt ceUnifIcc :=
      measurePreserving_fst.comp measurePreserving_fst
    have hae : ∀ᵐ t ∂ceProbSt.map (ceTSampSt 0), t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hmp_t.map_eq, ceUnifIcc]
      exact ae_restrict_mem measurableSet_Icc
    have hTh : ceT - ceH = 1 := by norm_num [ceT, ceH]
    rw [hTh]
    exact ae_of_ae_map hmp_t.measurable.aemeasurable hae
  have hRes_eval : ∀ (m k : ℕ) (hmk : m + k < 4) (ω : (ℝ × ℝ) × (Fin 4 → Fin 3)),
      rdmResidual ceMu ceSigma (ceF (-1)) ceH ceVHat
        (ceTSampSt m ω) (ceXSampSt m ω) (ceXiSampSt m k ω) =
        threePointVal 1 (ω.2 ⟨m + k, hmk⟩) + 1 := fun m k hmk ω ↦ by
    have h := congrFun (ceResidual_eq (-1))
      ((ceTSampSt m ω, ceXSampSt m ω), ceXiSampSt m k ω)
    dsimp only at h
    rw [h]
    simp only [ceXiSampSt, hmk, ↓reduceDIte]
    ring
  have hae_tp : ∀ k : Fin 4, ∀ᵐ ω ∂ceProbSt, |threePointVal 1 (ω.2 k)| = 1 := fun k ↦ by
    have h1 := ae_of_ae_map (hmp_coord k).measurable.aemeasurable
      (by rw [(hmp_coord k).map_eq]; exact threePointCoordOne_ae_abs_eq_one)
    exact h1
  have hMem4 : MemLp (fun ω ↦ rdmResidual ceMu ceSigma (ceF (-1)) ceH ceVHat
      (ceTSampSt 0 ω) (ceXSampSt 0 ω) (ceXiSampSt 0 0 ω)) 4 ceProbSt := by
    refine MemLp.of_bound
      ((Measurable.of_discrete.comp (hmp_coord 0).measurable).add measurable_const
        |>.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun ω ↦
          (hRes_eval 0 0 (by omega) ω).symm))
      2 ?_
    filter_upwards [hae_tp 0] with ω hω
    rw [hRes_eval 0 0 (by omega) ω, Real.norm_eq_abs]
    calc |threePointVal 1 (ω.2 0) + 1|
        ≤ |threePointVal 1 (ω.2 0)| + |1| := abs_add_le _ _
      _ = 2 := by rw [hω]; norm_num
  have hRes_ref : ∀ ω₀ : (ℝ × ℝ) × (Fin 4 → Fin 3),
      (fun ω' : (ℝ × ℝ) × (Fin 4 → Fin 3) ↦
        rdmResidual ceMu ceSigma (ceF (-1)) ceH ceVHat
          (ceTSampSt 0 ω₀) (ceXSampSt 0 ω₀) (ceXiRefSt ω')) =
        fun ω' ↦ threePointVal 1 (ω'.2 0) + 1 := fun ω₀ ↦ by
    ext ω'
    have h := congrFun (ceResidual_eq (-1))
      ((ceTSampSt 0 ω₀, ceXSampSt 0 ω₀), ceXiRefSt ω')
    dsimp only at h
    rw [h]
    simp only [ceXiRefSt]
    ring
  obtain ⟨htp1, htp2⟩ := threePointVal_one_sq_01
  have hVar_true : Var[strongMiniBatchRdmLoss ceMu ceSigma (ceF (-1)) ceH ceVHat
      ceTSampSt ceXSampSt ceXiSampSt 1 2; ceProbSt] = (5 / 4 : ℝ) := by
    rw [strongMiniBatchRdmLoss_variance_eq hT hX hξ hξRef hR hIndep hIdTX hIdξ (by omega)
      (by omega) hMem4]
    have hm1 : ∀ ω, residualCondMean ceProbSt ceXiRefSt ceMu ceSigma (ceF (-1)) ceH ceVHat
        (ceTSampSt 0 ω) (ceXSampSt 0 ω) = 1 := fun ω ↦ by
      rw [residualCondMean_apply, hRes_ref ω]
      have hg : Measurable fun k : Fin 3 ↦ threePointVal 1 k + 1 := Measurable.of_discrete
      have heq := integral_map (hmp_coord 0).measurable.aemeasurable
        (by rw [(hmp_coord 0).map_eq]; exact hg.aestronglyMeasurable)
      rw [(hmp_coord 0).map_eq] at heq
      rw [← heq, threePointCoordOne_integral, htp1]
      ring
    have hv1 : ∀ ω, residualCondVar ceProbSt ceXiRefSt ceMu ceSigma (ceF (-1)) ceH ceVHat
        (ceTSampSt 0 ω) (ceXSampSt 0 ω) = 1 := fun ω ↦ by
      rw [residualCondVar_apply, hRes_ref ω]
      have hvf := (hmp_coord 0).variance_fun_comp
        (f := fun k : Fin 3 ↦ threePointVal 1 k + 1) Measurable.of_discrete.aemeasurable
      rw [hvf, threePointCoordOne_var, htp1]
      have hsq : ((threePointVal 1 0 + 1 - (-threePointVal 1 0 + 1)) / 2) ^ 2 =
          threePointVal 1 0 ^ 2 := by ring
      rw [hsq, htp2]
    simp only [hm1, hv1, one_pow, mul_one, integral_const, probReal_univ, smul_eq_mul,
      variance_const_fun]
    norm_num
  refine ⟨(ℝ × ℝ) × (Fin 4 → Fin 3), inferInstance, ceProbSt, inferInstance, ceMu, ceSigma,
    ceF (-1), ceH, ceT, ceVHat, ceTSampSt, ceXSampSt, ceXiSampSt, ceXiRefSt,
    by norm_num [ceH], by norm_num [ceH, ceT], by norm_num [ceH, ceT],
    hT, hX, hξ, hξRef, hRdm, hR, hIndep, hIdTX, hIdξ, hPDF, hSupp, hMem4, hVar_true, ?_⟩
  dsimp only
  let W₀ : (ℝ × ℝ) × (Fin 4 → Fin 3) → ℝ × Euc 1 := fun ω ↦ (ceTSampSt 0 ω, ceXSampSt 0 ω)
  let Z : (ℝ × ℝ) × (Fin 4 → Fin 3) → ℝ := fun ω ↦
    rdmResidual ceMu ceSigma (ceF (-1)) ceH ceVHat (ceTSampSt 0 ω) (ceXSampSt 0 ω)
      (ceXiSampSt 0 0 ω) *
    rdmResidual ceMu ceSigma (ceF (-1)) ceH ceVHat (ceTSampSt 0 ω) (ceXSampSt 0 ω)
      (ceXiSampSt 0 1 ω)
  have hW₀_m : Measurable W₀ := (hT 0 (by omega)).prodMk (hX 0 (by omega))
  have hZ_eq : Z = fun ω ↦
      (threePointVal 1 (ω.2 0) + 1) * (threePointVal 1 (ω.2 1) + 1) := by
    ext ω
    dsimp only [Z]
    rw [hRes_eval 0 0 (by omega) ω, hRes_eval 0 1 (by omega) ω]
    rfl
  have hZ_m : Measurable Z := by
    rw [hZ_eq]
    exact (Measurable.of_discrete (f := fun y : Fin 4 → Fin 3 ↦
      (threePointVal 1 (y 0) + 1) * (threePointVal 1 (y 1) + 1))).comp measurable_snd
  have hZ_mem : MemLp Z 2 ceProbSt := by
    refine MemLp.of_bound hZ_m.aestronglyMeasurable 4 ?_
    filter_upwards [hae_tp 0, hae_tp 1] with ω h0 h1
    rw [congrFun hZ_eq ω, Real.norm_eq_abs, abs_mul]
    have hb0 : |threePointVal 1 (ω.2 0) + 1| ≤ 2 := by
      calc |threePointVal 1 (ω.2 0) + 1|
          ≤ |threePointVal 1 (ω.2 0)| + |1| := abs_add_le _ _
        _ = 2 := by rw [h0]; norm_num
    have hb1 : |threePointVal 1 (ω.2 1) + 1| ≤ 2 := by
      calc |threePointVal 1 (ω.2 1) + 1|
          ≤ |threePointVal 1 (ω.2 1)| + |1| := abs_add_le _ _
        _ = 2 := by rw [h1]; norm_num
    nlinarith [abs_nonneg (threePointVal 1 (ω.2 0) + 1),
      abs_nonneg (threePointVal 1 (ω.2 1) + 1)]
  have hInd_WZ : IndepFun W₀ Z ceProbSt := by
    have hW_comp : W₀ = ceLiftProd ∘ Prod.fst := rfl
    have hZ_comp : Z =
        (fun y : Fin 4 → Fin 3 ↦
          (threePointVal 1 (y 0) + 1) * (threePointVal 1 (y 1) + 1)) ∘ Prod.snd := by
      ext ω; exact congrFun hZ_eq ω
    rw [hW_comp, hZ_comp]
    exact (indepFun_fst_snd_prod ceUnif2 ceThreePoint4).comp measurable_ceLiftProd
      Measurable.of_discrete
  obtain ⟨hC1, hC2⟩ := condExp_var_of_indepFun hW₀_m hZ_m hZ_mem hInd_WZ
  have hVarZ : Var[Z; ceProbSt] = 3 := by
    let g₀ : Fin 3 → ℝ := fun k ↦ threePointVal 1 k + 1
    let φZ : (Fin 4 → Fin 3) → ℝ := fun y ↦ g₀ (y 0) * g₀ (y 1)
    have hZ_snd : Z = fun ω ↦ φZ (Prod.snd ω) := funext fun ω ↦ congrFun hZ_eq ω
    have hmp_snd : MeasurePreserving (Prod.snd : (ℝ × ℝ) × (Fin 4 → Fin 3) → Fin 4 → Fin 3)
        ceProbSt ceThreePoint4 := measurePreserving_snd
    have hvfZ := hmp_snd.variance_fun_comp (f := φZ)
      (Measurable.of_discrete : Measurable φZ).aemeasurable
    rw [hZ_snd, hvfZ]
    have hpi : iIndepFun (fun (k : Fin 4) (y : Fin 4 → Fin 3) ↦ y k) ceThreePoint4 :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hg0 : Measurable g₀ := Measurable.of_discrete
    have h01_ind : IndepFun (fun y : Fin 4 → Fin 3 ↦ g₀ (y 0))
        (fun y : Fin 4 → Fin 3 ↦ g₀ (y 1)) ceThreePoint4 :=
      (hpi.indepFun (by decide : (0 : Fin 4) ≠ 1)).comp hg0 hg0
    have h01_sq_ind : IndepFun (fun y : Fin 4 → Fin 3 ↦ (g₀ (y 0)) ^ 2)
        (fun y : Fin 4 → Fin 3 ↦ (g₀ (y 1)) ^ 2) ceThreePoint4 :=
      h01_ind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hmp_e : ∀ k : Fin 4,
        MeasurePreserving (fun y : Fin 4 → Fin 3 ↦ y k) ceThreePoint4
          (threePointCoordMeasure 1) := fun k ↦
      measurePreserving_eval (fun _ : Fin 4 ↦ threePointCoordMeasure 1) k
    have hm1 : ∀ k : Fin 4, ∫ y, g₀ (y k) ∂ceThreePoint4 = 1 := fun k ↦ by
      have heq := integral_map (hmp_e k).measurable.aemeasurable
        (by rw [(hmp_e k).map_eq]; exact hg0.aestronglyMeasurable)
      rw [(hmp_e k).map_eq] at heq
      rw [← heq, threePointCoordOne_integral]
      simp only [g₀]; rw [htp1]; ring
    have hm2 : ∀ k : Fin 4, ∫ y, (g₀ (y k)) ^ 2 ∂ceThreePoint4 = 2 := fun k ↦ by
      have hg2 : Measurable fun x : Fin 3 ↦ g₀ x ^ 2 := Measurable.of_discrete
      have heq := integral_map (hmp_e k).measurable.aemeasurable
        (by rw [(hmp_e k).map_eq]; exact hg2.aestronglyMeasurable)
      rw [(hmp_e k).map_eq] at heq
      rw [← heq, threePointCoordOne_integral]
      simp only [g₀]; rw [htp1]
      linear_combination htp2
    have hae_tp3 : ∀ k : Fin 4, ∀ᵐ y ∂ceThreePoint4, |threePointVal 1 (y k)| = 1 := fun k ↦
      ae_of_ae_map (hmp_e k).measurable.aemeasurable
        (by rw [(hmp_e k).map_eq]; exact threePointCoordOne_ae_abs_eq_one)
    have hφ_mem : MemLp φZ 2 ceThreePoint4 := by
      refine MemLp.of_bound (Measurable.of_discrete : Measurable φZ).aestronglyMeasurable 4 ?_
      filter_upwards [hae_tp3 0, hae_tp3 1] with y hy0 hy1
      simp only [φZ, Real.norm_eq_abs, abs_mul, g₀]
      have hb0 : |threePointVal 1 (y 0) + 1| ≤ 2 := by
        calc |threePointVal 1 (y 0) + 1|
            ≤ |threePointVal 1 (y 0)| + |1| := abs_add_le _ _
          _ = 2 := by rw [hy0]; norm_num
      have hb1 : |threePointVal 1 (y 1) + 1| ≤ 2 := by
        calc |threePointVal 1 (y 1) + 1|
            ≤ |threePointVal 1 (y 1)| + |1| := abs_add_le _ _
          _ = 2 := by rw [hy1]; norm_num
      nlinarith [abs_nonneg (threePointVal 1 (y 0) + 1),
        abs_nonneg (threePointVal 1 (y 1) + 1)]
    rw [variance_eq_sub hφ_mem]
    have hint1 : ∫ y, φZ y ∂ceThreePoint4 = 1 := by
      change ∫ y, g₀ (y 0) * g₀ (y 1) ∂ceThreePoint4 = 1
      rw [h01_ind.integral_fun_mul_eq_mul_integral
        (Measurable.of_discrete : Measurable fun y : Fin 4 → Fin 3 ↦ g₀ (y 0)).aestronglyMeasurable
        (Measurable.of_discrete : Measurable fun y : Fin 4 → Fin 3 ↦ g₀ (y 1)).aestronglyMeasurable,
        hm1 0, hm1 1, mul_one]
    have hint2 : ∫ y, (φZ y) ^ 2 ∂ceThreePoint4 = 4 := by
      change ∫ y, (g₀ (y 0) * g₀ (y 1)) ^ 2 ∂ceThreePoint4 = 4
      simp_rw [mul_pow]
      have hsq0 : Measurable fun y : Fin 4 → Fin 3 ↦ g₀ (y 0) ^ 2 := Measurable.of_discrete
      have hsq1 : Measurable fun y : Fin 4 → Fin 3 ↦ g₀ (y 1) ^ 2 := Measurable.of_discrete
      rw [h01_sq_ind.integral_fun_mul_eq_mul_integral
        hsq0.aestronglyMeasurable hsq1.aestronglyMeasurable, hm2 0, hm2 1]; norm_num
    simp only [Pi.pow_apply]; rw [hint2, hint1]; norm_num
  rw [hVar_true]
  change (1 / (1 : ℝ)) * (Var[condExpGiven W₀ Z ceProbSt; ceProbSt] +
    (∫ ω, condVarGiven W₀ Z ceProbSt ω ∂ceProbSt) / (2 : ℝ) ^ 2) = 3 / 4 ∧ _
  rw [hC1, hC2, hVarZ]
  constructor <;> norm_num

private noncomputable def ceBlock : Measure ((ℝ × ℝ) × Fin 3) :=
  ceUnif2.prod (threePointCoordMeasure 1)

private instance instIsProbabilityMeasureCeBlock : IsProbabilityMeasure ceBlock := by
  dsimp only [ceBlock]; infer_instance

private noncomputable def ceProbMm : Measure (Fin 4 → (ℝ × ℝ) × Fin 3) :=
  Measure.pi fun _ : Fin 4 ↦ ceBlock

private instance instIsProbabilityMeasureCeProbMm : IsProbabilityMeasure ceProbMm := by
  dsimp only [ceProbMm]; infer_instance

private noncomputable def ceTSampMm : ℕ → (Fin 4 → (ℝ × ℝ) × Fin 3) → ℝ :=
  fun m ω ↦ (ω ⟨m % 4, Nat.mod_lt _ (by decide)⟩).1.1

private noncomputable def ceXSampMm : ℕ → (Fin 4 → (ℝ × ℝ) × Fin 3) → Euc 1 :=
  fun m ω ↦ ceLift1 (ω ⟨m % 4, Nat.mod_lt _ (by decide)⟩).1.2

private noncomputable def ceXiSampMm : ℕ → ℕ → (Fin 4 → (ℝ × ℝ) × Fin 3) → Euc 1 :=
  fun m _ ω ↦ WithLp.toLp 2 fun _ ↦
    threePointVal 1 (ω ⟨m % 4, Nat.mod_lt _ (by decide)⟩).2

private noncomputable def ceXiRefMm : (Fin 4 → (ℝ × ℝ) × Fin 3) → Euc 1 :=
  fun ω ↦ WithLp.toLp 2 fun _ ↦ threePointVal 1 (ω 0).2

private lemma ce_minimax_prod (c₀ : ℝ) :
    (Measurable fun p : (ℝ × Euc 1) × Euc 1 ↦
      rdmResidual ceMu ceSigma (ceF c₀) ceH ceVHat p.1.1 p.1.2 p.2) ∧
      MemLp (minimaxSampleVec ceMu ceSigma (ceF c₀) ceH ceVHat ceRho
        ceTSampMm ceXSampMm ceXiSampMm 0) 2 ceProbMm ∧
      Var[minimaxMiniBatchSqEstimator ceMu ceSigma (ceF c₀) ceH ceVHat ceRho
        ceTSampMm ceXSampMm ceXiSampMm 1 2; ceProbMm] =
        (2 * (-c₀) ^ 2 * 1) / 2 + 1 ^ 2 / 4 ∧
      (1 / ((1 : ℝ) * (2 : ℝ))) * Var[fun ω ↦ ‖ceRho (ceTSampMm 0 ω) (ceXSampMm 0 ω)‖ ^ 2 *
        (rdmResidual ceMu ceSigma (ceF c₀) ceH ceVHat (ceTSampMm 0 ω) (ceXSampMm 0 ω)
          (ceXiSampMm 0 0 ω)) ^ 2; ceProbMm] =
        2 * c₀ ^ 2 := by
  have hT : ∀ m < 2 * (1 * 2), Measurable (ceTSampMm m) := fun m _ ↦
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply _))
  have hX : ∀ m < 2 * (1 * 2), Measurable (ceXSampMm m) := fun m _ ↦
    measurable_ceLift1.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _)))
  have hξ : ∀ m < 2 * (1 * 2), Measurable (ceXiSampMm m 0) := fun m _ ↦
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun _ ↦
      Measurable.of_discrete.comp (measurable_snd.comp (measurable_pi_apply _)))
  have hR := measurable_ceResidual c₀
  have hρ : Measurable fun p : ℝ × Euc 1 ↦ ceRho p.1 p.2 := measurable_const
  let φ : (ℝ × ℝ) × Fin 3 → (ℝ × Euc 1) × Euc 1 := fun b ↦
    (ceLiftProd b.1, WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 b.2)
  have hφ : Measurable φ :=
    (measurable_ceLiftProd.comp measurable_fst).prodMk
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete.comp measurable_snd))
  have hIndep :
      iIndepFun (minimaxSampleFamily ceTSampMm ceXSampMm ceXiSampMm 1 2) ceProbMm := by
    have hpi : iIndepFun (fun (m : Fin 4) (ω : Fin 4 → (ℝ × ℝ) × Fin 3) ↦ ω m) ceProbMm :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    convert hpi.comp (fun _ ↦ φ) (fun _ ↦ hφ) using 1
    funext m ω
    rw [minimaxSampleFamily_apply]
    have hm4 : (⟨m.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = m :=
      Fin.ext (Nat.mod_eq_of_lt m.2)
    simp only [ceTSampMm, ceXSampMm, ceXiSampMm, Function.comp_apply, φ, ceLiftProd, hm4]
  have hId : ∀ m < 2 * (1 * 2),
      IdentDistrib (fun ω ↦ ((ceTSampMm m ω, ceXSampMm m ω), ceXiSampMm m 0 ω))
        (fun ω ↦ ((ceTSampMm 0 ω, ceXSampMm 0 ω), ceXiSampMm 0 0 ω)) ceProbMm ceProbMm := by
    intro m hm
    have h1 : (fun ω ↦ ((ceTSampMm m ω, ceXSampMm m ω), ceXiSampMm m 0 ω)) =
        φ ∘ (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ ω ⟨m % 4, Nat.mod_lt _ (by decide)⟩) := rfl
    have h0 : (fun ω ↦ ((ceTSampMm 0 ω, ceXSampMm 0 ω), ceXiSampMm 0 0 ω)) =
        φ ∘ (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ ω 0) := rfl
    have hid_coord : IdentDistrib
        (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ ω ⟨m % 4, Nat.mod_lt _ (by decide)⟩)
        (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ ω 0) ceProbMm ceProbMm :=
      ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, by
        dsimp only [ceProbMm]
        rw [(measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) _).map_eq,
          (measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) 0).map_eq]⟩
    rw [h1, h0]
    exact hid_coord.comp hφ
  have hU0_eq : (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦
      minimaxSampleVec ceMu ceSigma (ceF c₀) ceH ceVHat ceRho
        ceTSampMm ceXSampMm ceXiSampMm 0 ω 0) =
      fun ω ↦ threePointVal 1 (ω 0).2 - c₀ := by
    ext ω
    rw [minimaxSampleVec_apply, PiLp.smul_apply, smul_eq_mul]
    have hres := congrFun (ceResidual_eq c₀)
      ((ceTSampMm 0 ω, ceXSampMm 0 ω), ceXiSampMm 0 0 ω)
    dsimp only at hres
    rw [hres]
    simp [ceRho, ceXiSampMm]
  have hmp_fin : MeasurePreserving (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ (ω 0).2)
      ceProbMm (threePointCoordMeasure 1) :=
    measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) 0)
  have hMem2 : MemLp
      (minimaxSampleVec ceMu ceSigma (ceF c₀) ceH ceVHat ceRho
        ceTSampMm ceXSampMm ceXiSampMm 0) 2 ceProbMm := by
    have hU0_m : Measurable
        (minimaxSampleVec ceMu ceSigma (ceF c₀) ceH ceVHat ceRho
          ceTSampMm ceXSampMm ceXiSampMm 0) := by
      rw [minimaxSampleVec_def]
      exact (hR.comp (((hT 0 (by omega)).prodMk (hX 0 (by omega))).prodMk (hξ 0 (by omega)))).smul
        (hρ.comp ((hT 0 (by omega)).prodMk (hX 0 (by omega))))
    have hae_tp : ∀ᵐ ω ∂ceProbMm, |threePointVal 1 (ω 0).2| = 1 :=
      ae_of_ae_map hmp_fin.measurable.aemeasurable
        (by rw [hmp_fin.map_eq]; exact threePointCoordOne_ae_abs_eq_one)
    refine MemLp.of_bound hU0_m.aestronglyMeasurable (1 + |c₀|) ?_
    filter_upwards [hae_tp] with ω hω
    have hnorm : ‖minimaxSampleVec ceMu ceSigma (ceF c₀) ceH ceVHat ceRho
        ceTSampMm ceXSampMm ceXiSampMm 0 ω‖ = |threePointVal 1 (ω 0).2 - c₀| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs]
      rw [congrFun hU0_eq ω, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    calc |threePointVal 1 (ω 0).2 - c₀|
        ≤ |threePointVal 1 (ω 0).2| + |-c₀| := abs_add_le _ _
      _ = 1 + |c₀| := by rw [hω, abs_neg]
  obtain ⟨htp1, htp2⟩ := threePointVal_one_sq_01
  refine ⟨hR, hMem2, ?_, ?_⟩
  · rw [minimaxMiniBatchSqEstimator_variance_eq_dim_one hT hX hξ hR hIndep hId (by omega)
      (by omega) hρ hMem2, hU0_eq]
    have hm_val : ∫ ω, (threePointVal 1 (ω 0).2 - c₀) ∂ceProbMm = -c₀ := by
      have hg : Measurable fun k : Fin 3 ↦ threePointVal 1 k - c₀ := Measurable.of_discrete
      have heq := integral_map hmp_fin.measurable.aemeasurable
        (by rw [hmp_fin.map_eq]; exact hg.aestronglyMeasurable)
      rw [hmp_fin.map_eq] at heq
      rw [← heq, threePointCoordOne_integral, htp1]; ring
    have hv_val : Var[fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ threePointVal 1 (ω 0).2 - c₀; ceProbMm] =
        1 := by
      have hvf := hmp_fin.variance_fun_comp
        (f := fun k : Fin 3 ↦ threePointVal 1 k - c₀) Measurable.of_discrete.aemeasurable
      rw [hvf, threePointCoordOne_var, htp1]
      have hsq : ((threePointVal 1 0 - c₀ - (-threePointVal 1 0 - c₀)) / 2) ^ 2 =
          threePointVal 1 0 ^ 2 := by ring
      rw [hsq, htp2]
    rw [hm_val, hv_val]; push_cast; ring
  · have hrho_norm : ∀ t x, ‖ceRho t x‖ ^ 2 = 1 := fun t x ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [ceRho]
    have hlit_eq : (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ ‖ceRho (ceTSampMm 0 ω) (ceXSampMm 0 ω)‖ ^ 2 *
        (rdmResidual ceMu ceSigma (ceF c₀) ceH ceVHat (ceTSampMm 0 ω) (ceXSampMm 0 ω)
          (ceXiSampMm 0 0 ω)) ^ 2) =
        fun ω ↦ (threePointVal 1 (ω 0).2 - c₀) ^ 2 := by
      ext ω
      rw [hrho_norm, one_mul]
      have hres := congrFun (ceResidual_eq c₀)
        ((ceTSampMm 0 ω, ceXSampMm 0 ω), ceXiSampMm 0 0 ω)
      dsimp only at hres
      rw [hres]
      simp [ceXiSampMm]
    rw [hlit_eq]
    have hvf := hmp_fin.variance_fun_comp
      (f := fun k : Fin 3 ↦ (threePointVal 1 k - c₀) ^ 2) Measurable.of_discrete.aemeasurable
    rw [hvf, threePointCoordOne_var, htp1]
    calc (1 / ((1 : ℝ) * (2 : ℝ))) *
          (((threePointVal 1 0 - c₀) ^ 2 - (-threePointVal 1 0 - c₀) ^ 2) / 2) ^ 2
        = 2 * c₀ ^ 2 * threePointVal 1 0 ^ 2 := by ring
      _ = 2 * c₀ ^ 2 := by rw [htp2, mul_one]

/-- Discrepancy 3 counterexample (Eq. (168)):
on the product probability space `(Fin 4 → (ℝ × ℝ) × Fin 3)` with i.i.d. `(t_m, x_m)` uniformly
distributed with Lebesgue density on `[0, 1] × [0, 1]` (`T = 2, h = 1`), i.i.d. symmetric
two-point `IsRdmNoise` noise `ξ_{m,0} ∈ {±1}` (`threePointMeasure 1 1`), `r = 1`, `M = 1`,
`K = 2`, `vHat(t, x) = x 0`, and `‖\rho‖ = 1`:
- for `f = -1` (`U_m ∈ {0, 2}` equally likely), true variance is `5 / 4`, whereas the literal
  formula `(1 / (M K)) \mathrm{Var}(‖\rho_1‖^2 R_{1,1}^2)` equals `2 ≠ 5 / 4`;
- for `f = 0` (`U_m ∈ {-1, 1}` equally likely), true variance is `1 / 4 > 0`, whereas the literal
  formula equals `0 ≠ 1 / 4`. -/
theorem not_eq_VarLrdm_minmax_literal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : ℝ → Euc 1 → ℝ → Euc 1) (σ : ℝ → Euc 1 → ℝ → Mat 1 1)
      (h T : ℝ) (vHat : ℝ → Euc 1 → ℝ) (ρ : ℝ → Euc 1 → Euc 1)
      (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc 1)
      (ξSamp : ℕ → ℕ → Ω → Euc 1) (ξRef : Ω → Euc 1),
      0 < h ∧ h < T ∧ 0 < T - h ∧
      (∀ m < 2 * (1 * 2), Measurable (tSamp m)) ∧
      (∀ m < 2 * (1 * 2), Measurable (xSamp m)) ∧
      (∀ m < 2 * (1 * 2), Measurable (ξSamp m 0)) ∧
      Measurable ξRef ∧
      IsRdmNoise P ξRef ∧
      (Measurable fun p : ℝ × Euc 1 ↦ ρ p.1 p.2) ∧
      iIndepFun (minimaxSampleFamily tSamp xSamp ξSamp 1 2) P ∧
      (∀ m < 2 * (1 * 2), IndepFun (fun ω ↦ (tSamp m ω, xSamp m ω)) (ξSamp m 0) P) ∧
      (∀ m < 2 * (1 * 2), IdentDistrib (fun ω ↦ ((tSamp m ω, xSamp m ω), ξSamp m 0 ω))
        (fun ω ↦ ((tSamp 0 ω, xSamp 0 ω), ξSamp 0 0 ω)) P P) ∧
      (∀ m < 2 * (1 * 2), IdentDistrib (ξSamp m 0) ξRef P P) ∧
      HasPDF (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P volume ∧
      (∀ᵐ ω ∂P, tSamp 0 ω ∈ Set.Icc 0 (T - h)) ∧
      (∃ f : ℝ → Euc 1 → ℝ → ℝ,
        (Measurable fun p : (ℝ × Euc 1) × Euc 1 ↦
          rdmResidual μ σ f h vHat p.1.1 p.1.2 p.2) ∧
        MemLp (minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0) 2 P ∧
        Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp 1 2; P] =
          (5 / 4 : ℝ) ∧
        (1 / ((1 : ℝ) * (2 : ℝ))) * Var[fun ω ↦ ‖ρ (tSamp 0 ω) (xSamp 0 ω)‖ ^ 2 *
          (rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) ^ 2; P] =
          (2 : ℝ) ∧
        Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp 1 2; P] ≠
          (1 / ((1 : ℝ) * (2 : ℝ))) * Var[fun ω ↦ ‖ρ (tSamp 0 ω) (xSamp 0 ω)‖ ^ 2 *
            (rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) ^ 2; P]) ∧
      (∃ f : ℝ → Euc 1 → ℝ → ℝ,
        (Measurable fun p : (ℝ × Euc 1) × Euc 1 ↦
          rdmResidual μ σ f h vHat p.1.1 p.1.2 p.2) ∧
        MemLp (minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp 0) 2 P ∧
        Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp 1 2; P] =
          (1 / 4 : ℝ) ∧
        0 < Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp 1 2; P] ∧
        (1 / ((1 : ℝ) * (2 : ℝ))) * Var[fun ω ↦ ‖ρ (tSamp 0 ω) (xSamp 0 ω)‖ ^ 2 *
          (rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) ^ 2; P] =
          (0 : ℝ) ∧
        Var[minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp 1 2; P] ≠
          (1 / ((1 : ℝ) * (2 : ℝ))) * Var[fun ω ↦ ‖ρ (tSamp 0 ω) (xSamp 0 ω)‖ ^ 2 *
            (rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) ^ 2; P]) := by
  have hT : ∀ m < 2 * (1 * 2), Measurable (ceTSampMm m) := fun _ _ ↦
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply _))
  have hX : ∀ m < 2 * (1 * 2), Measurable (ceXSampMm m) := fun _ _ ↦
    measurable_ceLift1.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _)))
  have hξ : ∀ m < 2 * (1 * 2), Measurable (ceXiSampMm m 0) := fun _ _ ↦
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun _ ↦
      Measurable.of_discrete.comp (measurable_snd.comp (measurable_pi_apply _)))
  have hξRef : Measurable ceXiRefMm :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun _ ↦
      Measurable.of_discrete.comp (measurable_snd.comp (measurable_pi_apply _)))
  have hmp_ξRef : MeasurePreserving (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ (ω 0).2)
      ceProbMm (threePointCoordMeasure 1) :=
    measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) 0)
  have hRdm : IsRdmNoise ceProbMm ceXiRefMm :=
    isRdmNoise_of_map (measurable_snd.comp (measurable_pi_apply 0)) hmp_ξRef.map_eq
  let φ : (ℝ × ℝ) × Fin 3 → (ℝ × Euc 1) × Euc 1 := fun b ↦
    (ceLiftProd b.1, WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 b.2)
  have hφ : Measurable φ :=
    (measurable_ceLiftProd.comp measurable_fst).prodMk
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete.comp measurable_snd))
  have hIndep :
      iIndepFun (minimaxSampleFamily ceTSampMm ceXSampMm ceXiSampMm 1 2) ceProbMm := by
    have hpi : iIndepFun (fun (m : Fin 4) (ω : Fin 4 → (ℝ × ℝ) × Fin 3) ↦ ω m) ceProbMm :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    convert hpi.comp (fun _ ↦ φ) (fun _ ↦ hφ) using 1
    funext m ω; rw [minimaxSampleFamily_apply]
    have hm4 : (⟨m.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = m :=
      Fin.ext (Nat.mod_eq_of_lt m.2)
    simp only [ceTSampMm, ceXSampMm, ceXiSampMm, Function.comp_apply, φ, ceLiftProd, hm4]
  have hIndTXξ : ∀ m < 2 * (1 * 2),
      IndepFun (fun ω ↦ (ceTSampMm m ω, ceXSampMm m ω)) (ceXiSampMm m 0) ceProbMm := fun m _ ↦ by
    let idx : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩
    have hmp : MeasurePreserving (Function.eval idx) (Measure.pi fun _ : Fin 4 ↦ ceBlock)
        ceBlock := measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) idx
    let f₁ : (ℝ × ℝ) × Fin 3 → ℝ × Euc 1 := ceLiftProd ∘ Prod.fst
    let f₂ : (ℝ × ℝ) × Fin 3 → Euc 1 :=
      (fun x : Fin 3 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ threePointVal 1 x) ∘ Prod.snd
    have hf₁ : Measurable f₁ := measurable_ceLiftProd.comp measurable_fst
    have hf₂ : Measurable f₂ := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete)).comp measurable_snd
    have hbase : IndepFun f₁ f₂ ceBlock :=
      (indepFun_fst_snd_prod ceUnif2 (threePointCoordMeasure 1)).comp
        measurable_ceLiftProd Measurable.of_discrete
    change IndepFun (f₁ ∘ Function.eval idx) (f₂ ∘ Function.eval idx) ceProbMm
    rw [indepFun_iff_map_prod_eq_prod_map_map (hf₁.comp hmp.measurable).aemeasurable
      (hf₂.comp hmp.measurable).aemeasurable]
    change ceProbMm.map ((fun b ↦ (f₁ b, f₂ b)) ∘ Function.eval idx) =
      (ceProbMm.map (f₁ ∘ Function.eval idx)).prod (ceProbMm.map (f₂ ∘ Function.eval idx))
    dsimp only [ceProbMm]
    rw [← Measure.map_map (hf₁.prodMk hf₂) hmp.measurable, ← Measure.map_map hf₁ hmp.measurable,
      ← Measure.map_map hf₂ hmp.measurable, hmp.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable).mp hbase
  have hId : ∀ m < 2 * (1 * 2),
      IdentDistrib (fun ω ↦ ((ceTSampMm m ω, ceXSampMm m ω), ceXiSampMm m 0 ω))
        (fun ω ↦ ((ceTSampMm 0 ω, ceXSampMm 0 ω), ceXiSampMm 0 0 ω)) ceProbMm ceProbMm := by
    intro m hm
    have h1 : (fun ω ↦ ((ceTSampMm m ω, ceXSampMm m ω), ceXiSampMm m 0 ω)) =
        φ ∘ Function.eval (⟨m % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) := rfl
    have h0 : (fun ω ↦ ((ceTSampMm 0 ω, ceXSampMm 0 ω), ceXiSampMm 0 0 ω)) =
        φ ∘ Function.eval (0 : Fin 4) := rfl
    have hid_coord : IdentDistrib (Function.eval (⟨m % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
        (Function.eval (0 : Fin 4)) ceProbMm ceProbMm :=
      ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, by
        dsimp only [ceProbMm]
        rw [(measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) _).map_eq,
          (measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) 0).map_eq]⟩
    rw [h1, h0]; exact hid_coord.comp hφ
  have hIdξ : ∀ m < 2 * (1 * 2),
      IdentDistrib (ceXiSampMm m 0) ceXiRefMm ceProbMm ceProbMm := fun m hm ↦ by
    have heq : ceXiRefMm = ceXiSampMm 0 0 := rfl
    rw [heq]; exact (hId m hm).comp measurable_snd
  have hPDF : HasPDF (fun ω ↦ (ceTSampMm 0 ω, ceXSampMm 0 ω)) ceProbMm volume := by
    have heq : (fun ω ↦ (ceTSampMm 0 ω, ceXSampMm 0 ω)) =
        ceLiftProd ∘ (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ (ω 0).1) := rfl
    have hmp_0 : MeasurePreserving (fun ω : Fin 4 → (ℝ × ℝ) × Fin 3 ↦ (ω 0).1)
        ceProbMm ceUnif2 :=
      measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) 0)
    rw [heq]; exact hasPDF_liftProd_of_map_eq hmp_0.measurable hmp_0.map_eq
  have hSupp : ∀ᵐ ω ∂ceProbMm, ceTSampMm 0 ω ∈ Set.Icc 0 (ceT - ceH) := by
    have hmp_t : MeasurePreserving (ceTSampMm 0) ceProbMm ceUnifIcc :=
      measurePreserving_fst.comp
        (measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin 4 ↦ ceBlock) 0))
    have hae : ∀ᵐ t ∂ceProbMm.map (ceTSampMm 0), t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hmp_t.map_eq, ceUnifIcc]; exact ae_restrict_mem measurableSet_Icc
    have hTh : ceT - ceH = 1 := by norm_num [ceT, ceH]
    rw [hTh]; exact ae_of_ae_map hmp_t.measurable.aemeasurable hae
  refine ⟨Fin 4 → (ℝ × ℝ) × Fin 3, inferInstance, ceProbMm, inferInstance, ceMu, ceSigma,
    ceH, ceT, ceVHat, ceRho, ceTSampMm, ceXSampMm, ceXiSampMm, ceXiRefMm,
    by norm_num [ceH], by norm_num [ceH, ceT], by norm_num [ceH, ceT], hT, hX, hξ, hξRef, hRdm,
    measurable_const, hIndep, hIndTXξ, hId, hIdξ, hPDF, hSupp, ?_, ?_⟩
  · obtain ⟨hR, hMem, hTrue, hLit⟩ := ce_minimax_prod (-1)
    exact ⟨ceF (-1), hR, hMem, by rw [hTrue]; norm_num, by rw [hLit]; norm_num,
      by rw [hTrue, hLit]; norm_num⟩
  · obtain ⟨hR, hMem, hTrue, hLit⟩ := ce_minimax_prod 0
    exact ⟨ceF 0, hR, hMem, by rw [hTrue]; norm_num, by rw [hTrue]; norm_num,
      by rw [hLit]; norm_num, by rw [hTrue, hLit]; norm_num⟩

end Counterexamples

end Papers.arxiv_2506_20308
