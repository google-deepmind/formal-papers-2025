module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2509_16171.VarianceBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Algorithms 1 & 2 (`CBNE` and `CBNE-Var`), Lemma 8, and Theorem 9

Formalization of Algorithm 1 (`main.tex:171-184`), Lemma 8
(`main.tex:397-417`), Algorithm 2 (`main.tex:462-480`), and Theorem 9 (`main.tex:425-459`) of
`arXiv:2509.16171v1`:

- `cbneMeanEstimator`, `cbne_hoeffding_isEpsEtaEstimate`: Algorithm 1 (`CBNE`) path-average
  estimator and exact Hoeffding sample complexity (`main.tex:171-184, 212, 391`).
- `uniformSimplexMeasure`, `varianceBoundMean`, `varianceBoundEstimator`: uniform simplex sampler
  and Stage-1 variance-bound estimator `\hat{V}`.
- `lem_betti2_num_samples_counterexample`: counterexample showing that the literal threshold
  `N_s \ge (C^{2\ell}/\epsilon)^2 \ln(1/\eta)` in Lemma 8 fails when `\eta > 1/2`.
- `varianceBoundEstimator_isEpsEtaEstimate_of_lt_half`, `varianceBoundEstimator_isEpsEtaEstimate`:
  both sharp repairs of Lemma 8 (exact formula for `0 < \eta < 1/2`, and
  `\frac{1}{2}(C^{2\ell}/\epsilon)^2 \ln(2/\eta) < N_s` for all `\epsilon, \eta > 0`).
- `cbneVarSimplexSamples`, `cbneVarPathSamples`, `cbneVarOutputMeasure`: formalization of
  Algorithm 2 (`CBNE-Var`).
- `cbneVar_isEpsEtaEstimate`: unconditional correctness of Algorithm 2 (Theorem 9, first claim),
  proved strictly `< \eta` for all `N_s \ge 1` via convexity and binomial identities without
  modifying the algorithm.
- `cbneVar_continuous_tradeoff`, `cbneVar_sampleComplexity_of_good_event`,
  `cbneVar_expected_sampleComplexity`, `cbneVar_sampleComplexity_general`,
  `cbneVar_sampleComplexity_clique`: sample complexity bounds of Theorem 9 (`main.tex:428, 432`).
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset

/-! ### Algorithm 1 (`CBNE`) Path-Average Estimator -/

/-- Sample average of `N_p` independent length-`ℓ` path estimators `f_k(\overline{\sigma}_i)`
returned by Algorithms 1 and 2 (`main.tex:181, 477`). -/
@[nolint defsWithUnderscore]
noncomputable def cbneMeanEstimator {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ N_p : ℕ) (ωs : Fin N_p → Fin (ℓ + 1) → KSimplex Γ k) : ℝ :=
  (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, pathEstimator Γ k ℓ (ωs i)

/-- Formula for `cbneMeanEstimator`. -/
theorem cbneMeanEstimator_eq {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ N_p : ℕ) (ωs : Fin N_p → Fin (ℓ + 1) → KSimplex Γ k) :
    cbneMeanEstimator Γ k ℓ N_p ωs = (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, pathEstimator Γ k ℓ (ωs i) := by
  rfl

/-- Pointwise bound `|f_k(\overline{\sigma})| \le C^\ell` whenever `\|H\ket{\sigma}\|_1 \le C`
for every `k`-simplex `\sigma`. -/
theorem abs_pathEstimator_le {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    {C : ℝ} (hC : ∀ σ : KSimplex Γ k, colOneNormH Γ k σ ≤ C)
    (ω : Fin (ℓ + 1) → KSimplex Γ k) :
    |pathEstimator Γ k ℓ ω| ≤ C ^ ℓ := by
  have hsq : (pathEstimator Γ k ℓ ω) ^ 2 ≤ (C ^ ℓ) ^ 2 := by
    rw [pathEstimator_sq]
    split_ifs
    · rw [one_mul, ← pow_mul, mul_comm ℓ 2, pow_mul]
      have hprod : ∀ (s : Finset (Fin ℓ)),
          ∏ i ∈ s, (colOneNormH Γ k (ω i.castSucc)) ^ 2 ≤ ∏ _i ∈ s, C ^ 2 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (pow_le_pow_left₀ (colOneNormH_nonneg Γ _) (hC _) 2) ih
            (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      calc
        ∏ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ 2
          ≤ ∏ _i : Fin ℓ, C ^ 2 := hprod Finset.univ
        _ = (C ^ 2) ^ ℓ := by simp
    · rw [zero_mul]
      exact sq_nonneg _
  have hC_nn : 0 ≤ C := (colOneNormH_nonneg Γ (ω 0)).trans (hC (ω 0))
  have habs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (pow_nonneg hC_nn ℓ)] at habs

/-- Algorithm 1 (`CBNE`, `main.tex:171-184, 212, 391`) Hoeffding correctness:
if `\|H\ket{\sigma}\|_1 \le C` for all `\sigma \in S_k` and
`2 C^{2\ell} \epsilon^{-2} \ln(2/\eta) < N_p` (repaired factor `2` for `[-C^\ell, C^\ell]`
interval width `2 C^\ell`), then averaging `N_p` i.i.d. path samples gives an
`(\epsilon, \eta)`-estimate for the normalized trace `\frac{1}{|S_k|} \mathrm{tr}(H^\ell)`. -/
theorem cbne_hoeffding_isEpsEtaEstimate {n k ℓ N_p : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)]
    {C ε η : ℝ} (hC_pos : 0 < C) (hC : ∀ σ : KSimplex Γ k, colOneNormH Γ k σ ≤ C)
    (hε : 0 < ε) (hη : 0 < η) (hNp_pos : 0 < N_p)
    (hNp : 2 * C ^ (2 * ℓ) / ε ^ 2 * Real.log (2 / η) < (N_p : ℝ)) :
    IsEpsEtaEstimate (Measure.pi fun _ : Fin N_p ↦ pathMeasure Γ k ℓ)
      (cbneMeanEstimator Γ k ℓ N_p)
      ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace) ε η := by
  rw [isEpsEtaEstimate_iff, ← expectation_pathEstimator_eq_normalizedTrace Γ]
  have hbound : ∀ ω : Fin (ℓ + 1) → KSimplex Γ k,
      pathEstimator Γ k ℓ ω ∈ Set.Icc (-(C ^ ℓ)) (C ^ ℓ) := fun ω ↦
    abs_le.mp (abs_pathEstimator_le Γ hC ω)
  have hhoeff := hoeffding_iid_mean (pathMeasure Γ k ℓ) hNp_pos (a := -(C ^ ℓ)) (b := C ^ ℓ) hε
    Measurable.of_discrete hbound
  have hsub :
      {ωs : Fin N_p → Fin (ℓ + 1) → KSimplex Γ k |
          ε < |cbneMeanEstimator Γ k ℓ N_p ωs - ∫ ω, pathEstimator Γ k ℓ ω ∂(pathMeasure Γ k ℓ)|} ⊆
        {ωs | ε ≤ |(N_p : ℝ)⁻¹ * ∑ i : Fin N_p, pathEstimator Γ k ℓ (ωs i) -
            ∫ ω, pathEstimator Γ k ℓ ω ∂(pathMeasure Γ k ℓ)|} := by
    intro ωs hωs
    simp only [Set.mem_ofPred_eq, cbneMeanEstimator_eq] at hωs ⊢
    exact le_of_lt hωs
  have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin N_p ↦ pathMeasure Γ k ℓ) hsub
  have hexp_lt : 2 * Real.exp (-2 * (N_p : ℝ) * ε ^ 2 / (C ^ ℓ - -(C ^ ℓ)) ^ 2) < η := by
    have hdenom : (C ^ ℓ - -(C ^ ℓ)) ^ 2 = 4 * C ^ (2 * ℓ) := by
      have h2 : (C ^ ℓ) ^ 2 = C ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
      linarith [show (C ^ ℓ - -(C ^ ℓ)) ^ 2 = 4 * (C ^ ℓ) ^ 2 by ring]
    rw [hdenom]
    have hC2_pos : 0 < C ^ (2 * ℓ) := pow_pos hC_pos (2 * ℓ)
    have harg : -2 * (N_p : ℝ) * ε ^ 2 / (4 * C ^ (2 * ℓ)) < -Real.log (2 / η) := by
      have hmul : 2 * C ^ (2 * ℓ) * Real.log (2 / η) < (N_p : ℝ) * ε ^ 2 := by
        have := mul_lt_mul_of_pos_right hNp (sq_pos_of_pos hε)
        have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
        have hsimp : 2 * C ^ (2 * ℓ) / ε ^ 2 * Real.log (2 / η) * ε ^ 2 =
            2 * C ^ (2 * ℓ) * Real.log (2 / η) := by field_simp [hε2]
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * C ^ (2 * ℓ))]
      linarith
    calc
      2 * Real.exp (-2 * (N_p : ℝ) * ε ^ 2 / (4 * C ^ (2 * ℓ)))
        < 2 * Real.exp (-Real.log (2 / η)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) (by norm_num)
      _ = 2 * (2 / η)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη)]
      _ = η := by field_simp [hη.ne']
  exact (hmono.trans hhoeff).trans_lt hexp_lt

/-! ### Uniform Simplex Sampling & Lemma 8 -/

/-- The variance upper bound `\frac{1}{|S_k|} \sum_{\sigma \in S_k} \|H\ket{\sigma}\|_1^{2\ell}`
estimated in Stage 1 of Algorithm 2 (`main.tex:395, 405`). -/
@[nolint defsWithUnderscore]
noncomputable def varianceBoundMean {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ : ℕ) : ℝ :=
  (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ)

/-- Formula for `varianceBoundMean`. -/
theorem varianceBoundMean_eq {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k ℓ : ℕ) :
    varianceBoundMean Γ k ℓ =
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) := by
  rfl

/-- `varianceBoundMean Γ k ℓ` is nonnegative. -/
theorem varianceBoundMean_nonneg {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k ℓ : ℕ) :
    0 ≤ varianceBoundMean Γ k ℓ := by
  rw [varianceBoundMean_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun σ _ ↦ pow_nonneg (colOneNormH_nonneg Γ σ) _)

/-- Uniform probability measure on `KSimplex Γ k`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformSimplexMeasure {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k : ℕ) [Nonempty (KSimplex Γ k)] : Measure (KSimplex Γ k) :=
  (Cslib.Probability.PMF.uniformOfFintype (KSimplex Γ k)).toMeasure

/-- `uniformSimplexMeasure Γ k` is a probability measure. -/
instance isProbabilityMeasure_uniformSimplexMeasure {n : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) [Nonempty (KSimplex Γ k)] :
    IsProbabilityMeasure (uniformSimplexMeasure Γ k) := by
  unfold uniformSimplexMeasure
  infer_instance

/-- Expectation under `uniformSimplexMeasure Γ k` is the uniform average over `KSimplex Γ k`. -/
theorem integral_uniformSimplexMeasure {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k : ℕ) [Nonempty (KSimplex Γ k)] (f : KSimplex Γ k → ℝ) :
    ∫ σ, f σ ∂(uniformSimplexMeasure Γ k) =
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * ∑ σ : KSimplex Γ k, f σ := by
  rw [uniformSimplexMeasure, integral_fintype (f := f) Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ),
    Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

/-- The Stage-1 estimator `\hat{V} = \frac{1}{N_s} \sum_i \|H\ket{\sigma_i}\|_1^{2\ell}`
(`main.tex:401, 472`). -/
@[nolint defsWithUnderscore]
noncomputable def varianceBoundEstimator {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ N_s : ℕ) (s : Fin N_s → KSimplex Γ k) : ℝ :=
  (N_s : ℝ)⁻¹ * ∑ i : Fin N_s, (colOneNormH Γ k (s i)) ^ (2 * ℓ)

/-- Formula for `varianceBoundEstimator`. -/
theorem varianceBoundEstimator_eq {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ N_s : ℕ) (s : Fin N_s → KSimplex Γ k) :
    varianceBoundEstimator Γ k ℓ N_s s =
      (N_s : ℝ)⁻¹ * ∑ i : Fin N_s, (colOneNormH Γ k (s i)) ^ (2 * ℓ) := by
  rfl

/-- `varianceBoundEstimator` is nonnegative. -/
theorem varianceBoundEstimator_nonneg {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ N_s : ℕ) (s : Fin N_s → KSimplex Γ k) :
    0 ≤ varianceBoundEstimator Γ k ℓ N_s s := by
  rw [varianceBoundEstimator_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ pow_nonneg (colOneNormH_nonneg Γ _) _)

/-- Counterexample to the literal sample-size bound in Lemma 8 (`main.tex:399`):
on `K_3 \sqcup K_2` (`n = 5`, `k = 1`, `\ell = 1`) with `C = 1`, `N_s = 1`,
`\epsilon = 1/25`, `\eta = 999/1000`, all hypotheses of Lemma 8 hold (including
`N_s \ge (C^{2\ell}/\epsilon)^2 \ln(1/\eta)`), yet every outcome deviates from the mean by at
least `1/20 > \epsilon`, so `\Pr[|\hat{V} - \mu_V| > \epsilon] = 1 > \eta`.
See `README.md` (`## Formalization Notes`). -/
theorem lem_betti2_num_samples_counterexample :
    ∃ (Γ : PreAbstractSimplicialComplex (Fin 5)) (_ : Nonempty (KSimplex Γ 1))
      (C ε η : ℝ) (N_s : ℕ),
      0 < ε ∧ 0 < η ∧ 0 < N_s ∧
      (∀ σ : KSimplex Γ 1, colOneNormH Γ 1 σ ≤ C) ∧
      (C ^ (2 * 1) / ε) ^ 2 * Real.log (1 / η) ≤ (N_s : ℝ) ∧
      ¬ IsEpsEtaEstimate (Measure.pi fun _ : Fin N_s ↦ uniformSimplexMeasure Γ 1)
          (varianceBoundEstimator Γ 1 1 N_s) (varianceBoundMean Γ 1 1) ε η := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun h' ↦ ⟨h'.2, h'.1⟩) (fun h' ↦ ⟨h'.2, h'.1⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  -- Explicit edges of `G = K_3 ⊔ K_2`.
  let e01 : Finset (Fin 5) := {0, 1}
  let e02 : Finset (Fin 5) := {0, 2}
  let e12 : Finset (Fin 5) := {1, 2}
  let e34 : Finset (Fin 5) := {3, 4}
  have hmem_pair : ∀ (a b : Fin 5), G.Adj a b → ({a, b} : Finset (Fin 5)) ∈ Γ := by
    intro a b hab
    rw [mem_cliqueComplex_toPre_iff]
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    intro u hu v hv hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact hab
    · exact hab.symm
    · exact absurd rfl hne
  have he01 : e01 ∈ Γ := hmem_pair 0 1 ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have he02 : e02 ∈ Γ := hmem_pair 0 2 ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have he12 : e12 ∈ Γ := hmem_pair 1 2 ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have he34 : e34 ∈ Γ := hmem_pair 3 4 ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩
  let σ01 : KSimplex Γ 1 := ⟨e01, he01, by decide⟩
  let σ02 : KSimplex Γ 1 := ⟨e02, he02, by decide⟩
  let σ12 : KSimplex Γ 1 := ⟨e12, he12, by decide⟩
  let σ34 : KSimplex Γ 1 := ⟨e34, he34, by decide⟩
  have hne : Nonempty (KSimplex Γ 1) := ⟨σ01⟩
  have h_enum : ∀ σ : KSimplex Γ 1, σ = σ01 ∨ σ = σ02 ∨ σ = σ12 ∨ σ = σ34 := by
    intro σ
    have hcl := ((mem_cliqueComplex_toPre_iff G σ.val).mp σ.mem_faces).2
    obtain ⟨a, b, hab, hσeq⟩ := Finset.card_eq_two.mp σ.card_eq
    have hadj : G.Adj a b := hcl (by rw [hσeq]; simp) (by rw [hσeq]; simp) hab
    have hpair : σ.val = e01 ∨ σ.val = e02 ∨ σ.val = e12 ∨ σ.val = e34 := by
      rw [hσeq]
      fin_cases a <;> fin_cases b <;>
        dsimp only [G, e01, e02, e12, e34] at hadj ⊢ <;>
        first | exact absurd hadj (by decide) | decide
    rcases hpair with h | h | h | h
    · exact Or.inl (KSimplex.ext h)
    · exact Or.inr (Or.inl (KSimplex.ext h))
    · exact Or.inr (Or.inr (Or.inl (KSimplex.ext h)))
    · exact Or.inr (Or.inr (Or.inr (KSimplex.ext h)))
  have h1 : σ01 ≠ σ02 := fun h ↦ by
    have hv : e01 = e02 := congrArg KSimplex.val h
    exact absurd hv (by decide)
  have h2 : σ01 ≠ σ12 := fun h ↦ by
    have hv : e01 = e12 := congrArg KSimplex.val h
    exact absurd hv (by decide)
  have h3 : σ01 ≠ σ34 := fun h ↦ by
    have hv : e01 = e34 := congrArg KSimplex.val h
    exact absurd hv (by decide)
  have h4 : σ02 ≠ σ12 := fun h ↦ by
    have hv : e02 = e12 := congrArg KSimplex.val h
    exact absurd hv (by decide)
  have h5 : σ02 ≠ σ34 := fun h ↦ by
    have hv : e02 = e34 := congrArg KSimplex.val h
    exact absurd hv (by decide)
  have h6 : σ12 ≠ σ34 := fun h ↦ by
    have hv : e12 = e34 := congrArg KSimplex.val h
    exact absurd hv (by decide)
  have hcard4 : Fintype.card (KSimplex Γ 1) = 4 := by
    have huniv : (Finset.univ : Finset (KSimplex Γ 1)) = {σ01, σ02, σ12, σ34} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact h_enum σ
    rw [← Finset.card_univ, huniv]
    simp [h1, h2, h3, h4, h5, h6]
  -- Every 1-simplex in `K_3 ⊔ K_2` has `simplexDeg = 0` (the union of any two adjacent edges in
  -- `K_3` is the full triangle `{0,1,2} ∈ Γ`).
  have htri : ({0, 1, 2} : Finset (Fin 5)) ∈ Γ := by
    rw [mem_cliqueComplex_toPre_iff]
    refine ⟨by decide, ?_⟩
    intro u hu v hv hne_uv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl hne_uv | exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hdeg0 : ∀ σ : KSimplex Γ 1, simplexDeg Γ 1 σ = 0 := by
    intro σ
    classical
    rw [simplexDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hadj
    rw [simplexGraph_adj_iff] at hadj
    rcases h_enum σ with rfl | rfl | rfl | rfl <;>
    rcases h_enum τ with rfl | rfl | rfl | rfl <;>
    dsimp only [σ01, σ02, σ12, σ34, e01, e02, e12, e34] at hadj
    · exact absurd hadj.1 (by decide)
    · exact hadj.2 (by convert htri using 1; decide)
    · exact hadj.2 (by convert htri using 1; decide)
    · exact absurd hadj.1 (by decide)
    · exact hadj.2 (by convert htri using 1; decide)
    · exact absurd hadj.1 (by decide)
    · exact hadj.2 (by convert htri using 1; decide)
    · exact absurd hadj.1 (by decide)
    · exact hadj.2 (by convert htri using 1; decide)
    · exact hadj.2 (by convert htri using 1; decide)
    · exact absurd hadj.1 (by decide)
    · exact absurd hadj.1 (by decide)
    · exact absurd hadj.1 (by decide)
    · exact absurd hadj.1 (by decide)
    · exact absurd hadj.1 (by decide)
    · exact absurd hadj.1 (by decide)
  have hup_tri : ∀ σ : KSimplex Γ 1, (σ = σ01 ∨ σ = σ02 ∨ σ = σ12) → upDegree Γ σ.val = 1 := by
    intro σ hσ
    classical
    rw [upDegree_eq_card_insert]
    have hfilt : ∀ (s : Finset (Fin 5)) (v0 : Fin 5),
        s ⊆ {0, 1, 2} → s.card = 2 → v0 ∈ ({0, 1, 2} : Finset (Fin 5)) → v0 ∉ s →
        insert v0 s = {0, 1, 2} →
        (Finset.univ.filter fun v : Fin 5 ↦ v ∉ s ∧ insert v s ∈ Γ) = {v0} := by
      intro s v0 hsub hsc hv0 hv0ns hins
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hvns, hvmem⟩
        have hcl := ((mem_cliqueComplex_toPre_iff G _).mp hvmem).2
        have hvlt : v.val < 3 := by
          obtain ⟨u, hu⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
          have hult : u.val < 3 := by
            have hu3 := hsub hu
            fin_cases u <;> simp at hu3 ⊢
          have hadj := hcl (Finset.mem_insert_self v s) (Finset.mem_insert_of_mem hu)
            (fun h ↦ hvns (h ▸ hu))
          rcases hadj.2 with ⟨hv3, _⟩ | ⟨_, hu3⟩
          · exact hv3
          · omega
        have hv3 : v ∈ ({0, 1, 2} : Finset (Fin 5)) := by
          fin_cases v <;> simp at hvlt ⊢
        have hv_diff : v ∈ ({0, 1, 2} : Finset (Fin 5)) \ s := Finset.mem_sdiff.mpr ⟨hv3, hvns⟩
        have hdiff_eq : ({0, 1, 2} : Finset (Fin 5)) \ s = {v0} := by
          rw [← hins, Finset.insert_sdiff_cancel hv0ns]
        rw [hdiff_eq, Finset.mem_singleton] at hv_diff
        exact hv_diff
      · rintro rfl
        exact ⟨hv0ns, by rw [hins]; exact htri⟩
    rcases hσ with rfl | rfl | rfl
    · rw [hfilt e01 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
    · rw [hfilt e02 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
    · rw [hfilt e12 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
  have hup34 : upDegree Γ σ34.val = 0 := by
    rw [upDegree_eq_zero_iff]
    intro v hv hmem
    have hcl := ((mem_cliqueComplex_toPre_iff G _).mp hmem).2
    have h3 : (3 : Fin 5) ∈ σ34.val := by change (3 : Fin 5) ∈ e34; decide
    have h4 : (4 : Fin 5) ∈ σ34.val := by change (4 : Fin 5) ∈ e34; decide
    have hadj3 := hcl (Finset.mem_insert_self v _) (Finset.mem_insert_of_mem h3)
      (fun h ↦ hv (h ▸ h3))
    have hadj4 := hcl (Finset.mem_insert_self v _) (Finset.mem_insert_of_mem h4)
      (fun h ↦ hv (h ▸ h4))
    fin_cases v <;> simp [G] at hadj3 hadj4
  have hnorm_tri : ∀ σ : KSimplex Γ 1, (σ = σ01 ∨ σ = σ02 ∨ σ = σ12) →
      colOneNormH Γ 1 σ = 2 / 5 := by
    intro σ hσ
    rw [colOneNormH_eq Γ (by omega) σ, hdeg0 σ, hup_tri σ hσ]
    norm_num
  have hnorm34 : colOneNormH Γ 1 σ34 = 3 / 5 := by
    rw [colOneNormH_eq Γ (by omega) σ34, hdeg0 σ34, hup34]
    norm_num
  have hmean : varianceBoundMean Γ 1 1 = 21 / 100 := by
    rw [varianceBoundMean_eq, hcard4]
    have huniv : (Finset.univ : Finset (KSimplex Γ 1)) = {σ01, σ02, σ12, σ34} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact h_enum σ
    rw [huniv]
    rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
      Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
    rw [hnorm_tri σ01 (Or.inl rfl), hnorm_tri σ02 (Or.inr (Or.inl rfl)),
      hnorm_tri σ12 (Or.inr (Or.inr rfl)), hnorm34]
    norm_num
  refine ⟨Γ, hne, 1, 1 / 25, 999 / 1000, 1, by norm_num, by norm_num, by omega, ?_, ?_, ?_⟩
  · intro σ
    rcases h_enum σ with rfl | rfl | rfl | rfl
    · rw [hnorm_tri σ01 (Or.inl rfl)]; norm_num
    · rw [hnorm_tri σ02 (Or.inr (Or.inl rfl))]; norm_num
    · rw [hnorm_tri σ12 (Or.inr (Or.inr rfl))]; norm_num
    · rw [hnorm34]; norm_num
  · have hlog : Real.log (1 / (999 / 1000 : ℝ)) ≤ 1 / 999 := by
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (999 / 1000 : ℝ))
      linarith
    have hpow : ((1 : ℝ) ^ (2 * 1) / (1 / 25)) ^ 2 = 625 := by norm_num
    rw [hpow, Nat.cast_one]
    linarith
  · rw [isEpsEtaEstimate_iff, not_lt]
    have hall : {s : Fin 1 → KSimplex Γ 1 |
        (1 / 25 : ℝ) < |varianceBoundEstimator Γ 1 1 1 s - varianceBoundMean Γ 1 1|} =
        Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, varianceBoundEstimator_eq,
        Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hmean]
      rcases h_enum (s 0) with h | h | h | h
      · rw [h, hnorm_tri σ01 (Or.inl rfl)]; norm_num
      · rw [h, hnorm_tri σ02 (Or.inr (Or.inl rfl))]; norm_num
      · rw [h, hnorm_tri σ12 (Or.inr (Or.inr rfl))]; norm_num
      · rw [h, hnorm34]; norm_num
    rw [hall, probReal_univ]
    norm_num

/-- Lemma 8 (`main.tex:397-417`), Repair 1 (exact sample-size
formula with `0 < \eta < 1/2`): if `\|H\ket{\sigma}\|_1 \le C` for all `\sigma \in S_k`,
`0 < \eta < 1/2`, and `N_s \ge (C^{2\ell}/\epsilon)^2 \ln(1/\eta)`, then `\hat{V}` is an
`(\epsilon, \eta)`-estimator for `\frac{1}{|S_k|} \sum_\sigma \|H\ket{\sigma}\|_1^{2\ell}`. -/
theorem varianceBoundEstimator_isEpsEtaEstimate_of_lt_half {n k ℓ N_s : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)]
    {C ε η : ℝ} (hC_pos : 0 < C) (hC : ∀ σ : KSimplex Γ k, colOneNormH Γ k σ ≤ C)
    (hε : 0 < ε) (hη_pos : 0 < η) (hη_lt : η < 1 / 2) (hNs_pos : 0 < N_s)
    (hNs : (C ^ (2 * ℓ) / ε) ^ 2 * Real.log (1 / η) ≤ (N_s : ℝ)) :
    IsEpsEtaEstimate (Measure.pi fun _ : Fin N_s ↦ uniformSimplexMeasure Γ k)
      (varianceBoundEstimator Γ k ℓ N_s) (varianceBoundMean Γ k ℓ) ε η := by
  rw [isEpsEtaEstimate_iff]
  have hmean : ∫ σ, (colOneNormH Γ k σ) ^ (2 * ℓ) ∂(uniformSimplexMeasure Γ k) =
      varianceBoundMean Γ k ℓ := by
    rw [integral_uniformSimplexMeasure, varianceBoundMean_eq]
  rw [← hmean]
  have hbound : ∀ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) ∈ Set.Icc 0 (C ^ (2 * ℓ)) :=
    fun σ ↦ ⟨pow_nonneg (colOneNormH_nonneg Γ σ) _,
      pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) (hC σ) _⟩
  have hhoeff := hoeffding_iid_mean (uniformSimplexMeasure Γ k) hNs_pos (a := 0)
    (b := C ^ (2 * ℓ)) hε Measurable.of_discrete hbound
  have hsub :
      {s : Fin N_s → KSimplex Γ k |
          ε < |varianceBoundEstimator Γ k ℓ N_s s -
              ∫ σ, (colOneNormH Γ k σ) ^ (2 * ℓ) ∂(uniformSimplexMeasure Γ k)|} ⊆
        {s | ε ≤ |(N_s : ℝ)⁻¹ * ∑ i : Fin N_s, (colOneNormH Γ k (s i)) ^ (2 * ℓ) -
            ∫ σ, (colOneNormH Γ k σ) ^ (2 * ℓ) ∂(uniformSimplexMeasure Γ k)|} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, varianceBoundEstimator_eq] at hs ⊢
    exact le_of_lt hs
  have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin N_s ↦ uniformSimplexMeasure Γ k) hsub
  have hexp_lt : 2 * Real.exp (-2 * (N_s : ℝ) * ε ^ 2 / (C ^ (2 * ℓ) - 0) ^ 2) < η := by
    rw [sub_zero]
    have hC4_pos : 0 < (C ^ (2 * ℓ)) ^ 2 := sq_pos_of_pos (pow_pos hC_pos _)
    have harg : -2 * (N_s : ℝ) * ε ^ 2 / (C ^ (2 * ℓ)) ^ 2 ≤ -(2 * Real.log (1 / η)) := by
      have hmul : (C ^ (2 * ℓ)) ^ 2 * Real.log (1 / η) ≤ (N_s : ℝ) * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_right hNs (sq_nonneg ε)
        have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
        have hsimp : (C ^ (2 * ℓ) / ε) ^ 2 * Real.log (1 / η) * ε ^ 2 =
            (C ^ (2 * ℓ)) ^ 2 * Real.log (1 / η) := by field_simp [hε2]
        linarith
      rw [div_le_iff₀ hC4_pos]
      linarith
    calc
      2 * Real.exp (-2 * (N_s : ℝ) * ε ^ 2 / (C ^ (2 * ℓ)) ^ 2)
        ≤ 2 * Real.exp (-(2 * Real.log (1 / η))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
      _ = 2 * (Real.exp (-Real.log (1 / η))) ^ 2 := by
          rw [show -(2 * Real.log (1 / η)) = ((2 : ℕ) : ℝ) * (-Real.log (1 / η)) by
            push_cast; ring, Real.exp_nat_mul]
      _ = 2 * η ^ 2 := by
          rw [Real.exp_neg, Real.exp_log (div_pos one_pos hη_pos), one_div, inv_inv]
      _ < η := by nlinarith
  exact (hmono.trans hhoeff).trans_lt hexp_lt

/-- Lemma 8 (`main.tex:397-417`), Repair 2 (`\epsilon, \eta > 0`):
if `\|H\ket{\sigma}\|_1 \le C` for all `\sigma \in S_k` and
`\frac{1}{2} (C^{2\ell}/\epsilon)^2 \ln(2/\eta) < N_s`, then `\hat{V}` is an
`(\epsilon, \eta)`-estimator for `\frac{1}{|S_k|} \sum_\sigma \|H\ket{\sigma}\|_1^{2\ell}`. -/
theorem varianceBoundEstimator_isEpsEtaEstimate {n k ℓ N_s : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)]
    {C ε η : ℝ} (hC_pos : 0 < C) (hC : ∀ σ : KSimplex Γ k, colOneNormH Γ k σ ≤ C)
    (hε : 0 < ε) (hη : 0 < η) (hNs_pos : 0 < N_s)
    (hNs : (1 / 2 : ℝ) * (C ^ (2 * ℓ) / ε) ^ 2 * Real.log (2 / η) < (N_s : ℝ)) :
    IsEpsEtaEstimate (Measure.pi fun _ : Fin N_s ↦ uniformSimplexMeasure Γ k)
      (varianceBoundEstimator Γ k ℓ N_s) (varianceBoundMean Γ k ℓ) ε η := by
  rw [isEpsEtaEstimate_iff]
  have hmean : ∫ σ, (colOneNormH Γ k σ) ^ (2 * ℓ) ∂(uniformSimplexMeasure Γ k) =
      varianceBoundMean Γ k ℓ := by
    rw [integral_uniformSimplexMeasure, varianceBoundMean_eq]
  rw [← hmean]
  have hbound : ∀ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ) ∈ Set.Icc 0 (C ^ (2 * ℓ)) :=
    fun σ ↦ ⟨pow_nonneg (colOneNormH_nonneg Γ σ) _,
      pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) (hC σ) _⟩
  have hhoeff := hoeffding_iid_mean (uniformSimplexMeasure Γ k) hNs_pos (a := 0)
    (b := C ^ (2 * ℓ)) hε Measurable.of_discrete hbound
  have hsub :
      {s : Fin N_s → KSimplex Γ k |
          ε < |varianceBoundEstimator Γ k ℓ N_s s -
              ∫ σ, (colOneNormH Γ k σ) ^ (2 * ℓ) ∂(uniformSimplexMeasure Γ k)|} ⊆
        {s | ε ≤ |(N_s : ℝ)⁻¹ * ∑ i : Fin N_s, (colOneNormH Γ k (s i)) ^ (2 * ℓ) -
            ∫ σ, (colOneNormH Γ k σ) ^ (2 * ℓ) ∂(uniformSimplexMeasure Γ k)|} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, varianceBoundEstimator_eq] at hs ⊢
    exact le_of_lt hs
  have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin N_s ↦ uniformSimplexMeasure Γ k) hsub
  have hexp_lt : 2 * Real.exp (-2 * (N_s : ℝ) * ε ^ 2 / (C ^ (2 * ℓ) - 0) ^ 2) < η := by
    rw [sub_zero]
    have hC4_pos : 0 < (C ^ (2 * ℓ)) ^ 2 := sq_pos_of_pos (pow_pos hC_pos _)
    have harg : -2 * (N_s : ℝ) * ε ^ 2 / (C ^ (2 * ℓ)) ^ 2 < -Real.log (2 / η) := by
      have hmul : (C ^ (2 * ℓ)) ^ 2 * Real.log (2 / η) < 2 * (N_s : ℝ) * ε ^ 2 := by
        have := mul_lt_mul_of_pos_right hNs (by positivity : (0 : ℝ) < 2 * ε ^ 2)
        have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
        rw [div_pow] at this
        have hsimp : (1 / 2 : ℝ) * ((C ^ (2 * ℓ)) ^ 2 / ε ^ 2) * Real.log (2 / η) * (2 * ε ^ 2) =
            (C ^ (2 * ℓ)) ^ 2 * Real.log (2 / η) := by
          field_simp [hε2]
        linarith
      rw [div_lt_iff₀ hC4_pos]
      linarith
    calc
      2 * Real.exp (-2 * (N_s : ℝ) * ε ^ 2 / (C ^ (2 * ℓ)) ^ 2)
        < 2 * Real.exp (-Real.log (2 / η)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) (by norm_num)
      _ = 2 * (2 / η)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη)]
      _ = η := by field_simp [hη.ne']
  exact (hmono.trans hhoeff).trans_lt hexp_lt

/-! ### Algorithm 2 (`CBNE-Var`) and Theorem 9 -/

/-- Stage-1 simplex sample count `N_s = \lceil C^{4\ell/3} \epsilon^{-4/3} \eta^{-2/3} \rceil`
in Algorithm 2 (`main.tex:468`). -/
@[nolint defsWithUnderscore]
noncomputable def cbneVarSimplexSamples (C ε η : ℝ) (ℓ : ℕ) : ℕ :=
  Nat.ceil (C ^ ((4 * (ℓ : ℝ)) / 3) * ε ^ (-(4 : ℝ) / 3) * η ^ (-(2 : ℝ) / 3))

/-- `cbneVarSimplexSamples` is strictly positive whenever `C, \epsilon, \eta > 0`. -/
theorem cbneVarSimplexSamples_pos {C ε η : ℝ} (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) (ℓ : ℕ) :
    0 < cbneVarSimplexSamples C ε η ℓ := by
  unfold cbneVarSimplexSamples
  exact Nat.ceil_pos.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos hC _)
    (Real.rpow_pos_of_pos hε _)) (Real.rpow_pos_of_pos hη _))

/-- Lower bound `C^{4\ell/3} \epsilon^{-4/3} \eta^{-2/3} \le N_s` for `cbneVarSimplexSamples`. -/
theorem le_cbneVarSimplexSamples (C ε η : ℝ) (ℓ : ℕ) :
    C ^ ((4 * (ℓ : ℝ)) / 3) * ε ^ (-(4 : ℝ) / 3) * η ^ (-(2 : ℝ) / 3) ≤
      (cbneVarSimplexSamples C ε η ℓ : ℝ) := by
  unfold cbneVarSimplexSamples
  exact Nat.le_ceil _

/-- Stage-2 path sample count `N_p(\hat{V}) = \lceil \frac{1}{\eta \epsilon^2}
(\hat{V} + \frac{C^{2\ell}}{\sqrt{N_s}}) \rceil` in Algorithm 2 (`main.tex:473`). -/
@[nolint defsWithUnderscore]
noncomputable def cbneVarPathSamples (C ε η : ℝ) (ℓ N_s : ℕ) (Vhat : ℝ) : ℕ :=
  Nat.ceil ((η * ε ^ 2)⁻¹ * (Vhat + C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ)))

/-- `cbneVarPathSamples` is strictly positive whenever `C, \epsilon, \eta > 0`, `N_s > 0`, and
`0 \le \hat{V}`. -/
theorem cbneVarPathSamples_pos {C ε η Vhat : ℝ} {ℓ N_s : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) (hNs : 0 < N_s) (hV : 0 ≤ Vhat) :
    0 < cbneVarPathSamples C ε η ℓ N_s Vhat := by
  unfold cbneVarPathSamples
  apply Nat.ceil_pos.mpr
  have h1 : 0 < (η * ε ^ 2)⁻¹ := inv_pos.mpr (mul_pos hη (sq_pos_of_pos hε))
  have h2 : 0 < C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ) :=
    div_pos (pow_pos hC _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs))
  exact mul_pos h1 (by linarith)

/-- Exact two-stage output probability distribution on `ℝ` produced by Algorithm 2 (`CBNE-Var`,
`main.tex:462-480`): Stage 1 draws `N_s` i.i.d. uniform `k`-simplices to form
`\hat{V}`, and Stage 2 draws `N_p(\hat{V})` i.i.d. Markov-chain paths and returns the empirical mean
of `f_k`. -/
@[nolint defsWithUnderscore]
noncomputable def cbneVarOutputMeasure {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ N_s : ℕ) (C ε η : ℝ) [Nonempty (KSimplex Γ k)] : Measure ℝ :=
  ENNReal.ofReal ((Fintype.card (Fin N_s → KSimplex Γ k) : ℝ)⁻¹) •
    ∑ s : Fin N_s → KSimplex Γ k,
      Measure.map
        (cbneMeanEstimator Γ k ℓ
          (cbneVarPathSamples C ε η ℓ N_s (varianceBoundEstimator Γ k ℓ N_s s)))
        (Measure.pi fun _ : Fin (cbneVarPathSamples C ε η ℓ N_s
          (varianceBoundEstimator Γ k ℓ N_s s)) ↦ pathMeasure Γ k ℓ)

/-- Evaluation of a finite sum of measures on any set. -/
private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ t, μ i) A = ∑ i ∈ t, μ i A := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- `cbneVarOutputMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_cbneVarOutputMeasure {n : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) (k ℓ N_s : ℕ) (C ε η : ℝ)
    [Nonempty (KSimplex Γ k)] :
    IsProbabilityMeasure (cbneVarOutputMeasure Γ k ℓ N_s C ε η) := by
  constructor
  rw [cbneVarOutputMeasure, smul_apply, measure_finset_sum_apply, smul_eq_mul]
  have h1 : ∀ s : Fin N_s → KSimplex Γ k,
      Measure.map
        (cbneMeanEstimator Γ k ℓ
          (cbneVarPathSamples C ε η ℓ N_s (varianceBoundEstimator Γ k ℓ N_s s)))
        (Measure.pi fun _ : Fin (cbneVarPathSamples C ε η ℓ N_s
          (varianceBoundEstimator Γ k ℓ N_s s)) ↦ pathMeasure Γ k ℓ)
        Set.univ = 1 := by
    intro s
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N_s → KSimplex Γ k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcard_pos.le),
    inv_mul_cancel₀ hcard_pos.ne', ENNReal.ofReal_one]

/-- Real probability of a measurable set under `cbneVarOutputMeasure` equals the uniform average
over Stage-1 simplex samples of the conditional Stage-2 probabilities. -/
theorem cbneVarOutputMeasure_real_apply {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k ℓ N_s : ℕ) (C ε η : ℝ) [Nonempty (KSimplex Γ k)]
    {A : Set ℝ} (hA : MeasurableSet A) :
    (cbneVarOutputMeasure Γ k ℓ N_s C ε η).real A =
      (Fintype.card (Fin N_s → KSimplex Γ k) : ℝ)⁻¹ *
        ∑ s : Fin N_s → KSimplex Γ k,
          (Measure.pi fun _ : Fin (cbneVarPathSamples C ε η ℓ N_s
              (varianceBoundEstimator Γ k ℓ N_s s)) ↦ pathMeasure Γ k ℓ).real
            {ωs | cbneMeanEstimator Γ k ℓ
              (cbneVarPathSamples C ε η ℓ N_s (varianceBoundEstimator Γ k ℓ N_s s)) ωs ∈ A} := by
  rw [measureReal_def, cbneVarOutputMeasure, smul_apply, measure_finset_sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.toReal_sum (fun s _ ↦ measure_ne_top _ _)]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete hA, ← measureReal_def]
  rfl

/-- Elementary convexity inequality on `[0, 1]`: for `a > 0` and `y ∈ [0, 1]`,
`(a + y)⁻¹ ≤ (1 - y) * a⁻¹ + y * (a + 1)⁻¹`. -/
private lemma inv_add_le_linear_of_mem_Icc {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (a + y)⁻¹ ≤ (1 - y) * a⁻¹ + y * (a + 1)⁻¹ := by
  have ha1 : 0 < a + 1 := by linarith
  have hay : 0 < a + y := by linarith
  have hdiff : (1 - y) * a⁻¹ + y * (a + 1)⁻¹ - (a + y)⁻¹ =
      y * (1 - y) / (a * (a + 1) * (a + y)) := by
    field_simp [ha.ne', ha1.ne', hay.ne']
    ring
  have hnn : 0 ≤ y * (1 - y) / (a * (a + 1) * (a + y)) :=
    div_nonneg (mul_nonneg hy0 (by linarith)) (mul_pos (mul_pos ha ha1) hay).le
  linarith

/-- Convexity reduction from bounded `[0, 1]` i.i.d. variables to i.i.d. `Bernoulli(p)`:
for any finite nonempty type `α`, `X : α → [0, 1]` with uniform mean `p`, `m : ℕ`, and `a > 0`,
`\mathbb{E}[(a +
  \sum_{i=1}^m X_i)^{-1}] \le \sum_{j=0}^m \binom{m}{j} p^j (1-p)^{m-j} (a+j)^{-1}`. -/
private lemma uniform_avg_inv_add_sum_le_binomial {α : Type*} [Fintype α] [Nonempty α]
    (X : α → ℝ) (hX0 : ∀ x, 0 ≤ X x) (hX1 : ∀ x, X x ≤ 1) :
    ∀ (m : ℕ) (a : ℝ), 0 < a →
      let p : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ x : α, X x
      (Fintype.card (Fin m → α) : ℝ)⁻¹ *
          ∑ s : Fin m → α, (a + ∑ i : Fin m, X (s i))⁻¹ ≤
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * (a + (j : ℝ))⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro a ha p
    simp [Finset.range_one]
  | succ m ih =>
    intro a ha p
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_fin : (Fintype.card (Fin (m + 1) → α) : ℝ) =
        (Fintype.card α : ℝ) * (Fintype.card (Fin m → α) : ℝ) := by
      simp [Fintype.card_pi, pow_succ']
    have hp_compl : (Fintype.card α : ℝ)⁻¹ * ∑ x : α, (1 - X x) = 1 - p := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        mul_sub, inv_mul_cancel₀ hcard_pos.ne']
    -- Split `Fin (m + 1) → α` into `(head, tail) : α × (Fin m → α)`.
    let equiv : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
      { toFun := fun s ↦ (s 0, Fin.tail s)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun s ↦ Fin.cons_self_tail s
        right_inv := fun ⟨x, s'⟩ ↦ by ext <;> simp }
    have hsplit_sum :
        ∑ s : Fin (m + 1) → α, (a + ∑ i : Fin (m + 1), X (s i))⁻¹ =
          ∑ s' : Fin m → α, ∑ x : α, ((a + ∑ i : Fin m, X (s' i)) + X x)⁻¹ := by
      rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [equiv, Equiv.coe_fn_symm_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      congr 1; ring
    have hstep1 :
        (Fintype.card (Fin (m + 1) → α) : ℝ)⁻¹ *
            ∑ s : Fin (m + 1) → α, (a + ∑ i : Fin (m + 1), X (s i))⁻¹ ≤
          (1 - p) * ((Fintype.card (Fin m → α) : ℝ)⁻¹ *
              ∑ s' : Fin m → α, (a + ∑ i : Fin m, X (s' i))⁻¹) +
            p * ((Fintype.card (Fin m → α) : ℝ)⁻¹ *
              ∑ s' : Fin m → α, ((a + 1) + ∑ i : Fin m, X (s' i))⁻¹) := by
      rw [hcard_fin, mul_inv, hsplit_sum, mul_comm (Fintype.card α : ℝ)⁻¹, mul_assoc,
        Finset.mul_sum]
      have hinner : ∀ s' : Fin m → α,
          (Fintype.card α : ℝ)⁻¹ * ∑ x : α, ((a + ∑ i : Fin m, X (s' i)) + X x)⁻¹ ≤
            (1 - p) * (a + ∑ i : Fin m, X (s' i))⁻¹ +
              p * ((a + 1) + ∑ i : Fin m, X (s' i))⁻¹ := by
        intro s'
        set b : ℝ := a + ∑ i : Fin m, X (s' i)
        have hb : 0 < b := lt_of_lt_of_le ha (le_add_of_nonneg_right
          (Finset.sum_nonneg fun i _ ↦ hX0 (s' i)))
        calc
          (Fintype.card α : ℝ)⁻¹ * ∑ x : α, (b + X x)⁻¹
            ≤ (Fintype.card α : ℝ)⁻¹ * ∑ x : α, ((1 - X x) * b⁻¹ + X x * (b + 1)⁻¹) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
                (inv_nonneg.mpr hcard_pos.le)
              exact inv_add_le_linear_of_mem_Icc hb (hX0 x) (hX1 x)
          _ = ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, (1 - X x)) * b⁻¹ +
                ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, X x) * (b + 1)⁻¹ := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_add]
              ring
          _ = (1 - p) * b⁻¹ + p * ((a + 1) + ∑ i : Fin m, X (s' i))⁻¹ := by
              rw [hp_compl]
              have hb1 : b + 1 = (a + 1) + ∑ i : Fin m, X (s' i) := by dsimp only [b]; ring
              rw [hb1]
      calc
        (Fintype.card (Fin m → α) : ℝ)⁻¹ *
            ∑ s' : Fin m → α, (Fintype.card α : ℝ)⁻¹ *
              ∑ x : α, ((a + ∑ i : Fin m, X (s' i)) + X x)⁻¹
          ≤ (Fintype.card (Fin m → α) : ℝ)⁻¹ *
              ∑ s' : Fin m → α, ((1 - p) * (a + ∑ i : Fin m, X (s' i))⁻¹ +
                p * ((a + 1) + ∑ i : Fin m, X (s' i))⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ hinner s')
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (1 - p) * ((Fintype.card (Fin m → α) : ℝ)⁻¹ *
                ∑ s' : Fin m → α, (a + ∑ i : Fin m, X (s' i))⁻¹) +
              p * ((Fintype.card (Fin m → α) : ℝ)⁻¹ *
                ∑ s' : Fin m → α, ((a + 1) + ∑ i : Fin m, X (s' i))⁻¹) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
            ring
    have hp0 : 0 ≤ p := mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun x _ ↦ hX0 x)
    have hp1 : p ≤ 1 := by
      calc
        p ≤ (Fintype.card α : ℝ)⁻¹ * ∑ _x : α, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hX1 x)
              (inv_nonneg.mpr hcard_pos.le)
        _ = 1 := by simp
    have hih1 := ih a ha
    have hih2 := ih (a + 1) (by linarith)
    -- Combine the two binomial sums via Pascal's identity.
    have hcomb :
        (1 - p) * (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * (a + (j : ℝ))⁻¹) +
          p * (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * ((a + 1) + (j : ℝ))⁻¹) =
          ∑ j ∈ Finset.range (m + 2),
            ((m + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m + 1 - j) * (a + (j : ℝ))⁻¹ := by
      rw [Finset.sum_range_succ' (f := fun j ↦
          ((m + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m + 1 - j) * (a + (j : ℝ))⁻¹) (m + 1)]
      rw [Finset.sum_range_succ' (f := fun j ↦
          (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * (a + (j : ℝ))⁻¹) m]
      rw [Finset.sum_range_succ (f := fun j ↦
          (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * ((a + 1) + (j : ℝ))⁻¹) m]
      rw [Finset.sum_range_succ (f := fun j ↦
          ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) *
            (a + ((j + 1 : ℕ) : ℝ))⁻¹) m]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hmid :
          ∑ j ∈ Finset.range m,
              (1 - p) * ((m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)) *
                (a + ((j + 1 : ℕ) : ℝ))⁻¹) +
            ∑ j ∈ Finset.range m,
              p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * ((a + 1) + (j : ℝ))⁻¹) =
            ∑ j ∈ Finset.range m,
              ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) *
                (a + ((j + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hch : ((m + 1).choose (j + 1) : ℝ) = (m.choose j : ℝ) + (m.choose (j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ m j
        have hexp1 : m - (j + 1) + 1 = m - j := by omega
        have hpow1 : (1 - p) * (1 - p) ^ (m - (j + 1)) = (1 - p) ^ (m - j) := by
          rw [mul_comm, ← pow_succ, hexp1]
        have hpow2 : p * p ^ j = p ^ (j + 1) := by rw [mul_comm, ← pow_succ]
        have hsub : m + 1 - (j + 1) = m - j := by omega
        have hadd : (a + 1) + (j : ℝ) = a + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hch, hsub, hadd]
        calc
          (1 - p) * ((m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)) *
              (a + ((j + 1 : ℕ) : ℝ))⁻¹) +
            p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * (a + ((j + 1 : ℕ) : ℝ))⁻¹)
            = (m.choose (j + 1) : ℝ) * p ^ (j + 1) * ((1 - p) * (1 - p) ^ (m - (j + 1))) *
                (a + ((j + 1 : ℕ) : ℝ))⁻¹ +
              (m.choose j : ℝ) * (p * p ^ j) * (1 - p) ^ (m - j) *
                (a + ((j + 1 : ℕ) : ℝ))⁻¹ := by ring
          _ = (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) *
                (a + ((j + 1 : ℕ) : ℝ))⁻¹ +
              (m.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) *
                (a + ((j + 1 : ℕ) : ℝ))⁻¹ := by rw [hpow1, hpow2]
          _ = ((m.choose j : ℝ) + (m.choose (j + 1) : ℝ)) * p ^ (j + 1) * (1 - p) ^ (m - j) *
                (a + ((j + 1 : ℕ) : ℝ))⁻¹ := by ring
      have h0 : (1 - p) * ((m.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (m - 0) * (a + (0 : ℕ))⁻¹) =
          ((m + 1).choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (m + 1 - 0) * (a + (0 : ℕ))⁻¹ := by
        simp [pow_succ']; ring
      have hlast : p * ((m.choose m : ℝ) * p ^ m * (1 - p) ^ (m - m) * ((a + 1) + (m : ℝ))⁻¹) =
          ((m + 1).choose (m + 1) : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1 - (m + 1)) *
            (a + ((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hadd : (a + 1) + (m : ℝ) = a + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        simp [hadd, pow_succ']; ring
      linarith
    calc
      (Fintype.card (Fin (m + 1) → α) : ℝ)⁻¹ *
          ∑ s : Fin (m + 1) → α, (a + ∑ i : Fin (m + 1), X (s i))⁻¹
        ≤ (1 - p) * ((Fintype.card (Fin m → α) : ℝ)⁻¹ *
              ∑ s' : Fin m → α, (a + ∑ i : Fin m, X (s' i))⁻¹) +
            p * ((Fintype.card (Fin m → α) : ℝ)⁻¹ *
              ∑ s' : Fin m → α, ((a + 1) + ∑ i : Fin m, X (s' i))⁻¹) := hstep1
      _ ≤ (1 - p) * (∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * (a + (j : ℝ))⁻¹) +
            p * (∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * ((a + 1) + (j : ℝ))⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left hih1 (by linarith))
            (mul_le_mul_of_nonneg_left hih2 hp0)
      _ = ∑ j ∈ Finset.range (m + 2),
            ((m + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m + 1 - j) * (a + (j : ℝ))⁻¹ := hcomb

/-- Exact binomial-sum bound: for `N_s ≥ 1` and `p ∈ [0, 1]`,
`N_s * p * \sum_{j=0}^{N_s} \binom{N_s}{j} p^j (1-p)^{N_s-j} / (j + 1)
= \frac{N_s}{N_s + 1} (1 - (1 - p)^{N_s + 1}) < 1`. -/
private lemma mul_binomial_inv_succ_lt_one {N_s : ℕ} (_hNs : 0 < N_s) {p : ℝ}
    (hp1 : p ≤ 1) :
    (N_s : ℝ) * p * ∑ j ∈ Finset.range (N_s + 1),
        (N_s.choose j : ℝ) * p ^ j * (1 - p) ^ (N_s - j) * (1 + (j : ℝ))⁻¹ < 1 := by
  have hNs1_pos : (0 : ℝ) < (N_s : ℝ) + 1 := by positivity
  have hsum_eq :
      (N_s : ℝ) * p * ∑ j ∈ Finset.range (N_s + 1),
          (N_s.choose j : ℝ) * p ^ j * (1 - p) ^ (N_s - j) * (1 + (j : ℝ))⁻¹ =
        ((N_s : ℝ) / ((N_s : ℝ) + 1)) * (1 - (1 - p) ^ (N_s + 1)) := by
    have hbinom : ∑ j ∈ Finset.range (N_s + 2),
        ((N_s + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (N_s + 1 - j) = 1 := by
      have h := add_pow p (1 - p) (N_s + 1)
      rw [add_sub_cancel, one_pow] at h
      refine (Finset.sum_congr rfl fun j _ ↦ by ring).trans h.symm
    rw [Finset.sum_range_succ' (f := fun j ↦
      ((N_s + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (N_s + 1 - j)) (N_s + 1)] at hbinom
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hbinom
    have htail : ∑ j ∈ Finset.range (N_s + 1),
        ((N_s + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N_s - j) =
        1 - (1 - p) ^ (N_s + 1) := by
      have heq : ∑ j ∈ Finset.range (N_s + 1),
          ((N_s + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N_s - j) =
          ∑ j ∈ Finset.range (N_s + 1),
          ((N_s + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N_s + 1 - (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [heq]; linarith
    rw [← htail, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch : ((N_s + 1 : ℕ) : ℝ) * (N_s.choose j : ℝ) =
        ((N_s + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq N_s j
    push_cast at hch
    have hj1_pos : (0 : ℝ) < 1 + (j : ℝ) := by positivity
    have hpow : p * p ^ j = p ^ (j + 1) := by rw [mul_comm, ← pow_succ]
    field_simp [hNs1_pos.ne', hj1_pos.ne']
    calc
      p * (N_s.choose j : ℝ) * p ^ j * (1 - p) ^ (N_s - j) * ((N_s : ℝ) + 1)
        = (((N_s : ℝ) + 1) * (N_s.choose j : ℝ)) * (p * p ^ j) *
            (1 - p) ^ (N_s - j) := by ring
      _ = (((N_s + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * p ^ (j + 1) *
            (1 - p) ^ (N_s - j) := by rw [hch, hpow]
      _ = (1 - p) ^ (N_s - j) * (1 + (j : ℝ)) * ((N_s + 1).choose (j + 1) : ℝ) *
            p ^ (j + 1) := by ring
  rw [hsum_eq]
  have h1 : 1 - (1 - p) ^ (N_s + 1) ≤ 1 := by
    have : 0 ≤ (1 - p) ^ (N_s + 1) := pow_nonneg (by linarith) _
    linarith
  have hfrac : (N_s : ℝ) / ((N_s : ℝ) + 1) < 1 := by
    rw [div_lt_one hNs1_pos]; linarith
  have hfrac_nn : 0 ≤ (N_s : ℝ) / ((N_s : ℝ) + 1) := div_nonneg (Nat.cast_nonneg _) hNs1_pos.le
  calc
    (N_s : ℝ) / ((N_s : ℝ) + 1) * (1 - (1 - p) ^ (N_s + 1))
      ≤ (N_s : ℝ) / ((N_s : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left h1 hfrac_nn
    _ < 1 := by linarith

/-- Theorem 9 (`main.tex:425-459`), unconditional correctness of Algorithm 2 (`CBNE-Var`):
for ANY simplicial complex `\Gamma`, `N_s \ge 1`, `C > 0` with `\|H\ket{\sigma}\|_1 \le C` for all
`\sigma \in S_k`, and any `\epsilon, \eta > 0`, executing Algorithm 2 produces an
`(\epsilon, \eta)`-estimate for the normalized trace `\frac{1}{|S_k|} \mathrm{tr}(H^\ell)`
(with strict failure probability `< \eta`, unconditionally without modifying Algorithm 2). -/
theorem cbneVar_isEpsEtaEstimate {n k ℓ N_s : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)]
    {C ε η : ℝ} (hC_pos : 0 < C) (hC : ∀ σ : KSimplex Γ k, colOneNormH Γ k σ ≤ C)
    (hε : 0 < ε) (hη : 0 < η) (hNs : 0 < N_s) :
    IsEpsEtaEstimate (cbneVarOutputMeasure Γ k ℓ N_s C ε η) id
      ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace) ε η := by
  rw [isEpsEtaEstimate_iff]
  set μ := (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace
  have hA_meas : MeasurableSet {x : ℝ | ε < |x - μ|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const μ))
  change (cbneVarOutputMeasure Γ k ℓ N_s C ε η).real {x : ℝ | ε < |x - μ|} < η
  rw [cbneVarOutputMeasure_real_apply Γ k ℓ N_s C ε η hA_meas]
  -- Normalize `X σ := \|H|σ⟩\|_1^{2ℓ} / C^{2ℓ} ∈ [0, 1]`.
  let X : KSimplex Γ k → ℝ := fun σ ↦ (colOneNormH Γ k σ) ^ (2 * ℓ) / C ^ (2 * ℓ)
  have hC2_pos : 0 < C ^ (2 * ℓ) := pow_pos hC_pos (2 * ℓ)
  have hX0 : ∀ σ, 0 ≤ X σ := fun σ ↦ div_nonneg (pow_nonneg (colOneNormH_nonneg Γ σ) _) hC2_pos.le
  have hX1 : ∀ σ, X σ ≤ 1 := fun σ ↦
    (div_le_one hC2_pos).mpr (pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) (hC σ) _)
  let p : ℝ := (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * ∑ σ : KSimplex Γ k, X σ
  have hp_eq : p = varianceBoundMean Γ k ℓ / C ^ (2 * ℓ) := by
    simp only [p, X, varianceBoundMean_eq, ← Finset.sum_div]
    ring
  have hp0 : 0 ≤ p := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun σ _ ↦ hX0 σ)
  have hp1 : p ≤ 1 := by
    rw [hp_eq, div_le_one hC2_pos, varianceBoundMean_eq]
    have hcard_ne : (Fintype.card (KSimplex Γ k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * ∑ σ : KSimplex Γ k, (colOneNormH Γ k σ) ^ (2 * ℓ)
        ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * ∑ _σ : KSimplex Γ k, C ^ (2 * ℓ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun σ _ ↦ pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) (hC σ) _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = C ^ (2 * ℓ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_ne, one_mul]
  -- Conditional Chebyshev bound for each Stage-1 sample `s`.
  have hcond : ∀ s : Fin N_s → KSimplex Γ k,
      (Measure.pi fun _ : Fin (cbneVarPathSamples C ε η ℓ N_s
          (varianceBoundEstimator Γ k ℓ N_s s)) ↦ pathMeasure Γ k ℓ).real
        {ωs | cbneMeanEstimator Γ k ℓ
          (cbneVarPathSamples C ε η ℓ N_s (varianceBoundEstimator Γ k ℓ N_s s)) ωs ∈
          {x : ℝ | ε < |x - μ|}} ≤
        η * (N_s : ℝ) * p * (1 + ∑ i : Fin N_s, X (s i))⁻¹ := by
    intro s
    set Vhat := varianceBoundEstimator Γ k ℓ N_s s
    set Np := cbneVarPathSamples C ε η ℓ N_s Vhat
    have hVhat_nn : 0 ≤ Vhat := varianceBoundEstimator_nonneg Γ k ℓ N_s s
    have hNp_pos : 0 < Np := cbneVarPathSamples_pos hC_pos hε hη hNs hVhat_nn
    have hNp_ge : (η * ε ^ 2)⁻¹ * (Vhat + C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ)) ≤ (Np : ℝ) :=
      Nat.le_ceil _
    -- Apply Chebyshev to the `Np`-sample mean of `pathEstimator`.
    let P := Measure.pi fun _ : Fin Np ↦ pathMeasure Γ k ℓ
    have hX_mem : MemLp (pathEstimator Γ k ℓ) 2 (pathMeasure Γ k ℓ) := MemLp.of_discrete
    have hXi_mem : ∀ i : Fin Np,
        MemLp (fun ωs : Fin Np → Fin (ℓ + 1) → KSimplex Γ k ↦ pathEstimator Γ k ℓ (ωs i)) 2 P :=
      fun i ↦ hX_mem.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin Np ↦ pathMeasure Γ k ℓ) i)
    have havg_mem : MemLp (cbneMeanEstimator Γ k ℓ Np) 2 P := by
      have heq : cbneMeanEstimator Γ k ℓ Np =
          fun ωs ↦ (Np : ℝ)⁻¹ * ∑ i : Fin Np, pathEstimator Γ k ℓ (ωs i) := rfl
      rw [heq]
      exact (memLp_finsetSum Finset.univ fun i _ ↦ hXi_mem i).const_mul _
    have hmean_avg : P[cbneMeanEstimator Γ k ℓ Np] = μ := by
      have heq : cbneMeanEstimator Γ k ℓ Np =
          fun ωs ↦ (Np : ℝ)⁻¹ * ∑ i : Fin Np, pathEstimator Γ k ℓ (ωs i) := rfl
      rw [heq, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ (hXi_mem i).integrable one_le_two]
      have hmi : ∀ i : Fin Np, P[fun ωs ↦ pathEstimator Γ k ℓ (ωs i)] = μ := by
        intro i
        have hmp := measurePreserving_eval (fun _ : Fin Np ↦ pathMeasure Γ k ℓ) i
        have hmap : Measure.map (Function.eval i) P = pathMeasure Γ k ℓ := hmp.map_eq
        dsimp only [μ]
        rw [← expectation_pathEstimator_eq_normalizedTrace Γ, ← hmap]
        exact (integral_map (measurable_pi_apply i).aemeasurable
          (hmap.symm ▸ hX_mem.aestronglyMeasurable)).symm
      simp_rw [hmi]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNp_ne : (Np : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp_pos.ne'
      field_simp [hNp_ne]
    have hvar_avg : variance (cbneMeanEstimator Γ k ℓ Np) P =
        variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) / (Np : ℝ) := by
      have heq : cbneMeanEstimator Γ k ℓ Np =
          fun ωs ↦ (Np : ℝ)⁻¹ * ∑ i : Fin Np, pathEstimator Γ k ℓ (ωs i) := rfl
      rw [heq, variance_const_mul]
      have hsum_var : variance (fun ωs : Fin Np → Fin (ℓ + 1) → KSimplex Γ k ↦
            ∑ i : Fin Np, pathEstimator Γ k ℓ (ωs i)) P =
          ∑ _i : Fin Np, variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) := by
        have h := variance_sum_pi (μ := fun _ : Fin Np ↦ pathMeasure Γ k ℓ)
          (X := fun _ ↦ pathEstimator Γ k ℓ) (fun _ ↦ hX_mem)
        have hfun : (∑ i : Fin Np, fun ωs : Fin Np → Fin (ℓ + 1) → KSimplex Γ k ↦
              pathEstimator Γ k ℓ (ωs i)) =
            fun ωs ↦ ∑ i : Fin Np, pathEstimator Γ k ℓ (ωs i) :=
          funext fun ωs ↦ Finset.sum_apply ωs Finset.univ _
        rw [hfun] at h
        simpa [P] using h
      rw [hsum_var]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNp_ne : (Np : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp_pos.ne'
      field_simp [hNp_ne]
    have hcheb : P.real {ωs | cbneMeanEstimator Γ k ℓ Np ωs ∈ {x : ℝ | ε < |x - μ|}} ≤
        variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) / ((Np : ℝ) * ε ^ 2) := by
      have hsub : {ωs | cbneMeanEstimator Γ k ℓ Np ωs ∈ {x : ℝ | ε < |x - μ|}} ⊆
          {ωs | ε ≤ |cbneMeanEstimator Γ k ℓ Np ωs - P[cbneMeanEstimator Γ k ℓ Np]|} := by
        intro ωs hωs
        simp only [Set.mem_ofPred_eq] at hωs ⊢
        rw [hmean_avg]
        exact le_of_lt hωs
      calc
        P.real {ωs | cbneMeanEstimator Γ k ℓ Np ωs ∈ {x : ℝ | ε < |x - μ|}}
          ≤ P.real {ωs | ε ≤ |cbneMeanEstimator Γ k ℓ Np ωs - P[cbneMeanEstimator Γ k ℓ Np]|} :=
            measureReal_mono hsub
        _ ≤ variance (cbneMeanEstimator Γ k ℓ Np) P / ε ^ 2 :=
            chebyshev_inequality havg_mem hε
        _ = variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) / ((Np : ℝ) * ε ^ 2) := by
            rw [hvar_avg, div_div]
    -- Use `Var ≤ varianceBoundMean` and `Np * ε^2 ≥ η⁻¹ * (Vhat + C^{2ℓ}/√N_s)`.
    have hdenom_pos : 0 < Vhat + C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ) := by
      have : 0 < C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ) :=
        div_pos hC2_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs))
      linarith
    have hNs_pos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hNs
    have hsqrt_le : Real.sqrt (N_s : ℝ) ≤ (N_s : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N_s : ℝ) := by exact_mod_cast hNs
      have hsq : Real.sqrt (N_s : ℝ) ^ 2 ≤ (N_s : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hNs_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg (N_s : ℝ)]
    have hinv_le : C ^ (2 * ℓ) / (N_s : ℝ) ≤ C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ) :=
      div_le_div_of_nonneg_left hC2_pos.le (Real.sqrt_pos.mpr hNs_pos) hsqrt_le
    have hNpε : (Vhat + C ^ (2 * ℓ) / (N_s : ℝ)) / η ≤ (Np : ℝ) * ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hNp_ge (sq_nonneg ε)
      have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
      have hrew : (η * ε ^ 2)⁻¹ * (Vhat + C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ)) * ε ^ 2 =
          (Vhat + C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ)) / η := by
        field_simp [hη.ne', hε2]
      rw [hrew] at hmul
      have hle : (Vhat + C ^ (2 * ℓ) / (N_s : ℝ)) / η ≤
          (Vhat + C ^ (2 * ℓ) / Real.sqrt (N_s : ℝ)) / η :=
        div_le_div_of_nonneg_right (by linarith) hη.le
      exact hle.trans hmul
    have hdenom2_pos : 0 < (Vhat + C ^ (2 * ℓ) / (N_s : ℝ)) / η :=
      div_pos (by linarith [div_pos hC2_pos hNs_pos]) hη
    have hvar_bd : variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) ≤ varianceBoundMean Γ k ℓ :=
      variance_pathEstimator_le_upper_bound Γ
    have hbound2 :
        variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) / ((Np : ℝ) * ε ^ 2) ≤
          varianceBoundMean Γ k ℓ / ((Vhat + C ^ (2 * ℓ) / (N_s : ℝ)) / η) := by
      calc
        variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) / ((Np : ℝ) * ε ^ 2)
          ≤ varianceBoundMean Γ k ℓ / ((Np : ℝ) * ε ^ 2) :=
            div_le_div_of_nonneg_right hvar_bd (by positivity)
        _ ≤ varianceBoundMean Γ k ℓ / ((Vhat + C ^ (2 * ℓ) / (N_s : ℝ)) / η) :=
            div_le_div_of_nonneg_left (varianceBoundMean_nonneg Γ k ℓ) hdenom2_pos hNpε
    have halg : varianceBoundMean Γ k ℓ / ((Vhat + C ^ (2 * ℓ) / (N_s : ℝ)) / η) =
        η * (N_s : ℝ) * p * (1 + ∑ i : Fin N_s, X (s i))⁻¹ := by
      have hVhat_eq : Vhat = C ^ (2 * ℓ) / (N_s : ℝ) * ∑ i : Fin N_s, X (s i) := by
        simp only [Vhat, varianceBoundEstimator_eq, X, ← Finset.sum_div]
        field_simp [hC2_pos.ne', hNs_pos.ne']
      have hmean_eq : varianceBoundMean Γ k ℓ = p * C ^ (2 * ℓ) := by
        rw [hp_eq, div_mul_cancel₀ _ hC2_pos.ne']
      have hsum_pos : 0 < 1 + ∑ i : Fin N_s, X (s i) := by
        have := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hX0 (s i)
        linarith
      have hsum_pos' : ∑ i : Fin N_s, X (s i) + 1 ≠ 0 := by linarith
      rw [hVhat_eq, hmean_eq]
      field_simp [hC2_pos.ne', hNs_pos.ne', hη.ne', hsum_pos.ne', hsum_pos']
      ring
    exact (hcheb.trans hbound2).trans (le_of_eq halg)
  -- Average the conditional bound over `s` and apply convexity + binomial bound!
  calc
    (Fintype.card (Fin N_s → KSimplex Γ k) : ℝ)⁻¹ *
        ∑ s : Fin N_s → KSimplex Γ k,
          (Measure.pi fun _ : Fin (cbneVarPathSamples C ε η ℓ N_s
              (varianceBoundEstimator Γ k ℓ N_s s)) ↦ pathMeasure Γ k ℓ).real
            {ωs | cbneMeanEstimator Γ k ℓ
              (cbneVarPathSamples C ε η ℓ N_s (varianceBoundEstimator Γ k ℓ N_s s)) ωs ∈
              {x : ℝ | ε < |x - μ|}}
      ≤ (Fintype.card (Fin N_s → KSimplex Γ k) : ℝ)⁻¹ *
          ∑ s : Fin N_s → KSimplex Γ k, η * (N_s : ℝ) * p * (1 + ∑ i : Fin N_s, X (s i))⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hcond s)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = η * ((N_s : ℝ) * p * ((Fintype.card (Fin N_s → KSimplex Γ k) : ℝ)⁻¹ *
          ∑ s : Fin N_s → KSimplex Γ k, (1 + ∑ i : Fin N_s, X (s i))⁻¹)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ η * ((N_s : ℝ) * p * ∑ j ∈ Finset.range (N_s + 1),
          (N_s.choose j : ℝ) * p ^ j * (1 - p) ^ (N_s - j) * (1 + (j : ℝ))⁻¹) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Nat.cast_nonneg _) hp0)) hη.le
        exact uniform_avg_inv_add_sum_le_binomial X hX0 hX1 N_s 1 one_pos
    _ < η * 1 :=
        mul_lt_mul_of_pos_left (mul_binomial_inv_succ_lt_one hNs hp1) hη
    _ = η := mul_one η

/-! ### Sample Complexity of Algorithm 2 (Theorem 9, `main.tex:421-458`) -/

/-- Continuous optimization identity from `main.tex:423, 454-457`:
for `N_s^* = C^{4\ell/3} \epsilon^{-4/3} \eta^{-2/3}`,
`N_s^* + \frac{2 C^{2\ell}}{\eta \epsilon^2 \sqrt{N_s^*}} =
\frac{3 C^{4\ell/3}}{\eta^{2/3} \epsilon^{4/3}}`. -/
theorem cbneVar_continuous_tradeoff {C ε η : ℝ} (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) (ℓ : ℕ) :
    let Ns : ℝ := C ^ ((4 * (ℓ : ℝ)) / 3) * ε ^ (-(4 : ℝ) / 3) * η ^ (-(2 : ℝ) / 3)
    Ns + 2 * C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt Ns) =
      3 * C ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) := by
  intro Ns
  have hNs_eq : Ns = C ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) := by
    dsimp only [Ns]
    have hε' : ε ^ (-(4 : ℝ) / 3) = (ε ^ ((4 : ℝ) / 3))⁻¹ := by
      rw [neg_div, Real.rpow_neg hε.le]
    have hη' : η ^ (-(2 : ℝ) / 3) = (η ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [neg_div, Real.rpow_neg hη.le]
    rw [hε', hη']
    ring
  have hsqrt : Real.sqrt Ns =
      C ^ ((2 * (ℓ : ℝ)) / 3) / (η ^ ((1 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3)) := by
    rw [Real.sqrt_eq_rpow, hNs_eq, Real.div_rpow (Real.rpow_nonneg hC.le _) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hC.le, ← Real.rpow_mul hη.le, ← Real.rpow_mul hε.le]
    congr 1
    · congr 1; ring
    · congr 1
      · congr 1; ring
      · congr 1; ring
  have hterm : C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt Ns) =
      C ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) := by
    rw [hsqrt]
    have hC2 : C ^ (2 * ℓ) = C ^ ((4 * (ℓ : ℝ)) / 3) * C ^ ((2 * (ℓ : ℝ)) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hC]
      congr 1; push_cast; ring
    have hη1 : η = η ^ ((2 : ℝ) / 3) * η ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hη]
      norm_num
    have hε2 : ε ^ 2 = ε ^ ((4 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hε]
      congr 1; norm_num
    have hc_ne : C ^ ((2 * (ℓ : ℝ)) / 3) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
    have hη1_ne : η ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    have hε1_ne : ε ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have hη2_ne : η ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    have hε2_ne : ε ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have hrew :
        C ^ (2 * ℓ) / (η * ε ^ 2 *
            (C ^ ((2 * (ℓ : ℝ)) / 3) / (η ^ ((1 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3)))) =
          (C ^ ((4 * (ℓ : ℝ)) / 3) * C ^ ((2 * (ℓ : ℝ)) / 3)) /
            ((η ^ ((2 : ℝ) / 3) * η ^ ((1 : ℝ) / 3)) *
              (ε ^ ((4 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3)) *
              (C ^ ((2 * (ℓ : ℝ)) / 3) / (η ^ ((1 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3)))) := by
      rw [← hC2, ← hη1, ← hε2]
    rw [hrew]
    field_simp [hc_ne, hη1_ne, hε1_ne, hη2_ne, hε2_ne]
  rw [show 2 * C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt Ns) =
      2 * (C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt Ns)) by ring, hterm, hNs_eq]
  ring

/-- Conditional sample complexity of Algorithm 2 (Theorem 9, `main.tex:452-458`): on the good
Stage-1 event `|\hat{V} - \mu_V| \le C^{2\ell} / \sqrt{N_s}`, the total integer sample count
`N_s + N_p(\hat{V})` satisfies
`N_s + N_p(\hat{V}) \le \frac{3 C^{4\ell/3}}{\eta^{2/3} \epsilon^{4/3}} +
\frac{1}{\eta \epsilon^2} \mu_V + 2`. -/
theorem cbneVar_sampleComplexity_of_good_event {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) {C ε η : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η)
    (s : Fin (cbneVarSimplexSamples C ε η ℓ) → KSimplex Γ k)
    (hgood : |varianceBoundEstimator Γ k ℓ (cbneVarSimplexSamples C ε η ℓ) s -
        varianceBoundMean Γ k ℓ| ≤
      C ^ (2 * ℓ) / Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ)) :
    (cbneVarSimplexSamples C ε η ℓ : ℝ) +
        (cbneVarPathSamples C ε η ℓ (cbneVarSimplexSamples C ε η ℓ)
          (varianceBoundEstimator Γ k ℓ (cbneVarSimplexSamples C ε η ℓ) s) : ℝ) ≤
      3 * C ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) +
        (η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ + 2 := by
  let NsStar : ℝ := C ^ ((4 * (ℓ : ℝ)) / 3) * ε ^ (-(4 : ℝ) / 3) * η ^ (-(2 : ℝ) / 3)
  have hNsStar_pos : 0 < NsStar :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hε _))
      (Real.rpow_pos_of_pos hη _)
  have hNs_ge : NsStar ≤ (cbneVarSimplexSamples C ε η ℓ : ℝ) := Nat.le_ceil NsStar
  have hNs_lt : (cbneVarSimplexSamples C ε η ℓ : ℝ) < NsStar + 1 :=
    Nat.ceil_lt_add_one hNsStar_pos.le
  set Vhat := varianceBoundEstimator Γ k ℓ (cbneVarSimplexSamples C ε η ℓ) s
  have hV_le : Vhat ≤ varianceBoundMean Γ k ℓ + C ^ (2 * ℓ) /
      Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ) := by
    have := (abs_le.mp hgood).2
    linarith
  have hsqrt_le : Real.sqrt NsStar ≤ Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ) :=
    Real.sqrt_le_sqrt hNs_ge
  have hdiv_le : C ^ (2 * ℓ) / Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ) ≤
      C ^ (2 * ℓ) / Real.sqrt NsStar :=
    div_le_div_of_nonneg_left (pow_nonneg hC.le _) (Real.sqrt_pos.mpr hNsStar_pos) hsqrt_le
  have hNp_arg_nn : 0 ≤ (η * ε ^ 2)⁻¹ *
      (Vhat + C ^ (2 * ℓ) / Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ)) := by
    have hVnn := varianceBoundEstimator_nonneg Γ k ℓ (cbneVarSimplexSamples C ε η ℓ) s
    positivity
  have hNp_lt : (cbneVarPathSamples C ε η ℓ (cbneVarSimplexSamples C ε η ℓ) Vhat : ℝ) <
      (η * ε ^ 2)⁻¹ * (Vhat + C ^ (2 * ℓ) / Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ)) + 1 :=
    Nat.ceil_lt_add_one hNp_arg_nn
  have hηε_pos : 0 < (η * ε ^ 2)⁻¹ := inv_pos.mpr (mul_pos hη (sq_pos_of_pos hε))
  have htrade : NsStar + 2 * C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar) =
      3 * C ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) :=
    cbneVar_continuous_tradeoff hC hε hη ℓ
  have hstep : (η * ε ^ 2)⁻¹ * (Vhat +
    C ^ (2 * ℓ) / Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ)) ≤
      (η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ +
        2 * C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar) := by
    have hsum : Vhat + C ^ (2 * ℓ) / Real.sqrt (cbneVarSimplexSamples C ε η ℓ : ℝ) ≤
        varianceBoundMean Γ k ℓ + 2 * (C ^ (2 * ℓ) / Real.sqrt NsStar) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hηε_pos.le
    have heq : (η * ε ^ 2)⁻¹ * (varianceBoundMean Γ k ℓ + 2 * (C ^ (2 * ℓ) / Real.sqrt NsStar)) =
        (η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ +
          2 * C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar) := by
      have hne1 : η * ε ^ 2 ≠ 0 := (mul_pos hη (sq_pos_of_pos hε)).ne'
      have hne2 : Real.sqrt NsStar ≠ 0 := (Real.sqrt_pos.mpr hNsStar_pos).ne'
      field_simp [hne1, hne2]
    linarith
  linarith

/-- Unconditional expected total sample complexity of Algorithm 2 (Theorem 9):
averaging `N_s + N_p(\hat{V})` over Stage-1 simplex samples gives
`\mathbb{E}[N_s + N_p(\hat{V})] \le \frac{3 C^{4\ell/3}}{\eta^{2/3} \epsilon^{4/3}} +
\frac{1}{\eta \epsilon^2} \mu_V + 2`. -/
theorem cbneVar_expected_sampleComplexity {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)]
    {C ε η : ℝ} (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) :
    ∫ s, ((cbneVarSimplexSamples C ε η ℓ : ℝ) +
          (cbneVarPathSamples C ε η ℓ (cbneVarSimplexSamples C ε η ℓ)
            (varianceBoundEstimator Γ k ℓ (cbneVarSimplexSamples C ε η ℓ) s) : ℝ))
        ∂(Measure.pi fun _ : Fin (cbneVarSimplexSamples C ε η ℓ) ↦ uniformSimplexMeasure Γ k) ≤
      3 * C ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) +
        (η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ + 2 := by
  let Ns := cbneVarSimplexSamples C ε η ℓ
  let P := Measure.pi fun _ : Fin Ns ↦ uniformSimplexMeasure Γ k
  let NsStar : ℝ := C ^ ((4 * (ℓ : ℝ)) / 3) * ε ^ (-(4 : ℝ) / 3) * η ^ (-(2 : ℝ) / 3)
  have hNsStar_pos : 0 < NsStar :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hε _))
      (Real.rpow_pos_of_pos hη _)
  have hNs_pos : 0 < Ns := cbneVarSimplexSamples_pos hC hε hη ℓ
  have hNs_ge : NsStar ≤ (Ns : ℝ) := Nat.le_ceil NsStar
  have hNs_lt : (Ns : ℝ) < NsStar + 1 := Nat.ceil_lt_add_one hNsStar_pos.le
  have hsqrt_le : Real.sqrt NsStar ≤ Real.sqrt (Ns : ℝ) := Real.sqrt_le_sqrt hNs_ge
  have hdiv_le : C ^ (2 * ℓ) / Real.sqrt (Ns : ℝ) ≤ C ^ (2 * ℓ) / Real.sqrt NsStar :=
    div_le_div_of_nonneg_left (pow_nonneg hC.le _) (Real.sqrt_pos.mpr hNsStar_pos) hsqrt_le
  have hηε_pos : 0 < (η * ε ^ 2)⁻¹ := inv_pos.mpr (mul_pos hη (sq_pos_of_pos hε))
  -- Pointwise upper bound on the integrand by an affine function of `varianceBoundEstimator`.
  have hpt : ∀ s : Fin Ns → KSimplex Γ k,
      ((Ns : ℝ) + (cbneVarPathSamples C ε η ℓ Ns (varianceBoundEstimator Γ k ℓ Ns s) : ℝ)) ≤
        (NsStar + 1) +
          ((η * ε ^ 2)⁻¹ * varianceBoundEstimator Γ k ℓ Ns s +
            (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt NsStar) + 1) := by
    intro s
    have hVnn := varianceBoundEstimator_nonneg Γ k ℓ Ns s
    have hNp_lt : (cbneVarPathSamples C ε η ℓ Ns (varianceBoundEstimator Γ k ℓ Ns s) : ℝ) <
        (η * ε ^ 2)⁻¹ * (varianceBoundEstimator Γ k ℓ Ns s +
          C ^ (2 * ℓ) / Real.sqrt (Ns : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt (Ns : ℝ)) ≤
        (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt NsStar) :=
      mul_le_mul_of_nonneg_left hdiv_le hηε_pos.le
    rw [mul_add] at hNp_lt
    linarith
  have hmean_V : P[varianceBoundEstimator Γ k ℓ Ns] = varianceBoundMean Γ k ℓ := by
    have heq : varianceBoundEstimator Γ k ℓ Ns =
        fun s ↦ (Ns : ℝ)⁻¹ * ∑ i : Fin Ns, (colOneNormH Γ k (s i)) ^ (2 * ℓ) := rfl
    rw [heq, integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hmi : ∀ i : Fin Ns,
        P[fun s ↦ (colOneNormH Γ k (s i)) ^ (2 * ℓ)] = varianceBoundMean Γ k ℓ := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin Ns ↦ uniformSimplexMeasure Γ k) i
      have hmap : Measure.map (Function.eval i) P = uniformSimplexMeasure Γ k := hmp.map_eq
      rw [varianceBoundMean_eq, ← integral_uniformSimplexMeasure, ← hmap]
      exact (integral_map (μ := P) (φ := Function.eval i)
        (f := fun σ : KSimplex Γ k ↦ (colOneNormH Γ k σ) ^ (2 * ℓ))
        (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete.aestronglyMeasurable)).symm
    simp_rw [hmi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNs_ne : (Ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNs_pos.ne'
    field_simp [hNs_ne]
  have hint_le :
      ∫ s, ((Ns : ℝ) +
            (cbneVarPathSamples C ε η ℓ Ns (varianceBoundEstimator Γ k ℓ Ns s) : ℝ)) ∂P ≤
        (NsStar + 1) + ((η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ +
          (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt NsStar) + 1) := by
    calc
      ∫ s, ((Ns : ℝ) +
            (cbneVarPathSamples C ε η ℓ Ns (varianceBoundEstimator Γ k ℓ Ns s) : ℝ)) ∂P
        ≤ ∫ s, ((NsStar + 1) + ((η * ε ^ 2)⁻¹ * varianceBoundEstimator Γ k ℓ Ns s +
            (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt NsStar) + 1)) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (NsStar + 1) + ((η * ε ^ 2)⁻¹ * P[varianceBoundEstimator Γ k ℓ Ns] +
            (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt NsStar) + 1) := by
          rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
            integral_add Integrable.of_finite (integrable_const _),
            integral_add Integrable.of_finite (integrable_const _),
            integral_const_mul, integral_const, integral_const]
          simp [smul_eq_mul]
      _ = (NsStar + 1) + ((η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ +
            (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt NsStar) + 1) := by rw [hmean_V]
  have htrade : NsStar + 2 * C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar) =
      3 * C ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) :=
    cbneVar_continuous_tradeoff hC hε hη ℓ
  have hdiv_eq : (η * ε ^ 2)⁻¹ * (C ^ (2 * ℓ) / Real.sqrt NsStar) =
      C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar) := by
    have hne1 : η * ε ^ 2 ≠ 0 := (mul_pos hη (sq_pos_of_pos hε)).ne'
    have hne2 : Real.sqrt NsStar ≠ 0 := (Real.sqrt_pos.mpr hNsStar_pos).ne'
    field_simp [hne1, hne2]
  have hdiv_nn : 0 ≤ C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar) := by positivity
  have h2 : 2 * C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar) =
      2 * (C ^ (2 * ℓ) / (η * ε ^ 2 * Real.sqrt NsStar)) := by ring
  change ∫ s, ((Ns : ℝ) +
        (cbneVarPathSamples C ε η ℓ Ns (varianceBoundEstimator Γ k ℓ Ns s) : ℝ)) ∂P ≤ _
  linarith

/-- Theorem 9 specialized to general simplicial complexes (`C = n`, `main.tex:428`). -/
theorem cbneVar_sampleComplexity_general {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) (hk : 0 < k) [Nonempty (KSimplex Γ k)]
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    IsEpsEtaEstimate (cbneVarOutputMeasure Γ k ℓ (cbneVarSimplexSamples (n : ℝ) ε η ℓ) (n : ℝ) ε η)
        id ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace) ε η ∧
      ∫ s, ((cbneVarSimplexSamples (n : ℝ) ε η ℓ : ℝ) +
            (cbneVarPathSamples (n : ℝ) ε η ℓ (cbneVarSimplexSamples (n : ℝ) ε η ℓ)
              (varianceBoundEstimator Γ k ℓ (cbneVarSimplexSamples (n : ℝ) ε η ℓ) s) : ℝ))
          ∂(Measure.pi fun _ : Fin (cbneVarSimplexSamples (n : ℝ) ε η ℓ) ↦
            uniformSimplexMeasure Γ k) ≤
        3 * (n : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) +
          (η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ + 2 := by
  obtain ⟨σ₀⟩ := ‹Nonempty (KSimplex Γ k)›
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := σ₀.val.card_le_univ
    rw [σ₀.card_eq, Fintype.card_fin] at this
    exact Nat.cast_pos.mpr (by omega)
  exact ⟨cbneVar_isEpsEtaEstimate Γ hn_pos (colOneNormH_le_n Γ hk) hε hη
      (cbneVarSimplexSamples_pos hn_pos hε hη ℓ),
    cbneVar_expected_sampleComplexity Γ hn_pos hε hη⟩

/-- Theorem 9 specialized to clique complexes (`C = 2`, `main.tex:432`). -/
theorem cbneVar_sampleComplexity_clique {n k ℓ : ℕ}
    (G : SimpleGraph (Fin n)) (hk : 0 < k)
    [Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k)]
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
    IsEpsEtaEstimate (cbneVarOutputMeasure Γ k ℓ (cbneVarSimplexSamples 2 ε η ℓ) 2 ε η)
        id ((Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace) ε η ∧
      ∫ s, ((cbneVarSimplexSamples 2 ε η ℓ : ℝ) +
            (cbneVarPathSamples 2 ε η ℓ (cbneVarSimplexSamples 2 ε η ℓ)
              (varianceBoundEstimator Γ k ℓ (cbneVarSimplexSamples 2 ε η ℓ) s) : ℝ))
          ∂(Measure.pi fun _ : Fin (cbneVarSimplexSamples 2 ε η ℓ) ↦
            uniformSimplexMeasure Γ k) ≤
        3 * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) +
          (η * ε ^ 2)⁻¹ * varianceBoundMean Γ k ℓ + 2 := by
  intro Γ
  exact ⟨cbneVar_isEpsEtaEstimate Γ (by norm_num) (colOneNormH_cliqueComplex_le_two G hk) hε hη
      (cbneVarSimplexSamples_pos (by norm_num) hε hη ℓ),
    cbneVar_expected_sampleComplexity Γ (by norm_num) hε hη⟩

end Papers.arxiv_2509_16171
