module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11555.Defs
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Measurability, Prefix Invariance, and Canonical Gaussian LDS-BO Realizations

Foundational measurability, causal factorization, prefix invariance, and Gaussian state-space
realization infrastructure for finite-horizon linear dynamical systems with bilinear observations
($\mathrm{LDS\text{-}BO}$) on `ProbabilityTheory.IsGaussianRealization`, `Measure.infinitePi`, and
`ProbabilityTheory.multivariateGaussian` carriers:

1. **Borel measurability and causal factorization**: measurability of bilinear observation
   matrices, matrix operations, information-history extensions, closed-loop trajectories
   (`ldsboHistory`, `ldsboState`, `ldsboControl`, `ldsboOutput`, `finiteHorizonQuadraticCost`),
   and sequential bilinear Kalman filter recursions (`bilinearKalmanCov`, `bilinearKalmanState`).
2. **Prefix invariance**: invariance of `bilinearKalmanCov` and `bilinearKalmanState` on
   prefixes `s < t` and compatibility with `extendFinSeqZero` and `ldsboHistory`.
3. **Canonical Gaussian state-space realizations and non-vacuity**: `IsGaussianLDSBORealization`
   built on `ProbabilityTheory.IsGaussianRealization`, conditional shock independence
   (`indepFun_noise_history`), second-order moments (`memLp_x₀`, `memLp_w`, `memLp_z`), and the
   canonical product shock space witness (`CanonicalGaussianShockSpace`,
   `canonicalGaussianShockMeasure`, `isGaussianLDSBORealization_canonical`).

## Main declarations

- `Papers.arxiv_2504_11555.measurable_extendInfoHistory`,
  `Papers.arxiv_2504_11555.exists_measurable_ldsboStep_factor`,
  `Papers.arxiv_2504_11555.measurable_ldsboHistory`,
  `Papers.arxiv_2504_11555.measurable_ldsboState`,
  `Papers.arxiv_2504_11555.measurable_ldsboControl`,
  `Papers.arxiv_2504_11555.measurable_ldsboOutput`,
  `Papers.arxiv_2504_11555.measurable_finiteHorizonQuadraticCost`,
  `Papers.arxiv_2504_11555.measurable_bilinearKalmanCov`,
  `Papers.arxiv_2504_11555.measurable_bilinearKalmanState`.
- `Papers.arxiv_2504_11555.measurable_extendFinSeqZero`,
  `Papers.arxiv_2504_11555.bilinearKalmanCov_congr_lt`,
  `Papers.arxiv_2504_11555.bilinearKalmanState_congr_lt`,
  `Papers.arxiv_2504_11555.bilinearKalmanCov_extendFinSeqZero_ldsboHistory`,
  `Papers.arxiv_2504_11555.bilinearKalmanState_extendFinSeqZero_ldsboHistory`.
- `Papers.arxiv_2504_11555.IsGaussianLDSBORealization`,
  `Papers.arxiv_2504_11555.CanonicalGaussianShockSpace`,
  `Papers.arxiv_2504_11555.canonicalGaussianShockMeasure`,
  `Papers.arxiv_2504_11555.isGaussianLDSBORealization_canonical`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Assumption 1(i)–(ii) (`newfile.tex:1261-1262`), Definition 1 (`newfile.tex:1265-1267`):
  `IsGaussianLDSBORealization`, `CanonicalGaussianShockSpace`, `canonicalGaussianShockMeasure`,
  `isGaussianLDSBORealization_canonical`.
- Sec. 2.2 & Lemma 1 (`newfile.tex:1272-1298`, prefix invariance & causal measurability):
  `exists_measurable_ldsboStep_factor`, `measurable_bilinearKalmanCov`,
  `measurable_bilinearKalmanState`, `bilinearKalmanCov_extendFinSeqZero_ldsboHistory`,
  `bilinearKalmanState_extendFinSeqZero_ldsboHistory`.
-/

public section

open MeasureTheory ProbabilityTheory WithLp Filter
open scoped BigOperators Matrix ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2504_11555

/-! ### Section 1: Measurability and prefix invariance -/

section MeasurabilityAndPrefixes

/-- Appending `(u, y)` to a history is Borel measurable. -/
lemma measurable_extendInfoHistory {p m : Type*} (t : ℕ) :
    Measurable (fun q : InfoHistory p m t × (p → ℝ) × (m → ℝ) ↦
      extendInfoHistory q.1 q.2.1 q.2.2) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) (measurable_pi_iff.mpr fun i ↦ ?_)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [extendInfoHistory_fst, Fin.snoc_last] using (by fun_prop : Measurable
        (fun q : InfoHistory p m t × (p → ℝ) × (m → ℝ) ↦ q.2.1))
    · simpa only [extendInfoHistory_fst, Fin.snoc_castSucc] using (by fun_prop : Measurable
        (fun q : InfoHistory p m t × (p → ℝ) × (m → ℝ) ↦ q.1.1 j))
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [extendInfoHistory_snd, Fin.snoc_last] using (by fun_prop : Measurable
        (fun q : InfoHistory p m t × (p → ℝ) × (m → ℝ) ↦ q.2.2))
    · simpa only [extendInfoHistory_snd, Fin.snoc_castSucc] using (by fun_prop : Measurable
        (fun q : InfoHistory p m t × (p → ℝ) × (m → ℝ) ↦ q.1.2 j))

/-- Left multiplication by a constant matrix `M` is Borel measurable. -/
lemma measurable_mulVec_const {r d : Type*} [Fintype d] (M : Matrix r d ℝ) :
    Measurable (fun x : d → ℝ ↦ M *ᵥ x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Joint matrix-vector multiplication `(M, x) ↦ M *ᵥ x` is Borel measurable. -/
lemma measurable_matVec_pair {r d : Type*} [Fintype d] :
    Measurable (fun q : Matrix r d ℝ × (d → ℝ) ↦ q.1 *ᵥ q.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (Matrix.measurable_apply.comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)

/-- The bilinear observation matrix map `u ↦ bilinearObsMatrix C₀ C u` is Borel measurable. -/
lemma measurable_bilinearObsMatrix {m n p : Type*} [Fintype p]
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) :
    Measurable (fun u : p → ℝ ↦ bilinearObsMatrix C₀ C u) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [bilinearObsMatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_pi_apply k).mul measurable_const)

/-- Matrix inversion `M ↦ M⁻¹` on square real matrices is Borel measurable. -/
lemma measurable_matrix_inv {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (fun M : Matrix m m ℝ ↦ M⁻¹) := by
  have h_eq : (fun M : Matrix m m ℝ ↦ M⁻¹) = fun M ↦ Ring.inverse M.det • M.adjugate :=
    funext Matrix.inv_def
  have h_det : Measurable (fun M : Matrix m m ℝ ↦ Ring.inverse M.det) := by
    simp_rw [Ring.inverse_eq_inv]
    exact measurable_inv.comp (Continuous.measurable (by fun_prop))
  rw [h_eq]
  exact h_det.smul (Continuous.measurable (by fun_prop))

/-- Joint matrix multiplication `(A, B) ↦ A * B` is Borel measurable. -/
lemma measurable_matrix_mul {r s d : Type*} [Fintype s] :
    Measurable (fun q : Matrix r s ℝ × Matrix s d ℝ ↦ q.1 * q.2) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (Matrix.measurable_apply.comp measurable_fst).mul (Matrix.measurable_apply.comp measurable_snd)

private lemma measurable_matrix_transpose {r d α : Type*} [MeasurableSpace α]
    (f : α → Matrix r d ℝ) (hf : Measurable f) : Measurable (fun a ↦ (f a)ᵀ) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hf.eval_matrix

private lemma measurable_matrix_add {r d α : Type*} [MeasurableSpace α]
    {f g : α → Matrix r d ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a + g a) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hf.eval_matrix.add hg.eval_matrix

private lemma measurable_matrix_sub {r d α : Type*} [MeasurableSpace α]
    {f g : α → Matrix r d ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a - g a) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hf.eval_matrix.sub hg.eval_matrix

/-- Causal measurability factorization: at time $t$, `(ldsboHistory ... t, ldsboState ... t)` is a
deterministic Borel-measurable function of `(x₀, fun k : Fin t ↦ (w k, z k))`. -/
lemma exists_measurable_ldsboStep_factor {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ) :
    ∃ F : (n → ℝ) × (Fin t → (n → ℝ) × (m → ℝ)) → InfoHistory p m t × (n → ℝ),
      Measurable F ∧
      ∀ (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ),
        ldsboStep A B C₀ C x₀ w z μ t = F (x₀, fun k : Fin t ↦ (w k, z k)) := by
  induction t with
  | zero =>
      exact ⟨fun q ↦ ((fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i), q.1),
        measurable_const.prodMk measurable_fst,
        fun x₀ w z ↦ ldsboStep_zero A B C₀ C x₀ w z μ⟩
  | succ t ih =>
      obtain ⟨F, hF_meas, hF_eq⟩ := ih
      let step : (InfoHistory p m t × (n → ℝ)) × ((n → ℝ) × (m → ℝ)) →
          InfoHistory p m (t + 1) × (n → ℝ) := fun q ↦
        let ut := μ t q.1.1
        (extendInfoHistory q.1.1 ut (bilinearObsMatrix C₀ C ut *ᵥ q.1.2 + q.2.2),
         A *ᵥ q.1.2 + B *ᵥ ut + q.2.1)
      have hstep_meas : Measurable step := by
        have h_hist : Measurable (fun q : (InfoHistory p m t × (n → ℝ)) × ((n → ℝ) × (m → ℝ)) ↦
            q.1.1) := by fun_prop
        have h_state : Measurable (fun q : (InfoHistory p m t × (n → ℝ)) × ((n → ℝ) × (m → ℝ)) ↦
            q.1.2) := by fun_prop
        have h_ut := ((isMeasurableAdmissiblePolicy_iff μ).mp hμ t).comp h_hist
        have h_yt := (measurable_matVec_pair.comp
          (((measurable_bilinearObsMatrix C₀ C).comp h_ut).prodMk h_state)).add
          (by fun_prop : Measurable
            (fun q : (InfoHistory p m t × (n → ℝ)) × ((n → ℝ) × (m → ℝ)) ↦ q.2.2))
        exact Measurable.prodMk
          ((measurable_extendInfoHistory t).comp (h_hist.prodMk (h_ut.prodMk h_yt)))
          ((((measurable_mulVec_const A).comp h_state).add
            ((measurable_mulVec_const B).comp h_ut)).add
            (by fun_prop : Measurable
              (fun q : (InfoHistory p m t × (n → ℝ)) × ((n → ℝ) × (m → ℝ)) ↦ q.2.1)))
      let G : (n → ℝ) × (Fin (t + 1) → (n → ℝ) × (m → ℝ)) →
          InfoHistory p m (t + 1) × (n → ℝ) :=
        fun q ↦ step (F (q.1, Fin.init q.2), q.2 (Fin.last t))
      have hG_meas : Measurable G := by
        have hinit : Measurable (fun q : (n → ℝ) × (Fin (t + 1) → (n → ℝ) × (m → ℝ)) ↦
            (q.1, Fin.init q.2)) :=
          measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
            (measurable_pi_apply k.castSucc).comp measurable_snd)
        exact hstep_meas.comp ((hF_meas.comp hinit).prodMk
          ((measurable_pi_apply (Fin.last t)).comp measurable_snd))
      refine ⟨G, hG_meas, fun x₀ w z ↦ ?_⟩
      dsimp only [G, step]
      rw [ldsboStep_succ, hF_eq x₀ w z, Fin.init_def]
      simp only [Fin.val_castSucc, Fin.val_last]

/-- Measurability of the closed-loop information history `ldsboHistory ... t`. -/
lemma measurable_ldsboHistory {m n p Ω : Type*} [Fintype n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hz : ∀ k, Measurable (z k))
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ) :
    Measurable (fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) := by
  obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_ldsboStep_factor A B C₀ C hμ t
  have h_in : Measurable (fun ω ↦ (x₀ ω, fun k : Fin t ↦ (w k ω, z k ω))) :=
    hx₀.prodMk (measurable_pi_iff.mpr fun k ↦ (hw k).prodMk (hz k))
  simp_rw [ldsboHistory_def, hF_eq]
  exact measurable_fst.comp (hF_meas.comp h_in)

/-- Measurability of the closed-loop state `ldsboState ... t`. -/
lemma measurable_ldsboState {m n p Ω : Type*} [Fintype n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hz : ∀ k, Measurable (z k))
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ) :
    Measurable (fun ω ↦ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) := by
  obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_ldsboStep_factor A B C₀ C hμ t
  have h_in : Measurable (fun ω ↦ (x₀ ω, fun k : Fin t ↦ (w k ω, z k ω))) :=
    hx₀.prodMk (measurable_pi_iff.mpr fun k ↦ (hw k).prodMk (hz k))
  simp_rw [ldsboState_def, hF_eq]
  exact measurable_snd.comp (hF_meas.comp h_in)

/-- Measurability of the closed-loop control input `ldsboControl ... t`. -/
lemma measurable_ldsboControl {m n p Ω : Type*} [Fintype n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hz : ∀ k, Measurable (z k))
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ) :
    Measurable (fun ω ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) := by
  simp_rw [ldsboControl_def]
  exact ((isMeasurableAdmissiblePolicy_iff μ).mp hμ t).comp
    (measurable_ldsboHistory A B C₀ C hx₀ hw hz hμ t)

/-- Measurability of the closed-loop observation `ldsboOutput ... t`. -/
lemma measurable_ldsboOutput {m n p Ω : Type*} [Fintype n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hz : ∀ k, Measurable (z k))
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ) :
    Measurable (fun ω ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) := by
  simp_rw [ldsboOutput_def]
  exact (measurable_matVec_pair.comp
    (((measurable_bilinearObsMatrix C₀ C).comp
      (measurable_ldsboControl A B C₀ C hx₀ hw hz hμ t)).prodMk
      (measurable_ldsboState A B C₀ C hx₀ hw hz hμ t))).add (hz t)

private lemma measurable_dotProduct_mulVec_const {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    (M : Matrix d d ℝ) {v : Ω → d → ℝ} (hv : Measurable v) :
    Measurable (fun ω ↦ v ω ⬝ᵥ (M *ᵥ v ω)) := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i |>.comp hv).mul
      (measurable_pi_apply i |>.comp ((measurable_mulVec_const M).comp hv))

/-- Measurability of the finite-horizon quadratic cost functional along measurable state and
control processes. -/
lemma measurable_finiteHorizonQuadraticCost {n p Ω : Type*} [Fintype n] [Fintype p]
    [MeasurableSpace Ω] (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    {x : ℕ → Ω → n → ℝ} {u : ℕ → Ω → p → ℝ}
    (hx : ∀ t, Measurable (x t)) (hu : ∀ t, Measurable (u t)) :
    Measurable (fun ω ↦
      finiteHorizonQuadraticCost Q Q_T R T (fun t ↦ x t ω) (fun t ↦ u t ω)) := by
  simp_rw [finiteHorizonQuadraticCost_def]
  exact (measurable_dotProduct_mulVec_const Q_T (hx T)).add
    (Finset.measurable_sum (Finset.range T) fun t _ ↦
      (measurable_dotProduct_mulVec_const Q (hx t)).add
        (measurable_dotProduct_mulVec_const R (hu t)))

/-- Measurability of zero-extension `extendFinSeqZero` on prefixes of length `t`. -/
lemma measurable_extendFinSeqZero {α : Type*} [Zero α] [MeasurableSpace α] (t : ℕ) :
    Measurable (extendFinSeqZero (α := α) (t := t)) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  by_cases hs : s < t
  · simp_rw [extendFinSeqZero_of_lt _ hs]; exact measurable_pi_apply (⟨s, hs⟩ : Fin t)
  · simp_rw [extendFinSeqZero_of_not_lt _ hs]; exact measurable_const

/-- Prefix invariance of `bilinearKalmanCov` up to time `t`. -/
lemma bilinearKalmanCov_congr_lt {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (cov₀ : Matrix n n ℝ)
    {u₁ u₂ : ℕ → p → ℝ} {t : ℕ} (hu : ∀ s < t, u₁ s = u₂ s) :
    bilinearKalmanCov A C₀ C covW covZ cov₀ u₁ t =
      bilinearKalmanCov A C₀ C covW covZ cov₀ u₂ t := by
  induction t with
  | zero => rw [bilinearKalmanCov_zero, bilinearKalmanCov_zero]
  | succ t ih =>
      simp only [bilinearKalmanCov_succ]
      rw [ih (fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)), hu t (Nat.lt_succ_self t)]

/-- Prefix invariance of `bilinearKalmanState` up to time `t`. -/
lemma bilinearKalmanState_congr_lt {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) {u₁ u₂ : ℕ → p → ℝ} {y₁ y₂ : ℕ → m → ℝ}
    {t : ℕ} (hu : ∀ s < t, u₁ s = u₂ s) (hy : ∀ s < t, y₁ s = y₂ s) :
    bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u₁ y₁ t =
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u₂ y₂ t := by
  induction t with
  | zero => rw [bilinearKalmanState_zero, bilinearKalmanState_zero]
  | succ t ih =>
      simp only [bilinearKalmanState_succ]
      rw [ih (fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hy s (Nat.lt_succ_of_lt hs)),
        bilinearKalmanCov_congr_lt A C₀ C covW covZ cov₀ (fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)),
        hu t (Nat.lt_succ_self t), hy t (Nat.lt_succ_self t)]

/-- One-step recursion for `bilinearKalmanCov` evaluated on `Fin.snoc` zero-extensions. -/
lemma bilinearKalmanCov_extendFinSeqZero_snoc {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (cov₀ : Matrix n n ℝ)
    {t : ℕ} (u : Fin t → p → ℝ) (ut : p → ℝ) :
    bilinearKalmanCov A C₀ C covW covZ cov₀
        (extendFinSeqZero (Fin.snoc (α := fun _ ↦ p → ℝ) u ut)) (t + 1) =
      bilinearKalmanCovStep A C₀ C covW covZ
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero u) t) ut := by
  rw [bilinearKalmanCov_succ, extendFinSeqZero_snoc_self,
    bilinearKalmanCov_congr_lt A C₀ C covW covZ cov₀
      (fun s hs ↦ extendFinSeqZero_snoc_lt u ut hs)]

/-- One-step recursion for `bilinearKalmanState` evaluated on `Fin.snoc` zero-extensions. -/
lemma bilinearKalmanState_extendFinSeqZero_snoc {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) {t : ℕ} (u : Fin t → p → ℝ) (ut : p → ℝ)
    (y : Fin t → m → ℝ) (yt : m → ℝ) :
    bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (extendFinSeqZero (Fin.snoc (α := fun _ ↦ p → ℝ) u ut))
        (extendFinSeqZero (Fin.snoc (α := fun _ ↦ m → ℝ) y yt)) (t + 1) =
      bilinearKalmanStateStep A B C₀ C covZ
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero u) (extendFinSeqZero y) t)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero u) t) ut yt := by
  rw [bilinearKalmanState_succ, extendFinSeqZero_snoc_self, extendFinSeqZero_snoc_self,
    bilinearKalmanState_congr_lt A B C₀ C covW covZ xhat₀ cov₀
      (fun s hs ↦ extendFinSeqZero_snoc_lt u ut hs)
      (fun s hs ↦ extendFinSeqZero_snoc_lt y yt hs),
    bilinearKalmanCov_congr_lt A C₀ C covW covZ cov₀
      (fun s hs ↦ extendFinSeqZero_snoc_lt u ut hs)]

/-- Extraction of past controls and outputs at time `s < t` from `ldsboHistory ... t`. -/
lemma ldsboHistory_apply_lt {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m)
    {t s : ℕ} (hs : s < t) :
    (ldsboHistory A B C₀ C x₀ w z μ t).1 ⟨s, hs⟩ = ldsboControl A B C₀ C x₀ w z μ s ∧
      (ldsboHistory A B C₀ C x₀ w z μ t).2 ⟨s, hs⟩ = ldsboOutput A B C₀ C x₀ w z μ s := by
  induction t with
  | zero => exact absurd hs (Nat.not_lt_zero s)
  | succ t ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · obtain ⟨ih1, ih2⟩ := ih hlt
        refine ⟨?_, ?_⟩
        · rw [ldsboHistory_succ, extendInfoHistory_fst]
          exact (Fin.snoc_castSucc (α := fun _ ↦ p → ℝ)
            (ldsboControl A B C₀ C x₀ w z μ t) (ldsboHistory A B C₀ C x₀ w z μ t).1
            ⟨s, hlt⟩).trans ih1
        · rw [ldsboHistory_succ, extendInfoHistory_snd]
          exact (Fin.snoc_castSucc (α := fun _ ↦ m → ℝ)
            (ldsboOutput A B C₀ C x₀ w z μ t) (ldsboHistory A B C₀ C x₀ w z μ t).2
            ⟨s, hlt⟩).trans ih2
      · refine ⟨?_, ?_⟩
        · rw [ldsboHistory_succ, extendInfoHistory_fst]
          exact Fin.snoc_last (α := fun _ ↦ p → ℝ)
            (ldsboControl A B C₀ C x₀ w z μ s) (ldsboHistory A B C₀ C x₀ w z μ s).1
        · rw [ldsboHistory_succ, extendInfoHistory_snd]
          exact Fin.snoc_last (α := fun _ ↦ m → ℝ)
            (ldsboOutput A B C₀ C x₀ w z μ s) (ldsboHistory A B C₀ C x₀ w z μ s).2

/-- Compatibility of `bilinearKalmanCov` with `extendFinSeqZero` of `ldsboHistory`. -/
lemma bilinearKalmanCov_extendFinSeqZero_ldsboHistory {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (cov₀ : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ)
    (μ : AdmissiblePolicy p m) (t : ℕ) :
    bilinearKalmanCov A C₀ C covW covZ cov₀
        (extendFinSeqZero (ldsboHistory A B C₀ C x₀ w z μ t).1) t =
      bilinearKalmanCov A C₀ C covW covZ cov₀ (ldsboControl A B C₀ C x₀ w z μ) t :=
  bilinearKalmanCov_congr_lt A C₀ C covW covZ cov₀ fun s hs ↦ by
    rw [extendFinSeqZero_of_lt _ hs, (ldsboHistory_apply_lt A B C₀ C x₀ w z μ hs).1]

/-- Compatibility of `bilinearKalmanState` with `extendFinSeqZero` of `ldsboHistory`. -/
lemma bilinearKalmanState_extendFinSeqZero_ldsboHistory {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ)
    (μ : AdmissiblePolicy p m) (t : ℕ) :
    bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (extendFinSeqZero (ldsboHistory A B C₀ C x₀ w z μ t).1)
        (extendFinSeqZero (ldsboHistory A B C₀ C x₀ w z μ t).2) t =
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (ldsboControl A B C₀ C x₀ w z μ) (ldsboOutput A B C₀ C x₀ w z μ) t :=
  bilinearKalmanState_congr_lt A B C₀ C covW covZ xhat₀ cov₀
    (fun s hs ↦ by rw [extendFinSeqZero_of_lt _ hs, (ldsboHistory_apply_lt A B C₀ C x₀ w z μ hs).1])
    (fun s hs ↦ by rw [extendFinSeqZero_of_lt _ hs, (ldsboHistory_apply_lt A B C₀ C x₀ w z μ hs).2])

/-- Borel measurability of `bilinearKalmanCov ... t` as a function of the control sequence `u`. -/
lemma measurable_bilinearKalmanCov {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (cov₀ : Matrix n n ℝ) (t : ℕ) :
    Measurable (fun u : ℕ → p → ℝ ↦ bilinearKalmanCov A C₀ C covW covZ cov₀ u t) := by
  have hC := measurable_bilinearObsMatrix C₀ C
  have hCT := measurable_matrix_transpose _ hC
  induction t with
  | zero =>
      simp only [bilinearKalmanCov_zero]
      exact measurable_const
  | succ t ih =>
      simp only [bilinearKalmanCov_succ, bilinearKalmanCovStep_def,
        ProbabilityTheory.kalmanCovarianceStep_def]
      have hut : Measurable (fun u : ℕ → p → ℝ ↦ u t) := measurable_pi_apply t
      have hCu := hC.comp hut
      have hAP : Measurable (fun u : ℕ → p → ℝ ↦
          A * bilinearKalmanCov A C₀ C covW covZ cov₀ u t) :=
        measurable_matrix_mul.comp (measurable_const.prodMk ih)
      have hCP := measurable_matrix_mul.comp (hCu.prodMk ih)
      have hInv := measurable_matrix_inv.comp
        (measurable_matrix_add
          (measurable_matrix_mul.comp (hCP.prodMk (hCT.comp hut)))
          (measurable_const (a := covZ)))
      have h1 := measurable_matrix_mul.comp
        ((measurable_matrix_mul.comp (hAP.prodMk (hCT.comp hut))).prodMk hInv)
      have h3 := measurable_matrix_mul.comp ((measurable_matrix_mul.comp (h1.prodMk hCu)).prodMk ih)
      exact measurable_matrix_sub
        (measurable_matrix_add
          (measurable_matrix_mul.comp (hAP.prodMk (measurable_const (a := Aᵀ))))
          (measurable_const (a := covW)))
        (measurable_matrix_mul.comp (h3.prodMk (measurable_const (a := Aᵀ))))

/-- Borel measurability of `bilinearKalmanState ... t` as a function of `(u, y)`. -/
lemma measurable_bilinearKalmanState {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (t : ℕ) :
    Measurable (fun q : (ℕ → p → ℝ) × (ℕ → m → ℝ) ↦
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ q.1 q.2 t) := by
  have hC := measurable_bilinearObsMatrix C₀ C
  have hCT := measurable_matrix_transpose _ hC
  have hGain : Measurable (fun r : Matrix n n ℝ × (p → ℝ) ↦
      bilinearKalmanGain A C₀ C covZ r.1 r.2) := by
    simp only [bilinearKalmanGain_def]
    have hCu := hC.comp (measurable_snd : Measurable (fun r : Matrix n n ℝ × (p → ℝ) ↦ r.2))
    have hCuT := hCT.comp (measurable_snd : Measurable (fun r : Matrix n n ℝ × (p → ℝ) ↦ r.2))
    have hnegA : Measurable (fun r : Matrix n n ℝ × (p → ℝ) ↦ -A * r.1) :=
      measurable_matrix_mul.comp ((measurable_const (a := -A)).prodMk measurable_fst)
    have h1 := measurable_matrix_mul.comp (hnegA.prodMk hCuT)
    have hInv := measurable_matrix_inv.comp
      (measurable_matrix_add
        (measurable_matrix_mul.comp
          ((measurable_matrix_mul.comp (hCu.prodMk measurable_fst)).prodMk hCuT))
        (measurable_const (a := covZ)))
    exact measurable_matrix_mul.comp (h1.prodMk hInv)
  induction t with
  | zero =>
      simp only [bilinearKalmanState_zero]
      exact measurable_const
  | succ t ih =>
      simp only [bilinearKalmanState_succ, bilinearKalmanStateStep_def]
      have hut : Measurable (fun q : (ℕ → p → ℝ) × (ℕ → m → ℝ) ↦ q.1 t) :=
        (measurable_pi_apply t).comp measurable_fst
      have hyt : Measurable (fun q : (ℕ → p → ℝ) × (ℕ → m → ℝ) ↦ q.2 t) :=
        (measurable_pi_apply t).comp measurable_snd
      have hcov : Measurable (fun q : (ℕ → p → ℝ) × (ℕ → m → ℝ) ↦
          bilinearKalmanCov A C₀ C covW covZ cov₀ q.1 t) :=
        (measurable_bilinearKalmanCov A C₀ C covW covZ cov₀ t).comp measurable_fst
      have hinnov := hyt.sub (measurable_matVec_pair.comp ((hC.comp hut).prodMk ih))
      exact (((measurable_mulVec_const A).comp ih).add
        ((measurable_mulVec_const B).comp hut)).sub
        (measurable_matVec_pair.comp ((hGain.comp (hcov.prodMk hut)).prodMk hinnov))

end MeasurabilityAndPrefixes

/-! ### Section 2: Gaussian LDS-BO realizations and canonical shock space -/

section GaussianRealizations

/-- Gaussian state-space realization of $\mathrm{LDS\text{-}BO}$ on $(\Omega, P)$ built on
`ProbabilityTheory.IsGaussianRealization`: measurable shocks with $x_0 \sim \mathcal{N}(\hat{x}_0,
\Sigma_0)$, $w_t \sim \mathcal{N}(0, \Sigma_w)$, $z_t \sim \mathcal{N}(0, \Sigma_z)$ mutually
independent under $P$. -/
def IsGaussianLDSBORealization.{u} {m n : Type u} {Ω : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (xhat₀ : n → ℝ) (cov₀ covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (P : Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ) : Prop :=
  Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (z t)) ∧
    ProbabilityTheory.IsGaussianRealization xhat₀ cov₀ (fun _ ↦ covW) (fun _ ↦ covZ)
      P x₀ w z

/-- Definitional formula for `IsGaussianLDSBORealization`. -/
lemma isGaussianLDSBORealization_def.{u} {m n : Type u} {Ω : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (xhat₀ : n → ℝ) (cov₀ covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (P : Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ) :
    IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z =
      (Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (z t)) ∧
        ProbabilityTheory.IsGaussianRealization xhat₀ cov₀ (fun _ ↦ covW) (fun _ ↦ covZ)
          P x₀ w z) := by rfl

/-- Characterization of `IsGaussianLDSBORealization`. -/
@[grind =]
lemma isGaussianLDSBORealization_iff.{u} {m n : Type u} {Ω : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (xhat₀ : n → ℝ) (cov₀ covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (P : Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ) :
    IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z ↔
      Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (z t)) ∧
        ProbabilityTheory.IsGaussianRealization xhat₀ cov₀ (fun _ ↦ covW) (fun _ ↦ covZ)
          P x₀ w z := Iff.rfl

/-- Measurability of the initial state `x₀` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.measurable_x₀.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) :
    Measurable x₀ :=
  ((isGaussianLDSBORealization_iff _ _ _ _ _ _ _ _).mp hReal).1

/-- Measurability of the process noise `w t` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.measurable_w.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) :
    Measurable (w t) :=
  ((isGaussianLDSBORealization_iff _ _ _ _ _ _ _ _).mp hReal).2.1 t

/-- Measurability of the measurement noise `z t` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.measurable_z.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) :
    Measurable (z t) :=
  ((isGaussianLDSBORealization_iff _ _ _ _ _ _ _ _).mp hReal).2.2.1 t

/-- Underlying `ProbabilityTheory.IsGaussianRealization` from `IsGaussianLDSBORealization`. -/
lemma IsGaussianLDSBORealization.isGaussianRealization.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) :
    ProbabilityTheory.IsGaussianRealization xhat₀ cov₀ (fun _ ↦ covW) (fun _ ↦ covZ)
      P x₀ w z :=
  ((isGaussianLDSBORealization_iff _ _ _ _ _ _ _ _).mp hReal).2.2.2

/-- Underlying `ProbabilityTheory.IsSecondOrderRealization` under well-posed covariances. -/
lemma IsGaussianLDSBORealization.isSecondOrderRealization.{u} {m n : Type u} {Ω : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) :
    ProbabilityTheory.IsSecondOrderRealization xhat₀ cov₀ (fun _ ↦ covW) (fun _ ↦ covZ)
      P x₀ w z := by
  obtain ⟨h0, hw, hz⟩ := isWellPosedNoiseCov_iff.mp hCov
  exact ProbabilityTheory.IsGaussianRealization.isSecondOrderRealization
    ((isWellPosedStateSpaceCov_iff _ _ _).mpr ⟨h0, fun _ ↦ hw, fun _ ↦ hz⟩)
    hReal.isGaussianRealization

/-- Pushforward law of the initial state `x₀` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.map_x₀.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) :
    P.map (WithLp.toLp 2 ∘ x₀) =
      ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat₀) cov₀ :=
  ((isGaussianRealization_iff _ _ _ _ _ _ _ _).mp hReal.isGaussianRealization).1.map_eq

/-- Pushforward law of the process noise `w t` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.map_w.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) :
    P.map (WithLp.toLp 2 ∘ w t) = ProbabilityTheory.multivariateGaussian 0 covW :=
  (((isGaussianRealization_iff _ _ _ _ _ _ _ _).mp hReal.isGaussianRealization).2.1 t).map_eq

/-- Pushforward law of the measurement noise `z t` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.map_z.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) :
    P.map (WithLp.toLp 2 ∘ z t) = ProbabilityTheory.multivariateGaussian 0 covZ :=
  (((isGaussianRealization_iff _ _ _ _ _ _ _ _).mp hReal.isGaussianRealization).2.2.1 t).map_eq

/-- Mutual independence of the shock family `(x₀, w, z)` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.iIndepFun.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) :
    ProbabilityTheory.iIndepFun (ProbabilityTheory.shockFamily x₀ w z) P :=
  ((isGaussianRealization_iff _ _ _ _ _ _ _ _).mp hReal.isGaussianRealization).2.2.2

/-- Independence of the process noise `w t` and measurement noise `z t` at the same step. -/
lemma IsGaussianLDSBORealization.indepFun_process_meas.{u} {m n : Type u} {Ω : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) :
    w t ⟂ᵢ[P] z t := by
  simpa only [ProbabilityTheory.shockFamily_inr_inl, ProbabilityTheory.shockFamily_inr_inr] using
    hReal.iIndepFun.indepFun (i := Sum.inr (Sum.inl t)) (j := Sum.inr (Sum.inr t)) (by simp)

/-- Product law of `(w t, z t)` on `EuclideanSpace ℝ n × EuclideanSpace ℝ m`. -/
lemma IsGaussianLDSBORealization.map_process_meas_prod.{u} {m n : Type u} {Ω : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) :
    P.map (fun ω ↦ (WithLp.toLp 2 (w t ω), WithLp.toLp 2 (z t ω))) =
      (ProbabilityTheory.multivariateGaussian 0 covW).prod
        (ProbabilityTheory.multivariateGaussian 0 covZ) := by
  have hind : (WithLp.toLp 2 ∘ w t) ⟂ᵢ[P] (WithLp.toLp 2 ∘ z t) :=
    (hReal.indepFun_process_meas t).comp
      (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable
      (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable
  have hprod := hind.map_prod_eq_prod_map_map
    ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp (hReal.measurable_w t)).aemeasurable
    ((PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable.comp (hReal.measurable_z t)).aemeasurable
  simpa only [Function.comp_apply, hReal.map_w t, hReal.map_z t] using hprod

/-- Independence of step-`t` innovations `(w t, z t)` from all prior shocks
`(x₀, (w k, z k)_{k < t})`. -/
lemma IsGaussianLDSBORealization.indepFun_noise_history.{u} {m n : Type u} {Ω : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) :
    (fun ω ↦ (w t ω, z t ω)) ⟂ᵢ[P] (fun ω ↦ (x₀ ω, fun k : Fin t ↦ (w k ω, z k ω))) := by
  let S_new : Finset (Unit ⊕ ℕ ⊕ ℕ) := {Sum.inr (Sum.inl t), Sum.inr (Sum.inr t)}
  let S_old : Finset (Unit ⊕ ℕ ⊕ ℕ) :=
    insert (Sum.inl ()) ((Finset.univ : Finset (Fin t)).biUnion fun k ↦
      {Sum.inr (Sum.inl k.1), Sum.inr (Sum.inr k.1)})
  have hdisj : Disjoint S_new S_old := by
    rw [Finset.disjoint_left]
    intro idx hnew hold
    simp only [S_new, Finset.mem_insert, Finset.mem_singleton] at hnew
    simp only [S_old, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_singleton, true_and] at hold
    rcases hnew with rfl | rfl
    · rcases hold with h0 | ⟨k, hk | hk⟩
      · cases h0
      · injection hk with h1; injection h1 with h2; omega
      · injection hk with h1; cases h1
    · rcases hold with h0 | ⟨k, hk | hk⟩
      · cases h0
      · injection hk with h1; cases h1
      · injection hk with h1; injection h1 with h2; omega
  have hm : ∀ idx, Measurable (ProbabilityTheory.shockFamily x₀ w z idx) := by
    rintro (⟨⟨⟩⟩ | k | k)
    · simpa only [ProbabilityTheory.shockFamily_inl] using hReal.measurable_x₀
    · simpa only [ProbabilityTheory.shockFamily_inr_inl] using hReal.measurable_w k
    · simpa only [ProbabilityTheory.shockFamily_inr_inr] using hReal.measurable_z k
  have hfin := hReal.iIndepFun.indepFun_finset S_new S_old hdisj hm
  have ht1 : Sum.inr (Sum.inl t) ∈ S_new := by simp [S_new]
  have ht2 : Sum.inr (Sum.inr t) ∈ S_new := by simp [S_new]
  have h0 : Sum.inl () ∈ S_old := by simp [S_old]
  have hk1 : ∀ k : Fin t, Sum.inr (Sum.inl k.1) ∈ S_old := fun k ↦ by
    simp [S_old]
  have hk2 : ∀ k : Fin t, Sum.inr (Sum.inr k.1) ∈ S_old := fun k ↦ by
    simp [S_old]
  let projNew : ((idx : S_new) → ProbabilityTheory.ShockSpace n n m idx.1) →
      (n → ℝ) × (m → ℝ) :=
    fun f ↦ (f ⟨Sum.inr (Sum.inl t), ht1⟩, f ⟨Sum.inr (Sum.inr t), ht2⟩)
  let projOld : ((idx : S_old) → ProbabilityTheory.ShockSpace n n m idx.1) →
      (n → ℝ) × (Fin t → (n → ℝ) × (m → ℝ)) :=
    fun f ↦ (f ⟨Sum.inl (), h0⟩, fun k : Fin t ↦
      (f ⟨Sum.inr (Sum.inl k.1), hk1 k⟩, f ⟨Sum.inr (Sum.inr k.1), hk2 k⟩))
  have hprojNew_meas : Measurable projNew :=
    (measurable_pi_apply (⟨Sum.inr (Sum.inl t), ht1⟩ : S_new)).prodMk
      (measurable_pi_apply (⟨Sum.inr (Sum.inr t), ht2⟩ : S_new))
  have hprojOld_meas : Measurable projOld :=
    (measurable_pi_apply (⟨Sum.inl (), h0⟩ : S_old)).prodMk
      (measurable_pi_iff.mpr fun k : Fin t ↦
        (measurable_pi_apply (⟨Sum.inr (Sum.inl k.1), hk1 k⟩ : S_old)).prodMk
          (measurable_pi_apply (⟨Sum.inr (Sum.inr k.1), hk2 k⟩ : S_old)))
  have hcomp := hfin.comp hprojNew_meas hprojOld_meas
  simpa only [Function.comp_def, projNew, projOld, ProbabilityTheory.shockFamily_inl,
    ProbabilityTheory.shockFamily_inr_inl, ProbabilityTheory.shockFamily_inr_inr] using hcomp

private lemma memLp_coord_of_map_multivariateGaussian {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → d → ℝ} (hX : Measurable X)
    {μ : EuclideanSpace ℝ d} {S : Matrix d d ℝ}
    (hmap : P.map (WithLp.toLp 2 ∘ X) = ProbabilityTheory.multivariateGaussian μ S) (i : d) :
    MemLp (fun ω ↦ X ω i) 2 P := by
  let proj_i : StrongDual ℝ (EuclideanSpace ℝ d) :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).toContinuousLinearMap
  have hν : MemLp (fun y : EuclideanSpace ℝ d ↦ proj_i y) 2
      (ProbabilityTheory.multivariateGaussian μ S) :=
    IsGaussian.memLp_dual (ProbabilityTheory.multivariateGaussian μ S) proj_i 2 (by simp)
  rw [← hmap, memLp_map_measure_iff hν.aestronglyMeasurable
    ((PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).measurable.comp hX).aemeasurable] at hν
  simpa only [Function.comp_def, proj_i, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply,
    ofLp_toLp] using hν

/-- Coordinatewise $L^2(P)$ integrability of `x₀` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.memLp_x₀.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (i : n) :
    MemLp (fun ω ↦ x₀ ω i) 2 P :=
  memLp_coord_of_map_multivariateGaussian hReal.measurable_x₀ hReal.map_x₀ i

/-- Coordinatewise $L^2(P)$ integrability of `w t` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.memLp_w.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) (i : n) :
    MemLp (fun ω ↦ w t ω i) 2 P :=
  memLp_coord_of_map_multivariateGaussian (hReal.measurable_w t) (hReal.map_w t) i

/-- Coordinatewise $L^2(P)$ integrability of `z t` in a Gaussian LDS-BO realization. -/
lemma IsGaussianLDSBORealization.memLp_z.{u} {m n : Type u} {Ω : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω] {xhat₀ : n → ℝ}
    {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) (t : ℕ) (i : m) :
    MemLp (fun ω ↦ z t ω i) 2 P :=
  memLp_coord_of_map_multivariateGaussian (hReal.measurable_z t) (hReal.map_z t) i

/-- Canonical infinite-product Gaussian shock space
$\mathbb{E}^n \times (\mathbb{N} \to \mathbb{E}^n) \times (\mathbb{N} \to \mathbb{E}^m)$. -/
abbrev CanonicalGaussianShockSpace (n m : Type*) :=
  EuclideanSpace ℝ n × (ℕ → EuclideanSpace ℝ n) × (ℕ → EuclideanSpace ℝ m)

/-- Product of `multivariateGaussian` measures on `CanonicalGaussianShockSpace n m`. -/
noncomputable def canonicalGaussianShockMeasure {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (xhat₀ : n → ℝ) (cov₀ covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) :
    Measure (CanonicalGaussianShockSpace n m) :=
  (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat₀) cov₀).prod
    ((Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.multivariateGaussian 0 covW).prod
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.multivariateGaussian 0 covZ))

/-- Definitional formula for `canonicalGaussianShockMeasure`. -/
lemma canonicalGaussianShockMeasure_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (xhat₀ : n → ℝ) (cov₀ covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) :
    canonicalGaussianShockMeasure xhat₀ cov₀ covW covZ =
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat₀) cov₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.multivariateGaussian 0 covW).prod
          (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.multivariateGaussian 0 covZ)) := by
  rfl

/-- Probability measure instance for `canonicalGaussianShockMeasure`. -/
instance isProbabilityMeasure_canonicalGaussianShockMeasure {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (xhat₀ : n → ℝ) (cov₀ covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) :
    IsProbabilityMeasure (canonicalGaussianShockMeasure xhat₀ cov₀ covW covZ) := by
  unfold canonicalGaussianShockMeasure
  infer_instance

/-- Initial state coordinate on `CanonicalGaussianShockSpace n m`. -/
def canonicalInitialState {n m : Type*} (ω : CanonicalGaussianShockSpace n m) : n → ℝ :=
  ω.1.ofLp

/-- Definitional formula for `canonicalInitialState`. -/
lemma canonicalInitialState_def {n m : Type*} :
    (canonicalInitialState (n := n) (m := m)) = fun ω ↦ ω.1.ofLp := by rfl

/-- Evaluation of `canonicalInitialState` on `ω`. -/
@[simp, grind =]
lemma canonicalInitialState_apply {n m : Type*} (ω : CanonicalGaussianShockSpace n m) :
    canonicalInitialState ω = ω.1.ofLp := by rfl

/-- Process noise coordinate at time `t` on `CanonicalGaussianShockSpace n m`. -/
def canonicalProcessNoise {n m : Type*} (t : ℕ) (ω : CanonicalGaussianShockSpace n m) :
    n → ℝ :=
  (ω.2.1 t).ofLp

/-- Definitional formula for `canonicalProcessNoise`. -/
lemma canonicalProcessNoise_def {n m : Type*} (t : ℕ) :
    (canonicalProcessNoise (n := n) (m := m) t) = fun ω ↦ (ω.2.1 t).ofLp := by rfl

/-- Evaluation of `canonicalProcessNoise` at time `t` on `ω`. -/
@[simp, grind =]
lemma canonicalProcessNoise_apply {n m : Type*} (t : ℕ)
    (ω : CanonicalGaussianShockSpace n m) :
    canonicalProcessNoise t ω = (ω.2.1 t).ofLp := by rfl

/-- Measurement noise coordinate at time `t` on `CanonicalGaussianShockSpace n m`. -/
def canonicalMeasNoise {n m : Type*} (t : ℕ) (ω : CanonicalGaussianShockSpace n m) : m → ℝ :=
  (ω.2.2 t).ofLp

/-- Definitional formula for `canonicalMeasNoise`. -/
lemma canonicalMeasNoise_def {n m : Type*} (t : ℕ) :
    (canonicalMeasNoise (n := n) (m := m) t) = fun ω ↦ (ω.2.2 t).ofLp := by rfl

/-- Evaluation of `canonicalMeasNoise` at time `t` on `ω`. -/
@[simp, grind =]
lemma canonicalMeasNoise_apply {n m : Type*} (t : ℕ) (ω : CanonicalGaussianShockSpace n m) :
    canonicalMeasNoise t ω = (ω.2.2 t).ofLp := by rfl

/-- Non-vacuity witness: for every well-posed noise covariance triple `(cov₀, covW, covZ)` and
initial mean `xhat₀`, the canonical shock space realizes `IsGaussianLDSBORealization`. -/
theorem isGaussianLDSBORealization_canonical.{u} {n m : Type u} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (xhat₀ : n → ℝ) {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ}
    (_hCov : IsWellPosedNoiseCov cov₀ covW covZ) :
    IsGaussianLDSBORealization xhat₀ cov₀ covW covZ
      (canonicalGaussianShockMeasure xhat₀ cov₀ covW covZ)
      canonicalInitialState canonicalProcessNoise canonicalMeasNoise := by
  let μ₀ := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat₀) cov₀
  let μW := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.multivariateGaussian 0 covW
  let μZ := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.multivariateGaussian 0 covZ
  let P : Measure (CanonicalGaussianShockSpace n m) := μ₀.prod (μW.prod μZ)
  have hP_eq : canonicalGaussianShockMeasure xhat₀ cov₀ covW covZ = P := rfl
  rw [hP_eq]
  have hx₀_meas : Measurable (canonicalInitialState (n := n) (m := m)) :=
    (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp measurable_fst
  have hw_meas : ∀ t, Measurable (canonicalProcessNoise (n := n) (m := m) t) := fun t ↦
    (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))
  have hz_meas : ∀ t, Measurable (canonicalMeasNoise (n := n) (m := m) t) := fun t ↦
    (PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).measurable.comp
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
  have h_fam_meas : ∀ idx, Measurable (ProbabilityTheory.shockFamily
      (canonicalInitialState (n := n) (m := m)) canonicalProcessNoise canonicalMeasNoise idx) := by
    rintro (⟨⟨⟩⟩ | k | k) <;> [exact hx₀_meas; exact hw_meas k; exact hz_meas k]
  have h_law0 : P.map (WithLp.toLp 2 ∘ canonicalInitialState (n := n) (m := m)) = μ₀ := by
    have hcomp : (WithLp.toLp 2 ∘ canonicalInitialState (n := n) (m := m)) = Prod.fst := by
      ext ω; simp [canonicalInitialState]
    rw [hcomp]; exact Measure.map_fst_prod.trans (by simp [μW, μZ])
  have h_lawW : ∀ t, P.map (WithLp.toLp 2 ∘ canonicalProcessNoise (n := n) (m := m) t) =
      ProbabilityTheory.multivariateGaussian 0 covW := fun t ↦ by
    have hcomp : (WithLp.toLp 2 ∘ canonicalProcessNoise (n := n) (m := m) t) =
        (fun f : ℕ → EuclideanSpace ℝ n ↦ f t) ∘ Prod.fst ∘ Prod.snd := by
      ext ω; simp [canonicalProcessNoise]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact Measure.infinitePi_map_eval _ t
  have h_lawZ : ∀ t, P.map (WithLp.toLp 2 ∘ canonicalMeasNoise (n := n) (m := m) t) =
      ProbabilityTheory.multivariateGaussian 0 covZ := fun t ↦ by
    have hcomp : (WithLp.toLp 2 ∘ canonicalMeasNoise (n := n) (m := m) t) =
        (fun f : ℕ → EuclideanSpace ℝ m ↦ f t) ∘ Prod.snd ∘ Prod.snd := by
      ext ω; simp [canonicalMeasNoise]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact Measure.infinitePi_map_eval _ t
  have hm0 : P.map (canonicalInitialState (n := n) (m := m)) =
      μ₀.map (fun x : EuclideanSpace ℝ n ↦ x.ofLp) := by
    rw [← h_law0, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      ((PiLp.continuous_toLp 2 _).measurable.comp hx₀_meas)]; congr 1
  have hmW : ∀ k, P.map (canonicalProcessNoise (n := n) (m := m) k) =
      (ProbabilityTheory.multivariateGaussian 0 covW).map
        (fun x : EuclideanSpace ℝ n ↦ x.ofLp) := fun k ↦ by
    rw [← h_lawW k, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      ((PiLp.continuous_toLp 2 _).measurable.comp (hw_meas k))]; congr 1
  have hmZ : ∀ k, P.map (canonicalMeasNoise (n := n) (m := m) k) =
      (ProbabilityTheory.multivariateGaussian 0 covZ).map
        (fun x : EuclideanSpace ℝ m ↦ x.ofLp) := fun k ↦ by
    rw [← h_lawZ k, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      ((PiLp.continuous_toLp 2 _).measurable.comp (hz_meas k))]; congr 1
  have toLp_n : Measurable (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n) :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable
  have toLp_m : Measurable (WithLp.toLp 2 : (m → ℝ) → EuclideanSpace ℝ m) :=
    (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable
  refine ⟨hx₀_meas, hw_meas, hz_meas,
    ⟨(toLp_n.comp hx₀_meas).aemeasurable, h_law0⟩,
    fun t ↦ ⟨(toLp_n.comp (hw_meas t)).aemeasurable, h_lawW t⟩,
    fun t ↦ ⟨(toLp_m.comp (hz_meas t)).aemeasurable, h_lawZ t⟩, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map h_fam_meas]
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hProbFam : ∀ idx, IsProbabilityMeasure (P.map (ProbabilityTheory.shockFamily
      (canonicalInitialState (n := n) (m := m)) canonicalProcessNoise canonicalMeasNoise idx)) :=
    fun _ ↦ inferInstance
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr h_fam_meas)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let A₀ : Set (EuclideanSpace ℝ n) :=
    if Sum.inl () ∈ s then (fun x : EuclideanSpace ℝ n ↦ x.ofLp) ⁻¹' t (Sum.inl ()) else Set.univ
  let fW : Unit ⊕ ℕ ⊕ ℕ → Finset ℕ := fun idx ↦
    match idx with | Sum.inr (Sum.inl k) => {k} | _ => ∅
  let fZ : Unit ⊕ ℕ ⊕ ℕ → Finset ℕ := fun idx ↦
    match idx with | Sum.inr (Sum.inr k) => {k} | _ => ∅
  let AW : Set (ℕ → EuclideanSpace ℝ n) := Set.pi (s.biUnion fW : Set ℕ)
    fun k ↦ (fun x : EuclideanSpace ℝ n ↦ x.ofLp) ⁻¹' t (Sum.inr (Sum.inl k))
  let AZ : Set (ℕ → EuclideanSpace ℝ m) := Set.pi (s.biUnion fZ : Set ℕ)
    fun k ↦ (fun x : EuclideanSpace ℝ m ↦ x.ofLp) ⁻¹' t (Sum.inr (Sum.inr k))
  have h_pre : (fun ω idx ↦ ProbabilityTheory.shockFamily
      canonicalInitialState canonicalProcessNoise canonicalMeasNoise idx ω) ⁻¹'
      (Set.pi (s : Set (Unit ⊕ ℕ ⊕ ℕ)) t) = A₀ ×ˢ (AW ×ˢ AZ) := by
    ext ⟨x₀, w, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A₀, AW, AZ, fW, fZ,
      Finset.mem_biUnion]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with h0
        · exact h (Sum.inl ()) h0
        · exact Set.mem_univ _
      · rintro k ⟨idx, hidx, hm⟩
        rcases idx with ⟨⟨⟩⟩ | j | j <;> dsimp only [fW] at hm
        · exact absurd hm (Finset.notMem_empty _)
        · obtain rfl := Finset.mem_singleton.mp hm; exact h (Sum.inr (Sum.inl k)) hidx
        · exact absurd hm (Finset.notMem_empty _)
      · rintro k ⟨idx, hidx, hm⟩
        rcases idx with ⟨⟨⟩⟩ | j | j <;> dsimp only [fZ] at hm
        · exact absurd hm (Finset.notMem_empty _)
        · exact absurd hm (Finset.notMem_empty _)
        · obtain rfl := Finset.mem_singleton.mp hm; exact h (Sum.inr (Sum.inr k)) hidx
    · rintro ⟨h0, hw, hz⟩ idx hidx
      rcases idx with ⟨⟨⟩⟩ | k | k
      · simpa [hidx] using h0
      · exact hw k ⟨Sum.inr (Sum.inl k), hidx, by simp⟩
      · exact hz k ⟨Sum.inr (Sum.inr k), hidx, by simp⟩
  rw [h_pre, Measure.prod_prod, Measure.prod_prod,
    Measure.infinitePi_pi _ fun k _ ↦
      (PiLp.continuous_ofLp 2 _).measurable (ht (Sum.inr (Sum.inl k))),
    Measure.infinitePi_pi _ fun k _ ↦
      (PiLp.continuous_ofLp 2 _).measurable (ht (Sum.inr (Sum.inr k)))]
  dsimp only [A₀]
  clear h_pre A₀ AW AZ
  have hμ₀_univ : μ₀ Set.univ = 1 := measure_univ
  induction s using Finset.induction_on with
  | empty => simp [fW, fZ]
  | @insert a s' ha ih =>
      rw [Finset.prod_insert ha]
      rcases a with ⟨⟨⟩⟩ | k | k
      · have hW : (insert (Sum.inl () : Unit ⊕ ℕ ⊕ ℕ) s').biUnion fW = s'.biUnion fW := by
          rw [Finset.biUnion_insert]; simp [fW]
        have hZ : (insert (Sum.inl () : Unit ⊕ ℕ ⊕ ℕ) s').biUnion fZ = s'.biUnion fZ := by
          rw [Finset.biUnion_insert]; simp [fZ]
        simp only [Finset.mem_insert_self, ↓reduceIte, ha, hW, hZ] at ih ⊢
        rw [hμ₀_univ, one_mul] at ih
        rw [← ih, ProbabilityTheory.shockFamily_inl, hm0,
          Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (ht (Sum.inl ()))]
      · have hk : k ∉ s'.biUnion fW := by
          simp only [Finset.mem_biUnion]; rintro ⟨idx, hidx, hm⟩
          rcases idx with ⟨⟨⟩⟩ | j | j <;> dsimp only [fW] at hm
          · exact absurd hm (Finset.notMem_empty _)
          · obtain rfl := Finset.mem_singleton.mp hm; exact ha hidx
          · exact absurd hm (Finset.notMem_empty _)
        have hW : (insert (Sum.inr (Sum.inl k)) s').biUnion fW = insert k (s'.biUnion fW) := by
          rw [Finset.biUnion_insert]; simp [fW]
        have hZ : (insert (Sum.inr (Sum.inl k)) s').biUnion fZ = s'.biUnion fZ := by
          rw [Finset.biUnion_insert]; simp [fZ]
        have h0 : (Sum.inl () ∈ insert (Sum.inr (Sum.inl k)) s') ↔ (Sum.inl () ∈ s') := by simp
        simp only [h0, hW, hZ] at ih ⊢
        rw [Finset.prod_insert hk, ProbabilityTheory.shockFamily_inr_inl, hmW k,
          Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (ht (Sum.inr (Sum.inl k))),
          ← ih]; ring
      · have hk : k ∉ s'.biUnion fZ := by
          simp only [Finset.mem_biUnion]; rintro ⟨idx, hidx, hm⟩
          rcases idx with ⟨⟨⟩⟩ | j | j <;> dsimp only [fZ] at hm
          · exact absurd hm (Finset.notMem_empty _)
          · exact absurd hm (Finset.notMem_empty _)
          · obtain rfl := Finset.mem_singleton.mp hm; exact ha hidx
        have hW : (insert (Sum.inr (Sum.inr k)) s').biUnion fW = s'.biUnion fW := by
          rw [Finset.biUnion_insert]; simp [fW]
        have hZ : (insert (Sum.inr (Sum.inr k)) s').biUnion fZ = insert k (s'.biUnion fZ) := by
          rw [Finset.biUnion_insert]; simp [fZ]
        have h0 : (Sum.inl () ∈ insert (Sum.inr (Sum.inr k)) s') ↔ (Sum.inl () ∈ s') := by simp
        simp only [h0, hW, hZ] at ih ⊢
        rw [Finset.prod_insert hk, ProbabilityTheory.shockFamily_inr_inr, hmZ k,
          Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (ht (Sum.inr (Sum.inr k))),
          ← ih]; ring

end GaussianRealizations

end Papers.arxiv_2504_11555
