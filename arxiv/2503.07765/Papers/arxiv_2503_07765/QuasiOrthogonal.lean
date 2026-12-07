module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nelson, Behrouz Farhang-Boroujeny,
   "Theoretical Analysis of Multi-coding with Arbitrary Correlations Among the Codes",
   arXiv:2503.07765 (v3), https://arxiv.org/abs/2503.07765. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07765.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Symbol Error Probability for Quasi-Orthogonal, Orthogonal, and Equi-Correlated Signaling

This module formalizes the exact iterated standard-normal integral representation of the
maximum-likelihood (ML) symbol correct-detection and error probabilities for quasi-orthogonal
multi-coding over additive white Gaussian noise (AWGN) channels, together with closed-form
one-dimensional integral specializations for orthogonal and equi-correlated code alphabets.

## Main declarations

- `Papers.arxiv_2503_07765.iteratedIntegralUpper`: recursive $M$-fold iterated standard-normal
  integral with upper limits $u'_j(v_0, \dots, v_{j-1})$.
- `Papers.arxiv_2503_07765.quasiOrthoCorrectProb_eq_iteratedIntegral`: exact identity between
  $P_{c|\mathbf{s}_i}$ and the iterated standard-normal integral over the thin QR factor
  $\mathbf{R}$ of $\mathbf{S}_i$.
- `Papers.arxiv_2503_07765.qrFactorR_of_orthonormal`,
  `Papers.arxiv_2503_07765.stdNormalUpperBound_of_orthonormal`,
  `Papers.arxiv_2503_07765.quasiOrthoCorrectProb_orth`, and
  `Papers.arxiv_2503_07765.quasiOrthoErrorProb_orth`: specialization to orthonormal multi-code
  alphabets.
- `Papers.arxiv_2503_07765.equiCorrMatrix`, `Papers.arxiv_2503_07765.equiCorrEigval0`,
  `Papers.arxiv_2503_07765.equiCorrEigvalRest`, `Papers.arxiv_2503_07765.equiCorrCoeffC`,
  `Papers.arxiv_2503_07765.equiCorrCoeffD`, and
  `Papers.arxiv_2503_07765.equiCorrSqrtMatrix`: correlation matrix $\mathbf{W}$, eigenvalues,
  and symmetric matrix square root $\mathbf{U}$ for equi-correlated alphabets.
- `Papers.arxiv_2503_07765.equiCorrCorrectProb_eq` and
  `Papers.arxiv_2503_07765.equiCorrErrorProb_eq`: single-integral representation of $P_c$ and
  $P_e$ for equi-correlated multi-coding with arbitrary ambient dimension $L$.

## Source correspondence

Formalizes Section II.B (equations (16)–(18)) and Section II.C (equations (19)–(35)) of
`non_ortho.tex` (`arXiv:2503.07765v3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07765

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace NNReal

/-! ### Iterated standard-normal integral for quasi-orthogonal signaling -/

/-- Recursive $M$-fold iterated standard-normal integral for quasi-orthogonal correct symbol
detection, starting from coordinate index `k` given prefix coordinates `v : Fin k → ℝ`:
- For `k = M`, evaluates to `1`.
- For `k = 0 < M`, integrates $f(v_0)$ over $(-\infty, \infty)$.
- For `0 < k < M`, integrates $f(v_k)$ over $(-\infty, u'_k(v_0, \dots, v_{k-1})]$. -/
noncomputable def iteratedIntegralUpper {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    (k : ℕ) (hk : k ≤ M) (v : Fin k → ℝ) : ℝ :=
  if h_eq : k = M then
    1
  else
    have hk_lt : k < M := lt_of_le_of_ne hk h_eq
    if hk0 : k = 0 then
      ∫ v₀ : ℝ, stdNormalPDF v₀ *
        iteratedIntegralUpper R snr (k + 1) (Nat.succ_le_of_lt hk_lt) (Fin.snoc v v₀)
    else
      ∫ v_k in Set.Iic (stdNormalUpperBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0) v),
        stdNormalPDF v_k *
          iteratedIntegralUpper R snr (k + 1) (Nat.succ_le_of_lt hk_lt) (Fin.snoc v v_k)
termination_by M - k
decreasing_by
  all_goals omega

@[simp]
lemma iteratedIntegralUpper_self {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    (v : Fin M → ℝ) :
    iteratedIntegralUpper R snr M (le_refl M) v = 1 := by
  rw [iteratedIntegralUpper]
  simp

lemma iteratedIntegralUpper_zero_of_pos {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    (hM : 0 < M) (v : Fin 0 → ℝ) :
    iteratedIntegralUpper R snr 0 (Nat.zero_le M) v =
      ∫ v₀ : ℝ, stdNormalPDF v₀ *
        iteratedIntegralUpper R snr 1 (Nat.succ_le_of_lt hM) (fun _ ↦ v₀) := by
  rw [iteratedIntegralUpper]
  have hne : (0 : ℕ) ≠ M := hM.ne
  simp [hne, Fin.snoc_zero]

lemma iteratedIntegralUpper_step_of_pos {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    {k : ℕ} (hk0 : 0 < k) (hk_lt : k < M) (v : Fin k → ℝ) :
    iteratedIntegralUpper R snr k hk_lt.le v =
      ∫ v_k in Set.Iic (stdNormalUpperBound R snr ⟨k, hk_lt⟩ hk0 v),
        stdNormalPDF v_k *
          iteratedIntegralUpper R snr (k + 1) (Nat.succ_le_of_lt hk_lt) (Fin.snoc v v_k) := by
  rw [iteratedIntegralUpper]
  have hne : k ≠ M := hk_lt.ne
  have hk_ne0 : k ≠ 0 := hk0.ne'
  simp [hne, hk_ne0]

/-- Tail indicator on the remaining `n` standard-normal coordinates `w : Fin n → ℝ` given the
prefix `v : Fin k → ℝ`, enforcing $z_j < u'_j(z_0, \dots, z_{j-1})$ for all $j \ge \max(1, k)$. -/
private noncomputable def tailStrictUpperIndicator {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (snr : ℝ) :
    (k n : ℕ) → (hkn : k + n = M) → (Fin k → ℝ) → (Fin n → ℝ) → ℝ
  | _, 0, _, _, _ => 1
  | 0, n + 1, hkn, v, w =>
      have hk1 : 1 + n = M := by omega
      tailStrictUpperIndicator R snr 1 n hk1 (Fin.snoc v (w 0)) (Fin.tail w)
  | k + 1, n + 1, hkn, v, w =>
      have hk_lt : k + 1 < M := by omega
      have hk1 : (k + 1) + 1 + n = M := by omega
      Set.indicator
        (Set.Iio (stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) v))
        (fun _ ↦ (1 : ℝ)) (w 0) *
      tailStrictUpperIndicator R snr (k + 1 + 1) n hk1 (Fin.snoc v (w 0)) (Fin.tail w)

private lemma measurable_stdNormalUpperBound {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (snr : ℝ) (j : Fin M) (hj : 0 < j.1) :
    Measurable (stdNormalUpperBound R snr j hj) := by
  have h_eq : stdNormalUpperBound R snr j hj = fun v : Fin j.1 → ℝ ↦
      (1 / R j j) * ((1 - R ⟨0, Fin.pos j⟩ j) * (v ⟨0, hj⟩ + √(2 * snr)) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
          R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k) := rfl
  rw [h_eq]
  refine measurable_const.mul (Measurable.sub ?_ ?_)
  · exact measurable_const.mul ((measurable_pi_apply (⟨0, hj⟩ : Fin j.1)).add measurable_const)
  · refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact measurable_const.mul (measurable_pi_apply k)

private lemma measurable_tailStrictUpperIndicator_uncurry {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (snr : ℝ) :
    ∀ (k n : ℕ) (hkn : k + n = M),
      Measurable (fun p : (Fin k → ℝ) × (Fin n → ℝ) ↦
        tailStrictUpperIndicator R snr k n hkn p.1 p.2)
  | k, 0, hkn => by
      simp [tailStrictUpperIndicator]
  | 0, n + 1, hkn => by
      have hk1 : 1 + n = M := by omega
      have ih := measurable_tailStrictUpperIndicator_uncurry R snr 1 n hk1
      have h_map : Measurable (fun p : (Fin 0 → ℝ) × (Fin (n + 1) → ℝ) ↦
          (@Fin.snoc 0 (fun _ ↦ ℝ) p.1 (p.2 0), Fin.tail p.2)) := by
        refine Measurable.prodMk ?_ ?_
        · rw [measurable_pi_iff]
          intro i
          have hi0 : i = (0 : Fin 1) := Fin.ext (by omega)
          subst hi0
          have h_fn : (fun p : (Fin 0 → ℝ) × (Fin (n + 1) → ℝ) ↦
              @Fin.snoc 0 (fun _ ↦ ℝ) p.1 (p.2 0) (0 : Fin 1)) =
              fun p ↦ p.2 0 := by
            ext p
            simp [Fin.snoc_zero]
          rw [h_fn]
          exact (measurable_pi_apply (0 : Fin (n + 1))).comp measurable_snd
        · rw [measurable_pi_iff]
          intro i
          exact (measurable_pi_apply i.succ).comp measurable_snd
      exact ih.comp h_map
  | k + 1, n + 1, hkn => by
      have hk_lt : k + 1 < M := by omega
      have hk1 : (k + 1) + 1 + n = M := by omega
      have ih := measurable_tailStrictUpperIndicator_uncurry R snr (k + 1 + 1) n hk1
      have h_ind : Measurable (fun p : (Fin (k + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          Set.indicator
            (Set.Iio (stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) p.1))
            (fun _ ↦ (1 : ℝ)) (p.2 0)) := by
        have hS : MeasurableSet
            {p : (Fin (k + 1) → ℝ) × (Fin (n + 1) → ℝ) |
              p.2 0 < stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) p.1} :=
          measurableSet_lt ((measurable_pi_apply (0 : Fin (n + 1))).comp measurable_snd)
            ((measurable_stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k)).comp
              measurable_fst)
        have h_eq : (fun p : (Fin (k + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
            Set.indicator
              (Set.Iio (stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) p.1))
              (fun _ ↦ (1 : ℝ)) (p.2 0)) =
            Set.indicator
              {p : (Fin (k + 1) → ℝ) × (Fin (n + 1) → ℝ) |
                p.2 0 < stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) p.1}
              (fun _ ↦ (1 : ℝ)) := by
          ext p
          by_cases hp : p.2 0 < stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) p.1 <;>
            simp [hp]
        rw [h_eq]
        exact measurable_const.indicator hS
      have h_map : Measurable (fun p : (Fin (k + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          (@Fin.snoc (k + 1) (fun _ ↦ ℝ) p.1 (p.2 0), Fin.tail p.2)) := by
        refine Measurable.prodMk ?_ ?_
        · rw [measurable_pi_iff]
          intro i
          refine Fin.lastCases ?_ ?_ i
          · have h_fn : (fun p : (Fin (k + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
                @Fin.snoc (k + 1) (fun _ ↦ ℝ) p.1 (p.2 0) (Fin.last (k + 1))) =
                fun p ↦ p.2 0 := by
              ext p
              simp [Fin.snoc_last]
            rw [h_fn]
            exact (measurable_pi_apply (0 : Fin (n + 1))).comp measurable_snd
          · intro j
            have h_fn : (fun p : (Fin (k + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
                @Fin.snoc (k + 1) (fun _ ↦ ℝ) p.1 (p.2 0) j.castSucc) =
                fun p ↦ p.1 j := by
              ext p
              simp [Fin.snoc_castSucc]
            rw [h_fn]
            exact (measurable_pi_apply j).comp measurable_fst
        · rw [measurable_pi_iff]
          intro i
          exact (measurable_pi_apply i.succ).comp measurable_snd
      exact h_ind.mul (ih.comp h_map)

private lemma tailStrictUpperIndicator_nonneg {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ) :
    ∀ (k n : ℕ) (hkn : k + n = M) (v : Fin k → ℝ) (w : Fin n → ℝ),
      0 ≤ tailStrictUpperIndicator R snr k n hkn v w
  | _, 0, _, _, _ => zero_le_one
  | 0, n + 1, hkn, v, w =>
      tailStrictUpperIndicator_nonneg R snr 1 n (by omega) (Fin.snoc v (w 0)) (Fin.tail w)
  | k + 1, n + 1, hkn, v, w => by
      dsimp [tailStrictUpperIndicator]
      refine mul_nonneg ?_
        (tailStrictUpperIndicator_nonneg R snr (k + 1 + 1) n (by omega)
          (Fin.snoc v (w 0)) (Fin.tail w))
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma tailStrictUpperIndicator_le_one {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ) :
    ∀ (k n : ℕ) (hkn : k + n = M) (v : Fin k → ℝ) (w : Fin n → ℝ),
      tailStrictUpperIndicator R snr k n hkn v w ≤ 1
  | _, 0, _, _, _ => le_rfl
  | 0, n + 1, hkn, v, w =>
      tailStrictUpperIndicator_le_one R snr 1 n (by omega) (Fin.snoc v (w 0)) (Fin.tail w)
  | k + 1, n + 1, hkn, v, w => by
      dsimp [tailStrictUpperIndicator]
      have h1 : Set.indicator
          (Set.Iio (stdNormalUpperBound R snr ⟨k + 1, by omega⟩ (Nat.succ_pos k) v))
          (fun _ ↦ (1 : ℝ)) (w 0) ≤ 1 := by
        by_cases h : w 0 < stdNormalUpperBound R snr ⟨k + 1, by omega⟩ (Nat.succ_pos k) v <;>
          simp [h]
      have h2 := tailStrictUpperIndicator_le_one R snr (k + 1 + 1) n (by omega)
        (Fin.snoc v (w 0)) (Fin.tail w)
      have h1_nn : 0 ≤ Set.indicator
          (Set.Iio (stdNormalUpperBound R snr ⟨k + 1, by omega⟩ (Nat.succ_pos k) v))
          (fun _ ↦ (1 : ℝ)) (w 0) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      nlinarith

private lemma integral_pi_fin_succ_head_first {n : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν]
    {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) {K : ℝ} (hFb : ∀ x, |F x| ≤ K) :
    ∫ x, F x ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
      ∫ a, ∫ w, F (Fin.cons a w) ∂Measure.pi (fun _ : Fin n ↦ ν) ∂ν := by
  have h_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.cons p.1 p.2))
      (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) :=
    MeasureTheory.Measure.integrable_comp_finCons_of_abs_le ν hF hFb
  have h_int' : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p))
      (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by
    simpa only [fun p : ℝ × (Fin n → ℝ) ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2] using h_int
  rw [TauCeti.integral_pi_succ (fun _ : Fin (n + 1) ↦ ν), integral_prod _ h_int']
  simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

private lemma integral_gaussianReal_std (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(gaussianReal 0 1) = ∫ x : ℝ, stdNormalPDF x * g x := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  rfl

private lemma integral_Iio_eq_integral_Iic_stdNormal (u : ℝ) (g : ℝ → ℝ) :
    (∫ x in Set.Iio u, stdNormalPDF x * g x) = ∫ x in Set.Iic u, stdNormalPDF x * g x :=
  MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic

private lemma iteratedIntegralUpper_eq_pi_integral {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (snr : ℝ) :
    ∀ (n k : ℕ) (hkn : k + n = M) (v : Fin k → ℝ),
      iteratedIntegralUpper R snr k (by omega) v =
        ∫ w : Fin n → ℝ, tailStrictUpperIndicator R snr k n hkn v w
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  | 0, k, hkn, v => by
      have hk : k = M := by omega
      subst hk
      simp only [iteratedIntegralUpper_self, tailStrictUpperIndicator, integral_const, smul_eq_mul,
        mul_one]
      rw [Measure.real, measure_univ, ENNReal.toReal_one]
  | n + 1, 0, hkn, v => by
      have hM : 0 < M := by omega
      have hk1 : 1 + n = M := by omega
      let ν : Measure ℝ := gaussianReal 0 1
      let F : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ tailStrictUpperIndicator R snr 0 (n + 1) hkn v w
      have hF_meas : Measurable F :=
        (measurable_tailStrictUpperIndicator_uncurry R snr 0 (n + 1) hkn).comp
          (measurable_const.prodMk measurable_id)
      have hF_abs : ∀ w, |F w| ≤ 1 := fun w ↦ by
        rw [abs_of_nonneg (tailStrictUpperIndicator_nonneg R snr 0 (n + 1) hkn v w)]
        exact tailStrictUpperIndicator_le_one R snr 0 (n + 1) hkn v w
      rw [integral_pi_fin_succ_head_first ν hF_meas hF_abs, integral_gaussianReal_std]
      rw [iteratedIntegralUpper_zero_of_pos R snr hM v]
      congr 1
      ext a
      have h_eq_ind : (fun w : Fin n → ℝ ↦ F (Fin.cons a w)) =
          fun w ↦ tailStrictUpperIndicator R snr 1 n hk1 (fun _ ↦ a) w := by
        ext w
        dsimp [F, tailStrictUpperIndicator]
        rw [Fin.cons_zero, Fin.tail_cons, Fin.snoc_zero]
      rw [h_eq_ind, ← iteratedIntegralUpper_eq_pi_integral R snr n 1 hk1 (fun _ ↦ a)]
  | n + 1, k + 1, hkn, v => by
      have hk_lt : k + 1 < M := by omega
      have hk1 : (k + 1) + 1 + n = M := by omega
      let ν : Measure ℝ := gaussianReal 0 1
      let F : (Fin (n + 1) → ℝ) → ℝ :=
        fun w ↦ tailStrictUpperIndicator R snr (k + 1) (n + 1) hkn v w
      have hF_meas : Measurable F :=
        (measurable_tailStrictUpperIndicator_uncurry R snr (k + 1) (n + 1) hkn).comp
          (measurable_const.prodMk measurable_id)
      have hF_abs : ∀ w, |F w| ≤ 1 := fun w ↦ by
        rw [abs_of_nonneg (tailStrictUpperIndicator_nonneg R snr (k + 1) (n + 1) hkn v w)]
        exact tailStrictUpperIndicator_le_one R snr (k + 1) (n + 1) hkn v w
      rw [integral_pi_fin_succ_head_first ν hF_meas hF_abs, integral_gaussianReal_std]
      rw [iteratedIntegralUpper_step_of_pos R snr (Nat.succ_pos k) hk_lt v]
      rw [← integral_Iio_eq_integral_Iic_stdNormal, ← integral_indicator measurableSet_Iio]
      congr 1
      ext a
      dsimp [F, tailStrictUpperIndicator]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [integral_const_mul]
      rw [← iteratedIntegralUpper_eq_pi_integral R snr n (k + 1 + 1) hk1 (Fin.snoc v a)]
      by_cases ha : a ∈ Set.Iio (stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) v) <;>
        simp [ha]

private lemma tailStrictUpperIndicator_eq_one_iff {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (snr : ℝ) :
    ∀ (n k : ℕ) (hkn : k + n = M) (z : Fin M → ℝ),
      tailStrictUpperIndicator R snr k n hkn
        (fun i : Fin k ↦ z ⟨i.1, by omega⟩)
        (fun i : Fin n ↦ z ⟨k + i.1, by omega⟩) =
      Set.indicator
        {x : Fin M → ℝ | ∀ (j : Fin M) (hj : 0 < j.1), k ≤ j.1 →
          x j < stdNormalUpperBound R snr j hj (fun m : Fin j.1 ↦ x ⟨m.1, Nat.lt_trans m.2 j.2⟩)}
        (fun _ ↦ (1 : ℝ)) z
  | 0, k, hkn, z => by
      dsimp [tailStrictUpperIndicator]
      symm
      refine Set.indicator_of_mem ?_ _
      intro j _ hkj
      omega
  | n + 1, 0, hkn, z => by
      have hk1 : 1 + n = M := by omega
      dsimp [tailStrictUpperIndicator]
      have h_snoc : @Fin.snoc 0 (fun _ ↦ ℝ) (fun i : Fin 0 ↦ z ⟨i.1, by omega⟩)
          (z ⟨0 + 0, by omega⟩) =
          fun i : Fin 1 ↦ z ⟨i.1, by omega⟩ := by
        ext i
        have hi0 : i = (0 : Fin 1) := Fin.ext (by omega)
        subst hi0
        simp [Fin.snoc_zero]
      have h_tail : Fin.tail (fun i : Fin (n + 1) ↦ z ⟨0 + i.1, by omega⟩) =
          fun i : Fin n ↦ z ⟨1 + i.1, by omega⟩ := by
        ext i
        simp [Fin.tail, Nat.add_comm]
      rw [h_snoc, h_tail, tailStrictUpperIndicator_eq_one_iff R snr n 1 hk1 z]
      congr 1
      ext x
      constructor
      · intro h j hj _
        exact h j hj (Nat.succ_le_of_lt hj)
      · intro h j hj _
        exact h j hj (Nat.zero_le _)
  | n + 1, k + 1, hkn, z => by
      have hk_lt : k + 1 < M := by omega
      have hk1 : (k + 1) + 1 + n = M := by omega
      dsimp [tailStrictUpperIndicator]
      have h_snoc : @Fin.snoc (k + 1) (fun _ ↦ ℝ) (fun i : Fin (k + 1) ↦ z ⟨i.1, by omega⟩)
          (z ⟨k + 1 + 0, by omega⟩) =
          fun i : Fin (k + 1 + 1) ↦ z ⟨i.1, by omega⟩ := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j
          simp [Fin.snoc_castSucc]
      have h_tail : Fin.tail (fun i : Fin (n + 1) ↦ z ⟨k + 1 + i.1, by omega⟩) =
          fun i : Fin n ↦ z ⟨k + 1 + 1 + i.1, by omega⟩ := by
        ext i
        dsimp [Fin.tail]
        congr 1
        ext
        dsimp
        omega
      rw [h_snoc, h_tail, tailStrictUpperIndicator_eq_one_iff R snr n (k + 1 + 1) hk1 z]
      have h_head : z ⟨k + 1 + 0, by omega⟩ = z ⟨k + 1, hk_lt⟩ := by
        congr 1
      rw [h_head]
      by_cases h_cur : z ⟨k + 1, hk_lt⟩ <
          stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k)
            (fun i : Fin (k + 1) ↦ z ⟨i.1, by omega⟩)
      · have h_ind1 : Set.indicator
            (Set.Iio (stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k)
              (fun i : Fin (k + 1) ↦ z ⟨i.1, by omega⟩)))
            (fun _ ↦ (1 : ℝ)) (z ⟨k + 1, hk_lt⟩) = 1 :=
          Set.indicator_of_mem h_cur _
        rw [h_ind1, one_mul]
        by_cases h_rest : ∀ (j : Fin M) (hj : 0 < j.1), k + 1 + 1 ≤ j.1 →
            z j < stdNormalUpperBound R snr j hj
              (fun m : Fin j.1 ↦ z ⟨m.1, Nat.lt_trans m.2 j.2⟩)
        · rw [Set.indicator_of_mem h_rest, Set.indicator_of_mem]
          intro j hj hkj
          rcases eq_or_lt_of_le hkj with hjeq | hjlt
          · have hj_eq : j = ⟨k + 1, hk_lt⟩ := Fin.ext hjeq.symm
            subst hj_eq
            exact h_cur
          · exact h_rest j hj hjlt
        · rw [Set.indicator_of_notMem h_rest, Set.indicator_of_notMem]
          intro h_all
          exact h_rest fun j hj hkj ↦ h_all j hj (by omega)
      · have h_ind0 : Set.indicator
            (Set.Iio (stdNormalUpperBound R snr ⟨k + 1, hk_lt⟩ (Nat.succ_pos k)
              (fun i : Fin (k + 1) ↦ z ⟨i.1, by omega⟩)))
            (fun _ ↦ (1 : ℝ)) (z ⟨k + 1, hk_lt⟩) = 0 :=
          Set.indicator_of_notMem h_cur _
        rw [h_ind0, zero_mul, Set.indicator_of_notMem]
        intro h_all
        exact h_cur (h_all ⟨k + 1, hk_lt⟩ (Nat.succ_pos k) le_rfl)

/-! ### Exact symbol correct-detection probability via the thin QR factor (eq. 16) -/

private lemma cyclicShiftIdx_surjective {M : ℕ} (i j : Fin M) :
    ∃ k : Fin M, cyclicShiftIdx M i k = j := by
  have hM : 0 < M := Fin.pos i
  refine ⟨⟨(j.1 + M - i.1) % M, Nat.mod_lt _ hM⟩, ?_⟩
  ext
  change (i.1 + (j.1 + M - i.1) % M) % M = j.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h_add : i.1 + (j.1 + M - i.1) = j.1 + M := by
    have hi : i.1 ≤ j.1 + M := by omega
    omega
  rw [h_add, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Decision region equivalence under the thin QR basis projection $\mathbf{y} =
\mathbf{Q}^{\mathsf{T}}\mathbf{x}$. -/
private lemma mem_quasiOrthoDecisionRegion_iff_orthoProj {L M : ℕ} [NeZero M]
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : IsUnitLinearIndepCode s)
    (i : Fin M) (x : EuclideanSpace ℝ (Fin L)) :
    x ∈ quasiOrthoDecisionRegion s i ↔
      ∀ (j : Fin M) (hj : 0 < j.1),
        (orthoProjCLM (qrBasis s i) x).ofLp j <
          upperBoundY (qrFactorR s i) j hj
            (fun k : Fin j.1 ↦
              (orthoProjCLM (qrBasis s i) x).ofLp ⟨k.1, Nat.lt_trans k.2 j.2⟩) := by
  set y : Fin M → ℝ := fun k ↦ (orthoProjCLM (qrBasis s i) x).ofLp k
  set R := qrFactorR s i
  have hU : R.IsUpperTriangular := qrFactorR_isUpperTriangular s i
  have h00 : ∀ h0 : 0 < M, R ⟨0, h0⟩ ⟨0, h0⟩ = 1 := fun _ ↦ qrFactorR_zero_zero hs i
  have h_inner_col : ∀ m : Fin M, ⟪cyclicCodeVectors s i m, x⟫_ℝ = ∑ k : Fin M, R k m * y k := by
    intro m
    rw [cyclicCodeVectors_eq_sum_qrBasis hs i m, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left]
    rfl
  have h_inner_i : ⟪s i, x⟫_ℝ = ∑ k : Fin M, R k 0 * y k := by
    have h0 := h_inner_col 0
    have h_cyc0 : cyclicCodeVectors s i 0 = s i :=
      congrArg s (cyclicShiftIdx_zero i)
    rwa [h_cyc0] at h0
  constructor
  · intro hx j hj
    have hj_ne0 : j ≠ 0 := fun h ↦ by simp [h] at hj
    have h_cyc_ne : cyclicShiftIdx M i j ≠ i := by
      intro h_eq
      have h_eq' : cyclicShiftIdx M i j = cyclicShiftIdx M i 0 :=
        h_eq.trans (cyclicShiftIdx_zero i).symm
      exact hj_ne0 (cyclicShiftIdx_injective i h_eq')
    have h_lt : ⟪cyclicCodeVectors s i j, x⟫_ℝ < ⟪s i, x⟫_ℝ := hx _ h_cyc_ne
    rw [h_inner_col j, h_inner_i] at h_lt
    have h_pos : 0 < ∑ k : Fin M, (R k ⟨0, Fin.pos j⟩ - R k j) * y k := by
      have h0_eq : (⟨0, Fin.pos j⟩ : Fin M) = 0 := rfl
      rw [h0_eq]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    exact (inner_col_zero_sub_pos_iff hU h00 hj (qrFactorR_diag_pos hs i j) y).mp h_pos
  · intro hy j' hj'
    obtain ⟨j, rfl⟩ := cyclicShiftIdx_surjective i j'
    have hj_pos : 0 < j.1 := by
      refine Nat.pos_of_ne_zero fun hj0 ↦ hj' ?_
      have hj_eq0 : j = 0 := Fin.ext hj0
      rw [hj_eq0, cyclicShiftIdx_zero]
    have h_pos : 0 < ∑ k : Fin M, (R k ⟨0, Fin.pos j⟩ - R k j) * y k :=
      (inner_col_zero_sub_pos_iff hU h00 hj_pos (qrFactorR_diag_pos hs i j) y).mpr (hy j hj_pos)
    have h0_eq : (⟨0, Fin.pos j⟩ : Fin M) = 0 := rfl
    rw [h0_eq] at h_pos
    simp only [sub_mul, Finset.sum_sub_distrib] at h_pos
    change ⟪cyclicCodeVectors s i j, x⟫_ℝ < ⟪s i, x⟫_ℝ
    rw [h_inner_col j, h_inner_i]
    linarith

/-- **Exact iterated standard-normal integral for quasi-orthogonal signaling**:
for a unit-norm linearly independent multi-code alphabet `s`, positive symbol energy `energy`,
and positive noise power spectral density `noisePSD`, the conditional probability of correct ML
detection $P_{c|\mathbf{s}_i}$ equals the $M$-fold iterated standard-normal integral over the
thin QR factor $\mathbf{R}$ of $\mathbf{S}_i$. -/
theorem quasiOrthoCorrectProb_eq_iteratedIntegral {L M : ℕ} [NeZero M]
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : IsUnitLinearIndepCode s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) (i : Fin M) :
    quasiOrthoCorrectProb energy noisePSD s i =
      iteratedIntegralUpper (qrFactorR s i) (energy / noisePSD) 0 (Nat.zero_le M) Fin.elim0 := by
  set R := qrFactorR s i
  set snr := energy / noisePSD
  set q := qrBasis s i
  have hq : Orthonormal ℝ q := qrBasis_orthonormal hs i
  set var : ℝ≥0 := ⟨noisePSD / 2, by positivity⟩
  set σ : ℝ := √(noisePSD / 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have h_ml_dist : quasiOrthoDecisionRegion s i =
      {x | ∀ j : Fin M, j ≠ i → ‖x - √energy • s i‖ ^ 2 < ‖x - √energy • s j‖ ^ 2} := by
    ext x
    exact forall₂_congr fun j _ ↦ inner_lt_iff_norm_sq_lt hE (hs.1 i) (hs.1 j)
  -- Step 1: Push forward `awgnReceivedMeasure` along `orthoProjCLM q`
  let Dy : Set (Fin M → ℝ) :=
    {y | ∀ (j : Fin M) (hj : 0 < j.1),
      y j < upperBoundY R j hj (fun k : Fin j.1 ↦ y ⟨k.1, Nat.lt_trans k.2 j.2⟩)}
  have hDy_meas : MeasurableSet Dy := by
    have h_eq : Dy = ⋂ (j : Fin M) (hj : 0 < j.1),
        {y : Fin M → ℝ | y j <
          upperBoundY R j hj (fun k : Fin j.1 ↦ y ⟨k.1, Nat.lt_trans k.2 j.2⟩)} := by
      ext y
      simp [Dy]
    rw [h_eq]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    refine measurableSet_lt (measurable_pi_apply j) ?_
    have h_ub : (fun y : Fin M → ℝ ↦
        upperBoundY R j hj (fun k : Fin j.1 ↦ y ⟨k.1, Nat.lt_trans k.2 j.2⟩)) =
        fun y ↦ (y ⟨0, Fin.pos j⟩ -
          ∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * y ⟨k.1, Nat.lt_trans k.2 j.2⟩) /
          R j j := rfl
    rw [h_ub]
    refine Measurable.div_const (Measurable.sub (measurable_pi_apply _) ?_) _
    exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply _)
  let Dy_eucl : Set (EuclideanSpace ℝ (Fin M)) :=
    (WithLp.ofLp : EuclideanSpace ℝ (Fin M) → (Fin M → ℝ)) ⁻¹' Dy
  have hDy_eucl_meas : MeasurableSet Dy_eucl :=
    hDy_meas.preimage (WithLp.measurable_ofLp 2 (Fin M → ℝ))
  have h_pre' : {x | ∀ j : Fin M, j ≠ i → ‖x - √energy • s i‖ ^ 2 < ‖x - √energy • s j‖ ^ 2} =
      (orthoProjCLM q) ⁻¹' Dy_eucl := by
    rw [← h_ml_dist]
    ext x
    exact mem_quasiOrthoDecisionRegion_iff_orthoProj hs i x
  have h_prob_map : quasiOrthoCorrectProb energy noisePSD s i =
      (Measure.pi fun k : Fin M ↦
        gaussianReal ((orthoProjCLM q (√energy • s i)).ofLp k) var).real Dy := by
    have h_pc_eq : quasiOrthoCorrectProb energy noisePSD s i =
        (multivariateGaussian (√energy • s i)
          ((var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ))).real (quasiOrthoDecisionRegion s i) := rfl
    rw [h_pc_eq, h_ml_dist, h_pre', Measure.real,
      ← Measure.map_apply (orthoProjCLM q).measurable hDy_eucl_meas,
      orthoProjCLM_map_multivariateGaussian_eq_pi hq (√energy • s i) var,
      Measure.map_apply (WithLp.measurable_toLp 2 (Fin M → ℝ)) hDy_eucl_meas]
    rfl
  -- Step 2: Evaluate mean `(orthoProjCLM q (√energy • s i)).ofLp k`
  have h_mean_k : ∀ k : Fin M,
      (orthoProjCLM q (√energy • s i)).ofLp k = if k.1 = 0 then √energy else 0 := by
    intro k
    rw [orthoProjCLM_apply, real_inner_smul_right]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      simp only [Fin.val_zero, ↓reduceIte]
      have hq0 : q 0 = s i := qrBasis_zero_eq hs i
      rw [hq0, real_inner_self_eq_norm_sq, hs.1 i, one_pow, mul_one]
    · simp only [hk0, ↓reduceIte]
      have hk_ne : k ≠ 0 := fun h ↦ hk0 (by simp [h])
      have hq0 : q 0 = s i := qrBasis_zero_eq hs i
      rw [← hq0, hq.2 hk_ne, mul_zero]
  -- Step 3: Standardize via `Measure.pi_map_pi` from `(gaussianReal 0 1)`
  let φ : Fin M → ℝ → ℝ := fun k v_k ↦ if k.1 = 0 then √energy + σ * v_k else σ * v_k
  have hφ_meas_each : ∀ k : Fin M, Measurable (φ k) := by
    intro k
    by_cases hk0 : k.1 = 0 <;> simp only [φ, hk0, ↓reduceIte] <;> fun_prop
  have hφ_meas : ∀ k : Fin M, AEMeasurable (φ k) (gaussianReal 0 1) :=
    fun k ↦ (hφ_meas_each k).aemeasurable
  have hφ_map : ∀ k : Fin M, (gaussianReal 0 1).map (φ k) =
      gaussianReal ((orthoProjCLM q (√energy • s i)).ofLp k) var := by
    intro k
    rw [h_mean_k k]
    have h_var : NNReal.mk (σ ^ 2) (sq_nonneg σ) * (1 : ℝ≥0) = var := by
      ext
      simp only [mul_one, NNReal.coe_mk, σ, var]
      exact Real.sq_sqrt (by positivity)
    by_cases hk0 : k.1 = 0
    · simp only [φ, hk0, ↓reduceIte]
      have h1 := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 √energy σ
      simp only [mul_zero, add_zero, h_var] at h1
      exact h1
    · simp only [φ, hk0, ↓reduceIte]
      have h1 := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 σ
      simp only [mul_zero, add_zero, zero_add, h_var] at h1
      exact h1
  let Dv : Set (Fin M → ℝ) :=
    {v | ∀ (j : Fin M) (hj : 0 < j.1), 0 ≤ j.1 →
      v j < stdNormalUpperBound R snr j hj (fun m : Fin j.1 ↦ v ⟨m.1, Nat.lt_trans m.2 j.2⟩)}
  have h_pre_φ : (fun (v : Fin M → ℝ) (k : Fin M) ↦ φ k (v k)) ⁻¹' Dy = Dv := by
    ext v
    simp only [Set.mem_preimage, Dy, Dv, Nat.zero_le, forall_const]
    refine forall₂_congr fun j hj ↦ ?_
    have hj0 : j.1 ≠ 0 := hj.ne'
    have h_lhs : φ j (v j) = σ * v j := ite_eq_right_iff.mpr fun h ↦ False.elim (hj0 h)
    have h_rhs : upperBoundY R j hj (fun k : Fin j.1 ↦ φ ⟨k.1, Nat.lt_trans k.2 j.2⟩
        (v ⟨k.1, Nat.lt_trans k.2 j.2⟩)) =
        σ * stdNormalUpperBound R snr j hj (fun m : Fin j.1 ↦ v ⟨m.1, Nat.lt_trans m.2 j.2⟩) :=
      upperBoundY_standardize R hN hj (fun m : Fin j.1 ↦ v ⟨m.1, Nat.lt_trans m.2 j.2⟩)
    change φ j (v j) < upperBoundY R j hj (fun k : Fin j.1 ↦ φ ⟨k.1, Nat.lt_trans k.2 j.2⟩
        (v ⟨k.1, Nat.lt_trans k.2 j.2⟩)) ↔
      v j < stdNormalUpperBound R snr j hj (fun m : Fin j.1 ↦ v ⟨m.1, Nat.lt_trans m.2 j.2⟩)
    rw [h_lhs, h_rhs, mul_lt_mul_iff_right₀ hσ_pos]
  have h_pi_eq : (Measure.pi fun k : Fin M ↦
      gaussianReal ((orthoProjCLM q (√energy • s i)).ofLp k) var) =
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).map
        (fun (v : Fin M → ℝ) (k : Fin M) ↦ φ k (v k)) := by
    simp only [← hφ_map]
    exact (Measure.pi_map_pi hφ_meas).symm
  have h_meas_vec : Measurable (fun (v : Fin M → ℝ) (k : Fin M) ↦ φ k (v k)) :=
    measurable_pi_iff.mpr fun k ↦ (hφ_meas_each k).comp (measurable_pi_apply k)
  rw [h_prob_map, h_pi_eq, Measure.real, Measure.map_apply h_meas_vec hDy_meas, h_pre_φ]
  -- Step 4: Identify `(Measure.pi ...).real Dv` with `iteratedIntegralUpper`
  have hDv_meas : MeasurableSet Dv := by
    rw [← h_pre_φ]
    exact h_meas_vec hDy_meas
  have h_ind_int : ((Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) Dv).toReal =
      ∫ v : Fin M → ℝ, Set.indicator Dv (fun _ ↦ (1 : ℝ)) v
        ∂Measure.pi (fun _ : Fin M ↦ gaussianReal 0 1) := by
    rw [integral_indicator hDv_meas, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [h_ind_int]
  rw [iteratedIntegralUpper_eq_pi_integral R snr M 0 (Nat.zero_add M) Fin.elim0]
  congr 1
  ext z
  have h_id := (tailStrictUpperIndicator_eq_one_iff R snr M 0 (Nat.zero_add M) z).symm
  have h_elim : (fun i : Fin 0 ↦ z ⟨i.1, by omega⟩) = Fin.elim0 := Subsingleton.elim _ _
  have h_z : (fun i : Fin M ↦ z ⟨0 + i.1, by omega⟩) = z := by
    ext i
    simp
  rw [h_elim, h_z] at h_id
  exact h_id

/-! ### Specialization to orthogonal signaling (Section II.C.1, eqs. 19–20) -/

/-- When the multi-code alphabet `s` is orthonormal, the thin QR factor $\mathbf{R}$ of any
cyclically shifted code matrix $\mathbf{S}_i$ is the $M \times M$ identity matrix. -/
theorem qrFactorR_of_orthonormal {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : Orthonormal ℝ s) (i : Fin M) :
    qrFactorR s i = 1 := by
  have hs_cyc : Orthonormal ℝ (cyclicCodeVectors s i) :=
    hs.comp _ (cyclicShiftIdx_injective i)
  set v := cyclicCodeVectors s i
  have hgs_eq : ∀ (n : ℕ) (k : Fin M), k.1 = n → InnerProductSpace.gramSchmidt ℝ v k = v k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hkn
      have h_def := InnerProductSpace.gramSchmidt_def'' ℝ v k
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h_def
      have h_sum_zero : ∑ j ∈ Finset.Iio k,
          (⟪InnerProductSpace.gramSchmidt ℝ v j, v k⟫_ℝ /
            ‖InnerProductSpace.gramSchmidt ℝ v j‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ v j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_Iio.mp hj
        have hjn : j.1 < n := hkn ▸ hjk
        rw [ih j.1 hjn j rfl, hs_cyc.2 hjk.ne, zero_div, zero_smul]
      rw [h_sum_zero, add_zero] at h_def
      exact h_def.symm
  have hq_eq : ∀ k : Fin M, qrBasis s i k = v k := by
    intro k
    have h_basis : qrBasis s i k = InnerProductSpace.gramSchmidtNormed ℝ v k := rfl
    rw [h_basis, InnerProductSpace.gramSchmidtNormed, hgs_eq k.1 k rfl, hs_cyc.1 k]
    simp
  ext k j
  have hR_entry : qrFactorR s i k j = ⟪qrBasis s i k, v j⟫_ℝ := rfl
  rw [hR_entry, hq_eq k, Matrix.one_apply]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq, hs_cyc.1 k, one_pow]
  · simp only [hkj, ↓reduceIte]
    exact hs_cyc.2 hkj

private lemma stdNormalUpperBound_one {M : ℕ} (snr : ℝ) (j : Fin M) (hj : 0 < j.1)
    (v : Fin j.1 → ℝ) :
    stdNormalUpperBound (1 : Matrix (Fin M) (Fin M) ℝ) snr j hj v = v ⟨0, hj⟩ + √(2 * snr) := by
  have h_def : stdNormalUpperBound (1 : Matrix (Fin M) (Fin M) ℝ) snr j hj v =
      (1 / (1 : Matrix (Fin M) (Fin M) ℝ) j j) *
        ((1 - (1 : Matrix (Fin M) (Fin M) ℝ) ⟨0, Fin.pos j⟩ j) * (v ⟨0, hj⟩ + √(2 * snr)) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
            (1 : Matrix (Fin M) (Fin M) ℝ) ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k) := rfl
  rw [h_def]
  have h0j : (⟨0, Fin.pos j⟩ : Fin M) ≠ j := fun h ↦ by
    have hv : (0 : ℕ) = j.1 := congrArg Fin.val h
    omega
  have h_sum_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
      (1 : Matrix (Fin M) (Fin M) ℝ) ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkj : (⟨k.1, Nat.lt_trans k.2 j.2⟩ : Fin M) ≠ j := fun h ↦ by
      have hv : k.1 = j.1 := congrArg Fin.val h
      exact k.2.ne hv
    rw [Matrix.one_apply_ne hkj, zero_mul]
  rw [h_sum_zero, Matrix.one_apply_eq, Matrix.one_apply_ne h0j]
  ring

/-- When the multi-code alphabet `s` is orthonormal, every standardized upper integration bound
$u'_j(v_0, \dots, v_{j-1})$ reduces to $v_0 + \sqrt{2 \cdot \mathrm{snr}}$. -/
theorem stdNormalUpperBound_of_orthonormal {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : Orthonormal ℝ s) (i : Fin M) (snr : ℝ) (j : Fin M) (hj : 0 < j.1)
    (v : Fin j.1 → ℝ) :
    stdNormalUpperBound (qrFactorR s i) snr j hj v = v ⟨0, hj⟩ + √(2 * snr) := by
  rw [qrFactorR_of_orthonormal hs i, stdNormalUpperBound_one]

private lemma iteratedIntegralUpper_one_step {M : ℕ} (snr : ℝ) :
    ∀ (n k : ℕ) (hkn : k + n = M) (hk0 : 0 < k) (v : Fin k → ℝ),
      iteratedIntegralUpper (1 : Matrix (Fin M) (Fin M) ℝ) snr k (by omega) v =
        (stdNormalCDF (v ⟨0, hk0⟩ + √(2 * snr))) ^ n
  | 0, k, hkn, _, v => by
      have hk : k = M := by omega
      subst hk
      simp
  | n + 1, k, hkn, hk0, v => by
      have hk_lt : k < M := by omega
      have hk1 : (k + 1) + n = M := by omega
      rw [iteratedIntegralUpper_step_of_pos 1 snr hk0 hk_lt v, stdNormalUpperBound_one]
      have h_inner : ∀ v_k : ℝ,
          iteratedIntegralUpper (1 : Matrix (Fin M) (Fin M) ℝ) snr (k + 1)
            (Nat.succ_le_of_lt hk_lt) (Fin.snoc v v_k) =
          (stdNormalCDF (v ⟨0, hk0⟩ + √(2 * snr))) ^ n := by
        intro v_k
        rw [iteratedIntegralUpper_one_step snr n (k + 1) hk1 (Nat.succ_pos k) (Fin.snoc v v_k)]
        have h_snoc0 : @Fin.snoc k (fun _ ↦ ℝ) v v_k ⟨0, Nat.succ_pos k⟩ = v ⟨0, hk0⟩ := by
          have h_cast : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = (⟨0, hk0⟩ : Fin k).castSucc := rfl
          rw [h_cast, Fin.snoc_castSucc]
        rw [h_snoc0]
      simp only [h_inner]
      rw [MeasureTheory.integral_mul_const, ← stdNormalCDF_eq_integral_Iic, pow_succ, mul_comm]

/-- **Probability of correct symbol detection for orthogonal signaling**:
when the multi-code alphabet `s` is orthonormal, $P_{c|\mathbf{s}_i} = \int_{-\infty}^{\infty}
f(v_0)\,\Phi\!\left(v_0 + \sqrt{2\mathcal{E}/N_0}\right)^{M-1} dv_0$. -/
theorem quasiOrthoCorrectProb_orth {L M : ℕ} [NeZero M]
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : Orthonormal ℝ s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) (i : Fin M) :
    quasiOrthoCorrectProb energy noisePSD s i =
      ∫ v₀ : ℝ, stdNormalPDF v₀ *
        (stdNormalCDF (v₀ + √(2 * (energy / noisePSD)))) ^ (M - 1) := by
  have hs_unit : IsUnitLinearIndepCode s := ⟨hs.1, hs.linearIndependent⟩
  have hM : 0 < M := NeZero.pos M
  rw [quasiOrthoCorrectProb_eq_iteratedIntegral hs_unit hE hN i,
    qrFactorR_of_orthonormal hs i,
    iteratedIntegralUpper_zero_of_pos 1 (energy / noisePSD) hM Fin.elim0]
  congr 1
  ext v₀
  congr 1
  have h1M : 1 + (M - 1) = M := by omega
  exact iteratedIntegralUpper_one_step (energy / noisePSD) (M - 1) 1 h1M Nat.one_pos (fun _ ↦ v₀)

/-- **Average symbol error probability for orthogonal signaling**:
when the multi-code alphabet `s` is orthonormal, $P_e = 1 - \int_{-\infty}^{\infty}
f(v_0)\,\Phi\!\left(v_0 + \sqrt{2\mathcal{E}/N_0}\right)^{M-1} dv_0$. -/
theorem quasiOrthoErrorProb_orth {L M : ℕ} [NeZero M]
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : Orthonormal ℝ s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) :
    quasiOrthoErrorProb energy noisePSD s =
      1 - ∫ v₀ : ℝ, stdNormalPDF v₀ *
        (stdNormalCDF (v₀ + √(2 * (energy / noisePSD)))) ^ (M - 1) := by
  have h_pe_eq : quasiOrthoErrorProb energy noisePSD s =
      1 - (1 / (M : ℝ)) * ∑ i : Fin M, quasiOrthoCorrectProb energy noisePSD s i := rfl
  rw [h_pe_eq]
  have h_sum : ∑ i : Fin M, quasiOrthoCorrectProb energy noisePSD s i =
      (M : ℝ) * ∫ v₀ : ℝ, stdNormalPDF v₀ *
        (stdNormalCDF (v₀ + √(2 * (energy / noisePSD)))) ^ (M - 1) := by
    simp only [quasiOrthoCorrectProb_orth hs hE hN, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [h_sum]
  field_simp [hM_ne]

/-! ### Equi-correlated signaling (Section II.C.2, eqs. 21–35) -/

/-- The $M \times M$ equi-correlation Gram matrix $\mathbf{W}$ with unit diagonal entries and
off-diagonal correlation $\eta$. -/
def equiCorrMatrix (M : ℕ) (η : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ if a = b then 1 else η

lemma equiCorrMatrix_def (M : ℕ) (η : ℝ) :
    equiCorrMatrix M η = Matrix.of fun a b ↦ if a = b then 1 else η := rfl

@[simp]
lemma equiCorrMatrix_apply (M : ℕ) (η : ℝ) (a b : Fin M) :
    equiCorrMatrix M η a b = if a = b then 1 else η := rfl

/-- Decomposition $\mathbf{W} = \eta\,\mathbf{1}\mathbf{1}^{\mathsf{T}} +
(1 - \eta)\mathbf{I}_M$. -/
theorem equiCorrMatrix_eq_one_add (M : ℕ) (η : ℝ) :
    equiCorrMatrix M η =
      η • Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) + (1 - η) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext a b
  by_cases hab : a = b <;> simp [hab]

/-- Principal eigenvalue $\lambda_0 = 1 + (M - 1)\eta$ of the equi-correlation matrix
$\mathbf{W}$. -/
def equiCorrEigval0 (M : ℕ) (η : ℝ) : ℝ :=
  1 + ((M : ℝ) - 1) * η

lemma equiCorrEigval0_def (M : ℕ) (η : ℝ) :
    equiCorrEigval0 M η = 1 + ((M : ℝ) - 1) * η := rfl

/-- Repeated eigenvalue $\lambda_i = 1 - \eta$ ($1 \le i \le M - 1$) of the equi-correlation
matrix $\mathbf{W}$. -/
def equiCorrEigvalRest (η : ℝ) : ℝ :=
  1 - η

lemma equiCorrEigvalRest_def (η : ℝ) :
    equiCorrEigvalRest η = 1 - η := rfl

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^M$ is an eigenvector of $\mathbf{W}$ with
eigenvalue $\lambda_0 = 1 + (M - 1)\eta$. -/
theorem equiCorrMatrix_mulVec_ones {M : ℕ} (η : ℝ) :
    (equiCorrMatrix M η).mulVec (fun _ : Fin M ↦ (1 : ℝ)) =
      equiCorrEigval0 M η • (fun _ : Fin M ↦ (1 : ℝ)) := by
  rw [equiCorrMatrix_eq_one_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    equiCorrEigval0]
  ring

/-- Any vector $\mathbf{v} \in \mathbb{R}^M$ orthogonal to the all-ones vector
($\sum_k v_k = 0$) is an eigenvector of $\mathbf{W}$ with eigenvalue $\lambda_i = 1 - \eta$. -/
theorem equiCorrMatrix_mulVec_orth_ones {M : ℕ} (η : ℝ) {v : Fin M → ℝ}
    (hv : ∑ k : Fin M, v k = 0) :
    (equiCorrMatrix M η).mulVec v = equiCorrEigvalRest η • v := by
  rw [equiCorrMatrix_eq_one_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul,
    hv, smul_eq_mul, mul_zero, zero_add, equiCorrEigvalRest]

/-- Off-diagonal entry $c = \frac{1}{M}\left(\sqrt{1 + \eta(M - 1)} - \sqrt{1 - \eta}\right)$
of the symmetric square-root matrix $\mathbf{U} = \mathbf{W}^{1/2}$. -/
noncomputable def equiCorrCoeffC (M : ℕ) (η : ℝ) : ℝ :=
  (1 / (M : ℝ)) * (√(1 + η * ((M : ℝ) - 1)) - √(1 - η))

lemma equiCorrCoeffC_def (M : ℕ) (η : ℝ) :
    equiCorrCoeffC M η = (1 / (M : ℝ)) * (√(1 + η * ((M : ℝ) - 1)) - √(1 - η)) := rfl

/-- Diagonal entry $d = \sqrt{1 - \eta} + c$ of the symmetric square-root matrix
$\mathbf{U} = \mathbf{W}^{1/2}$. -/
noncomputable def equiCorrCoeffD (M : ℕ) (η : ℝ) : ℝ :=
  √(1 - η) + equiCorrCoeffC M η

lemma equiCorrCoeffD_def (M : ℕ) (η : ℝ) :
    equiCorrCoeffD M η = √(1 - η) + equiCorrCoeffC M η := rfl

/-- Difference identity $d - c = \sqrt{1 - \eta}$ between diagonal and off-diagonal entries of
$\mathbf{U}$. -/
@[simp]
theorem equiCorrCoeffD_sub_equiCorrCoeffC (M : ℕ) (η : ℝ) :
    equiCorrCoeffD M η - equiCorrCoeffC M η = √(1 - η) := by
  simp [equiCorrCoeffD]

/-- The symmetric $M \times M$ square-root matrix $\mathbf{U}$ of $\mathbf{W}$, having diagonal
entries $d$ and off-diagonal entries $c$. -/
noncomputable def equiCorrSqrtMatrix (M : ℕ) (η : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ if a = b then equiCorrCoeffD M η else equiCorrCoeffC M η

lemma equiCorrSqrtMatrix_def (M : ℕ) (η : ℝ) :
    equiCorrSqrtMatrix M η =
      Matrix.of fun a b ↦ if a = b then equiCorrCoeffD M η else equiCorrCoeffC M η := rfl

@[simp]
lemma equiCorrSqrtMatrix_apply (M : ℕ) (η : ℝ) (a b : Fin M) :
    equiCorrSqrtMatrix M η a b =
      if a = b then equiCorrCoeffD M η else equiCorrCoeffC M η := rfl

/-- The matrix $\mathbf{U}$ is symmetric ($\mathbf{U}^{\mathsf{T}} = \mathbf{U}$). -/
@[simp]
theorem equiCorrSqrtMatrix_symm (M : ℕ) (η : ℝ) :
    (equiCorrSqrtMatrix M η).transpose = equiCorrSqrtMatrix M η := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

private lemma equiCorrSqrtMatrix_eq_one_add (M : ℕ) (η : ℝ) :
    equiCorrSqrtMatrix M η =
      equiCorrCoeffC M η • Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) +
        √(1 - η) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext a b
  by_cases hab : a = b <;> simp [hab, equiCorrCoeffD, add_comm]

/-- Matrix square-root identity $\mathbf{U}^2 = \mathbf{W}$ whenever $M > 0$,
$1 + (M - 1)\eta \ge 0$, and $1 - \eta \ge 0$. -/
theorem equiCorrSqrtMatrix_mul_self {M : ℕ} (hM : 0 < M) {η : ℝ}
    (heig0 : 0 ≤ 1 + ((M : ℝ) - 1) * η) (heig1 : 0 ≤ 1 - η) :
    equiCorrSqrtMatrix M η * equiCorrSqrtMatrix M η = equiCorrMatrix M η := by
  set J : Matrix (Fin M) (Fin M) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJ_mul : J * J = (M : ℝ) • J := by
    ext a b
    simp [J, Matrix.mul_apply]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h_sq0 : √(1 + η * ((M : ℝ) - 1)) ^ 2 = 1 + ((M : ℝ) - 1) * η := by
    have h_eq : 1 + η * ((M : ℝ) - 1) = 1 + ((M : ℝ) - 1) * η := by ring
    rw [h_eq, Real.sq_sqrt heig0]
  have h_sq1 : √(1 - η) ^ 2 = 1 - η := Real.sq_sqrt heig1
  have hc_coeff : (M : ℝ) * equiCorrCoeffC M η ^ 2 + 2 * equiCorrCoeffC M η * √(1 - η) = η := by
    have h_lhs : (M : ℝ) * equiCorrCoeffC M η ^ 2 + 2 * equiCorrCoeffC M η * √(1 - η) =
        ((equiCorrCoeffC M η * (M : ℝ) + √(1 - η)) ^ 2 - √(1 - η) ^ 2) / (M : ℝ) := by
      field_simp [hM_ne]
      ring
    have hcM : equiCorrCoeffC M η * (M : ℝ) + √(1 - η) = √(1 + η * ((M : ℝ) - 1)) := by
      rw [equiCorrCoeffC]
      field_simp [hM_ne]
      ring
    rw [h_lhs, hcM, h_sq0, h_sq1]
    field_simp [hM_ne]
    ring
  rw [equiCorrSqrtMatrix_eq_one_add, equiCorrMatrix_eq_one_add]
  ext a b
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    hJ_mul, smul_smul, Matrix.add_apply, Matrix.smul_apply, J, Matrix.of_apply,
    smul_eq_mul, mul_one]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.one_apply_eq, mul_one]
    have h_b2 : √(1 - η) * √(1 - η) = 1 - η := by
      rw [← sq, h_sq1]
    nlinarith [hc_coeff, h_b2]
  · simp only [Matrix.one_apply_ne hab, mul_zero, add_zero]
    nlinarith [hc_coeff]

/-- **Probability of correct symbol detection for equi-correlated signaling**:
for an alphabet `s` of $M \ge 2$ equi-correlated vectors in $\mathbb{R}^L$ with Gram matrix
$\mathbf{W} = \mathrm{equiCorrMatrix}(M, \eta)$ satisfying $-\frac{1}{M - 1} < \eta < 1$,
$P_{c|\mathbf{s}_i} = \int_{-\infty}^{\infty} f(v_0)\,\Phi\!\left(v_0 +
\sqrt{2\mathcal{E}(1 - \eta)/N_0}\right)^{M-1} dv_0$. -/
theorem equiCorrCorrectProb_eq {L M : ℕ} (hM : 2 ≤ M) {η : ℝ}
    (hη_low : -(1 / ((M : ℝ) - 1)) < η) (hη_high : η < 1)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD)
    {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : ∀ a b : Fin M, ⟪s a, s b⟫_ℝ = equiCorrMatrix M η a b) (i : Fin M) :
    quasiOrthoCorrectProb energy noisePSD s i =
      ∫ v₀ : ℝ, stdNormalPDF v₀ *
        (stdNormalCDF (v₀ + √(2 * energy * (1 - η) / noisePSD))) ^ (M - 1) := by
  have hM_pos : 0 < M := by omega
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have heig0_pos : 0 < 1 + ((M : ℝ) - 1) * η := by
    have h_gt : -(1 : ℝ) < ((M : ℝ) - 1) * η := by
      have h1 := mul_lt_mul_of_pos_left hη_low hM1_pos
      have h_cancel : ((M : ℝ) - 1) * -(1 / ((M : ℝ) - 1)) = -1 := by
        field_simp [hM1_pos.ne']
      linarith
    linarith
  have heig1_pos : 0 < 1 - η := by linarith
  set W := equiCorrMatrix M η
  set U := equiCorrSqrtMatrix M η
  have hU_sq : U * U = W := equiCorrSqrtMatrix_mul_self hM_pos heig0_pos.le heig1_pos.le
  have hU_symm : U.transpose = U := equiCorrSqrtMatrix_symm M η
  -- Columns `u j` of `U` in `EuclideanSpace ℝ (Fin M)`
  let u : Fin M → EuclideanSpace ℝ (Fin M) := fun j ↦ WithLp.toLp 2 (fun k : Fin M ↦ U k j)
  have hu_inner : ∀ a b : Fin M, ⟪u a, u b⟫_ℝ = W a b := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, u]
    have h_entry : (U.transpose * U) a b = ∑ k : Fin M, U k a * U k b := by
      simp [Matrix.mul_apply]
    have h_comm : ∑ k : Fin M, U k b * U k a = ∑ k : Fin M, U k a * U k b :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h_comm, ← h_entry, hU_symm, hU_sq]
  -- Correlator CLMs `T_s : ℝ^L →L[ℝ] ℝ^M` and `T_u : ℝ^M →L[ℝ] ℝ^M`
  let T_s : EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin M) := orthoProjCLM s
  let T_u : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := orthoProjCLM u
  set var : ℝ≥0 := ⟨noisePSD / 2, by positivity⟩
  set μ_s : Measure (EuclideanSpace ℝ (Fin L)) :=
    multivariateGaussian (√energy • s i) ((var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ))
  set μ_u : Measure (EuclideanSpace ℝ (Fin M)) :=
    multivariateGaussian (√energy • u i) ((var : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ))
  -- Step 1: Equal Gaussian laws of correlator outputs `μ_s.map T_s = μ_u.map T_u`
  have h_law_eq : μ_s.map T_s = μ_u.map T_u := by
    have hPSD_L : ((var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul var.2
    have hPSD_M : ((var : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul var.2
    have hGs : IsGaussian μ_s := inferInstance
    have hGu : IsGaussian μ_u := inferInstance
    have hGs_map : IsGaussian (μ_s.map T_s) := by
      have := (hGs.hasGaussianLaw_id.map T_s).isGaussian_map
      simpa [Function.comp_def] using this
    have hGu_map : IsGaussian (μ_u.map T_u) := by
      have := (hGu.hasGaussianLaw_id.map T_u).isGaussian_map
      simpa [Function.comp_def] using this
    refine IsGaussian.ext ?_ ?_
    · rw [integral_map T_s.measurable.aemeasurable aestronglyMeasurable_id,
        integral_map T_u.measurable.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq]
      rw [T_s.integral_comp_id_comm hGs.hasGaussianLaw_id.integrable,
        T_u.integral_comp_id_comm hGu.hasGaussianLaw_id.integrable,
        integral_id_multivariateGaussian, integral_id_multivariateGaussian]
      ext k
      simp only [T_s, T_u, orthoProjCLM_apply, real_inner_smul_right, hs k i, hu_inner k i, W]
    · ext a b
      rw [covarianceBilin_apply_eq_cov hGs_map.hasGaussianLaw_id.memLp_two a b,
        covarianceBilin_apply_eq_cov hGu_map.hasGaussianLaw_id.memLp_two a b]
      have h_map_s : cov[fun z ↦ ⟪a, z⟫_ℝ, fun z ↦ ⟪b, z⟫_ℝ; μ_s.map T_s] =
          cov[fun x ↦ ⟪a, T_s x⟫_ℝ, fun x ↦ ⟪b, T_s x⟫_ℝ; μ_s] :=
        covariance_map (innerSL ℝ a).continuous.aestronglyMeasurable
          (innerSL ℝ b).continuous.aestronglyMeasurable T_s.measurable.aemeasurable
      have h_map_u : cov[fun z ↦ ⟪a, z⟫_ℝ, fun z ↦ ⟪b, z⟫_ℝ; μ_u.map T_u] =
          cov[fun y ↦ ⟪a, T_u y⟫_ℝ, fun y ↦ ⟪b, T_u y⟫_ℝ; μ_u] :=
        covariance_map (innerSL ℝ a).continuous.aestronglyMeasurable
          (innerSL ℝ b).continuous.aestronglyMeasurable T_u.measurable.aemeasurable
      have h_adj_s : ∀ w : EuclideanSpace ℝ (Fin M), ∀ x : EuclideanSpace ℝ (Fin L),
          ⟪w, T_s x⟫_ℝ = ⟪∑ k : Fin M, w.ofLp k • s k, x⟫_ℝ := by
        intro w x
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, T_s, orthoProjCLM_apply, sum_inner,
          real_inner_smul_left]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h_adj_u : ∀ w : EuclideanSpace ℝ (Fin M), ∀ y : EuclideanSpace ℝ (Fin M),
          ⟪w, T_u y⟫_ℝ = ⟪∑ k : Fin M, w.ofLp k • u k, y⟫_ℝ := by
        intro w y
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, T_u, orthoProjCLM_apply, sum_inner,
          real_inner_smul_left]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h_cov_s : cov[fun x ↦ ⟪a, T_s x⟫_ℝ, fun x ↦ ⟪b, T_s x⟫_ℝ; μ_s] =
          covarianceBilin μ_s (∑ k : Fin M, a.ofLp k • s k) (∑ k : Fin M, b.ofLp k • s k) := by
        rw [covarianceBilin_apply_eq_cov hGs.hasGaussianLaw_id.memLp_two]
        congr 1 <;> ext x <;> exact h_adj_s _ x
      have h_cov_u : cov[fun y ↦ ⟪a, T_u y⟫_ℝ, fun y ↦ ⟪b, T_u y⟫_ℝ; μ_u] =
          covarianceBilin μ_u (∑ k : Fin M, a.ofLp k • u k) (∑ k : Fin M, b.ofLp k • u k) := by
        rw [covarianceBilin_apply_eq_cov hGu.hasGaussianLaw_id.memLp_two]
        congr 1 <;> ext y <;> exact h_adj_u _ y
      have h_dot : ∀ {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)), p.ofLp ⬝ᵥ q.ofLp = ⟪p, q⟫_ℝ := by
        intro n p q
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        simp [dotProduct]
      rw [h_map_s, h_map_u, h_cov_s, h_cov_u,
        covarianceBilin_multivariateGaussian hPSD_L,
        covarianceBilin_multivariateGaussian hPSD_M]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, h_dot]
      rw [← WithLp.ofLp_smul, WithLp.toLp_ofLp, real_inner_smul_right,
        ← WithLp.ofLp_smul, WithLp.toLp_ofLp, real_inner_smul_right]
      congr 1
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hs,
        hu_inner, W]
  -- Step 2: Express `quasiOrthoCorrectProb` via `μ_u` on `{y | ∀ j ≠ i, y_j < y_i}`
  let Dz : Set (EuclideanSpace ℝ (Fin M)) := {z | ∀ j : Fin M, j ≠ i → z.ofLp j < z.ofLp i}
  have hDz_meas : MeasurableSet Dz := by
    have h_eq : Dz = ⋂ (j : Fin M) (_ : j ≠ i),
        {z : EuclideanSpace ℝ (Fin M) | z.ofLp j < z.ofLp i} := by
      ext z
      simp [Dz]
    rw [h_eq]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _))
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
  have h_prob_u : quasiOrthoCorrectProb energy noisePSD s i =
      μ_u.real {y : EuclideanSpace ℝ (Fin M) | ∀ j : Fin M, j ≠ i → y.ofLp j < y.ofLp i} := by
    have h_pre_s : quasiOrthoDecisionRegion s i = T_s ⁻¹' Dz := by
      ext x
      have h_mem : x ∈ quasiOrthoDecisionRegion s i ↔
          ∀ j : Fin M, j ≠ i → ⟪s j, x⟫_ℝ < ⟪s i, x⟫_ℝ := Iff.rfl
      rw [h_mem]
      simp [Dz, T_s]
    have h_pre_u : T_u ⁻¹' Dz =
        {y : EuclideanSpace ℝ (Fin M) | ∀ j : Fin M, j ≠ i → y.ofLp j < y.ofLp i} := by
      ext y
      simp only [Set.mem_preimage, Dz, Set.mem_ofPred_eq, T_u, orthoProjCLM_apply]
      refine forall₂_congr fun j hj ↦ ?_
      have h_diff_inner : ⟪u i, y⟫_ℝ - ⟪u j, y⟫_ℝ = √(1 - η) * (y.ofLp i - y.ofLp j) := by
        rw [← inner_sub_left, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, WithLp.ofLp_sub, Pi.sub_apply, u]
        have h_sum_eq : ∑ k : Fin M, y.ofLp k * (U k i - U k j) =
            y.ofLp i * (U i i - U i j) + y.ofLp j * (U j i - U j j) := by
          have h_pair : ∑ k : Fin M, y.ofLp k * (U k i - U k j) =
              ∑ k ∈ ({i, j} : Finset (Fin M)), y.ofLp k * (U k i - U k j) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [U, equiCorrSqrtMatrix, hk.1, hk.2]
          rw [h_pair, Finset.sum_pair hj.symm]
        rw [h_sum_eq]
        have hij : i ≠ j := hj.symm
        simp only [U, equiCorrSqrtMatrix_apply, ↓reduceIte, hij, hj, equiCorrCoeffD]
        ring
      have h_sqrt_pos : 0 < √(1 - η) := Real.sqrt_pos.mpr heig1_pos
      constructor
      · intro h_lt
        have h_pos : 0 < √(1 - η) * (y.ofLp i - y.ofLp j) := by linarith
        have h_sub_pos : 0 < y.ofLp i - y.ofLp j := pos_of_mul_pos_right h_pos h_sqrt_pos.le
        linarith
      · intro h_lt
        have h_pos : 0 < √(1 - η) * (y.ofLp i - y.ofLp j) :=
          mul_pos h_sqrt_pos (by linarith)
        linarith
    have h_pc_eq : quasiOrthoCorrectProb energy noisePSD s i =
        μ_s.real (quasiOrthoDecisionRegion s i) := rfl
    rw [h_pc_eq, h_pre_s, Measure.real,
      ← Measure.map_apply T_s.measurable hDz_meas, h_law_eq,
      Measure.map_apply T_u.measurable hDz_meas, h_pre_u]
    rfl
  -- Step 3: Compare `μ_u` on `{y | ∀ j ≠ i, y_j < y_i}` with the standard basis orthonormal code
  let e_orth : Fin M → EuclideanSpace ℝ (Fin M) :=
    fun k ↦ WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have he_inner : ∀ (k : Fin M) (y : EuclideanSpace ℝ (Fin M)), ⟪e_orth k, y⟫_ℝ = y.ofLp k := by
    intro k y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, e_orth]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      rw [Pi.single_eq_of_ne hbk, mul_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have he_orth : Orthonormal ℝ e_orth := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [he_inner]
    by_cases hab : a = b
    · subst hab
      simp [e_orth]
    · simp [e_orth, hab]
  have : NeZero M := ⟨hM_pos.ne'⟩
  set E_eff : ℝ := energy * (1 - η)
  have hE_eff_pos : 0 < E_eff := mul_pos hE heig1_pos
  -- Shifting every coordinate by `-(√energy * c)` preserves `{y | ∀ j ≠ i, y_j < y_i}`
  -- and maps `N(√energy • u i, (N_0/2) I)` to `N(√E_eff • e_orth i, (N_0/2) I)`.
  let shiftVec : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 (fun _ : Fin M ↦ -(√energy * equiCorrCoeffC M η))
  have h_mean_shift : √energy • u i + shiftVec = √E_eff • e_orth i := by
    ext k
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      u, shiftVec, e_orth]
    have h_prod_sqrt : √energy * √(1 - η) = √E_eff :=
      (Real.sqrt_mul hE.le (1 - η)).symm
    by_cases hki : k = i
    · subst hki
      simp only [U, equiCorrSqrtMatrix_apply, ↓reduceIte, equiCorrCoeffD, Pi.single_eq_same,
        mul_one]
      linarith [h_prod_sqrt]
    · simp only [U, equiCorrSqrtMatrix_apply, hki, ↓reduceIte, Pi.single_eq_of_ne hki, mul_zero]
      ring
  have h_shift_meas : Measurable (fun y : EuclideanSpace ℝ (Fin M) ↦ y + shiftVec) :=
    measurable_id.add_const shiftVec
  have h_map_shift : μ_u.map (fun y ↦ y + shiftVec) =
      awgnReceivedMeasure E_eff noisePSD (e_orth i) := by
    have h_id_fn : ⇑(orthoProjCLM e_orth) = id := by
      ext y k
      simp [orthoProjCLM_apply, he_inner]
    have h_pi_u := orthoProjCLM_map_multivariateGaussian_eq_pi he_orth (√energy • u i) var
    have h_pi_e := orthoProjCLM_map_multivariateGaussian_eq_pi he_orth (√E_eff • e_orth i) var
    rw [h_id_fn, Measure.map_id] at h_pi_u h_pi_e
    have h_u_eq : μ_u = (Measure.pi fun k : Fin M ↦
        gaussianReal ((√energy • u i).ofLp k) var).map
        (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) := by
      simpa [μ_u, orthoProjCLM_apply, he_inner] using h_pi_u
    have h_e_eq : awgnReceivedMeasure E_eff noisePSD (e_orth i) =
        (Measure.pi fun k : Fin M ↦
          gaussianReal ((√E_eff • e_orth i).ofLp k) var).map
          (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) := by
      have h_awgn : awgnReceivedMeasure E_eff noisePSD (e_orth i) =
          multivariateGaussian (√E_eff • e_orth i)
            ((var : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)) := rfl
      rw [h_awgn]
      simpa [orthoProjCLM_apply, he_inner] using h_pi_e
    rw [h_u_eq, h_e_eq,
      Measure.map_map h_shift_meas (WithLp.measurable_toLp 2 (Fin M → ℝ))]
    have h_comp : ((fun y : EuclideanSpace ℝ (Fin M) ↦ y + shiftVec) ∘
        (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M))) =
        (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) ∘
        (fun (w : Fin M → ℝ) (k : Fin M) ↦ w k + shiftVec.ofLp k) := by
      ext w k
      simp
    rw [h_comp, ← Measure.map_map (WithLp.measurable_toLp 2 (Fin M → ℝ))
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).add_const _)]
    congr 1
    have h_pi_add := Measure.pi_map_pi (μ := fun k : Fin M ↦
      gaussianReal ((√energy • u i).ofLp k) var)
      (f := fun k (x : ℝ) ↦ x + shiftVec.ofLp k)
      (fun k ↦ (measurable_id.add_const _).aemeasurable)
    rw [h_pi_add]
    congr 1
    ext k
    rw [ProbabilityTheory.gaussianReal_map_add_const]
    have hk : (√energy • u i).ofLp k + shiftVec.ofLp k = (√E_eff • e_orth i).ofLp k := by
      have hk' := congrArg (fun z : EuclideanSpace ℝ (Fin M) ↦ z.ofLp k) h_mean_shift
      rwa [WithLp.ofLp_add, Pi.add_apply] at hk'
    rw [hk]
  have h_region_e : quasiOrthoDecisionRegion e_orth i =
      {y : EuclideanSpace ℝ (Fin M) | ∀ j : Fin M, j ≠ i → y.ofLp j < y.ofLp i} := by
    ext y
    have h_mem : y ∈ quasiOrthoDecisionRegion e_orth i ↔
        ∀ j : Fin M, j ≠ i → ⟪e_orth j, y⟫_ℝ < ⟪e_orth i, y⟫_ℝ := Iff.rfl
    rw [h_mem]
    simp [he_inner]
  have h_pre_shift : (fun y : EuclideanSpace ℝ (Fin M) ↦ y + shiftVec) ⁻¹'
      (quasiOrthoDecisionRegion e_orth i) =
      {y : EuclideanSpace ℝ (Fin M) | ∀ j : Fin M, j ≠ i → y.ofLp j < y.ofLp i} := by
    rw [h_region_e]
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply, shiftVec]
    exact forall₂_congr fun _ _ ↦ add_lt_add_iff_right _
  have h_eq_orth : quasiOrthoCorrectProb energy noisePSD s i =
      quasiOrthoCorrectProb E_eff noisePSD e_orth i := by
    have h_pc_e : quasiOrthoCorrectProb E_eff noisePSD e_orth i =
        (awgnReceivedMeasure E_eff noisePSD (e_orth i)).real
          (quasiOrthoDecisionRegion e_orth i) := rfl
    rw [h_prob_u, h_pc_e, ← h_map_shift, Measure.real, Measure.real,
      Measure.map_apply h_shift_meas (measurableSet_quasiOrthoDecisionRegion e_orth i),
      h_pre_shift]
  rw [h_eq_orth, quasiOrthoCorrectProb_orth he_orth hE_eff_pos hN i]
  have h_snr_eq : 2 * (E_eff / noisePSD) = 2 * energy * (1 - η) / noisePSD := by
    dsimp [E_eff]
    ring
  rw [h_snr_eq]

/-- **Average symbol error probability for equi-correlated signaling**:
for an alphabet `s` of $M \ge 2$ equi-correlated vectors in $\mathbb{R}^L$ with Gram matrix
$\mathbf{W} = \mathrm{equiCorrMatrix}(M, \eta)$ satisfying $-\frac{1}{M - 1} < \eta < 1$,
$P_e = 1 - \int_{-\infty}^{\infty} f(v_0)\,\Phi\!\left(v_0 +
\sqrt{2\mathcal{E}(1 - \eta)/N_0}\right)^{M-1} dv_0$. -/
theorem equiCorrErrorProb_eq {L M : ℕ} (hM : 2 ≤ M) {η : ℝ}
    (hη_low : -(1 / ((M : ℝ) - 1)) < η) (hη_high : η < 1)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD)
    {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : ∀ a b : Fin M, ⟪s a, s b⟫_ℝ = equiCorrMatrix M η a b) :
    quasiOrthoErrorProb energy noisePSD s =
      1 - ∫ v₀ : ℝ, stdNormalPDF v₀ *
        (stdNormalCDF (v₀ + √(2 * energy * (1 - η) / noisePSD))) ^ (M - 1) := by
  have hM_pos : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have h_pe_eq : quasiOrthoErrorProb energy noisePSD s =
      1 - (1 / (M : ℝ)) * ∑ i : Fin M, quasiOrthoCorrectProb energy noisePSD s i := rfl
  rw [h_pe_eq]
  have h_sum : ∑ i : Fin M, quasiOrthoCorrectProb energy noisePSD s i =
      (M : ℝ) * ∫ v₀ : ℝ, stdNormalPDF v₀ *
        (stdNormalCDF (v₀ + √(2 * energy * (1 - η) / noisePSD))) ^ (M - 1) := by
    simp only [equiCorrCorrectProb_eq hM hη_low hη_high hE hN hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_sum]
  field_simp [hM_ne]

end Papers.arxiv_2503_07765
