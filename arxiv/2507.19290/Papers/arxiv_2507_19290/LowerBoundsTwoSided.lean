module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.GaussianInnerProd
public import Papers.arxiv_2507_19290.WishartBlockReduction
public import Papers.arxiv_2507_19290.WishartQueryLemma

import all Papers.arxiv_2507_19290.QueryModel
import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Two-Sided Adaptive Matvec Lower Bounds

Formalizes the main two-sided adaptive matvec query lower bound of Section 5
(`\label{sec:lower_bounds}`, `main.tex` L849–950) on top of
`GaussianInnerProd`, `WishartBlockReduction`, and `WishartQueryLemma`:

1. **`thm_two_sided_lower_bound`**: For every `n > 0`,
   approximation factor `γ ≥ 1.1`, and `1 ≤ k ≤ n ^ 2 * log γ`, there exist a nonempty finite
   matrix family `F ⊆ ℝ^{n × n}` with `k / 4 ≤ log |F| ≤ 97 * k` and a probability distribution `μ`
   such that any measurable two-sided `AdaptiveMatvecAlg` issuing fewer than
   `c √(log |F|) / √(log γ)` queries (`c = 1 / 100_000_000`) fails to achieve a `γ`-approximation
   with probability at least `9 / 10` (and in fact strictly fails with probability `> 9 / 10`).
2. **`thm_two_sided_lower_bound_success_lt`**: Equivalent `< 1 / 10` success-probability bound
   matching `main.tex` L859.
3. **`not_two_sided_lower_bound_of_card_one`**: `k = 0` (`|F| = 1`) boundary witness showing `k ≥ 1`
   is necessary for `γ > 1` lower bounds.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{thm:two_sided_lower_bound}` (L854–860, L893–949): `thm_two_sided_lower_bound`,
    `thm_two_sided_lower_bound_success_lt`, `not_two_sided_lower_bound_of_card_one`.

## Formalization Notes

- `\label{thm:two_sided_lower_bound}` (L855) omits `k ≥ 1` (needed when `k = 0` forces `|F| = 1`,
  witnessed by `not_two_sided_lower_bound_of_card_one`), and proof L894 writes
  `k ^ 2 = c' n ^ 2 log n` instead of `k = c' n ^ 2 log γ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_19290

/-! ### 1. Volumetric, Measurability, and Euclidean–Matrix Helpers -/

section TwoSidedHelpers

private lemma frobenius_norm_sub_eq_sqrt' {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A - B‖) =
      Real.sqrt (∑ i : Fin a, ∑ j : Fin b, (A i j - B i j) ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.sub_apply]

private lemma one_eleventh_le_log' {γ : ℝ} (hγ : 11 / 10 ≤ γ) : (1 / 11 : ℝ) ≤ Real.log γ := by
  have hlog_inv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (11 / 10 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hlog_inv
  exact (show (1 / 11 : ℝ) ≤ Real.log (11 / 10) by linarith).trans
    (Real.log_le_log (by norm_num) hγ)

private lemma two_le_pow_eight {γ : ℝ} (hγ : 11 / 10 ≤ γ) : (2 : ℝ) ≤ γ ^ 8 :=
  (show (2 : ℝ) ≤ (11 / 10 : ℝ) ^ 8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hγ 8)

private def matToEuc {z : ℕ} (M : Matrix (Fin z) (Fin z) ℝ) :
    EuclideanSpace ℝ (Fin (z * z)) :=
  WithLp.toLp 2 fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

private def eucToMat {z : ℕ} (v : EuclideanSpace ℝ (Fin (z * z))) :
    Matrix (Fin z) (Fin z) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

private lemma eucToMat_matToEuc {z : ℕ} (M : Matrix (Fin z) (Fin z) ℝ) :
    eucToMat (matToEuc M) = M := by
  ext i j
  dsimp only [eucToMat, matToEuc]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]

private lemma matToEuc_eucToMat {z : ℕ} (v : EuclideanSpace ℝ (Fin (z * z))) :
    matToEuc (eucToMat v) = v := by
  ext idx
  change (eucToMat v) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 = v idx
  simp only [eucToMat, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

private lemma eucToMat_injective {z : ℕ} : Function.Injective (eucToMat (z := z)) :=
  Function.LeftInverse.injective matToEuc_eucToMat

private lemma frobenius_norm_eucToMat_sub {z : ℕ} (u v : EuclideanSpace ℝ (Fin (z * z))) :
    (open scoped Matrix.Norms.Frobenius in ‖eucToMat u - eucToMat v‖) = ‖u - v‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖eucToMat u - eucToMat v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin z, ∑ j : Fin z, (eucToMat u - eucToMat v) i j ^ 2
        = ∑ p : Fin z × Fin z, (u (finProdFinEquiv p) - v (finProdFinEquiv p)) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [eucToMat]
      _ = ∑ idx : Fin (z * z), (u idx - v idx) ^ 2 :=
          finProdFinEquiv.sum_comp (fun idx ↦ (u idx - v idx) ^ 2)
      _ = ∑ idx : Fin (z * z), ‖(u - v) idx‖ ^ 2 := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
  exact (le_of_sq_le_sq hsq.le (norm_nonneg _)).antisymm
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma norm_matToEuc {z : ℕ} (M : Matrix (Fin z) (Fin z) ℝ) :
    ‖matToEuc M‖ = (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  have h := frobenius_norm_eucToMat_sub (matToEuc M) 0
  have he0 : eucToMat (0 : EuclideanSpace ℝ (Fin (z * z))) = 0 := by ext i j; simp [eucToMat]
  rw [eucToMat_matToEuc, he0, sub_zero, sub_zero] at h
  exact h.symm

private lemma card_closedBall_net_ge {d : ℕ} (hd : 0 < d) {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_cov : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R → ∃ y ∈ N, ‖x - y‖ ≤ α) :
    (R / α) ^ d ≤ (N.card : ℝ) := by
  have hcov_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      ⋃ y ∈ N, Metric.closedBall y α := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    obtain ⟨y, hyN, hy_dist⟩ := hN_cov x hx
    refine Set.mem_iUnion₂.mpr ⟨y, hyN, ?_⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy_dist
  have hvol_le : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤
      ∑ y ∈ N, volume (Metric.closedBall y α) :=
    (measure_mono hcov_ball).trans (measure_biUnion_finset_le N fun y ↦ Metric.closedBall y α)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol0 := EuclideanSpace.volume_closedBall (Fin d) (0 : EuclideanSpace ℝ (Fin d)) R
  have hvoly (y : EuclideanSpace ℝ (Fin d)) := EuclideanSpace.volume_closedBall (Fin d) y α
  simp only [Fintype.card_fin] at hvol0 hvoly
  rw [hvol0] at hvol_le
  simp_rw [hvoly] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul] at hvol_le
  let cVol : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hcVol_pos : 0 < cVol := by positivity
  have hfin : (N.card : ℝ≥0∞) * (ENNReal.ofReal α ^ d *
      ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono hfin hvol_le
  have hcVol_nn : 0 ≤ √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hα.le,
    ENNReal.toReal_ofReal hcVol_nn] at hreal
  change R ^ d * cVol ≤ (N.card : ℝ) * (α ^ d * cVol) at hreal
  rw [← mul_assoc] at hreal
  have hRα_pow : R ^ d ≤ (N.card : ℝ) * α ^ d := le_of_mul_le_mul_right hreal hcVol_pos
  rw [div_pow, div_le_iff₀ (pow_pos hα d)]
  exact hRα_pow

end TwoSidedHelpers

/-! ### 2. Small-`k` Hard Instance (`1 ≤ k < 20_000_002 ^ 2 * log γ`) -/

section TwoSidedSmallK

private lemma twoSided_small_k_lower_bound {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 11 / 10 ≤ γ)
    {k : ℝ} (hk1 : 1 ≤ k) (_hk_lt : k < (20_000_002 : ℝ) ^ 2 * Real.log γ) :
    ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
      F.Nonempty ∧ IsProbabilityMeasure μ ∧
      (k ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 4 * k) ∧
      (1 / 100_000_000 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) < 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
        (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
        alg.IsMeasurable → m = 0 →
        (9 / 10 : ℝ) < (P.prod μ).real {p | γ * optFrob p.2 F <
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} ∧
        (P.prod μ).real {p |
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤ γ * optFrob p.2 F} <
          1 / 10 := by
  let M : ℕ := max 11 (Nat.ceil (Real.exp k))
  have hM11 : 11 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by omega
  let e00 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c ↦ if r.1 = 0 ∧ c.1 = 0 then 1 else 0
  have he00_norm : (open scoped Matrix.Norms.Frobenius in ‖e00‖) = 1 := by
    open scoped Matrix.Norms.Frobenius in
    have hsq : ‖e00‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_eq_single ⟨0, hn⟩]
      · rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp [e00]
        · intro c _ hc; have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h); simp [e00, hc0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro r _ hr; have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h); simp [e00, hr0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact (le_of_sq_le_sq (by simpa using hsq.le) zero_le_one).antisymm
      (le_of_sq_le_sq (by simpa using hsq.symm.le) (norm_nonneg _))
  let Bmat : Fin M → Matrix (Fin n) (Fin n) ℝ := fun i ↦ ((i : ℝ) * (4 * γ)) • e00
  let Amat : Fin M → Matrix (Fin n) (Fin n) ℝ := fun i ↦ ((i : ℝ) * (4 * γ) + 1) • e00
  have hBmat_inj : Function.Injective Bmat := by
    intro i j h
    have hij := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Bmat, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply, and_self, ↓reduceIte,
      mul_one] at hij
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (by linarith : 4 * γ ≠ 0) hij))
  let F : Finset (Matrix (Fin n) (Fin n) ℝ) := Finset.univ.image Bmat
  have hF_card : F.card = M := by
    rw [Finset.card_image_of_injective Finset.univ hBmat_inj, Finset.card_fin]
  have hF_ne : F.Nonempty := by rw [← Finset.card_pos, hF_card]; exact hM_pos
  let uPMF : PMF (Fin M) :=
    PMF.ofFintype (fun _ : Fin M ↦ (M : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM_pos.ne') (ENNReal.natCast_ne_top M))
  let μ : Measure (Matrix (Fin n) (Fin n) ℝ) := uPMF.toMeasure.map Amat
  have hAmat_meas : Measurable Amat := fun _ _ ↦ .of_discrete
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hAmat_meas.aemeasurable).mpr inferInstance
  have hk_le_log : k ≤ Real.log (F.card : ℝ) := by
    rw [hF_card]
    have hexp_le : Real.exp k ≤ (M : ℝ) :=
      (Nat.le_ceil (Real.exp k)).trans (by exact_mod_cast le_max_right 11 (Nat.ceil (Real.exp k)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos k) hexp_le
  have hlog_le_4k : Real.log (F.card : ℝ) ≤ 4 * k := by
    rw [hF_card]
    rcases le_or_gt (Nat.ceil (Real.exp k)) 11 with hle | hgt
    · dsimp only [M]; rw [max_eq_left hle]
      have h11_lt : (11 : ℝ) < Real.exp (4 * k) := by
        have h16 : (16 : ℝ) ≤ Real.exp 4 := by
          have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
            pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le 4
          rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
          linarith
        have hexp4k : Real.exp 4 ≤ Real.exp (4 * k) := Real.exp_le_exp.mpr (by linarith)
        linarith
      exact (Real.log_le_log (by norm_num) h11_lt.le).trans_eq (by simp)
    · dsimp only [M]; rw [max_eq_right hgt.le]
      have hceil_lt : (Nat.ceil (Real.exp k) : ℝ) < Real.exp k + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos k).le
      have hone_le : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp (by linarith)
      have h2exp : (Nat.ceil (Real.exp k) : ℝ) ≤ 2 * Real.exp k := by linarith
      calc Real.log (Nat.ceil (Real.exp k) : ℝ)
          ≤ Real.log (2 * Real.exp k) := Real.log_le_log (by positivity) h2exp
        _ = Real.log 2 + k := by rw [Real.log_mul two_ne_zero (Real.exp_ne_zero k), Real.log_exp]
        _ ≤ 1 + k := by linarith [Real.log_two_lt_d9]
        _ ≤ 4 * k := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (by linarith)
  have hsqrt_lt : (1 / 100_000_000 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) /
      Real.sqrt (Real.log γ) < 1 := by
    have hlogF_nn : 0 ≤ Real.log (F.card : ℝ) := by linarith
    have hdiv_lt : Real.log (F.card : ℝ) / Real.log γ < 4 * (20_000_002 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hlogγ_pos]; nlinarith
    have hsq : Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) < 40_000_005 := by
      rw [← Real.sqrt_div hlogF_nn, Real.sqrt_lt' (by norm_num)]
      linarith [show (4 * (20_000_002 : ℝ) ^ 2 : ℝ) < 40_000_005 ^ 2 by norm_num]
    rw [mul_div_assoc]; linarith
  refine ⟨F, μ, hF_ne, hμ_prob, ⟨hk_le_log, hlog_le_4k⟩, hsqrt_lt, ?_⟩
  intro Ω _ P _ m alg hm_alg hm0
  subst hm0
  let Sfail : Set (Ω × Matrix (Fin n) (Fin n) ℝ) :=
    {p | γ * optFrob p.2 F < (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)}
  let Ssucc : Set (Ω × Matrix (Fin n) (Fin n) ℝ) :=
    {p | (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤ γ * optFrob p.2 F}
  have hSfail_meas : MeasurableSet Sfail := by
    have hmeas1 : Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)) := by
      simp_rw [frobenius_norm_sub_eq_sqrt']
      exact continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((Matrix.measurable_apply.comp measurable_snd).sub
            (Matrix.measurable_apply.comp hm_alg.measurable_run)).pow_const 2)
    have heq : Sfail = ⋃ B ∈ F, {p : Ω × Matrix (Fin n) (Fin n) ℝ |
        γ * (open scoped Matrix.Norms.Frobenius in ‖p.2 - B‖) <
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
      ext p
      simp only [Sfail, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hp
        obtain ⟨B, hBF, hB⟩ := exists_mem_frobenius_norm_eq_optFrob p.2 hF_ne
        exact ⟨B, hBF, hB ▸ hp⟩
      · rintro ⟨B, hBF, hB⟩
        exact (mul_le_mul_of_nonneg_left (optFrob_le_norm_sub p.2 hBF)
          (by linarith : (0 : ℝ) ≤ γ)).trans_lt hB
    rw [heq]
    refine Finset.measurableSet_biUnion F fun B _ ↦
      measurableSet_lt (measurable_const.mul ?_) hmeas1
    simp_rw [frobenius_norm_sub_eq_sqrt']
    exact continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply.comp measurable_snd).sub measurable_const).pow_const 2)
  have hSsucc_meas : MeasurableSet Ssucc := by
    have hcomp : Ssucc = Sfailᶜ := by ext p; simp [Ssucc, Sfail]
    rw [hcomp]; exact hSfail_meas.compl
  have hslice (ω : Ω) : ((10 : ℝ≥0∞) / 11) ≤ μ (Prod.mk ω ⁻¹' Sfail) := by
    let Btilde : Matrix (Fin n) (Fin n) ℝ := alg.output ω Fin.elim0
    have hrun_const : ∀ A : Matrix (Fin n) (Fin n) ℝ, alg.run ω A = Btilde := fun A ↦ by
      rw [AdaptiveMatvecAlg.run_def]
      exact congrArg (alg.output ω) (funext fun j ↦ Fin.elim0 j)
    let bad : Finset (Fin M) := Finset.univ.filter fun i ↦
      (open scoped Matrix.Norms.Frobenius in ‖Amat i - Btilde‖) ≤ γ
    have hbad_le : bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      by_contra hne
      have hdiff : 4 * γ ≤ (open scoped Matrix.Norms.Frobenius in ‖Amat i - Amat j‖) := by
        open scoped Matrix.Norms.Frobenius in
        have hsub : Amat i - Amat j = (((i : ℝ) - (j : ℝ)) * (4 * γ)) • e00 := by
          simp only [Amat, ← sub_smul]; ring_nf
        rw [hsub, norm_smul, Real.norm_eq_abs, he00_norm, mul_one, abs_mul,
          abs_of_pos (by linarith : (0 : ℝ) < 4 * γ)]
        have hij1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        nlinarith
      open scoped Matrix.Norms.Frobenius in
      have htri := norm_sub_le_norm_sub_add_norm_sub (Amat i) Btilde (Amat j)
      rw [norm_sub_rev Btilde (Amat j)] at htri
      linarith
    let good : Finset (Fin M) := Finset.univ \ bad
    have hgood_card : 10 * M ≤ 11 * good.card := by
      have hs : (Finset.univ \ bad).card + (Finset.univ ∩ bad).card = M := by
        rw [Finset.card_sdiff_add_card_inter, Finset.card_univ, Fintype.card_fin]
      rw [Finset.univ_inter] at hs
      change good.card + bad.card = M at hs
      omega
    have hgood_sub : (good : Set (Fin M)) ⊆ Amat ⁻¹' (Prod.mk ω ⁻¹' Sfail) := by
      intro i hi
      simp only [good, bad, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_le] at hi
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq, hrun_const]
      have hopt : optFrob (Amat i) F ≤ 1 := by
        open scoped Matrix.Norms.Frobenius in
        refine (optFrob_le_norm_sub (Amat i)
          (Finset.mem_image_of_mem Bmat (Finset.mem_univ i))).trans_eq ?_
        have hsub : Amat i - Bmat i = (1 : ℝ) • e00 := by
          simp only [Amat, Bmat, ← sub_smul]; ring_nf
        rw [hsub, one_smul, he00_norm]
      exact (mul_le_mul_of_nonneg_left hopt (by linarith)).trans_lt (by linarith)
    rw [Measure.map_apply hAmat_meas (hSfail_meas.preimage measurable_prodMk_left)]
    have hgood_meas : uPMF.toMeasure (good : Set (Fin M)) =
        (good.card : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
      rw [PMF.toMeasure_ofFintype_apply _ _ MeasurableSet.of_discrete, tsum_fintype]
      simp [Set.indicator_apply, Finset.sum_ite_mem]
    refine le_trans ?_ (measure_mono hgood_sub)
    rw [hgood_meas, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hM_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top M)),
      show ((10 : ℝ≥0∞) / 11) * (M : ℝ≥0∞) = ((10 * M : ℕ) : ℝ≥0∞) / (11 : ℝ≥0∞) by
        push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
      ENNReal.div_le_iff (by simp) (by simp)]
    exact_mod_cast (show 10 * M ≤ good.card * 11 by omega)
  have hprod : ((10 : ℝ≥0∞) / 11) ≤ (P.prod μ) Sfail := by
    rw [Measure.prod_apply hSfail_meas]
    calc ((10 : ℝ≥0∞) / 11)
        = ∫⁻ _ω, ((10 : ℝ≥0∞) / 11) ∂P := by simp
      _ ≤ ∫⁻ ω, μ (Prod.mk ω ⁻¹' Sfail) ∂P := lintegral_mono hslice
  have h10_11 : (10 / 11 : ℝ) ≤ (P.prod μ).real Sfail := by
    rw [measureReal_def]
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hprod
    simpa [ENNReal.toReal_div] using hreal
  refine ⟨by linarith, ?_⟩
  have hcompl : (P.prod μ).real Ssucc = 1 - (P.prod μ).real Sfail := by
    have hsc : Ssucc = Sfailᶜ := by ext p; simp [Ssucc, Sfail]
    rw [hsc, measureReal_compl hSfail_meas, probReal_univ]
  linarith

end TwoSidedSmallK

/-! ### 3. Large-`k` Hard Instance (`20_000_002 ^ 2 * log γ ≤ k ≤ n ^ 2 * log γ`) -/

section TwoSidedLargeK

private lemma twoSided_large_k_lower_bound {n : ℕ} {γ : ℝ} (hγ : 11 / 10 ≤ γ)
    {k : ℝ} (hk_ge : (20_000_002 : ℝ) ^ 2 * Real.log γ ≤ k)
    (hk_le : k ≤ (n : ℝ) ^ 2 * Real.log γ) :
    ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
      F.Nonempty ∧ IsProbabilityMeasure μ ∧
      (k / 4 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 97 * k) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
        (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
        alg.IsMeasurable →
        (m : ℝ) < (1 / 100_000_000 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) /
          Real.sqrt (Real.log γ) →
        (9 / 10 : ℝ) < (P.prod μ).real {p | γ * optFrob p.2 F <
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} ∧
        (P.prod μ).real {p |
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤ γ * optFrob p.2 F} <
          1 / 10 := by
  have hγ_pos : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (by linarith)
  have hk_nn : 0 ≤ k := (mul_nonneg (sq_nonneg _) hlogγ_pos.le).trans hk_ge
  let z : ℕ := Nat.floor (Real.sqrt (k / Real.log γ))
  have hz_lb : 20_000_002 ≤ z := by
    refine Nat.le_floor ?_
    rw [Real.le_sqrt (by norm_num) (div_nonneg hk_nn hlogγ_pos.le),
      le_div_iff₀ hlogγ_pos]
    exact hk_ge
  have hz_pos : 0 < z := by omega
  have hzn : z ≤ n := by
    have hsqrt_le : Real.sqrt (k / Real.log γ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg n), div_le_iff₀ hlogγ_pos]
      exact hk_le
    exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg _)).trans hsqrt_le
  have hz2_log_le_k : (z : ℝ) ^ 2 * Real.log γ ≤ k := by
    have hz_le_sqrt : (z : ℝ) ≤ Real.sqrt (k / Real.log γ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hz2_le : (z : ℝ) ^ 2 ≤ k / Real.log γ := by
      calc (z : ℝ) ^ 2 ≤ (Real.sqrt (k / Real.log γ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le_sqrt 2
        _ = k / Real.log γ := Real.sq_sqrt (div_nonneg hk_nn hlogγ_pos.le)
    exact (le_div_iff₀ hlogγ_pos).mp hz2_le
  have hk_le_4z2 : k ≤ 4 * (z : ℝ) ^ 2 * Real.log γ := by
    have hlt_z1 : Real.sqrt (k / Real.log γ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hz1 : (z : ℝ) + 1 ≤ 2 * (z : ℝ) := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
      linarith
    have hlt_2z : Real.sqrt (k / Real.log γ) < 2 * (z : ℝ) := hlt_z1.trans_le hz1
    have hsq : k / Real.log γ < (2 * (z : ℝ)) ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hk_nn hlogγ_pos.le)]
      exact pow_lt_pow_left₀ hlt_2z (Real.sqrt_nonneg _) two_ne_zero
    rw [div_lt_iff₀ hlogγ_pos] at hsq
    nlinarith
  let rEmb : Fin z ↪ Fin n := ⟨Fin.castLE hzn, Fin.castLE_injective hzn⟩
  let R : ℝ := Real.sqrt (25 * (2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2))
  let α : ℝ := (z : ℝ) * Real.sqrt (z : ℝ) / (201 * γ)
  have hz_real_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hα_pos : 0 < α := div_pos (by positivity) (by positivity)
  obtain ⟨N, _, hN_cov, hN_card⟩ :=
    ProbabilityTheory.exists_net_closedBall_euclidean (z * z) hR_pos hα_pos
  have hN_ne : N.Nonempty := by
    obtain ⟨y, hy, _⟩ := hN_cov 0 (by simp [hR_pos.le])
    exact ⟨y, hy⟩
  let embedMat : EuclideanSpace ℝ (Fin (z * z)) → Matrix (Fin n) (Fin n) ℝ :=
    fun v ↦ embedGridMat rEmb rEmb (eucToMat v)
  have hembed_inj : Function.Injective embedMat := by
    intro v₁ v₂ h
    apply eucToMat_injective
    ext a b
    have hij := congrFun (congrFun h (rEmb a)) (rEmb b)
    simpa [embedMat] using hij
  let F : Finset (Matrix (Fin n) (Fin n) ℝ) := N.image embedMat
  have hF_card : F.card = N.card := Finset.card_image_of_injective N hembed_inj
  have hF_ne : F.Nonempty := hN_ne.image embedMat
  let μ : Measure (Matrix (Fin n) (Fin n) ℝ) :=
    (TauCeti.Probability.stdGaussianMatrix z z).map (fun G ↦ embedGridMat rEmb rEmb (G * Gᵀ))
  have hG_map_meas : Measurable (fun G : Matrix (Fin z) (Fin z) ℝ ↦
      embedGridMat rEmb rEmb (G * Gᵀ)) := by
    have hGT : Measurable
        (Matrix.transpose : Matrix (Fin z) (Fin z) ℝ → Matrix (Fin z) (Fin z) ℝ) := by
      rw [Matrix.measurable_iff]; intro i j; exact Matrix.measurable_apply
    exact (measurable_embedGridMat rEmb rEmb).comp
      (TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hGT))
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hG_map_meas.aemeasurable).mpr inferInstance
  have hR_bounds : 7 * ((z : ℝ) * Real.sqrt (z : ℝ)) ≤ R ∧
      R ≤ 9 * ((z : ℝ) * Real.sqrt (z : ℝ)) := by
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
    have hz2_le_3 : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 3 := by nlinarith
    have h_inner_lb : 49 * (z : ℝ) ^ 3 ≤ 25 * (2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2) := by nlinarith
    have h_inner_ub : 25 * (2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2) ≤ 81 * (z : ℝ) ^ 3 := by nlinarith
    have hz3_sqrt : Real.sqrt ((z : ℝ) ^ 3) = (z : ℝ) * Real.sqrt (z : ℝ) := by
      rw [show (z : ℝ) ^ 3 = (z : ℝ) ^ 2 * (z : ℝ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz_real_pos.le]
    have hsqrt49 : Real.sqrt 49 = 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt81 : Real.sqrt 81 = 9 := by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨?_, ?_⟩
    · calc 7 * ((z : ℝ) * Real.sqrt (z : ℝ))
          = Real.sqrt (49 * (z : ℝ) ^ 3) := by
            rw [Real.sqrt_mul (by norm_num), hsqrt49, hz3_sqrt]
        _ ≤ R := Real.sqrt_le_sqrt h_inner_lb
    · calc R ≤ Real.sqrt (81 * (z : ℝ) ^ 3) := Real.sqrt_le_sqrt h_inner_ub
        _ = 9 * ((z : ℝ) * Real.sqrt (z : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), hsqrt81, hz3_sqrt]
  have hzsq_ne : (z : ℝ) * Real.sqrt (z : ℝ) ≠ 0 := by positivity
  have hN_lb : γ ^ (z * z) ≤ (N.card : ℝ) := by
    have hcov_lb := card_closedBall_net_ge (mul_pos hz_pos hz_pos) hR_pos hα_pos hN_cov
    have hg_le : γ ≤ R / α := by
      calc γ ≤ 7 * 201 * γ := by linarith
        _ = (7 * ((z : ℝ) * Real.sqrt (z : ℝ))) / α := by
            dsimp only [α]; field_simp [hzsq_ne, hγ_pos.ne']
        _ ≤ R / α := div_le_div_of_nonneg_right hR_bounds.1 hα_pos.le
    exact (pow_le_pow_left₀ hγ_pos.le hg_le (z * z)).trans hcov_lb
  have hN_ub : (N.card : ℝ) ≤ γ ^ (97 * (z * z)) := by
    have h2Rα : 1 + 2 * R / α ≤ 3619 * γ := by
      have hrub : 2 * R / α ≤ 3618 * γ := by
        calc 2 * R / α ≤ 2 * (9 * ((z : ℝ) * Real.sqrt (z : ℝ))) / α := by
              gcongr; exact hR_bounds.2
          _ = 3618 * γ := by dsimp only [α]; field_simp [hzsq_ne, hγ_pos.ne']; ring
      linarith
    have hpow96 : (3619 : ℝ) ≤ γ ^ 96 := by
      have h2_12 : (3619 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      have hpow12 : (2 : ℝ) ^ 12 ≤ (γ ^ 8) ^ 12 :=
        pow_le_pow_left₀ zero_le_two (two_le_pow_eight hγ) 12
      rw [← pow_mul] at hpow12
      exact h2_12.trans hpow12
    have h3619 : 3619 * γ ≤ γ ^ 97 := by
      calc 3619 * γ ≤ γ ^ 96 * γ := mul_le_mul_of_nonneg_right hpow96 hγ_pos.le
        _ = γ ^ 97 := by ring
    calc (N.card : ℝ)
        ≤ (1 + 2 * R / α) ^ (z * z) := hN_card
      _ ≤ (γ ^ 97) ^ (z * z) := pow_le_pow_left₀ (by positivity) (h2Rα.trans h3619) (z * z)
      _ = γ ^ (97 * (z * z)) := by rw [← pow_mul]
  have hk4_le_logF : k / 4 ≤ Real.log (F.card : ℝ) := by
    rw [hF_card]
    have hlog_ge := Real.log_le_log (pow_pos hγ_pos (z * z)) hN_lb
    conv at hlog_ge => lhs; rw [Real.log_pow, Nat.cast_mul, ← sq]
    linarith
  have hlogF_le_97z2 : Real.log (F.card : ℝ) ≤ 97 * (z : ℝ) ^ 2 * Real.log γ := by
    rw [hF_card]
    have hlog_ub := Real.log_le_log (by positivity : (0 : ℝ) < (N.card : ℝ)) hN_ub
    conv at hlog_ub => rhs; rw [Real.log_pow, Nat.cast_mul, ← sq]
    push_cast at hlog_ub
    nlinarith
  have hlogF_le_97k : Real.log (F.card : ℝ) ≤ 97 * k := by nlinarith
  refine ⟨F, μ, hF_ne, hμ_prob, ⟨hk4_le_logF, hlogF_le_97k⟩, ?_⟩
  intro Ω _ P _ m alg halg hm_lt
  have hm_half : 2 * m ≤ z := by
    have hlogF_nn : 0 ≤ Real.log (F.card : ℝ) := by linarith
    have hdiv : Real.log (F.card : ℝ) / Real.log γ ≤ 100 * (z : ℝ) ^ 2 := by
      rw [div_le_iff₀ hlogγ_pos]; nlinarith
    have hsqrt_le : Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) ≤ 10 * (z : ℝ) := by
      rw [← Real.sqrt_div hlogF_nn, ← Real.sqrt_sq (show 0 ≤ 10 * (z : ℝ) by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hm_real : (m : ℝ) < (1 / 100_000_000 : ℝ) * (10 * (z : ℝ)) := by
      calc (m : ℝ) < (1 / 100_000_000 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) /
            Real.sqrt (Real.log γ) := hm_lt
        _ = (1 / 100_000_000 : ℝ) * (Real.sqrt (Real.log (F.card : ℝ)) /
            Real.sqrt (Real.log γ)) := by ring
        _ ≤ (1 / 100_000_000 : ℝ) * (10 * (z : ℝ)) := by gcongr
    have hm2_real : (2 * m : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast hm2_real
  have hblock := prob_two_sided_wishart_block_ge (P_Ω := P) hz_lb hm_half rEmb rEmb alg halg
  let Gset : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | (open scoped Matrix.Norms.Frobenius in ‖extractGridMat rEmb rEmb A‖) ≤ R ∧
      ∀ i j : Fin n, ((∀ a : Fin z, rEmb a ≠ i) ∨ (∀ b : Fin z, rEmb b ≠ j)) → A i j = 0}
  let zeroCells : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun q ↦ (∀ a : Fin z, rEmb a ≠ q.1) ∨ (∀ b : Fin z, rEmb b ≠ q.2)
  have hGset_meas : MeasurableSet Gset := by
    have heq : Gset =
        {A : Matrix (Fin n) (Fin n) ℝ |
          Real.sqrt (∑ a : Fin z, ∑ b : Fin z, (extractGridMat rEmb rEmb A a b) ^ 2) ≤ R} ∩
        ⋂ q ∈ zeroCells, {A : Matrix (Fin n) (Fin n) ℝ | A q.1 q.2 = 0} := by
      ext A
      simp only [Gset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, zeroCells,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hnorm : (open scoped Matrix.Norms.Frobenius in ‖extractGridMat rEmb rEmb A‖) =
          Real.sqrt (∑ a : Fin z, ∑ b : Fin z, (extractGridMat rEmb rEmb A a b) ^ 2) := by
        simpa using frobenius_norm_sub_eq_sqrt' (extractGridMat rEmb rEmb A) 0
      rw [hnorm]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun q hq ↦ h2 q.1 q.2 hq⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun q₁ q₂ hq ↦ h2 (q₁, q₂) hq⟩⟩
    rw [heq]
    refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter zeroCells fun q _ ↦
      (measurableSet_singleton 0).preimage Matrix.measurable_apply)
    refine measurableSet_le (continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun a _ ↦ Finset.measurable_sum Finset.univ fun b _ ↦ ?_))
      measurable_const
    simp only [extractGridMat_apply]
    exact Matrix.measurable_apply.pow_const 2
  have hGset_prob : μ.real Gsetᶜ ≤ 1 / 25 := by
    have hpre : (fun G : Matrix (Fin z) (Fin z) ℝ ↦ embedGridMat rEmb rEmb (G * Gᵀ)) ⁻¹' Gsetᶜ ⊆
        {G : Matrix (Fin z) (Fin z) ℝ |
          R < (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ‖)} := by
      intro G hG
      simp only [Set.mem_preimage, Set.mem_compl_iff, Gset, Set.mem_ofPred_eq, not_and,
        not_forall] at hG
      by_contra hle
      rw [Set.mem_ofPred_eq, not_lt] at hle
      have hext : extractGridMat rEmb rEmb (embedGridMat rEmb rEmb (G * Gᵀ)) = G * Gᵀ := by
        ext a b; simp
      have h1 : (open scoped Matrix.Norms.Frobenius in
          ‖extractGridMat rEmb rEmb (embedGridMat rEmb rEmb (G * Gᵀ))‖) ≤ R := by
        rw [hext]; exact hle
      obtain ⟨i, j, hij, hne⟩ := hG h1
      exact hne (embedGridMat_apply_eq_zero rEmb rEmb (G * Gᵀ) hij)
    rw [measureReal_def, Measure.map_apply hG_map_meas hGset_meas.compl, ← measureReal_def]
    exact (measureReal_mono hpre).trans (prob_wishart_frobenius_gt_le hz_pos)
  let Salg : Set (Ω × Matrix (Fin n) (Fin n) ℝ) :=
    {p | (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
      (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)}
  have hSalg_meas : MeasurableSet Salg := by
    have heq : Salg = {p : Ω × Matrix (Fin n) (Fin n) ℝ |
        (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
          Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (p.2 i j - alg.run p.1 p.2 i j) ^ 2)} := by
      ext p; simp only [Salg, Set.mem_ofPred_eq, frobenius_norm_sub_eq_sqrt']
    rw [heq]
    refine measurableSet_le measurable_const (continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    exact ((Matrix.measurable_apply.comp measurable_snd).sub
      (Matrix.measurable_apply.comp halg.measurable_run)).pow_const 2
  have hSalg_prob : (P.prod μ).real Salgᶜ ≤ 1 / 25 := by
    rw [measureReal_compl hSalg_meas, probReal_univ]; linarith
  let goodEv : Set (Ω × Matrix (Fin n) (Fin n) ℝ) := (Prod.snd ⁻¹' Gsetᶜ ∪ Salgᶜ)ᶜ
  have hgood_meas : MeasurableSet goodEv :=
    ((hGset_meas.compl.preimage measurable_snd).union hSalg_meas.compl).compl
  have hgood_prob : (23 / 25 : ℝ) ≤ (P.prod μ).real goodEv := by
    rw [measureReal_compl ((hGset_meas.compl.preimage measurable_snd).union hSalg_meas.compl),
      probReal_univ]
    have hpre_snd : (P.prod μ).real (Prod.snd ⁻¹' Gsetᶜ) = μ.real Gsetᶜ := by
      rw [measureReal_def, measureReal_def,
        show Prod.snd ⁻¹' Gsetᶜ = (Set.univ : Set Ω) ×ˢ Gsetᶜ by ext ⟨_, _⟩; simp,
        Measure.prod_prod, measure_univ, one_mul]
    have hun := (measureReal_union_le (Prod.snd ⁻¹' Gsetᶜ) Salgᶜ).trans
      (add_le_add (hpre_snd ▸ hGset_prob) hSalg_prob)
    linarith
  have hgood_sub : goodEv ⊆ {p | γ * optFrob p.2 F <
      (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
    intro p hp
    simp only [goodEv, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or,
      not_not] at hp
    rcases hp with ⟨hpG, hpA⟩
    have hW_norm : ‖matToEuc (extractGridMat rEmb rEmb p.2)‖ ≤ R := by
      rw [norm_matToEuc]; exact hpG.1
    obtain ⟨y, hyN, hy_dist⟩ := hN_cov (matToEuc (extractGridMat rEmb rEmb p.2)) hW_norm
    have hp2_eq : p.2 = embedGridMat rEmb rEmb (extractGridMat rEmb rEmb p.2) := by
      ext i j
      by_cases hi : ∃ a : Fin z, rEmb a = i <;> by_cases hj : ∃ b : Fin z, rEmb b = j
      · rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; simp
      · push Not at hj
        rw [embedGridMat_apply_eq_zero rEmb rEmb _ (Or.inr hj)]
        exact hpG.2 i j (Or.inr hj)
      · push Not at hi
        rw [embedGridMat_apply_eq_zero rEmb rEmb _ (Or.inl hi)]
        exact hpG.2 i j (Or.inl hi)
      · push Not at hi
        rw [embedGridMat_apply_eq_zero rEmb rEmb _ (Or.inl hi)]
        exact hpG.2 i j (Or.inl hi)
    have hopt : optFrob p.2 F ≤ α := by
      refine (optFrob_le_norm_sub p.2 (Finset.mem_image_of_mem embedMat hyN)).trans ?_
      have hnorm : (open scoped Matrix.Norms.Frobenius in ‖p.2 - embedMat y‖) =
          ‖matToEuc (extractGridMat rEmb rEmb p.2) - y‖ := by
        conv_lhs => rw [hp2_eq]
        change (open scoped Matrix.Norms.Frobenius in
          ‖embedGridMat rEmb rEmb (extractGridMat rEmb rEmb p.2) -
            embedGridMat rEmb rEmb (eucToMat y)‖) = _
        rw [frobenius_embedGridMat_sub]
        conv_lhs => rw [← eucToMat_matToEuc (extractGridMat rEmb rEmb p.2)]
        exact frobenius_norm_eucToMat_sub _ y
      exact hnorm.trans_le hy_dist
    have hga : γ * α = (z : ℝ) * Real.sqrt (z : ℝ) / 201 := by
      dsimp only [α]; field_simp [hγ_pos.ne']
    have hlt_200 : (z : ℝ) * Real.sqrt (z : ℝ) / 201 < (z : ℝ) * Real.sqrt (z : ℝ) / 200 := by
      have hz_s : 0 < (z : ℝ) * Real.sqrt (z : ℝ) := by positivity
      linarith
    have h1 : γ * optFrob p.2 F ≤ (z : ℝ) * Real.sqrt (z : ℝ) / 201 :=
      (mul_le_mul_of_nonneg_left hopt hγ_pos.le).trans_eq hga
    have h2 : (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) := hpA
    exact h1.trans_lt (hlt_200.trans_le h2)
  have hfail_ge : (23 / 25 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F <
      (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} :=
    hgood_prob.trans (measureReal_mono hgood_sub)
  have hsucc_sub : {p : Ω × Matrix (Fin n) (Fin n) ℝ |
      (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤ γ * optFrob p.2 F} ⊆
      goodEvᶜ := fun p hp hgood ↦
    not_le_of_gt (hgood_sub hgood) (Set.mem_ofPred_eq.mp hp)
  have hsucc_le : (P.prod μ).real {p |
      (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤ γ * optFrob p.2 F} ≤
      2 / 25 := by
    refine (measureReal_mono hsucc_sub).trans ?_
    rw [measureReal_compl hgood_meas, probReal_univ]
    linarith
  exact ⟨by linarith, by linarith⟩

end TwoSidedLargeK

/-! ### 4. Main Theorems and Butterfly Corollary -/

section MainTheorems

private lemma exists_hard_family_two_sided {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 11 / 10 ≤ γ)
    {k : ℝ} (hk1 : 1 ≤ k) (hk_le : k ≤ (n : ℝ) ^ 2 * Real.log γ) :
    ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
      F.Nonempty ∧ IsProbabilityMeasure μ ∧
      (k / 4 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 97 * k) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
        (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
        alg.IsMeasurable →
        (m : ℝ) < (1 / 100_000_000 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) /
          Real.sqrt (Real.log γ) →
        (9 / 10 : ℝ) < (P.prod μ).real {p | γ * optFrob p.2 F <
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} ∧
        (P.prod μ).real {p |
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤ γ * optFrob p.2 F} <
          1 / 10 := by
  by_cases hsplit : k < (20_000_002 : ℝ) ^ 2 * Real.log γ
  · obtain ⟨F, μ, hF_ne, hμ_prob, ⟨hk_le_log, hlog_le_4k⟩, hsqrt_lt, hrun⟩ :=
      twoSided_small_k_lower_bound hn hγ hk1 hsplit
    refine ⟨F, μ, hF_ne, hμ_prob, ⟨by linarith, by linarith⟩, ?_⟩
    intro Ω _ P _ m alg hm_alg hm_lt
    have hm_nat : m < 1 := by exact_mod_cast hm_lt.trans hsqrt_lt
    exact hrun alg hm_alg (by omega)
  · push Not at hsplit
    exact twoSided_large_k_lower_bound hγ hsplit hk_le

/-- **Section 5** — tight two-sided adaptive matvec query
lower bound: for any `n > 0`, `γ ≥ 1.1`, and `1 ≤ k ≤ n ^ 2 * log γ`, there exist a nonempty
finite family `F ⊆ ℝ^{n × n}` with `k / 4 ≤ log |F| ≤ 97 k` and a distribution `μ` over
`ℝ^{n × n}` such that any measurable two-sided `AdaptiveMatvecAlg` issuing fewer than
`c √(log |F|) / √(log γ)` queries (`c = 1 / 100_000_000`) incurs error at least
`γ * optFrob A F` with probability at least `9 / 10`. -/
theorem thm_two_sided_lower_bound :
    ∃ (c' c : ℝ), 0 < c' ∧ 0 < c ∧
      ∀ {n : ℕ}, 0 < n → ∀ {γ : ℝ}, 11 / 10 ≤ γ →
        ∀ {k : ℝ}, 1 ≤ k → k ≤ c' * (n : ℝ) ^ 2 * Real.log γ →
        ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
          F.Nonempty ∧ IsProbabilityMeasure μ ∧
          (k / 4 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 97 * k) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
            (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
            alg.IsMeasurable →
            (m : ℝ) < c * Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) →
            (9 / 10 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F ≤
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  refine ⟨1, 1 / 100_000_000, one_pos, by norm_num, fun {n} hn {γ} hγ {k} hk1 hk_le ↦ ?_⟩
  rw [one_mul] at hk_le
  obtain ⟨F, μ, hF_ne, hμ_prob, hlog_bd, hrun⟩ := exists_hard_family_two_sided hn hγ hk1 hk_le
  refine ⟨F, μ, hF_ne, hμ_prob, hlog_bd, fun {Ω} _ {P} _ {m} alg halg hm_lt ↦ ?_⟩
  have hsub : {p : Ω × Matrix (Fin n) (Fin n) ℝ | γ * optFrob p.2 F <
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} ⊆
      {p : Ω × Matrix (Fin n) (Fin n) ℝ | γ * optFrob p.2 F ≤
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} :=
    fun _ hp ↦ le_of_lt (Set.mem_ofPred_eq.mp hp)
  exact (hrun (P := P) alg halg hm_lt).1.le.trans (measureReal_mono hsub)

/-- **Section 5 (`\label{thm:two_sided_lower_bound}`, `< 1 / 10` success form, L859)**: under the
same conditions, any measurable two-sided algorithm achieving `‖A - \tilde B‖_F ≤ γ * optFrob A F`
with probability at least `1 / 10` must issue at least `c √(log |F|) / √(log γ)` queries. -/
theorem thm_two_sided_lower_bound_success_lt :
    ∃ (c' c : ℝ), 0 < c' ∧ 0 < c ∧
      ∀ {n : ℕ}, 0 < n → ∀ {γ : ℝ}, 11 / 10 ≤ γ →
        ∀ {k : ℝ}, 1 ≤ k → k ≤ c' * (n : ℝ) ^ 2 * Real.log γ →
        ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
          F.Nonempty ∧ IsProbabilityMeasure μ ∧
          (k / 4 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 97 * k) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
            (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
            alg.IsMeasurable →
            (1 / 10 : ℝ) ≤ (P.prod μ).real {p |
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤
                γ * optFrob p.2 F} →
            c * Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) ≤ (m : ℝ) := by
  refine ⟨1, 1 / 100_000_000, one_pos, by norm_num, fun {n} hn {γ} hγ {k} hk1 hk_le ↦ ?_⟩
  rw [one_mul] at hk_le
  obtain ⟨F, μ, hF_ne, hμ_prob, hlog_bd, hrun⟩ := exists_hard_family_two_sided hn hγ hk1 hk_le
  refine ⟨F, μ, hF_ne, hμ_prob, hlog_bd, fun {Ω} _ {P} _ {m} alg halg hsucc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt2 := (hrun (P := P) alg halg hlt).2
  linarith

/-- Erratum witness for `\label{thm:two_sided_lower_bound}` (`main.tex` L855): when `k = 0` forces
`|F| = 1`, a `0`-query algorithm returning the unique matrix `B₀ ∈ F` satisfies
`‖A - B₀‖_F < γ * optFrob A {B₀}` whenever `γ > 1` and `A ≠ B₀`. -/
theorem not_two_sided_lower_bound_of_card_one {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} (hγ : 1 < γ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ≠ B₀) :
    let alg : AdaptiveMatvecAlg n 0 PUnit (Matrix (Fin n) (Fin n) ℝ) :=
      { step := fun k ↦ Fin.elim0 k, output := fun _ _ ↦ B₀ }
    (open scoped Matrix.Norms.Frobenius in ‖A - alg.run PUnit.unit A‖) < γ * optFrob A {B₀} := by
  open scoped Matrix.Norms.Frobenius in
  intro alg
  have hopt : optFrob A ({B₀} : Finset (Matrix (Fin n) (Fin n) ℝ)) = ‖A - B₀‖ := by
    obtain ⟨B, hB, hBopt⟩ :=
      exists_mem_frobenius_norm_eq_optFrob A ⟨B₀, Finset.mem_singleton_self _⟩
    rw [Finset.mem_singleton.mp hB] at hBopt
    exact hBopt.symm
  have hpos : 0 < ‖A - B₀‖ := norm_sub_pos_iff.mpr hA
  change ‖A - B₀‖ < γ * optFrob A {B₀}
  rw [hopt]
  exact lt_mul_of_one_lt_left hpos hγ

end MainTheorems

end Papers.arxiv_2507_19290

end
