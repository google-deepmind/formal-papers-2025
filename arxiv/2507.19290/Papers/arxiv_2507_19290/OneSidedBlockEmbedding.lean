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

public import Papers.arxiv_2507_19290.GaussianOrthonormalStep
public import Papers.arxiv_2507_19290.QueryModel

import all Papers.arxiv_2507_19290.QueryModel
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Top-Left Block Embeddings, Analytic Bounds, and Small-`k` Regime

Helper infrastructure for `\label{thm:lower_bound_onesided}` of Appendix A.2
(`arXiv:2507.19290v2`):

1. **Top-left block embeddings (`padTopLeftMat`, `embedTopLeftAlg`)**: Simulates any measurable
   one-sided `AdaptiveMatvecAlg` over `ℝ^{n × n}` restricted to matrices supported in the top-left
   `z × z` block (`z ≤ n`) via a one-sided algorithm over `ℝ^{z × z}`, preserving Frobenius error
   bounds.
2. **Measurability and concentration bounds**: Entrywise measurability of Frobenius error against
   a finite family `F`, chi-squared upper tail `P[‖g‖ > √(2z)] ≤ 1/20` for `z ≥ 60`, and elementary
   exponential bounds used in the volumetric covering calculation.
3. **Small-`k` regime (`onesided_lower_bound_small_k`)**: Explicit `M = max 10 ⌈exp k⌉`-element
   well-separated family forcing `m = 0` queries and failure probability `≥ 9 / 10` for
   `1 ≤ k < 60 log γ`.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - Block-embedding reduction (L1098): `padTopLeftMat`, `embedTopLeftAlg`,
    `run_embedTopLeftAlg_padTopLeftMat`.
  - Chi-squared and anti-concentration bounds (L1107–1128):
    `prob_norm_stdGaussian_gt_sqrt_two_mul_le`, `nat_mul_three_eighths_pow_le`.

## Formalization Notes

None in this helper module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_19290

/-! ### 1. Top-Left Block Embeddings and One-Sided Simulation -/

section BlockEmbedding

/-- Embed a `z × z` matrix into the top-left `z × z` block of an `n × n` matrix. -/
def padTopLeftMat (z n : ℕ) (M : Matrix (Fin z) (Fin z) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < z then if hj : j.1 < z then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

/-- Definitional unfolding of `padTopLeftMat`. -/
lemma padTopLeftMat_def (z n : ℕ) (M : Matrix (Fin z) (Fin z) ℝ) :
    padTopLeftMat z n M = Matrix.of fun i j ↦
      if hi : i.1 < z then if hj : j.1 < z then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by rfl

/-- Extract the top-left `z × z` block of an `n × n` matrix when `z ≤ n`. -/
def unpadMat {z n : ℕ} (hzn : z ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin z) (Fin z) ℝ :=
  Matrix.of fun i j ↦ B ⟨i.1, lt_of_lt_of_le i.2 hzn⟩ ⟨j.1, lt_of_lt_of_le j.2 hzn⟩

/-- Definitional unfolding of `unpadMat`. -/
lemma unpadMat_def {z n : ℕ} (hzn : z ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    unpadMat hzn B =
      Matrix.of fun i j ↦ B ⟨i.1, lt_of_lt_of_le i.2 hzn⟩ ⟨j.1, lt_of_lt_of_le j.2 hzn⟩ := by
  rfl

/-- Embed a vector `v ∈ ℝ^z` into the first `z` coordinates of `ℝ^n`. -/
def padVec (z n : ℕ) (v : Fin z → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : i.1 < z then v ⟨i.1, hi⟩ else 0

/-- Extract the first `z` coordinates of `u ∈ ℝ^n` when `z ≤ n`. -/
def unpadVec {z n : ℕ} (hzn : z ≤ n) (u : Fin n → ℝ) : Fin z → ℝ :=
  fun i ↦ u ⟨i.1, lt_of_lt_of_le i.2 hzn⟩

private lemma eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b :=
  (le_of_sq_le_sq h.le hb).antisymm (le_of_sq_le_sq h.symm.le ha)

/-- Subtraction commutes with `padTopLeftMat`. -/
lemma padTopLeftMat_sub (z n : ℕ) (M₁ M₂ : Matrix (Fin z) (Fin z) ℝ) :
    padTopLeftMat z n (M₁ - M₂) = padTopLeftMat z n M₁ - padTopLeftMat z n M₂ := by
  ext i j
  simp only [padTopLeftMat, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> ring

/-- `padTopLeftMat z n` is injective whenever `z ≤ n`. -/
lemma padTopLeftMat_injective {z n : ℕ} (hzn : z ≤ n) :
    Function.Injective (padTopLeftMat z n) := by
  intro M₁ M₂ h
  ext i j
  have hij := congrFun (congrFun h ⟨i.1, lt_of_lt_of_le i.2 hzn⟩) ⟨j.1, lt_of_lt_of_le j.2 hzn⟩
  simpa [padTopLeftMat, i.isLt, j.isLt] using hij

/-- `unpadMat hzn` is a left inverse to `padTopLeftMat z n`. -/
lemma unpadMat_padTopLeftMat {z n : ℕ} (hzn : z ≤ n) (M : Matrix (Fin z) (Fin z) ℝ) :
    unpadMat hzn (padTopLeftMat z n M) = M := by
  ext i j
  simp [unpadMat, padTopLeftMat]

/-- Measurability of `padTopLeftMat z n`. -/
lemma measurable_padTopLeftMat (z n : ℕ) : Measurable (padTopLeftMat z n) := by
  rw [Matrix.measurable_iff]
  intro i j
  by_cases hi : i.1 < z <;> by_cases hj : j.1 < z
  · simp only [padTopLeftMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
    exact Matrix.measurable_apply
  · simp [padTopLeftMat, hi, hj, measurable_const]
  · simp [padTopLeftMat, hi, measurable_const]
  · simp [padTopLeftMat, hi, measurable_const]

private lemma padTopLeftMat_mulVec {z n : ℕ} (hzn : z ≤ n) (M : Matrix (Fin z) (Fin z) ℝ)
    (u : Fin n → ℝ) :
    padTopLeftMat z n M *ᵥ u = padVec z n (M *ᵥ unpadVec hzn u) := by
  let e : Fin z ⊕ Fin (n - z) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hzn))
  ext i
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hzero : ∀ b : Fin (n - z),
      padTopLeftMat z n M i (e (Sum.inr b)) * u (e (Sum.inr b)) = 0 := fun b ↦ by
    have hlt : ¬ (e (Sum.inr b)).1 < z := by
      change ¬ (z + b.1 < z)
      omega
    simp [padTopLeftMat, hlt]
  simp only [hzero, Finset.sum_const_zero, add_zero]
  by_cases hi : i.1 < z
  · simp only [padVec, hi, ↓reduceDIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (e (Sum.inl j)).1 < z := by
      change j.1 < z
      exact j.isLt
    simp only [padTopLeftMat, Matrix.of_apply, hi, hj, ↓reduceDIte, unpadVec]
    rfl
  · simp only [padVec, hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [padTopLeftMat, hi]

/-- Frobenius norm is preserved by `padTopLeftMat z n` when `z ≤ n`. -/
lemma frobenius_norm_padTopLeftMat {z n : ℕ} (hzn : z ≤ n) (M : Matrix (Fin z) (Fin z) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖padTopLeftMat z n M‖) =
      (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  open scoped Matrix.Norms.Frobenius in
  let e : Fin z ⊕ Fin (n - z) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hzn))
  have hsq : ‖padTopLeftMat z n M‖ ^ 2 = ‖M‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hrow0 : ∀ a : Fin (n - z),
        ∑ j : Fin n, ‖padTopLeftMat z n M (e (Sum.inr a)) j‖ ^ 2 = 0 := fun a ↦ by
      have ha : ¬ (e (Sum.inr a)).1 < z := by change ¬ (z + a.1 < z); omega
      simp [padTopLeftMat, ha]
    simp only [hrow0, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : (e (Sum.inl a)).1 < z := by change a.1 < z; exact a.isLt
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hcol0 : ∀ b : Fin (n - z),
        ‖padTopLeftMat z n M (e (Sum.inl a)) (e (Sum.inr b))‖ ^ 2 = 0 := fun b ↦ by
      have hb : ¬ (e (Sum.inr b)).1 < z := by change ¬ (z + b.1 < z); omega
      simp [padTopLeftMat, ha, hb]
    simp only [hcol0, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : (e (Sum.inl b)).1 < z := by change b.1 < z; exact b.isLt
    simp only [padTopLeftMat, Matrix.of_apply, ha, hb, ↓reduceDIte]
    rfl
  exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) hsq

/-- Restricting to the top-left `z × z` block does not increase Frobenius distance. -/
lemma frobenius_norm_sub_unpadMat_le {z n : ℕ} (hzn : z ≤ n)
    (M : Matrix (Fin z) (Fin z) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖M - unpadMat hzn B‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖padTopLeftMat z n M - B‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_norm_padTopLeftMat hzn (M - unpadMat hzn B)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hi : i.1 < z <;> by_cases hj : j.1 < z
  · simp only [padTopLeftMat, unpadMat, Matrix.of_apply, Matrix.sub_apply, hi, hj, ↓reduceDIte,
      le_refl]
  · simp [padTopLeftMat, hi, hj, sq_nonneg]
  · simp [padTopLeftMat, hi, sq_nonneg]
  · simp [padTopLeftMat, hi, sq_nonneg]

/-- Frobenius norm of `rankOneFirstRow g` equals the Euclidean norm `‖g‖₂`. -/
lemma frobenius_norm_rankOneFirstRow {z : ℕ} (hz : 0 < z) (g : Fin z → ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖rankOneFirstRow g‖) = ‖WithLp.toLp 2 g‖ := by
  open scoped Matrix.Norms.Frobenius in
  apply eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _)
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_eq_single ⟨0, hz⟩]
  · simp only [rankOneFirstRow_def, Matrix.of_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [rankOneFirstRow_def, hi0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `rankOneFirstRow` preserves differences. -/
lemma rankOneFirstRow_sub {z : ℕ} (u v : Fin z → ℝ) :
    rankOneFirstRow u - rankOneFirstRow v = rankOneFirstRow (u - v) := by
  rw [rankOneFirstRow_def, rankOneFirstRow_def, rankOneFirstRow_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
  split_ifs <;> ring

/-- Restrict a one-sided matvec algorithm over `ℝ^{n × n}` to top-left `z × z` block inputs. -/
def embedTopLeftAlg {z n m : ℕ} {Ω : Type*} (hzn : z ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)) :
    AdaptiveMatvecAlg z m Ω (Matrix (Fin z) (Fin z) ℝ) where
  step k ω prev :=
    (false, unpadVec hzn (alg.step k ω (fun j ↦ padVec z n (prev j))).2)
  output ω h :=
    unpadMat hzn (alg.output ω (fun j ↦ padVec z n (h j)))

/-- The restricted algorithm `embedTopLeftAlg` is always one-sided. -/
lemma isOneSided_embedTopLeftAlg {z n m : ℕ} {Ω : Type*} (hzn : z ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)) :
    (embedTopLeftAlg hzn alg).IsOneSided := fun _ _ _ ↦ rfl

/-- Measurability of `alg` implies measurability of `embedTopLeftAlg hzn alg`. -/
lemma isMeasurable_embedTopLeftAlg {z n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hzn : z ≤ n) (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ))
    (hm_alg : alg.IsMeasurable) :
    (embedTopLeftAlg hzn alg).IsMeasurable := by
  have hpadVec : ∀ r : ℕ,
      Measurable (fun h : Fin r → Fin z → ℝ ↦ fun j : Fin r ↦ padVec z n (h j)) := by
    intro r
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i.1 < z
    · simp only [padVec, hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin z)).comp (measurable_pi_apply j)
    · simp [padVec, hi, measurable_const]
  refine ⟨fun k ↦ measurable_const.prodMk (measurable_pi_iff.mpr fun i ↦ ?_), ?_⟩
  · simp only [unpadVec]
    exact ((measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hzn⟩ : Fin n)).comp
      (measurable_snd.comp ((hm_alg.step_measurable k).comp
        (measurable_fst.prodMk ((hpadVec k.1).comp measurable_snd)))))
  · rw [Matrix.measurable_iff]
    intro i j
    simp only [embedTopLeftAlg, unpadMat, Matrix.of_apply]
    exact (Matrix.measurable_apply.comp (hm_alg.output_measurable.comp
      (measurable_fst.prodMk ((hpadVec m).comp measurable_snd))))

private lemma evalPrefix_embedTopLeftAlg {z n m : ℕ} {Ω : Type*} (hzn : z ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)) (halg : alg.IsOneSided)
    (ω : Ω) (M : Matrix (Fin z) (Fin z) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      alg.evalPrefix ω (padTopLeftMat z n M) k hk =
        fun j ↦ padVec z n ((embedTopLeftAlg hzn alg).evalPrefix ω M k hk j)
  | 0, _ => funext fun j ↦ Fin.elim0 j
  | k + 1, hk => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have ih := evalPrefix_embedTopLeftAlg hzn alg halg ω M k hk'
    funext j
    cases j using Fin.lastCases with
    | last =>
      rw [alg.evalPrefix_last ω (padTopLeftMat z n M) hk,
        (embedTopLeftAlg hzn alg).evalPrefix_last ω M hk]
      dsimp only
      rw [ih]
      have hside : (alg.step ⟨k, hk⟩ ω
          (fun j ↦ padVec z n ((embedTopLeftAlg hzn alg).evalPrefix ω M k hk' j))).1 = false :=
        halg ⟨k, hk⟩ ω _
      have hsideZ : ((embedTopLeftAlg hzn alg).step ⟨k, hk⟩ ω
          ((embedTopLeftAlg hzn alg).evalPrefix ω M k hk')).1 = false := rfl
      rw [hside, hsideZ, matvecSide_false, matvecSide_false]
      exact padTopLeftMat_mulVec hzn M _
    | cast j' =>
      rw [alg.evalPrefix_castSucc ω (padTopLeftMat z n M) hk j',
        (embedTopLeftAlg hzn alg).evalPrefix_castSucc ω M hk j']
      exact congrFun ih j'

private lemma matvec_evalAnswers_eq {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    alg.evalAnswers ω A = alg.evalPrefix ω A m le_rfl := by rfl

/-- Running `embedTopLeftAlg hzn alg` on `M` produces the top-left `z × z` block of running
`alg` on `padTopLeftMat z n M`. -/
lemma run_embedTopLeftAlg_padTopLeftMat {z n m : ℕ} {Ω : Type*} (hzn : z ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)) (halg : alg.IsOneSided)
    (ω : Ω) (M : Matrix (Fin z) (Fin z) ℝ) :
    (embedTopLeftAlg hzn alg).run ω M = unpadMat hzn (alg.run ω (padTopLeftMat z n M)) := by
  rw [AdaptiveMatvecAlg.run_def, AdaptiveMatvecAlg.run_def, matvec_evalAnswers_eq,
    matvec_evalAnswers_eq, evalPrefix_embedTopLeftAlg hzn alg halg ω M m le_rfl]
  rfl

end BlockEmbedding

/-! ### 2. Auxiliary Measurability, Chi-Squared, and Analytic Bounds -/

section AuxBounds

/-- Rewrite Frobenius distance `‖A - B‖_F` as the square root of squared entrywise differences. -/
lemma frobenius_norm_sub_eq_sqrt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A - B‖) =
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Matrix.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Measurability of the Frobenius distance `p ↦ ‖p.1 - p.2‖_F` on pairs of matrices. -/
lemma measurable_frobenius_norm_pair {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (open scoped Matrix.Norms.Frobenius in ‖p.1 - p.2‖)) := by
  have hfun : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (open scoped Matrix.Norms.Frobenius in ‖p.1 - p.2‖)) =
      fun p ↦ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (p.1 i j - p.2 i j) ^ 2) :=
    funext fun p ↦ frobenius_norm_sub_eq_sqrt p.1 p.2
  rw [hfun]
  exact continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_apply.comp measurable_fst).sub
        (Matrix.measurable_apply.comp measurable_snd)).pow_const 2)

/-- Measurability of `{a | ‖f₁ a - f₂ a‖_F ≤ r}` for measurable matrix-valued maps `f₁, f₂`. -/
lemma measurableSet_frobenius_norm_sub_le {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f₁ f₂ : α → Matrix (Fin n) (Fin n) ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (r : ℝ) :
    MeasurableSet {a | (open scoped Matrix.Norms.Frobenius in ‖f₁ a - f₂ a‖) ≤ r} := by
  simp_rw [frobenius_norm_sub_eq_sqrt]
  refine measurableSet_le (continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    measurable_const
  exact ((Matrix.measurable_apply.comp hf₁).sub (Matrix.measurable_apply.comp hf₂)).pow_const 2

/-- Measurability of the `γ`-approximation failure set for a nonempty finite family `F`. -/
lemma measurableSet_gamma_optFrob_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)) (hm_alg : alg.IsMeasurable)
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) {γ : ℝ} (hγ : 0 ≤ γ) :
    MeasurableSet {p : Ω × Matrix (Fin n) (Fin n) ℝ |
      γ * optFrob p.2 F ≤ (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  have heq : {p : Ω × Matrix (Fin n) (Fin n) ℝ |
      γ * optFrob p.2 F ≤ (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} =
      ⋃ B ∈ F, {p : Ω × Matrix (Fin n) (Fin n) ℝ |
        γ * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (p.2 i j - B i j) ^ 2) ≤
          Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (p.2 i j - alg.run p.1 p.2 i j) ^ 2)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, ← frobenius_norm_sub_eq_sqrt]
    constructor
    · intro hp
      obtain ⟨B, hBF, hB⟩ := exists_mem_frobenius_norm_eq_optFrob p.2 hF
      exact ⟨B, hBF, hB ▸ hp⟩
    · rintro ⟨B, hBF, hB⟩
      exact (mul_le_mul_of_nonneg_left (optFrob_le_norm_sub p.2 hBF) hγ).trans hB
  rw [heq]
  refine Finset.measurableSet_biUnion F fun B _ ↦ measurableSet_le ?_ ?_
  · refine measurable_const.mul (continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    exact ((Matrix.measurable_apply.comp measurable_snd).sub measurable_const).pow_const 2
  · refine continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    exact ((Matrix.measurable_apply.comp measurable_snd).sub
      (Matrix.measurable_apply.comp hm_alg.measurable_run)).pow_const 2

private lemma hasLaw_norm_sq_stdGaussian (z : ℕ) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin z) ↦ ‖x‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure z) (stdGaussian (EuclideanSpace ℝ (Fin z))) := by
  have hmeas_sq : Measurable (fun x : EuclideanSpace ℝ (Fin z) ↦ ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  refine ⟨hmeas_sq.aemeasurable, ?_⟩
  have hpi : (stdGaussian (EuclideanSpace ℝ (Fin z))) =
      (Measure.pi fun _ : Fin z ↦ gaussianReal (0 : ℝ) 1).map (WithLp.toLp 2) :=
    map_pi_eq_stdGaussian.symm
  have hcomp : (fun x : EuclideanSpace ℝ (Fin z) ↦ ‖x‖ ^ 2) ∘ (WithLp.toLp 2) =
      fun y : Fin z → ℝ ↦ ∑ i : Fin z, y i ^ 2 := by
    funext y
    simp [EuclideanSpace.norm_sq_eq]
  rw [hpi, Measure.map_map hmeas_sq (by fun_prop), hcomp]
  have hsq := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin z) (1 : NNReal)
  simpa using hsq

/-- Chi-squared upper tail: `Pr[‖g‖₂ > √(2z)] ≤ 1 / 20` for `g ~ 𝒩(0, I_z)` and `z ≥ 60`. -/
lemma prob_norm_stdGaussian_gt_sqrt_two_mul_le {z : ℕ} (hz : 60 ≤ z) :
    (stdGaussian (EuclideanSpace ℝ (Fin z))).real {x | Real.sqrt (2 * (z : ℝ)) < ‖x‖} ≤
      1 / 20 := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hsub : {x : EuclideanSpace ℝ (Fin z) | Real.sqrt (2 * (z : ℝ)) < ‖x‖} ⊆
      {x : EuclideanSpace ℝ (Fin z) | 1 + (1 : ℝ) ≤ (‖x‖ ^ 2) / (z : ℝ)} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, le_div_iff₀ hz_pos]
    have hsq : (Real.sqrt (2 * (z : ℝ))) ^ 2 < ‖x‖ ^ 2 :=
      pow_lt_pow_left₀ hx (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact hsq.le
  have hchi := (hasLaw_norm_sq_stdGaussian z).chiSquared_div_ge_le_exp hz_pos zero_le_one
  have hexp_eval : Real.exp (-(z : ℝ) * (1 ^ 2 / 2 - 1 ^ 3 / 3) / 2) ≤ 1 / 20 := by
    have hle : -(z : ℝ) * (1 ^ 2 / 2 - 1 ^ 3 / 3) / 2 ≤ -5 := by
      have hz60 : (60 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    have hexp5 : (20 : ℝ) ≤ Real.exp 5 := by
      have h2_lt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hpow : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
        pow_le_pow_left₀ zero_le_two h2_lt.le 5
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    calc Real.exp (-(z : ℝ) * (1 ^ 2 / 2 - 1 ^ 3 / 3) / 2)
        ≤ Real.exp (-5) := Real.exp_le_exp.mpr hle
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ (20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp5
      _ = 1 / 20 := by norm_num
  exact (measureReal_mono hsub).trans (hchi.trans hexp_eval)

/-- Lower bound `1 / 11 ≤ log γ` for `γ ≥ 1.1`. -/
lemma one_eleventh_le_log_of_ge {γ : ℝ} (hγ : 11 / 10 ≤ γ) :
    (1 / 11 : ℝ) ≤ Real.log γ := by
  have hlog_inv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (11 / 10 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hlog_inv
  have hbase : (1 / 11 : ℝ) ≤ Real.log (11 / 10) := by linarith
  exact hbase.trans (Real.log_le_log (by norm_num) hγ)

/-- Polynomial bound `13 ≤ γ ^ 30` for `γ ≥ 1.1`. -/
lemma thirteen_le_pow_thirty {γ : ℝ} (hγ : 11 / 10 ≤ γ) :
    (13 : ℝ) ≤ γ ^ 30 := by
  have hnum : (13 : ℝ) ≤ (11 / 10 : ℝ) ^ 30 := by norm_num
  exact hnum.trans (pow_le_pow_left₀ (by norm_num) hγ 30)

/-- Elementary decay bound `r * (3 / 8)^r ≤ 1 / 400` for `r ≥ 30`. -/
lemma nat_mul_three_eighths_pow_le {r : ℕ} (hr : 30 ≤ r) :
    (r : ℝ) * (3 / 8 : ℝ) ^ r ≤ 1 / 400 := by
  have hpow2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  have hr2 : (r : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1 := by
    calc (r : ℝ) * (1 / 2 : ℝ) ^ r
        ≤ (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_right hpow2 (by positivity)
      _ = (2 * (1 / 2 : ℝ)) ^ r := by rw [← mul_pow]
      _ = 1 := by norm_num
  have h34_30 : (3 / 4 : ℝ) ^ 30 ≤ 1 / 400 := by
    have h3 : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2 := by norm_num
    have h30 : ((3 / 4 : ℝ) ^ 3) ^ 10 ≤ (1 / 2 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by positivity) h3 10
    rw [← pow_mul] at h30
    linarith [h30, show (1 / 2 : ℝ) ^ 10 ≤ 1 / 400 by norm_num]
  have h34_r : (3 / 4 : ℝ) ^ r ≤ (3 / 4 : ℝ) ^ 30 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hr
  calc (r : ℝ) * (3 / 8 : ℝ) ^ r
      = ((r : ℝ) * (1 / 2 : ℝ) ^ r) * (3 / 4 : ℝ) ^ r := by
        rw [show (3 / 8 : ℝ) = (1 / 2 : ℝ) * (3 / 4 : ℝ) by ring, mul_pow]; ring
    _ ≤ 1 * (3 / 4 : ℝ) ^ 30 :=
        mul_le_mul hr2 h34_r (by positivity) zero_le_one
    _ ≤ 1 / 400 := by linarith

end AuxBounds

/-! ### 3. Small-`k` Hard Instance (`1 ≤ k < 60 log γ`) -/

section SmallK

/-- Small-`k` construction (`1 ≤ k < 60 log γ`): an explicit `max 10 ⌈exp k⌉`-element family
with `k ≤ log |F| ≤ 4k`, `log |F| < 71 log γ`, and failure probability `≥ 9 / 10` for `m = 0`. -/
lemma onesided_lower_bound_small_k {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 11 / 10 ≤ γ)
    {k : ℝ} (hk1 : 1 ≤ k) (_hk_lt : k < 60 * Real.log γ) :
    ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
      F.Nonempty ∧ IsProbabilityMeasure μ ∧
      (k ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 4 * k) ∧
      Real.log (F.card : ℝ) < 71 * Real.log γ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
        (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
        alg.IsMeasurable → m = 0 →
        (9 / 10 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F ≤
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  let M : ℕ := max 10 (Nat.ceil (Real.exp k))
  have hM10 : 10 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by omega
  let e00 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c ↦ if r.1 = 0 ∧ c.1 = 0 then 1 else 0
  have he00_norm : (open scoped Matrix.Norms.Frobenius in ‖e00‖) = 1 := by
    open scoped Matrix.Norms.Frobenius in
    apply eq_of_sq_eq_sq (norm_nonneg _) zero_le_one
    simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [e00]
      · intro c _ hc
        have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
        simp [e00, hc0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr
      have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [e00, hr0]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let Bmat : Fin M → Matrix (Fin n) (Fin n) ℝ := fun i ↦ ((i : ℝ) * (4 * γ)) • e00
  let Amat : Fin M → Matrix (Fin n) (Fin n) ℝ := fun i ↦ ((i : ℝ) * (4 * γ) + 1) • e00
  have hBmat_inj : Function.Injective Bmat := by
    intro i j h
    have hij := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Bmat, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply, and_self, ↓reduceIte,
      mul_one] at hij
    have h4g : 4 * γ ≠ 0 := by linarith
    have : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ h4g hij
    exact Fin.ext (Nat.cast_injective this)
  let F : Finset (Matrix (Fin n) (Fin n) ℝ) := Finset.univ.image Bmat
  have hF_card : F.card = M := by
    rw [Finset.card_image_of_injective Finset.univ hBmat_inj, Finset.card_fin]
  have hF_ne : F.Nonempty := by
    rw [← Finset.card_pos, hF_card]; exact hM_pos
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
      (Nat.le_ceil (Real.exp k)).trans (by exact_mod_cast le_max_right 10 (Nat.ceil (Real.exp k)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos k) hexp_le
  have hlog_le_4k : Real.log (F.card : ℝ) ≤ 4 * k := by
    rw [hF_card]
    rcases le_or_gt (Nat.ceil (Real.exp k)) 10 with hle | hgt
    · have hM_eq : M = 10 := max_eq_left hle
      rw [hM_eq]
      have h10_lt : (10 : ℝ) < Real.exp (4 * k) := by
        have hexp1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two hexp1.le 4
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h16
        have hexp4k : Real.exp 4 ≤ Real.exp (4 * k) := Real.exp_le_exp.mpr (by linarith)
        linarith
      exact (Real.log_le_log (by norm_num) h10_lt.le).trans_eq (by simp)
    · have hM_eq : M = Nat.ceil (Real.exp k) := max_eq_right hgt.le
      rw [hM_eq]
      have hceil_lt : (Nat.ceil (Real.exp k) : ℝ) < Real.exp k + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos k).le
      have hone_le : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp (by linarith)
      have h2exp : (Nat.ceil (Real.exp k) : ℝ) ≤ 2 * Real.exp k := by linarith
      calc Real.log (Nat.ceil (Real.exp k) : ℝ)
          ≤ Real.log (2 * Real.exp k) := Real.log_le_log (by positivity) h2exp
        _ = Real.log 2 + k := by rw [Real.log_mul two_ne_zero (Real.exp_ne_zero k), Real.log_exp]
        _ ≤ 1 + k := by linarith [Real.log_two_lt_d9]
        _ ≤ 4 * k := by linarith
  have hlog_lt_71 : Real.log (F.card : ℝ) < 71 * Real.log γ := by
    have hlogγ : (1 / 11 : ℝ) ≤ Real.log γ := one_eleventh_le_log_of_ge hγ
    rw [hF_card]
    rcases le_or_gt (Nat.ceil (Real.exp k)) 10 with hle | hgt
    · dsimp only [M]; rw [max_eq_left hle]
      have h10_lt : Real.log (10 : ℝ) < 4 := by
        have h16 : (10 : ℝ) < Real.exp 4 := by
          have hexp1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
          have h2 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 :=
            (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num).symm ▸
              pow_le_pow_left₀ zero_le_two hexp1.le 4
          rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
          linarith
        exact (Real.log_lt_log (by norm_num) h16).trans_eq (by simp)
      simp only [Nat.cast_ofNat]
      linarith
    · dsimp only [M]; rw [max_eq_right hgt.le]
      have hceil_lt : (Nat.ceil (Real.exp k) : ℝ) < Real.exp k + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos k).le
      have hone_le : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp (by linarith)
      have h2exp : (Nat.ceil (Real.exp k) : ℝ) ≤ 2 * Real.exp k := by linarith
      have hlog_ub : Real.log (Nat.ceil (Real.exp k) : ℝ) ≤ 1 + k := by
        calc Real.log (Nat.ceil (Real.exp k) : ℝ)
            ≤ Real.log (2 * Real.exp k) := Real.log_le_log (by positivity) h2exp
          _ = Real.log 2 + k := by
              rw [Real.log_mul two_ne_zero (Real.exp_ne_zero k), Real.log_exp]
          _ ≤ 1 + k := by linarith [Real.log_two_lt_d9]
      linarith
  refine ⟨F, μ, hF_ne, hμ_prob, ⟨hk_le_log, hlog_le_4k⟩, hlog_lt_71, ?_⟩
  intro Ω _ P _ m alg hm_alg hm0
  subst hm0
  let S : Set (Ω × Matrix (Fin n) (Fin n) ℝ) := {p | γ * optFrob p.2 F ≤
    (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)}
  have hS_meas : MeasurableSet S := measurableSet_gamma_optFrob_le alg hm_alg F hF_ne (by linarith)
  have hslice : ∀ ω : Ω, (9 / 10 : ℝ≥0∞) ≤ μ (Prod.mk ω ⁻¹' S) := fun ω ↦ by
    let Btilde : Matrix (Fin n) (Fin n) ℝ := alg.output ω Fin.elim0
    have hrun_const : ∀ A : Matrix (Fin n) (Fin n) ℝ, alg.run ω A = Btilde := fun A ↦ by
      rw [AdaptiveMatvecAlg.run_def]
      exact congrArg (alg.output ω) (funext fun j ↦ Fin.elim0 j)
    let bad : Finset (Fin M) := Finset.univ.filter fun i ↦
      (open scoped Matrix.Norms.Frobenius in ‖Amat i - Btilde‖) < γ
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
            rw [abs_of_neg (by linarith)]
            linarith
          · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]
            linarith
        nlinarith
      open scoped Matrix.Norms.Frobenius in
      have htri := norm_sub_le_norm_sub_add_norm_sub (Amat i) Btilde (Amat j)
      rw [norm_sub_rev Btilde (Amat j)] at htri
      linarith
    let good : Finset (Fin M) := Finset.univ \ bad
    have hgood_card : 9 * M ≤ 10 * good.card := by
      have hs : (Finset.univ \ bad).card + (Finset.univ ∩ bad).card = M := by
        rw [Finset.card_sdiff_add_card_inter, Finset.card_univ, Fintype.card_fin]
      rw [Finset.univ_inter] at hs
      change good.card + bad.card = M at hs
      omega
    have hgood_sub : (good : Set (Fin M)) ⊆ Amat ⁻¹' (Prod.mk ω ⁻¹' S) := by
      intro i hi
      simp only [good, bad, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_lt] at hi
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq, hrun_const]
      have hopt : optFrob (Amat i) F ≤ 1 := by
        open scoped Matrix.Norms.Frobenius in
        refine (optFrob_le_norm_sub (Amat i)
          (Finset.mem_image_of_mem Bmat (Finset.mem_univ i))).trans_eq ?_
        have hsub : Amat i - Bmat i = (1 : ℝ) • e00 := by
          simp only [Amat, Bmat, ← sub_smul]; ring_nf
        rw [hsub, one_smul, he00_norm]
      exact (mul_le_mul_of_nonneg_left hopt (by linarith)).trans (by linarith)
    have hmeas_μ : μ (Prod.mk ω ⁻¹' S) = uPMF.toMeasure (Amat ⁻¹' (Prod.mk ω ⁻¹' S)) :=
      Measure.map_apply hAmat_meas (hS_meas.preimage measurable_prodMk_left)
    rw [hmeas_μ]
    have hgood_meas : uPMF.toMeasure (good : Set (Fin M)) =
        (good.card : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
      rw [PMF.toMeasure_ofFintype_apply _ _ MeasurableSet.of_discrete, tsum_fintype]
      simp [Set.indicator_apply, Finset.sum_ite_mem]
    refine le_trans ?_ (measure_mono hgood_sub)
    rw [hgood_meas, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hM_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top M)),
      show (9 / 10 : ℝ≥0∞) * (M : ℝ≥0∞) = ((9 * M : ℕ) : ℝ≥0∞) / (10 : ℝ≥0∞) by
        push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
      ENNReal.div_le_iff (by simp) (by simp)]
    exact_mod_cast (show 9 * M ≤ good.card * 10 by omega)
  have hprod : (9 / 10 : ℝ≥0∞) ≤ (P.prod μ) S := by
    rw [Measure.prod_apply hS_meas]
    calc (9 / 10 : ℝ≥0∞)
        = ∫⁻ _ω, (9 / 10 : ℝ≥0∞) ∂P := by simp
      _ ≤ ∫⁻ ω, μ (Prod.mk ω ⁻¹' S) ∂P := lintegral_mono hslice
  rw [measureReal_def]
  have hne : (P.prod μ) S ≠ ⊤ := measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hne hprod
  simpa using hreal

end SmallK

end Papers.arxiv_2507_19290

end
