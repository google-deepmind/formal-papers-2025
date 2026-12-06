module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18412.HermiteBasis
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multiscale Analysis of the Truncated Vlasov–Poisson Moment System

This module formalizes Section 3.1 and the truncated kinetic reconstruction from Section 3.2 of
`arXiv:2508.18412v1` under standard Lean axioms, establishing spectral decay estimates for
higher-order Hermite moments via the velocity ladder operator and the truncated kinetic
reconstruction $f_N$ with its $L^2$, moment-projection, and PDE error identities.

## Main declarations

- `Papers.arxiv_2508_18412.weightedVelNormSq_partialSum_sub_eq`,
  `Papers.arxiv_2508_18412.tendsto_weightedVelNormSq_partialSum_sub`: weighted
  $L^2(\mathbb{R}, e^{v^2/2}\,dv)$ Hermite expansion tail identity and $L^2$ convergence of
  partial sums.
- `Papers.arxiv_2508_18412.ladderOp`, `Papers.arxiv_2508_18412.iterLadderOp`: the velocity
  ladder operator $\mathcal{A} g(v) = \partial_v g(v) + v g(v)$ and its $k$-fold iterate.
- `Papers.arxiv_2508_18412.hermiteMoment_succ_eq_ladderOp`,
  `Papers.arxiv_2508_18412.hermiteMoment_eq_iterLadderOp`: single-step and $k$-fold iterated
  integration-by-parts identities for normalized Hermite moments.
- `Papers.arxiv_2508_18412.tsum_tail_sq_hermiteMoment_le_factorial`,
  `Papers.arxiv_2508_18412.tsum_tail_sq_hermiteMoment_le_pow`,
  `Papers.arxiv_2508_18412.hermiteMoment_sq_le_pow`: Proposition 3.1 tail and single-mode
  spectral decay bounds for Hermite moments.
- `Papers.arxiv_2508_18412.tsum_tail_spatial_moment_sq_le`: Corollary 3.2 spatial-velocity
  tail decay bound.
- `Papers.arxiv_2508_18412.truncatedDist`, `Papers.arxiv_2508_18412.truncatedDist_l2_bound`,
  `Papers.arxiv_2508_18412.hermiteMoment_truncatedDist_eq`,
  `Papers.arxiv_2508_18412.truncatedDist_pde_identity`: truncated kinetic reconstruction $f_N$,
  its $L^2$ perturbation bound, exact moment projection, and kinetic evolution identity.

## Source correspondence

- Weighted $L^2(\mathbb{R}, e^{v^2/2}\,dv)$ Hermite series tail identity and convergence
  (`main_v1.tex:306, 531–535`):
  `weightedVelNormSq_partialSum_sub_eq`, `tendsto_weightedVelNormSq_partialSum_sub`.
- Ladder operator $\mathcal{A}$ and iterated integration by parts (`main_v1.tex:533, 547–555`):
  `ladderOp`, `iterLadderOp`, `hermiteMoment_succ_eq_ladderOp`, `hermiteMoment_eq_iterLadderOp`.
- Proposition 3.1 (`prop1`, `main_v1.tex:528–537, 558–563`):
  `tsum_tail_sq_hermiteMoment_le_factorial`, `tsum_tail_sq_hermiteMoment_le_pow`,
  `hermiteMoment_sq_le_pow`.
- Corollary 3.2 (`col`, `main_v1.tex:566–571`): `tsum_tail_spatial_moment_sq_le`.
- Truncated kinetic reconstruction $f_N$ (`eq:fN near-equi`, `eq:f_N L^2 bound`,
  `eq:truncated kinetic eqn`, `main_v1.tex:577–608`): `truncatedDist`, `truncatedDist_l2_bound`,
  `hermiteMoment_truncatedDist_eq`, `truncatedDist_pde_identity`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Filter Topology Real

/-! ### 0. Weighted $L^2$ Hermite Partial Sums -/

private lemma integrable_finset_sum {ι : Type*} {μ : Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {ι : Type*} {μ : Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum s f hsub),
      ih hsub, Finset.sum_insert ha]

private lemma continuous_sum_range (M : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n ∈ Finset.range M, Continuous (f n)) :
    Continuous (fun x ↦ ∑ n ∈ Finset.range M, f n x) := by
  induction M with
  | zero => simpa using continuous_const
  | succ M ih =>
    have hrew : (fun x ↦ ∑ n ∈ Finset.range (M + 1), f n x) =
        fun x ↦ (∑ n ∈ Finset.range M, f n x) + f M x := by
      ext x; exact Finset.sum_range_succ _ M
    rw [hrew]
    refine (ih fun n hn ↦ hf n ?_).add (hf M (Finset.self_mem_range_succ M))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn))

private lemma integrable_pow_mul_exp_neg_half_sq (d : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) volume := by
  have hd_gt : (-1 : ℝ) < (d : ℝ) := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hrpow : Integrable (fun v : ℝ ↦ v ^ (d : ℝ) * Real.exp (-(1 / 2) * v ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) hd_gt
  have hIoi : IntegrableOn (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) (Set.Ioi 0) volume := by
    refine hrpow.integrableOn.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast v d]
    congr 2
    ring
  have hneg_pre : IntegrableOn
      (fun v : ℝ ↦ (-v) ^ d * Real.exp (-((-v) ^ 2 / 2))) (Set.Iio 0) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext v; simp
    have hcomp : ((fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) ∘ Neg.neg) =
        fun v : ℝ ↦ (-v) ^ d * Real.exp (-((-v) ^ 2 / 2)) := rfl
    rw [← hcomp]
    simpa [hpre] using
      (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hIoi
  have hIio : IntegrableOn (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) (Set.Iio 0) volume := by
    have hrew : (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) =
        fun v : ℝ ↦ (-1 : ℝ) ^ d * ((-v) ^ d * Real.exp (-((-v) ^ 2 / 2))) := by
      ext v
      have h1 : (-1 : ℝ) ^ d * (-v) ^ d = v ^ d := by
        rw [← mul_pow]
        simp
      have h2 : (-v) ^ 2 / 2 = v ^ 2 / 2 := by ring
      rw [h2, ← mul_assoc, h1]
    rw [hrew]
    exact hneg_pre.const_mul ((-1 : ℝ) ^ d)
  have hIic : IntegrableOn (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) (Set.Iic 0) volume :=
    hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_eval_mul_exp_neg_half_sq (P : Polynomial ℝ) :
    Integrable (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-(v ^ 2 / 2))) volume := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hrew : (fun v : ℝ ↦ Polynomial.eval v (p + q) * Real.exp (-(v ^ 2 / 2))) =
        fun v : ℝ ↦ Polynomial.eval v p * Real.exp (-(v ^ 2 / 2)) +
          Polynomial.eval v q * Real.exp (-(v ^ 2 / 2)) := by
      ext v
      rw [Polynomial.eval_add, add_mul]
    rw [hrew]
    exact hp.add hq
  | monomial d c =>
    have hrew : (fun v : ℝ ↦ Polynomial.eval v (Polynomial.monomial d c) *
        Real.exp (-(v ^ 2 / 2))) =
        fun v : ℝ ↦ c * (v ^ d * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      rw [Polynomial.eval_monomial, mul_assoc]
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_half_sq d).const_mul c

private lemma integrable_normProbHermite_mul_gaussian (m n : ℕ) :
    Integrable (fun v : ℝ ↦ normProbHermite m v * normProbHermite n v *
      Real.exp (-(v ^ 2 / 2))) volume := by
  have hrew : (fun v : ℝ ↦ normProbHermite m v * normProbHermite n v *
      Real.exp (-(v ^ 2 / 2))) =
      fun v : ℝ ↦ (Real.sqrt (hermiteNormConst m) * Real.sqrt (hermiteNormConst n))⁻¹ *
        (Polynomial.eval v (Polynomial.map (algebraMap ℤ ℝ)
          (Polynomial.hermite m * Polynomial.hermite n)) *
          Real.exp (-(v ^ 2 / 2))) := by
    ext v
    rw [normProbHermite_def, normProbHermite_def, probHermite_def, probHermite_def,
      Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_mul, Polynomial.eval_mul]
    ring
  rw [hrew]
  exact (integrable_eval_mul_exp_neg_half_sq _).const_mul _

/-- Tail identity for the weighted $L^2(\mathbb{R}, e^{v^2/2}\,dv)$ Hermite expansion
(`main_v1.tex:306, 531–535`): subtracting the degree-$< M$ partial sum leaves the squared $\ell^2$
tail $\sum_{m=0}^{\infty} m_{M+m}(g)^2$. -/
theorem weightedVelNormSq_partialSum_sub_eq (M : ℕ) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun v ↦ g v ^ 2 * invGaussianWeight v) volume) :
    weightedVelNormSq
        (fun v ↦ g v - ∑ n ∈ Finset.range M, hermiteMoment n g * hermiteBasisFn n v) =
      ∑' m : ℕ, hermiteMoment (M + m) g ^ 2 := by
  let sM : ℝ → ℝ := fun v ↦ ∑ n ∈ Finset.range M, hermiteMoment n g * hermiteBasisFn n v
  let h : ℝ → ℝ := fun v ↦ g v - sM v
  have hsM_cont : Continuous sM :=
    continuous_sum_range M (fun n v ↦ hermiteMoment n g * hermiteBasisFn n v) fun n _ ↦
      continuous_const.mul (differentiable_hermiteBasisFn n).continuous
  have hh_meas : AEStronglyMeasurable h volume := hg_meas.sub hsM_cont.aestronglyMeasurable
  have hsM_sq_int : Integrable (fun v ↦ sM v ^ 2 * invGaussianWeight v) volume := by
    have hrew : (fun v : ℝ ↦ sM v ^ 2 * invGaussianWeight v) =
        fun v : ℝ ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          (hermiteMoment i g * hermiteMoment j g) *
            (normProbHermite i v * normProbHermite j v * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      have hfac : sM v =
          (∑ n ∈ Finset.range M, hermiteMoment n g * normProbHermite n v) *
            Real.exp (-(v ^ 2 / 2)) := by
        simp only [sM, hermiteBasisFn_def, ← mul_assoc]
        rw [← Finset.sum_mul]
      have hexp : Real.exp (-(v ^ 2 / 2)) ^ 2 * invGaussianWeight v = Real.exp (-(v ^ 2 / 2)) := by
        rw [invGaussianWeight_def, sq, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one]
      rw [hfac, mul_pow, mul_assoc, hexp, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrew]
    exact integrable_finset_sum (Finset.range M) _ fun i _ ↦
      integrable_finset_sum (Finset.range M) _ fun j _ ↦
        (integrable_normProbHermite_mul_gaussian i j).const_mul _
  have hw_cont : Continuous invGaussianWeight := by
    have hrew : invGaussianWeight = fun v : ℝ ↦ Real.exp (v ^ 2 / 2) := by
      ext v; exact invGaussianWeight_def v
    rw [hrew]
    fun_prop
  have hh_int : Integrable (fun v ↦ h v ^ 2 * invGaussianWeight v) volume := by
    refine ((hg_int.const_mul 2).add (hsM_sq_int.const_mul 2)).mono'
      ((hh_meas.pow 2).mul hw_cont.aestronglyMeasurable) ?_
    filter_upwards with v
    have hnonneg : 0 ≤ h v ^ 2 * invGaussianWeight v :=
      mul_nonneg (sq_nonneg _) (invGaussianWeight_pos v).le
    rw [Real.norm_of_nonneg hnonneg]
    have hsq : h v ^ 2 ≤ 2 * g v ^ 2 + 2 * sM v ^ 2 := by
      dsimp only [h]
      nlinarith [sq_nonneg (g v + sM v)]
    calc
      h v ^ 2 * invGaussianWeight v
          ≤ (2 * g v ^ 2 + 2 * sM v ^ 2) * invGaussianWeight v :=
            mul_le_mul_of_nonneg_right hsq (invGaussianWeight_pos v).le
      _ = 2 * (g v ^ 2 * invGaussianWeight v) + 2 * (sM v ^ 2 * invGaussianWeight v) := by ring
  have hg_mom_int : ∀ n : ℕ, Integrable (fun v ↦ g v * normProbHermite n v) volume := by
    intro n
    have hbound : Integrable (fun v ↦ (1 / 2 : ℝ) * (g v ^ 2 * invGaussianWeight v +
        normProbHermite n v * normProbHermite n v * Real.exp (-(v ^ 2 / 2)))) volume :=
      (hg_int.add (integrable_normProbHermite_mul_gaussian n n)).const_mul (1 / 2)
    refine hbound.mono'
      (hg_meas.mul (differentiable_normProbHermite n).continuous.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_eq_abs]
    have hexp_mul : Real.exp (v ^ 2 / 4) * Real.exp (-(v ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_pos : Real.exp (v ^ 2 / 4) ^ 2 = invGaussianWeight v := by
      rw [invGaussianWeight_def, sq, ← Real.exp_add]
      congr 1; ring
    have hexp_neg : Real.exp (-(v ^ 2 / 4)) ^ 2 = Real.exp (-(v ^ 2 / 2)) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    have h1 : |g v * normProbHermite n v| =
        (|g v| * Real.exp (v ^ 2 / 4)) * (|normProbHermite n v| * Real.exp (-(v ^ 2 / 4))) := by
      rw [abs_mul]
      calc
        |g v| * |normProbHermite n v|
            = |g v| * |normProbHermite n v| * (Real.exp (v ^ 2 / 4) * Real.exp (-(v ^ 2 / 4))) := by
              rw [hexp_mul, mul_one]
        _ = (|g v| * Real.exp (v ^ 2 / 4)) * (|normProbHermite n v| * Real.exp (-(v ^ 2 / 4))) := by
              ring
    have h2 : 2 * ((|g v| * Real.exp (v ^ 2 / 4)) *
        (|normProbHermite n v| * Real.exp (-(v ^ 2 / 4)))) ≤
        (|g v| * Real.exp (v ^ 2 / 4)) ^ 2 +
          (|normProbHermite n v| * Real.exp (-(v ^ 2 / 4))) ^ 2 := by
      nlinarith [sq_nonneg (|g v| * Real.exp (v ^ 2 / 4) -
        |normProbHermite n v| * Real.exp (-(v ^ 2 / 4)))]
    rw [h1]
    calc
      (|g v| * Real.exp (v ^ 2 / 4)) * (|normProbHermite n v| * Real.exp (-(v ^ 2 / 4)))
          ≤ (1 / 2 : ℝ) * ((|g v| * Real.exp (v ^ 2 / 4)) ^ 2 +
              (|normProbHermite n v| * Real.exp (-(v ^ 2 / 4))) ^ 2) := by linarith
      _ = (1 / 2 : ℝ) * (g v ^ 2 * invGaussianWeight v +
            normProbHermite n v * normProbHermite n v * Real.exp (-(v ^ 2 / 2))) := by
            rw [mul_pow, mul_pow, sq_abs, sq_abs, hexp_pos, hexp_neg]
            ring
  have hmom_h : ∀ n : ℕ, hermiteMoment n h = if n < M then 0 else hermiteMoment n g := by
    intro n
    have hint_term : ∀ k : ℕ,
        Integrable (fun v ↦ (hermiteMoment k g * hermiteBasisFn k v) * normProbHermite n v)
          volume := by
      intro k
      have hrew : (fun v ↦ (hermiteMoment k g * hermiteBasisFn k v) * normProbHermite n v) =
          fun v ↦ hermiteMoment k g *
            (normProbHermite k v * normProbHermite n v * Real.exp (-(v ^ 2 / 2))) := by
        ext v; rw [hermiteBasisFn_def]; ring
      rw [hrew]
      exact (integrable_normProbHermite_mul_gaussian k n).const_mul _
    have hsM_mom_int : Integrable (fun v ↦ sM v * normProbHermite n v) volume := by
      have hrew : (fun v ↦ sM v * normProbHermite n v) =
          fun v ↦ ∑ k ∈ Finset.range M,
            (hermiteMoment k g * hermiteBasisFn k v) * normProbHermite n v := by
        ext v; exact Finset.sum_mul _ _ _
      rw [hrew]
      exact integrable_finset_sum (Finset.range M) _ fun k _ ↦ hint_term k
    have hrew_h : (fun v ↦ h v * normProbHermite n v) =
        fun v ↦ g v * normProbHermite n v - sM v * normProbHermite n v := by
      ext v; dsimp only [h]; ring
    have hsM_int_val : ∫ v : ℝ, sM v * normProbHermite n v =
        if n < M then hermiteMoment n g else 0 := by
      have hrew : (fun v ↦ sM v * normProbHermite n v) =
          fun v ↦ ∑ k ∈ Finset.range M,
            (hermiteMoment k g * hermiteBasisFn k v) * normProbHermite n v := by
        ext v; exact Finset.sum_mul _ _ _
      rw [hrew, integral_finset_sum (Finset.range M) _ fun k _ ↦ hint_term k]
      have hterm_val : ∀ k : ℕ,
          (∫ v : ℝ, (hermiteMoment k g * hermiteBasisFn k v) * normProbHermite n v) =
            if k = n then hermiteMoment n g else 0 := by
        intro k
        have hrew_k : (fun v ↦ (hermiteMoment k g * hermiteBasisFn k v) * normProbHermite n v) =
            fun v ↦ hermiteMoment k g *
              (normProbHermite k v * normProbHermite n v * Real.exp (-(v ^ 2 / 2))) := by
          ext v; rw [hermiteBasisFn_def]; ring
        rw [hrew_k, integral_const_mul, integral_normProbHermite_mul_gaussian]
        split_ifs with hkn
        · subst hkn; ring
        · ring
      simp_rw [hterm_val]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    rw [hermiteMoment_def, hrew_h, integral_sub (hg_mom_int n) hsM_mom_int,
      ← hermiteMoment_def, hsM_int_val]
    split_ifs <;> ring
  have hh_sum : Summable (fun n : ℕ ↦ hermiteMoment n h ^ 2) :=
    summable_sq_hermiteMoment hh_meas hh_int
  have hsplit := hh_sum.sum_add_tsum_nat_add M
  have hfin_zero : ∑ i ∈ Finset.range M, hermiteMoment i h ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hmom_h i]
    split_ifs
    simp
  have htail_eq : ∑' m : ℕ, hermiteMoment (m + M) h ^ 2 =
      ∑' m : ℕ, hermiteMoment (M + m) g ^ 2 := by
    refine tsum_congr fun m ↦ ?_
    rw [hmom_h (m + M)]
    split_ifs with hlt
    · omega
    · rw [Nat.add_comm]
  rw [← tsum_sq_hermiteMoment_eq hh_meas hh_int, ← hsplit, hfin_zero, zero_add, htail_eq]

/-- $L^2(\mathbb{R}, e^{v^2/2}\,dv)$ convergence of the Hermite partial sums
(`main_v1.tex:306, 531–535`):
$\lim_{M \to \infty} \|g - \sum_{n=0}^{M-1} m_n(g)\mathcal{H}_n\|_{w_v^{-1}}^2 = 0$. -/
theorem tendsto_weightedVelNormSq_partialSum_sub {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun v ↦ g v ^ 2 * invGaussianWeight v) volume) :
    Tendsto (fun M : ℕ ↦
      weightedVelNormSq
        (fun v ↦ g v - ∑ n ∈ Finset.range M, hermiteMoment n g * hermiteBasisFn n v))
      atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ ↦ hermiteMoment n g ^ 2) :=
    summable_sq_hermiteMoment hg_meas hg_int
  have hrew : (fun M : ℕ ↦
      weightedVelNormSq
        (fun v ↦ g v - ∑ n ∈ Finset.range M, hermiteMoment n g * hermiteBasisFn n v)) =
      fun M : ℕ ↦
        (∑' n : ℕ, hermiteMoment n g ^ 2) - ∑ n ∈ Finset.range M, hermiteMoment n g ^ 2 := by
    ext M
    rw [weightedVelNormSq_partialSum_sub_eq M hg_meas hg_int]
    have hsplit := hsum.sum_add_tsum_nat_add M
    have hcomm : ∑' m : ℕ, hermiteMoment (M + m) g ^ 2 =
        ∑' m : ℕ, hermiteMoment (m + M) g ^ 2 := by
      refine tsum_congr fun m ↦ ?_
      rw [Nat.add_comm]
    linarith
  rw [hrew]
  have htend : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, hermiteMoment n g ^ 2)
      atTop (𝓝 (∑' n : ℕ, hermiteMoment n g ^ 2)) := hsum.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun M : ℕ ↦
        (∑' n : ℕ, hermiteMoment n g ^ 2) - ∑ n ∈ Finset.range M, hermiteMoment n g ^ 2)
      atTop (𝓝 ((∑' n : ℕ, hermiteMoment n g ^ 2) - ∑' n : ℕ, hermiteMoment n g ^ 2)) :=
    tendsto_const_nhds.sub htend
  simpa [sub_self] using hsub

/-! ### 1. Velocity Ladder Operator and Spectral Tail Bounds -/

/-- Differential ladder operator $\mathcal{A} g(v) = \partial_v g(v) + v g(v)$
(`main_v1.tex:533`). -/
noncomputable def ladderOp (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  deriv g v + v * g v

lemma ladderOp_def (g : ℝ → ℝ) (v : ℝ) :
    ladderOp g v = deriv g v + v * g v := by
  unfold ladderOp; rfl

/-- $k$-fold iterated ladder operator $\mathcal{A}^k g$ (`main_v1.tex:535`). -/
noncomputable def iterLadderOp (k : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  ladderOp^[k] g

lemma iterLadderOp_def (k : ℕ) (g : ℝ → ℝ) :
    iterLadderOp k g = ladderOp^[k] g := by
  unfold iterLadderOp; rfl

@[simp]
lemma iterLadderOp_zero (g : ℝ → ℝ) : iterLadderOp 0 g = g := by
  simp [iterLadderOp_def]

lemma iterLadderOp_succ (k : ℕ) (g : ℝ → ℝ) :
    iterLadderOp (k + 1) g = iterLadderOp k (ladderOp g) := by
  rw [iterLadderOp_def, Function.iterate_succ_apply, ← iterLadderOp_def]

private lemma hasDerivAt_ladderOp_mul_exp {g : ℝ → ℝ} (hg : Differentiable ℝ g) (v : ℝ) :
    HasDerivAt (fun u ↦ g u * Real.exp (u ^ 2 / 2))
      (ladderOp g v * Real.exp (v ^ 2 / 2)) v := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2 / 2)) (v * Real.exp (v ^ 2 / 2)) v := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) v v := by
      simpa using (hasDerivAt_pow 2 v).div_const (2 : ℝ)
    simpa [mul_comm] using hp.exp
  have hprod := (hg.differentiableAt.hasDerivAt).mul hexp
  refine hprod.congr_deriv ?_
  rw [ladderOp_def]
  ring

private lemma hasDerivAt_ibp_prod (n : ℕ) {g : ℝ → ℝ} (hg : Differentiable ℝ g) (v : ℝ) :
    HasDerivAt (fun u ↦ Real.sqrt ((n : ℝ) + 1) * (g u * normProbHermite n u))
      (Real.sqrt ((n : ℝ) + 1) * (ladderOp g v * normProbHermite n v) -
        ((n : ℝ) + 1) * (g v * normProbHermite (n + 1) v)) v := by
  have hfn : (fun u ↦ Real.sqrt ((n : ℝ) + 1) * (g u * normProbHermite n u)) =
      fun u ↦ (g u * Real.exp (u ^ 2 / 2)) *
        (Real.exp (-(u ^ 2 / 2)) * deriv (normProbHermite (n + 1)) u) := by
    ext u
    rw [deriv_normProbHermite (n + 1) u]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc
      Real.sqrt ((n : ℝ) + 1) * (g u * normProbHermite n u)
          = (g u * (Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)))) *
              (Real.sqrt ((n : ℝ) + 1) * normProbHermite n u) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            ring
      _ = (g u * Real.exp (u ^ 2 / 2)) *
            (Real.exp (-(u ^ 2 / 2)) * (Real.sqrt ((n : ℝ) + 1) * normProbHermite n u)) := by
            ring
  rw [hfn]
  have hsl := sturmLiouville_normProbHermite (n + 1) v
  have hprod := (hasDerivAt_ladderOp_mul_exp hg v).mul hsl
  refine hprod.congr_deriv ?_
  rw [deriv_normProbHermite (n + 1) v]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hexp : Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    ladderOp g v * Real.exp (v ^ 2 / 2) *
        (Real.exp (-(v ^ 2 / 2)) * (Real.sqrt ((n : ℝ) + 1) * normProbHermite n v)) +
        g v * Real.exp (v ^ 2 / 2) *
          (-((n : ℝ) + 1) * Real.exp (-(v ^ 2 / 2)) * normProbHermite (n + 1) v)
        = (Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2 / 2))) *
            (Real.sqrt ((n : ℝ) + 1) * (ladderOp g v * normProbHermite n v) -
              ((n : ℝ) + 1) * (g v * normProbHermite (n + 1) v)) := by ring
    _ = Real.sqrt ((n : ℝ) + 1) * (ladderOp g v * normProbHermite n v) -
          ((n : ℝ) + 1) * (g v * normProbHermite (n + 1) v) := by
          rw [hexp, one_mul]

/-- Single-step integration by parts for normalized Hermite moments (`main_v1.tex:549–553`):
$\int_{\mathbb{R}} g(v)\widetilde{\mathrm{He}}_{n+1}(v)\,dv
= (n+1)^{-1/2}\int_{\mathbb{R}} (\mathcal{A}g)(v)\widetilde{\mathrm{He}}_n(v)\,dv$. -/
theorem hermiteMoment_succ_eq_ladderOp (n : ℕ) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g)
    (hint_g : Integrable (fun v ↦ g v * normProbHermite (n + 1) v) volume)
    (hint_Ag : Integrable (fun v ↦ ladderOp g v * normProbHermite n v) volume)
    (htop : Tendsto (fun v ↦ g v * normProbHermite n v) atTop (𝓝 0))
    (hbot : Tendsto (fun v ↦ g v * normProbHermite n v) atBot (𝓝 0)) :
    hermiteMoment (n + 1) g =
      (Real.sqrt ((n : ℝ) + 1))⁻¹ * hermiteMoment n (ladderOp g) := by
  let F : ℝ → ℝ := fun u ↦ Real.sqrt ((n : ℝ) + 1) * (g u * normProbHermite n u)
  let F' : ℝ → ℝ := fun v ↦
    Real.sqrt ((n : ℝ) + 1) * (ladderOp g v * normProbHermite n v) -
      ((n : ℝ) + 1) * (g v * normProbHermite (n + 1) v)
  have hderiv : ∀ v : ℝ, HasDerivAt F (F' v) v := fun v ↦ hasDerivAt_ibp_prod n hg v
  have hF'_int : Integrable F' volume :=
    (hint_Ag.const_mul _).sub (hint_g.const_mul _)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    simpa [F] using htop.const_mul (Real.sqrt ((n : ℝ) + 1))
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    simpa [F] using hbot.const_mul (Real.sqrt ((n : ℝ) + 1))
  have hIoi : ∫ v in Set.Ioi (0 : ℝ), F' v = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ ↦ hderiv v) hF'_int.integrableOn hF_top
  have hIic : ∫ v in Set.Iic (0 : ℝ), F' v = F 0 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun v _ ↦ hderiv v) hF'_int.integrableOn hF_bot
  have htot : ∫ v : ℝ, F' v = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hF'_int.integrableOn hF'_int.integrableOn,
      hIic, hIoi]
    ring
  have hint_eq : ∫ v : ℝ, F' v =
      Real.sqrt ((n : ℝ) + 1) * hermiteMoment n (ladderOp g) -
        ((n : ℝ) + 1) * hermiteMoment (n + 1) g := by
    rw [integral_sub (hint_Ag.const_mul _) (hint_g.const_mul _),
      integral_const_mul, integral_const_mul, hermiteMoment_def, hermiteMoment_def]
  have hrel : ((n : ℝ) + 1) * hermiteMoment (n + 1) g =
      Real.sqrt ((n : ℝ) + 1) * hermiteMoment n (ladderOp g) := by
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsn_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
  calc
    hermiteMoment (n + 1) g
        = (((n : ℝ) + 1) * hermiteMoment (n + 1) g) / ((n : ℝ) + 1) := by
          field_simp [hn1_pos.ne']
    _ = (Real.sqrt ((n : ℝ) + 1) * hermiteMoment n (ladderOp g)) /
          (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
          rw [hrel, Real.mul_self_sqrt hn1_pos.le]
    _ = (Real.sqrt ((n : ℝ) + 1))⁻¹ * hermiteMoment n (ladderOp g) := by
          field_simp [hsn_ne]

/-- $k$-fold iterated integration-by-parts identity (`eq:0614`, `main_v1.tex:555`):
$\int_{\mathbb{R}} g(v)\widetilde{\mathrm{He}}_n(v)\,dv
= \sqrt{c_{n-k}/c_n}\int_{\mathbb{R}} (\mathcal{A}^k g)(v)\widetilde{\mathrm{He}}_{n-k}(v)\,dv$. -/
theorem hermiteMoment_eq_iterLadderOp {k n : ℕ} (hk : k ≤ n) {g : ℝ → ℝ}
    (hdiff : ∀ j < k, Differentiable ℝ (iterLadderOp j g))
    (hint₀ : ∀ j < k,
      Integrable (fun v ↦ iterLadderOp j g v * normProbHermite (n - j) v) volume)
    (hint₁ : ∀ j < k,
      Integrable (fun v ↦ iterLadderOp (j + 1) g v * normProbHermite (n - (j + 1)) v) volume)
    (htop : ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (n - (j + 1)) v) atTop (𝓝 0))
    (hbot : ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (n - (j + 1)) v) atBot (𝓝 0)) :
    hermiteMoment n g =
      Real.sqrt (hermiteNormConst (n - k) / hermiteNormConst n) *
        hermiteMoment (n - k) (iterLadderOp k g) := by
  induction k generalizing n g with
  | zero =>
    simp [div_self (hermiteNormConst_ne_zero n)]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hkm : k ≤ m := by omega
    have hstep := hermiteMoment_succ_eq_ladderOp m
      (by simpa using hdiff 0 (Nat.zero_lt_succ k))
      (by simpa using hint₀ 0 (Nat.zero_lt_succ k))
      (by simpa [iterLadderOp_succ] using hint₁ 0 (Nat.zero_lt_succ k))
      (by simpa using htop 0 (Nat.zero_lt_succ k))
      (by simpa using hbot 0 (Nat.zero_lt_succ k))
    have hih := ih hkm (g := ladderOp g)
      (fun j hj ↦ by simpa [iterLadderOp_succ] using hdiff (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ by simpa [iterLadderOp_succ] using hint₀ (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ by simpa [iterLadderOp_succ] using hint₁ (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ by simpa [iterLadderOp_succ] using htop (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ by simpa [iterLadderOp_succ] using hbot (j + 1) (Nat.succ_lt_succ hj))
    rw [hstep, hih, iterLadderOp_succ]
    simp only [Nat.add_sub_add_right]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv : hermiteNormConst (m - k) / hermiteNormConst (m + 1) =
        ((m : ℝ) + 1)⁻¹ * (hermiteNormConst (m - k) / hermiteNormConst m) := by
      rw [hermiteNormConst_succ]
      field_simp [hm1_pos.ne', hermiteNormConst_ne_zero m]
    rw [← mul_assoc, hdiv, Real.sqrt_mul (inv_nonneg.mpr hm1_pos.le), Real.sqrt_inv]

private lemma hermiteNormConst_ratio_eq_factorial (a b : ℕ) :
    hermiteNormConst a / hermiteNormConst b = (a.factorial : ℝ) / (b.factorial : ℝ) := by
  rw [hermiteNormConst_def, hermiteNormConst_def]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpi]

private lemma factorial_ratio_antitone {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    ((m - k).factorial : ℝ) / (m.factorial : ℝ) ≤
      ((l - k).factorial : ℝ) / (l.factorial : ℝ) := by
  induction m, hlm using Nat.le_induction with
  | base => exact le_rfl
  | succ r hlr ih =>
    refine le_trans ?_ ih
    have hkr : k ≤ r := le_trans hkl hlr
    have hsub : r + 1 - k = (r - k) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hnum_le : ((r - k : ℕ) : ℝ) + 1 ≤ (r : ℝ) + 1 := by
      have : r - k ≤ r := Nat.sub_le r k
      exact_mod_cast Nat.add_le_add_right this 1
    calc
      (((r - k : ℕ) : ℝ) + 1) * ((r - k).factorial : ℝ) / (((r : ℝ) + 1) * (r.factorial : ℝ))
          = ((((r - k : ℕ) : ℝ) + 1) / ((r : ℝ) + 1)) *
              (((r - k).factorial : ℝ) / (r.factorial : ℝ)) := by
            field_simp [hr_pos.ne', hrf_pos.ne']
      _ ≤ 1 * (((r - k).factorial : ℝ) / (r.factorial : ℝ)) := by
            gcongr
            exact (div_le_one hr_pos).mpr hnum_le
      _ = ((r - k).factorial : ℝ) / (r.factorial : ℝ) := one_mul _

private lemma factorial_ratio_le_pow {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N + 1) :
    ((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ) ≤
      (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [div_self (by positivity : ((N + 1).factorial : ℝ) ≠ 0)]
  · have hprod_nat : ∀ j ≤ N + 1,
        (N + 1 - j).factorial * (∏ i ∈ Finset.range j, (N + 1 - i)) = (N + 1).factorial := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : (N + 1 - (j + 1)).factorial * (N + 1 - j) = (N + 1 - j).factorial := by
          have : N + 1 - j = (N + 1 - (j + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
          ring
        calc
          (N + 1 - (j + 1)).factorial * (∏ i ∈ Finset.range (j + 1), (N + 1 - i))
              = ((N + 1 - (j + 1)).factorial * (N + 1 - j)) *
                  (∏ i ∈ Finset.range j, (N + 1 - i)) := by
                rw [Finset.prod_range_succ]; ring
          _ = (N + 1 - j).factorial * (∏ i ∈ Finset.range j, (N + 1 - i)) := by rw [hstep]
          _ = (N + 1).factorial := ih (Nat.le_of_succ_le hj)
    have hprod_real :
        ((N + 1 - k).factorial : ℝ) * (∏ i ∈ Finset.range k, ((N + 1 - i : ℕ) : ℝ)) =
          ((N + 1).factorial : ℝ) := by
      exact_mod_cast hprod_nat k hk
    have hterm_bound : ∀ i ∈ Finset.range k, (N : ℝ) ≤ (k : ℝ) * ((N + 1 - i : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hnat : N ≤ k * (N + 1 - i) := by
        rcases Nat.eq_or_lt_of_le hk_pos with hk1 | hk2
        · subst hk1; omega
        · have hi_le : i ≤ N + 1 := by omega
          zify [hi_le] at hN hk hi hk2 ⊢
          nlinarith
      exact_mod_cast hnat
    have hprod_bound : (N : ℝ) ^ k ≤
        (k : ℝ) ^ k * (∏ i ∈ Finset.range k, ((N + 1 - i : ℕ) : ℝ)) := by
      suffices h : ∀ j ≤ k, (N : ℝ) ^ j ≤
          (k : ℝ) ^ j * (∏ i ∈ Finset.range j, ((N + 1 - i : ℕ) : ℝ)) from h k le_rfl
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, Finset.prod_range_succ]
        have hstep := hterm_bound j (Finset.mem_range.mpr (Nat.lt_of_succ_le hj))
        have hih := ih (Nat.le_of_succ_le hj)
        calc
          (N : ℝ) ^ j * (N : ℝ)
              ≤ ((k : ℝ) ^ j * (∏ i ∈ Finset.range j, ((N + 1 - i : ℕ) : ℝ))) *
                  ((k : ℝ) * ((N + 1 - j : ℕ) : ℝ)) :=
                mul_le_mul hih hstep (Nat.cast_nonneg N) (by positivity)
          _ = (k : ℝ) ^ j * (k : ℝ) *
                ((∏ i ∈ Finset.range j, ((N + 1 - i : ℕ) : ℝ)) * ((N + 1 - j : ℕ) : ℝ)) := by
              ring
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))
    have hfac_sub_pos : (0 : ℝ) < ((N + 1 - k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (N + 1 - k))
    have hmain : ((N + 1 - k).factorial : ℝ) * (N : ℝ) ^ k ≤
        (k : ℝ) ^ k * ((N + 1).factorial : ℝ) := by
      calc
        ((N + 1 - k).factorial : ℝ) * (N : ℝ) ^ k
            ≤ ((N + 1 - k).factorial : ℝ) *
                ((k : ℝ) ^ k * (∏ i ∈ Finset.range k, ((N + 1 - i : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod_bound hfac_sub_pos.le
        _ = (k : ℝ) ^ k *
              (((N + 1 - k).factorial : ℝ) *
                (∏ i ∈ Finset.range k, ((N + 1 - i : ℕ) : ℝ))) := by ring
        _ = (k : ℝ) ^ k * ((N + 1).factorial : ℝ) := by rw [hprod_real]
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hfac_pos]
    calc
      ((N + 1 - k).factorial : ℝ)
          = (((N + 1 - k).factorial : ℝ) * (N : ℝ) ^ k) * ((N : ℝ) ^ k)⁻¹ := by
            field_simp [pow_ne_zero k hN_pos.ne']
      _ ≤ ((k : ℝ) ^ k * ((N + 1).factorial : ℝ)) * ((N : ℝ) ^ k)⁻¹ :=
            mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr (pow_nonneg hN_pos.le k))
      _ = (k : ℝ) ^ k * ((N : ℝ) ^ k)⁻¹ * ((N + 1).factorial : ℝ) := by ring

/-- Proposition 3.1 (factorial form, `main_v1.tex:535, 558–563`):
$\sum_{m=0}^{\infty} m_{N+1+m}(g)^2
\le \frac{(N+1-k)!}{(N+1)!} \|\mathcal{A}^k g\|_{w_v^{-1}}^2$. -/
theorem tsum_tail_sq_hermiteMoment_le_factorial {N k : ℕ} (hk : k ≤ N + 1) {g : ℝ → ℝ}
    (hdiff : ∀ j < k, Differentiable ℝ (iterLadderOp j g))
    (hint₀ : ∀ m : ℕ, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp j g v * normProbHermite (N + 1 + m - j) v) volume)
    (hint₁ : ∀ m : ℕ, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp (j + 1) g v * normProbHermite (N + 1 + m - (j + 1)) v)
        volume)
    (htop : ∀ m : ℕ, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N + 1 + m - (j + 1)) v) atTop (𝓝 0))
    (hbot : ∀ m : ℕ, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N + 1 + m - (j + 1)) v) atBot (𝓝 0))
    (hAk_meas : AEStronglyMeasurable (iterLadderOp k g) volume)
    (hAk_int : Integrable (fun v ↦ iterLadderOp k g v ^ 2 * invGaussianWeight v) volume) :
    ∑' m : ℕ, hermiteMoment (N + 1 + m) g ^ 2 ≤
      ((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ) *
        weightedVelNormSq (iterLadderOp k g) := by
  have hc_nonneg : (0 : ℝ) ≤ ((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ) := by
    positivity
  have hsum_Ak : Summable (fun n : ℕ ↦ hermiteMoment n (iterLadderOp k g) ^ 2) :=
    summable_sq_hermiteMoment hAk_meas hAk_int
  have hshift : Summable (fun m : ℕ ↦ hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2) := by
    have h0 := (summable_nat_add_iff (N + 1 - k)).2 hsum_Ak
    simpa [Nat.add_comm] using h0
  have hterm : ∀ m : ℕ, hermiteMoment (N + 1 + m) g ^ 2 ≤
      (((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ)) *
        hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2 := by
    intro m
    have hkm : k ≤ N + 1 + m := le_trans hk (Nat.le_add_right _ _)
    have hid := hermiteMoment_eq_iterLadderOp hkm hdiff (hint₀ m) (hint₁ m) (htop m) (hbot m)
    have hsub : N + 1 + m - k = N + 1 - k + m := by omega
    rw [hid, mul_pow,
      Real.sq_sqrt (div_nonneg (hermiteNormConst_pos _).le (hermiteNormConst_pos _).le),
      hermiteNormConst_ratio_eq_factorial, hsub]
    have hratio := factorial_ratio_antitone hk (Nat.le_add_right (N + 1) m)
    rw [hsub] at hratio
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hsrhs : Summable (fun m : ℕ ↦
      (((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ)) *
        hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2) :=
    hshift.mul_left _
  have hslhs : Summable (fun m : ℕ ↦ hermiteMoment (N + 1 + m) g ^ 2) :=
    hsrhs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
  have htail_le : ∑' m : ℕ, hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2 ≤
      weightedVelNormSq (iterLadderOp k g) := by
    have hdecomp := hsum_Ak.sum_add_tsum_nat_add (N + 1 - k)
    have hdecomp' : (∑ i ∈ Finset.range (N + 1 - k), hermiteMoment i (iterLadderOp k g) ^ 2) +
        ∑' m : ℕ, hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2 =
        ∑' n : ℕ, hermiteMoment n (iterLadderOp k g) ^ 2 := by
      simpa [Nat.add_comm] using hdecomp
    have hfin_nonneg : 0 ≤ ∑ i ∈ Finset.range (N + 1 - k),
        hermiteMoment i (iterLadderOp k g) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      ∑' m : ℕ, hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2
          ≤ (∑ i ∈ Finset.range (N + 1 - k), hermiteMoment i (iterLadderOp k g) ^ 2) +
              ∑' m : ℕ, hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2 :=
            le_add_of_nonneg_left hfin_nonneg
      _ = ∑' n : ℕ, hermiteMoment n (iterLadderOp k g) ^ 2 := hdecomp'
      _ = weightedVelNormSq (iterLadderOp k g) := tsum_sq_hermiteMoment_eq hAk_meas hAk_int
  calc
    ∑' m : ℕ, hermiteMoment (N + 1 + m) g ^ 2
        ≤ ∑' m : ℕ, (((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ)) *
            hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2 :=
          hslhs.tsum_le_tsum hterm hsrhs
    _ = (((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ)) *
          ∑' m : ℕ, hermiteMoment (N + 1 - k + m) (iterLadderOp k g) ^ 2 := tsum_mul_left
    _ ≤ (((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ)) *
          weightedVelNormSq (iterLadderOp k g) :=
          mul_le_mul_of_nonneg_left htail_le hc_nonneg

/-- Proposition 3.1 (power-law form `eq:prop1`, `main_v1.tex:535`):
$\sum_{m=0}^{\infty} m_{N+1+m}(g)^2 \le k^k N^{-k} \|\mathcal{A}^k g\|_{w_v^{-1}}^2$. -/
theorem tsum_tail_sq_hermiteMoment_le_pow {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N + 1) {g : ℝ → ℝ}
    (hdiff : ∀ j < k, Differentiable ℝ (iterLadderOp j g))
    (hint₀ : ∀ m : ℕ, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp j g v * normProbHermite (N + 1 + m - j) v) volume)
    (hint₁ : ∀ m : ℕ, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp (j + 1) g v * normProbHermite (N + 1 + m - (j + 1)) v)
        volume)
    (htop : ∀ m : ℕ, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N + 1 + m - (j + 1)) v) atTop (𝓝 0))
    (hbot : ∀ m : ℕ, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N + 1 + m - (j + 1)) v) atBot (𝓝 0))
    (hAk_meas : AEStronglyMeasurable (iterLadderOp k g) volume)
    (hAk_int : Integrable (fun v ↦ iterLadderOp k g v ^ 2 * invGaussianWeight v) volume) :
    ∑' m : ℕ, hermiteMoment (N + 1 + m) g ^ 2 ≤
      (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) * weightedVelNormSq (iterLadderOp k g) := by
  calc
    ∑' m : ℕ, hermiteMoment (N + 1 + m) g ^ 2
        ≤ ((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ) *
            weightedVelNormSq (iterLadderOp k g) :=
          tsum_tail_sq_hermiteMoment_le_factorial hk hdiff hint₀ hint₁ htop hbot hAk_meas hAk_int
    _ ≤ (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) * weightedVelNormSq (iterLadderOp k g) :=
          mul_le_mul_of_nonneg_right (factorial_ratio_le_pow hN hk) (weightedVelNormSq_nonneg _)

/-- Corollary 3.2 (`col`, `main_v1.tex:566–571`):
$\sum_{m=0}^{\infty} \|m_{N+1+m} - \bar{m}_{N+1+m}\|_{L^2(s)}^2
\le k^k N^{-k} \int_s \|\mathcal{A}^k(f(x,\cdot) - \mu)\|_{w_v^{-1}}^2\,dx$. -/
theorem tsum_tail_spatial_moment_sq_le {s : Set ℝ} (hs : MeasurableSet s)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N + 1)
    {f : ℝ → ℝ → ℝ} {μ : ℝ → ℝ}
    (hf_mom_int : ∀ x ∈ s, ∀ m : ℕ,
      Integrable (fun v ↦ f x v * normProbHermite (N + 1 + m) v) volume)
    (hμ_mom_int : ∀ m : ℕ,
      Integrable (fun v ↦ μ v * normProbHermite (N + 1 + m) v) volume)
    (hdiff : ∀ x ∈ s, ∀ j < k, Differentiable ℝ (iterLadderOp j (fun v ↦ f x v - μ v)))
    (hint₀ : ∀ x ∈ s, ∀ m : ℕ, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
        normProbHermite (N + 1 + m - j) v) volume)
    (hint₁ : ∀ x ∈ s, ∀ m : ℕ, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp (j + 1) (fun u ↦ f x u - μ u) v *
        normProbHermite (N + 1 + m - (j + 1)) v) volume)
    (htop : ∀ x ∈ s, ∀ m : ℕ, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
        normProbHermite (N + 1 + m - (j + 1)) v) atTop (𝓝 0))
    (hbot : ∀ x ∈ s, ∀ m : ℕ, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
        normProbHermite (N + 1 + m - (j + 1)) v) atBot (𝓝 0))
    (hAk_meas : ∀ x ∈ s, AEStronglyMeasurable (iterLadderOp k (fun v ↦ f x v - μ v)) volume)
    (hAk_int : ∀ x ∈ s,
      Integrable (fun v ↦ iterLadderOp k (fun u ↦ f x u - μ u) v ^ 2 * invGaussianWeight v)
        volume)
    (h_int_sq : ∀ m : ℕ,
      IntegrableOn (fun x ↦ (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2) s)
    (h_int_rhs :
      IntegrableOn (fun x ↦ weightedVelNormSq (iterLadderOp k (fun v ↦ f x v - μ v))) s) :
    ∑' m : ℕ, ∫ x in s, (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2 ≤
      (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
        ∫ x in s, weightedVelNormSq (iterLadderOp k (fun v ↦ f x v - μ v)) := by
  have hmom_sub : ∀ x ∈ s, ∀ m : ℕ,
      hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ =
        hermiteMoment (N + 1 + m) (fun v ↦ f x v - μ v) := by
    intro x hx m
    rw [hermiteMoment_def, hermiteMoment_def, hermiteMoment_def,
      ← integral_sub (hf_mom_int x hx m) (hμ_mom_int m)]
    congr 1 with v
    ring
  have hsumm_x : ∀ x ∈ s, Summable (fun m : ℕ ↦
      (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2) := by
    intro x hx
    simp_rw [hmom_sub x hx]
    have hsum_Ak := summable_sq_hermiteMoment (hAk_meas x hx) (hAk_int x hx)
    have hshift0 := (summable_nat_add_iff (N + 1 - k)).2 hsum_Ak
    have hshift : Summable (fun m : ℕ ↦
        (((N + 1 - k).factorial : ℝ) / ((N + 1).factorial : ℝ)) *
          hermiteMoment (N + 1 - k + m) (iterLadderOp k (fun v ↦ f x v - μ v)) ^ 2) := by
      have h1 : Summable (fun m : ℕ ↦
          hermiteMoment (N + 1 - k + m) (iterLadderOp k (fun v ↦ f x v - μ v)) ^ 2) := by
        simpa [Nat.add_comm] using hshift0
      exact h1.mul_left _
    refine hshift.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    have hkm : k ≤ N + 1 + m := le_trans hk (Nat.le_add_right _ _)
    have hid := hermiteMoment_eq_iterLadderOp hkm (hdiff x hx) (hint₀ x hx m) (hint₁ x hx m)
      (htop x hx m) (hbot x hx m)
    have hsub : N + 1 + m - k = N + 1 - k + m := by omega
    rw [hid, mul_pow,
      Real.sq_sqrt (div_nonneg (hermiteNormConst_pos _).le (hermiteNormConst_pos _).le),
      hermiteNormConst_ratio_eq_factorial, hsub]
    have hratio := factorial_ratio_antitone hk (Nat.le_add_right (N + 1) m)
    rw [hsub] at hratio
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hpt : ∀ x ∈ s,
      ∑' m : ℕ, (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2 ≤
        (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
          weightedVelNormSq (iterLadderOp k (fun v ↦ f x v - μ v)) := by
    intro x hx
    simp_rw [hmom_sub x hx]
    exact tsum_tail_sq_hermiteMoment_le_pow hN hk (hdiff x hx) (hint₀ x hx) (hint₁ x hx)
      (htop x hx) (hbot x hx) (hAk_meas x hx) (hAk_int x hx)
  have hfin_bound : ∀ F : Finset ℕ,
      ∑ m ∈ F, ∫ x in s, (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2 ≤
        (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
          ∫ x in s, weightedVelNormSq (iterLadderOp k (fun v ↦ f x v - μ v)) := by
    intro F
    rw [← integral_finset_sum F _ (fun m _ ↦ h_int_sq m)]
    have hfin_le : ∀ x ∈ s,
        ∑ m ∈ F, (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2 ≤
          (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
            weightedVelNormSq (iterLadderOp k (fun v ↦ f x v - μ v)) := fun x hx ↦
      le_trans (Summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _) (hsumm_x x hx)) (hpt x hx)
    calc
      ∫ x in s, ∑ m ∈ F, (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2
          ≤ ∫ x in s, (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
              weightedVelNormSq (iterLadderOp k (fun v ↦ f x v - μ v)) :=
            integral_mono_ae
              (integrable_finset_sum F _ fun m _ ↦ h_int_sq m)
              (h_int_rhs.const_mul _)
              ((ae_restrict_mem hs).mono hfin_le)
      _ = (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
            ∫ x in s, weightedVelNormSq (iterLadderOp k (fun v ↦ f x v - μ v)) :=
            integral_const_mul _ _
  have hsum_int : Summable (fun m : ℕ ↦
      ∫ x in s, (hermiteMoment (N + 1 + m) (f x) - hermiteMoment (N + 1 + m) μ) ^ 2) :=
    summable_of_sum_le (fun m ↦ setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _) hfin_bound
  exact hsum_int.tsum_le_of_sum_le hfin_bound

private lemma factorial_ratio_le_pow_self {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    ((N - k).factorial : ℝ) / (N.factorial : ℝ) ≤ (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [div_self (by positivity : (N.factorial : ℝ) ≠ 0)]
  · have hprod_nat : ∀ j ≤ N,
        (N - j).factorial * (∏ i ∈ Finset.range j, (N - i)) = N.factorial := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : (N - (j + 1)).factorial * (N - j) = (N - j).factorial := by
          have : N - j = (N - (j + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
          ring
        calc
          (N - (j + 1)).factorial * (∏ i ∈ Finset.range (j + 1), (N - i))
              = ((N - (j + 1)).factorial * (N - j)) * (∏ i ∈ Finset.range j, (N - i)) := by
                rw [Finset.prod_range_succ]; ring
          _ = (N - j).factorial * (∏ i ∈ Finset.range j, (N - i)) := by rw [hstep]
          _ = N.factorial := ih (Nat.le_of_succ_le hj)
    have hprod_real :
        ((N - k).factorial : ℝ) * (∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ)) =
          (N.factorial : ℝ) := by
      exact_mod_cast hprod_nat k hk
    have hterm_bound : ∀ i ∈ Finset.range k, (N : ℝ) ≤ (k : ℝ) * ((N - i : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hnat : N ≤ k * (N - i) := by
        rcases Nat.eq_or_lt_of_le hk_pos with hk1 | hk2
        · subst hk1; omega
        · have hi_le : i ≤ N := by omega
          zify [hi_le] at hN hk hi hk2 ⊢
          nlinarith
      exact_mod_cast hnat
    have hprod_bound : (N : ℝ) ^ k ≤
        (k : ℝ) ^ k * (∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ)) := by
      suffices h : ∀ j ≤ k, (N : ℝ) ^ j ≤
          (k : ℝ) ^ j * (∏ i ∈ Finset.range j, ((N - i : ℕ) : ℝ)) from h k le_rfl
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, Finset.prod_range_succ]
        have hstep := hterm_bound j (Finset.mem_range.mpr (Nat.lt_of_succ_le hj))
        have hih := ih (Nat.le_of_succ_le hj)
        calc
          (N : ℝ) ^ j * (N : ℝ)
              ≤ ((k : ℝ) ^ j * (∏ i ∈ Finset.range j, ((N - i : ℕ) : ℝ))) *
                  ((k : ℝ) * ((N - j : ℕ) : ℝ)) :=
                mul_le_mul hih hstep (Nat.cast_nonneg N) (by positivity)
          _ = (k : ℝ) ^ j * (k : ℝ) *
                ((∏ i ∈ Finset.range j, ((N - i : ℕ) : ℝ)) * ((N - j : ℕ) : ℝ)) := by ring
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hfac_sub_pos : (0 : ℝ) < ((N - k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (N - k))
    have hmain : ((N - k).factorial : ℝ) * (N : ℝ) ^ k ≤ (k : ℝ) ^ k * (N.factorial : ℝ) := by
      calc
        ((N - k).factorial : ℝ) * (N : ℝ) ^ k
            ≤ ((N - k).factorial : ℝ) *
                ((k : ℝ) ^ k * (∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod_bound hfac_sub_pos.le
        _ = (k : ℝ) ^ k *
              (((N - k).factorial : ℝ) * (∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ))) := by ring
        _ = (k : ℝ) ^ k * (N.factorial : ℝ) := by rw [hprod_real]
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hfac_pos]
    calc
      ((N - k).factorial : ℝ)
          = (((N - k).factorial : ℝ) * (N : ℝ) ^ k) * ((N : ℝ) ^ k)⁻¹ := by
            field_simp [pow_ne_zero k hN_pos.ne']
      _ ≤ ((k : ℝ) ^ k * (N.factorial : ℝ)) * ((N : ℝ) ^ k)⁻¹ :=
            mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr (pow_nonneg hN_pos.le k))
      _ = (k : ℝ) ^ k * ((N : ℝ) ^ k)⁻¹ * (N.factorial : ℝ) := by ring

/-- Single-mode factorial decay bound for the $N$-th Hermite moment (`main_v1.tex:555, 675`):
$m_N(g)^2 \le \frac{(N-k)!}{N!} \|\mathcal{A}^k g\|_{w_v^{-1}}^2$. -/
theorem hermiteMoment_sq_le_factorial {N k : ℕ} (hk : k ≤ N) {g : ℝ → ℝ}
    (hdiff : ∀ j < k, Differentiable ℝ (iterLadderOp j g))
    (hint₀ : ∀ j < k,
      Integrable (fun v ↦ iterLadderOp j g v * normProbHermite (N - j) v) volume)
    (hint₁ : ∀ j < k,
      Integrable (fun v ↦ iterLadderOp (j + 1) g v * normProbHermite (N - (j + 1)) v) volume)
    (htop : ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N - (j + 1)) v) atTop (𝓝 0))
    (hbot : ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N - (j + 1)) v) atBot (𝓝 0))
    (hAk_meas : AEStronglyMeasurable (iterLadderOp k g) volume)
    (hAk_int : Integrable (fun v ↦ iterLadderOp k g v ^ 2 * invGaussianWeight v) volume) :
    hermiteMoment N g ^ 2 ≤
      ((N - k).factorial : ℝ) / (N.factorial : ℝ) * weightedVelNormSq (iterLadderOp k g) := by
  have hid := hermiteMoment_eq_iterLadderOp hk hdiff hint₀ hint₁ htop hbot
  have hsum_Ak : Summable (fun n : ℕ ↦ hermiteMoment n (iterLadderOp k g) ^ 2) :=
    summable_sq_hermiteMoment hAk_meas hAk_int
  have hle_tsum : hermiteMoment (N - k) (iterLadderOp k g) ^ 2 ≤
      weightedVelNormSq (iterLadderOp k g) := by
    rw [← tsum_sq_hermiteMoment_eq hAk_meas hAk_int]
    exact hsum_Ak.le_tsum (N - k) (fun _ _ ↦ sq_nonneg _)
  rw [hid, mul_pow,
    Real.sq_sqrt (div_nonneg (hermiteNormConst_pos _).le (hermiteNormConst_pos _).le),
    hermiteNormConst_ratio_eq_factorial]
  exact mul_le_mul_of_nonneg_left hle_tsum (by positivity)

/-- Single-mode power-law decay bound for the $N$-th Hermite moment (`main_v1.tex:535, 675`):
$m_N(g)^2 \le k^k N^{-k} \|\mathcal{A}^k g\|_{w_v^{-1}}^2$. -/
theorem hermiteMoment_sq_le_pow {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) {g : ℝ → ℝ}
    (hdiff : ∀ j < k, Differentiable ℝ (iterLadderOp j g))
    (hint₀ : ∀ j < k,
      Integrable (fun v ↦ iterLadderOp j g v * normProbHermite (N - j) v) volume)
    (hint₁ : ∀ j < k,
      Integrable (fun v ↦ iterLadderOp (j + 1) g v * normProbHermite (N - (j + 1)) v) volume)
    (htop : ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N - (j + 1)) v) atTop (𝓝 0))
    (hbot : ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (N - (j + 1)) v) atBot (𝓝 0))
    (hAk_meas : AEStronglyMeasurable (iterLadderOp k g) volume)
    (hAk_int : Integrable (fun v ↦ iterLadderOp k g v ^ 2 * invGaussianWeight v) volume) :
    hermiteMoment N g ^ 2 ≤
      (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) * weightedVelNormSq (iterLadderOp k g) := by
  calc
    hermiteMoment N g ^ 2
        ≤ ((N - k).factorial : ℝ) / (N.factorial : ℝ) * weightedVelNormSq (iterLadderOp k g) :=
          hermiteMoment_sq_le_factorial hk hdiff hint₀ hint₁ htop hbot hAk_meas hAk_int
    _ ≤ (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) * weightedVelNormSq (iterLadderOp k g) :=
          mul_le_mul_of_nonneg_right (factorial_ratio_le_pow_self hN hk)
            (weightedVelNormSq_nonneg _)

/-! ### 2. Truncated Kinetic Reconstruction $f_N$ -/

/-- Truncated kinetic reconstruction
$f_N(x,v) = \mu(v) + \sum_{n=0}^{N} (m_n^N(x) - \bar{m}_n(x)) \mathcal{H}_n(v)$
(`eq:fN near-equi`, `main_v1.tex:578`). -/
noncomputable def truncatedDist (N : ℕ) (μ : ℝ → ℝ) (mN mbar : ℕ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  μ v + ∑ n ∈ Finset.range (N + 1), (mN n x - mbar n x) * hermiteBasisFn n v

lemma truncatedDist_def (N : ℕ) (μ : ℝ → ℝ) (mN mbar : ℕ → ℝ → ℝ) (x v : ℝ) :
    truncatedDist N μ mN mbar x v =
      μ v + ∑ n ∈ Finset.range (N + 1), (mN n x - mbar n x) * hermiteBasisFn n v := by
  unfold truncatedDist; rfl

private lemma integral_sq_sum_hermiteBasisFn_le (N : ℕ) (c : ℕ → ℝ) :
    ∫ v : ℝ, (∑ n ∈ Finset.range (N + 1), c n * hermiteBasisFn n v) ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1), c n ^ 2 := by
  have hpoint : ∀ v : ℝ, (∑ n ∈ Finset.range (N + 1), c n * hermiteBasisFn n v) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (c i * c j) * (normProbHermite i v * normProbHermite j v * Real.exp (-(v ^ 2 / 2))) := by
    intro v
    have hfac : ∑ n ∈ Finset.range (N + 1), c n * hermiteBasisFn n v =
        (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) * Real.exp (-(v ^ 2 / 2)) := by
      simp_rw [hermiteBasisFn_def, ← mul_assoc]
      rw [← Finset.sum_mul]
    have hexp_le : Real.exp (-(v ^ 2 / 2)) ^ 2 ≤ Real.exp (-(v ^ 2 / 2)) := by
      rw [sq]
      have hneg : -(v ^ 2 / 2) ≤ 0 := by
        have : 0 ≤ v ^ 2 / 2 := by positivity
        linarith
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hneg)
    have hdouble : (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) ^ 2 *
        Real.exp (-(v ^ 2 / 2)) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (c i * c j) * (normProbHermite i v * normProbHermite j v * Real.exp (-(v ^ 2 / 2))) := by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfac, mul_pow, ← hdouble]
    exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
  let P : Polynomial ℝ := (∑ n ∈ Finset.range (N + 1),
    Polynomial.C (c n * (Real.sqrt (hermiteNormConst n))⁻¹) *
      Polynomial.map (algebraMap ℤ ℝ) (Polynomial.hermite n)) ^ 2
  have hint_lhs : Integrable (fun v : ℝ ↦
      (∑ n ∈ Finset.range (N + 1), c n * hermiteBasisFn n v) ^ 2) volume := by
    have hrew : (fun v : ℝ ↦ (∑ n ∈ Finset.range (N + 1), c n * hermiteBasisFn n v) ^ 2) =
        fun v : ℝ ↦ (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) ^ 2 *
          (Real.exp (-(v ^ 2 / 2)) * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      have hfac : ∑ n ∈ Finset.range (N + 1), c n * hermiteBasisFn n v =
          (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) * Real.exp (-(v ^ 2 / 2)) := by
        simp_rw [hermiteBasisFn_def, ← mul_assoc]
        rw [← Finset.sum_mul]
      rw [hfac]
      ring
    rw [hrew]
    refine (integrable_eval_mul_exp_neg_half_sq P).mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact ((continuous_sum_range (N + 1) (fun n v ↦ c n * normProbHermite n v) fun n _ ↦
          continuous_const.mul (differentiable_normProbHermite n).continuous).pow
          2).aestronglyMeasurable
      · fun_prop
    · filter_upwards with v
      rw [Real.norm_of_nonneg (by positivity)]
      have hP_eval : Polynomial.eval v P =
          (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) ^ 2 := by
        dsimp only [P]
        rw [Polynomial.eval_pow, ← Polynomial.coe_evalRingHom, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def,
          normProbHermite_def, probHermite_def]
        ring
      rw [hP_eval]
      have hneg : -(v ^ 2 / 2) ≤ 0 := by
        have : 0 ≤ v ^ 2 / 2 := by positivity
        linarith
      have hle1 : Real.exp (-(v ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
      calc
        (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) ^ 2 *
            (Real.exp (-(v ^ 2 / 2)) * Real.exp (-(v ^ 2 / 2)))
            = (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) ^ 2 *
                Real.exp (-(v ^ 2 / 2)) * Real.exp (-(v ^ 2 / 2)) := by ring
        _ ≤ (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) ^ 2 *
              Real.exp (-(v ^ 2 / 2)) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (∑ n ∈ Finset.range (N + 1), c n * normProbHermite n v) ^ 2 *
              Real.exp (-(v ^ 2 / 2)) := mul_one _
  have hint_rhs : Integrable (fun v : ℝ ↦
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (c i * c j) * (normProbHermite i v * normProbHermite j v * Real.exp (-(v ^ 2 / 2))))
      volume :=
    integrable_finset_sum (Finset.range (N + 1)) _ fun i _ ↦
      integrable_finset_sum (Finset.range (N + 1)) _ fun j _ ↦
        (integrable_normProbHermite_mul_gaussian i j).const_mul _
  calc
    ∫ v : ℝ, (∑ n ∈ Finset.range (N + 1), c n * hermiteBasisFn n v) ^ 2
        ≤ ∫ v : ℝ, ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (c i * c j) *
              (normProbHermite i v * normProbHermite j v * Real.exp (-(v ^ 2 / 2))) :=
          integral_mono hint_lhs hint_rhs hpoint
    _ = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (c i * c j) * (if i = j then 1 else 0) := by
          rw [integral_finset_sum (Finset.range (N + 1)) _ fun i _ ↦
            integrable_finset_sum (Finset.range (N + 1)) _ fun j _ ↦
              (integrable_normProbHermite_mul_gaussian i j).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finset_sum (Finset.range (N + 1)) _ fun j _ ↦
            (integrable_normProbHermite_mul_gaussian i j).const_mul _]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_normProbHermite_mul_gaussian]
    _ = ∑ n ∈ Finset.range (N + 1), c n ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [hi, sq]

/-- $L^2$ perturbation bound for the truncated kinetic reconstruction $f_N$
(`eq:f_N L^2 bound`, `main_v1.tex:582`):
$\frac{1}{2}\|f_N - \mu\|_{L^2(s \times \mathbb{R})}^2
\le \frac{1}{2}\sum_{n=0}^{N} \|m_n^N - \bar{m}_n\|_{L^2(s)}^2$. -/
theorem truncatedDist_l2_bound {s : Set ℝ} (hs : MeasurableSet s)
    (N : ℕ) (μ : ℝ → ℝ) (mN mbar : ℕ → ℝ → ℝ)
    (h_int_lhs : IntegrableOn (fun x ↦ ∫ v : ℝ, (truncatedDist N μ mN mbar x v - μ v) ^ 2) s)
    (h_int_rhs : ∀ n ∈ Finset.range (N + 1), IntegrableOn (fun x ↦ (mN n x - mbar n x) ^ 2) s) :
    1 / 2 * ∫ x in s, ∫ v : ℝ, (truncatedDist N μ mN mbar x v - μ v) ^ 2 ≤
      1 / 2 * ∑ n ∈ Finset.range (N + 1), ∫ x in s, (mN n x - mbar n x) ^ 2 := by
  have hpt : ∀ x ∈ s,
      (∫ v : ℝ, (truncatedDist N μ mN mbar x v - μ v) ^ 2) ≤
        ∑ n ∈ Finset.range (N + 1), (mN n x - mbar n x) ^ 2 := by
    intro x _
    have hdiff : (fun v : ℝ ↦ (truncatedDist N μ mN mbar x v - μ v) ^ 2) =
        fun v : ℝ ↦
          (∑ n ∈ Finset.range (N + 1), (mN n x - mbar n x) * hermiteBasisFn n v) ^ 2 := by
      ext v
      simp [truncatedDist_def]
    rw [hdiff]
    exact integral_sq_sum_hermiteBasisFn_le N (fun n ↦ mN n x - mbar n x)
  have hint_sum : IntegrableOn (fun x ↦ ∑ n ∈ Finset.range (N + 1), (mN n x - mbar n x) ^ 2) s :=
    integrable_finset_sum (Finset.range (N + 1)) _ h_int_rhs
  have hint_le : ∫ x in s, ∫ v : ℝ, (truncatedDist N μ mN mbar x v - μ v) ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1), ∫ x in s, (mN n x - mbar n x) ^ 2 := by
    calc
      ∫ x in s, ∫ v : ℝ, (truncatedDist N μ mN mbar x v - μ v) ^ 2
          ≤ ∫ x in s, ∑ n ∈ Finset.range (N + 1), (mN n x - mbar n x) ^ 2 :=
            integral_mono_ae h_int_lhs hint_sum ((ae_restrict_mem hs).mono hpt)
      _ = ∑ n ∈ Finset.range (N + 1), ∫ x in s, (mN n x - mbar n x) ^ 2 :=
            integral_finset_sum (Finset.range (N + 1)) _ h_int_rhs
  exact mul_le_mul_of_nonneg_left hint_le (by norm_num)

/-- Kinetic PDE identity for the truncated reconstruction $f_N$ around a spatially homogeneous
equilibrium (`eq:truncated kinetic eqn`, `main_v1.tex:588–601`):
$\partial_t f_N + v \partial_x f_N + (E_N + H)\partial_v
\bigl(\sum_{n=0}^{N-1} m_n^N \mathcal{H}_n\bigr)
= \sqrt{N+1}\,\partial_x m_N^N\,\mathcal{H}_{N+1}$. -/
theorem truncatedDist_pde_identity {N : ℕ}
    {μ : ℝ → ℝ} {mbar : ℕ → ℝ} {mN : ℕ → ℝ → ℝ → ℝ} {EN H t x v : ℝ}
    (ht : ∀ n ∈ Finset.range (N + 1), DifferentiableAt ℝ (fun t' ↦ mN n t' x) t)
    (hx : ∀ n ∈ Finset.range (N + 1), DifferentiableAt ℝ (mN n t) x)
    (hmom : ∀ n ∈ Finset.range (N + 1),
      deriv (fun t' ↦ mN n t' x) t + Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x +
        (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) =
        (EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x) :
    deriv (fun t' ↦ truncatedDist N μ (fun n y ↦ mN n t' y) (fun n _ ↦ mbar n) x v) t +
      v * deriv (fun x' ↦ truncatedDist N μ (fun n y ↦ mN n t y) (fun n _ ↦ mbar n) x' v) x +
      (EN + H) * deriv (fun v' ↦ ∑ n ∈ Finset.range N, mN n t x * hermiteBasisFn n v') v =
      Real.sqrt ((N : ℝ) + 1) * deriv (mN N t) x * hermiteBasisFn (N + 1) v := by
  have hdt : deriv (fun t' ↦ truncatedDist N μ (fun n y ↦ mN n t' y) (fun n _ ↦ mbar n) x v) t =
      ∑ n ∈ Finset.range (N + 1), deriv (fun t' ↦ mN n t' x) t * hermiteBasisFn n v := by
    have hfn : (fun t' ↦ truncatedDist N μ (fun n y ↦ mN n t' y) (fun n _ ↦ mbar n) x v) =
        fun t' ↦
          μ v + ∑ n ∈ Finset.range (N + 1), (mN n t' x - mbar n) * hermiteBasisFn n v := by
      ext t'; exact truncatedDist_def _ _ _ _ _ _
    rw [hfn]
    have hd : HasDerivAt
        (fun t' ↦ μ v + ∑ n ∈ Finset.range (N + 1), (mN n t' x - mbar n) * hermiteBasisFn n v)
        (0 + ∑ n ∈ Finset.range (N + 1), deriv (fun t' ↦ mN n t' x) t * hermiteBasisFn n v) t :=
      (hasDerivAt_const t (μ v)).add (HasDerivAt.fun_sum fun n hn ↦
        (((ht n hn).hasDerivAt.sub_const (mbar n)).mul_const (hermiteBasisFn n v)))
    simpa using hd.deriv
  have hdx : deriv (fun x' ↦ truncatedDist N μ (fun n y ↦ mN n t y) (fun n _ ↦ mbar n) x' v) x =
      ∑ n ∈ Finset.range (N + 1), deriv (mN n t) x * hermiteBasisFn n v := by
    have hfn : (fun x' ↦ truncatedDist N μ (fun n y ↦ mN n t y) (fun n _ ↦ mbar n) x' v) =
        fun x' ↦
          μ v + ∑ n ∈ Finset.range (N + 1), (mN n t x' - mbar n) * hermiteBasisFn n v := by
      ext x'; exact truncatedDist_def _ _ _ _ _ _
    rw [hfn]
    have hd : HasDerivAt
        (fun x' ↦ μ v + ∑ n ∈ Finset.range (N + 1), (mN n t x' - mbar n) * hermiteBasisFn n v)
        (0 + ∑ n ∈ Finset.range (N + 1), deriv (mN n t) x * hermiteBasisFn n v) x :=
      (hasDerivAt_const x (μ v)).add (HasDerivAt.fun_sum fun n hn ↦
        (((hx n hn).hasDerivAt.sub_const (mbar n)).mul_const (hermiteBasisFn n v)))
    simpa using hd.deriv
  have hdv : deriv (fun v' ↦ ∑ n ∈ Finset.range N, mN n t x * hermiteBasisFn n v') v =
      ∑ n ∈ Finset.range N, mN n t x * (-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v) := by
    have hd : HasDerivAt (fun v' ↦ ∑ n ∈ Finset.range N, mN n t x * hermiteBasisFn n v')
        (∑ n ∈ Finset.range N,
          mN n t x * (-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v)) v :=
      HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_hermiteBasisFn n v).const_mul (mN n t x)
    exact hd.deriv
  have hshift1 :
      ∑ n ∈ Finset.range (N + 1),
        Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x * hermiteBasisFn n v =
      ∑ n ∈ Finset.range N,
        deriv (mN n t) x * Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hshift2 :
      ∑ n ∈ Finset.range (N + 1),
        (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) *
          hermiteBasisFn n v =
        ∑ n ∈ Finset.range (N + 1),
          deriv (mN n t) x * Real.sqrt (n : ℝ) * hermiteBasisFn (n - 1) v := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero, Nat.cast_zero, Real.sqrt_zero,
      mul_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    simp only [hn, ↓reduceIte]
    ring
  have hshift3 :
      (EN + H) * ∑ n ∈ Finset.range N,
        mN n t x * (-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v) =
        ∑ n ∈ Finset.range (N + 1),
          -(EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x * hermiteBasisFn n v := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hv_split : v * ∑ n ∈ Finset.range (N + 1), deriv (mN n t) x * hermiteBasisFn n v =
      (∑ n ∈ Finset.range N,
          deriv (mN n t) x * Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v) +
        Real.sqrt ((N : ℝ) + 1) * deriv (mN N t) x * hermiteBasisFn (N + 1) v +
        ∑ n ∈ Finset.range (N + 1),
          deriv (mN n t) x * Real.sqrt (n : ℝ) * hermiteBasisFn (n - 1) v := by
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.range (N + 1),
        v * (deriv (mN n t) x * hermiteBasisFn n v) =
          deriv (mN n t) x * Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v +
            deriv (mN n t) x * Real.sqrt (n : ℝ) * hermiteBasisFn (n - 1) v := by
      intro n _
      calc
        v * (deriv (mN n t) x * hermiteBasisFn n v)
            = deriv (mN n t) x * (v * hermiteBasisFn n v) := by ring
        _ = deriv (mN n t) x * (Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v +
              Real.sqrt (n : ℝ) * hermiteBasisFn (n - 1) v) := by rw [mul_hermiteBasisFn]
        _ = deriv (mN n t) x * Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v +
              deriv (mN n t) x * Real.sqrt (n : ℝ) * hermiteBasisFn (n - 1) v := by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ]
    ring
  rw [hdt, hdx, hdv, hv_split, ← hshift1, ← hshift2, hshift3]
  have hcomb :
      (∑ n ∈ Finset.range (N + 1), deriv (fun t' ↦ mN n t' x) t * hermiteBasisFn n v) +
        ((∑ n ∈ Finset.range (N + 1),
            Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x * hermiteBasisFn n v) +
          Real.sqrt ((N : ℝ) + 1) * deriv (mN N t) x * hermiteBasisFn (N + 1) v +
          ∑ n ∈ Finset.range (N + 1),
            (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) *
              hermiteBasisFn n v) +
        (∑ n ∈ Finset.range (N + 1),
          -(EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x * hermiteBasisFn n v) =
      (∑ n ∈ Finset.range (N + 1),
        (deriv (fun t' ↦ mN n t' x) t + Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x +
          (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) -
          (EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x) * hermiteBasisFn n v) +
        Real.sqrt ((N : ℝ) + 1) * deriv (mN N t) x * hermiteBasisFn (N + 1) v := by
    have hsum_eq :
        (∑ n ∈ Finset.range (N + 1), deriv (fun t' ↦ mN n t' x) t * hermiteBasisFn n v) +
          (∑ n ∈ Finset.range (N + 1),
            Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x * hermiteBasisFn n v) +
          (∑ n ∈ Finset.range (N + 1),
            (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) *
              hermiteBasisFn n v) +
          (∑ n ∈ Finset.range (N + 1),
            -(EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x * hermiteBasisFn n v) =
        ∑ n ∈ Finset.range (N + 1),
          (deriv (fun t' ↦ mN n t' x) t + Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x +
            (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) -
            (EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x) * hermiteBasisFn n v := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    calc
      (∑ n ∈ Finset.range (N + 1), deriv (fun t' ↦ mN n t' x) t * hermiteBasisFn n v) +
          ((∑ n ∈ Finset.range (N + 1),
              Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x * hermiteBasisFn n v) +
            Real.sqrt ((N : ℝ) + 1) * deriv (mN N t) x * hermiteBasisFn (N + 1) v +
            ∑ n ∈ Finset.range (N + 1),
              (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) *
                hermiteBasisFn n v) +
          (∑ n ∈ Finset.range (N + 1),
            -(EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x * hermiteBasisFn n v)
          = ((∑ n ∈ Finset.range (N + 1), deriv (fun t' ↦ mN n t' x) t * hermiteBasisFn n v) +
              (∑ n ∈ Finset.range (N + 1),
                Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x * hermiteBasisFn n v) +
              (∑ n ∈ Finset.range (N + 1),
                (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) *
                  hermiteBasisFn n v) +
              (∑ n ∈ Finset.range (N + 1),
                -(EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x * hermiteBasisFn n v)) +
              Real.sqrt ((N : ℝ) + 1) * deriv (mN N t) x * hermiteBasisFn (N + 1) v := by ring
      _ = (∑ n ∈ Finset.range (N + 1),
            (deriv (fun t' ↦ mN n t' x) t + Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x +
              (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) -
              (EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x) * hermiteBasisFn n v) +
            Real.sqrt ((N : ℝ) + 1) * deriv (mN N t) x * hermiteBasisFn (N + 1) v := by
          rw [hsum_eq]
  rw [hcomb]
  have hzero : ∑ n ∈ Finset.range (N + 1),
      (deriv (fun t' ↦ mN n t' x) t + Real.sqrt (n : ℝ) * deriv (mN (n - 1) t) x +
        (if n < N then Real.sqrt ((n : ℝ) + 1) * deriv (mN (n + 1) t) x else 0) -
        (EN + H) * Real.sqrt (n : ℝ) * mN (n - 1) t x) * hermiteBasisFn n v = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [hmom n hn]
    ring
  rw [hzero, zero_add]

/-- Exact Hermite moment projection of the truncated kinetic reconstruction $f_N$
(`eq:fN near-equi`, `main_v1.tex:578`): for any $m \le N$, if $\bar{m}_m(x) = m_m(\mu)$, then
$m_m(f_N(x, \cdot)) = m_m^N(x)$. -/
theorem hermiteMoment_truncatedDist_eq {N m : ℕ} (hm : m ≤ N)
    {μ : ℝ → ℝ} {mN mbar : ℕ → ℝ → ℝ} {x : ℝ}
    (hμ_int : Integrable (fun v ↦ μ v * normProbHermite m v) volume)
    (hmbar : mbar m x = hermiteMoment m μ) :
    hermiteMoment m (truncatedDist N μ mN mbar x) = mN m x := by
  have hint_term : ∀ n : ℕ,
      Integrable (fun v ↦ ((mN n x - mbar n x) * hermiteBasisFn n v) * normProbHermite m v)
        volume := by
    intro n
    have hrew : (fun v : ℝ ↦ ((mN n x - mbar n x) * hermiteBasisFn n v) * normProbHermite m v) =
        fun v : ℝ ↦ (mN n x - mbar n x) *
          (normProbHermite n v * normProbHermite m v * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      rw [hermiteBasisFn_def]
      ring
    rw [hrew]
    exact (integrable_normProbHermite_mul_gaussian n m).const_mul _
  have hsum_int : Integrable (fun v ↦
      ∑ n ∈ Finset.range (N + 1),
        ((mN n x - mbar n x) * hermiteBasisFn n v) * normProbHermite m v) volume :=
    integrable_finset_sum (Finset.range (N + 1)) _ fun n _ ↦ hint_term n
  have hrew : (fun v : ℝ ↦ truncatedDist N μ mN mbar x v * normProbHermite m v) =
      fun v : ℝ ↦ μ v * normProbHermite m v +
        ∑ n ∈ Finset.range (N + 1),
          ((mN n x - mbar n x) * hermiteBasisFn n v) * normProbHermite m v := by
    ext v
    rw [truncatedDist_def, add_mul, Finset.sum_mul]
  rw [hermiteMoment_def, hrew, integral_add hμ_int hsum_int,
    integral_finset_sum (Finset.range (N + 1)) _ fun n _ ↦ hint_term n]
  have hterm_eq : ∀ n : ℕ,
      (∫ v : ℝ, ((mN n x - mbar n x) * hermiteBasisFn n v) * normProbHermite m v) =
        if n = m then mN m x - mbar m x else 0 := by
    intro n
    have hrew_n : (fun v : ℝ ↦ ((mN n x - mbar n x) * hermiteBasisFn n v) * normProbHermite m v) =
        fun v : ℝ ↦ (mN n x - mbar n x) *
          (normProbHermite n v * normProbHermite m v * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      rw [hermiteBasisFn_def]
      ring
    rw [hrew_n, integral_const_mul, integral_normProbHermite_mul_gaussian]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm_eq]
  have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  rw [Finset.sum_ite_eq']
  simp only [hm_mem, ↓reduceIte, ← hermiteMoment_def, hmbar]
  ring

/-- Macroscopic mass density of the truncated reconstruction $f_N$
(`eq:optim constraint`, `eq:truncated kinetic eqn`, `main_v1.tex:501, 605`):
if $\bar{m}_0(x) = m_0(\mu)$, then $\rho_N(x) = \int_{\mathbb{R}} f_N(x, v)\,dv =
  (2\pi)^{1/4} m_0^N(x)$. -/
theorem macroDensity_truncatedDist_eq (N : ℕ)
    {μ : ℝ → ℝ} {mN mbar : ℕ → ℝ → ℝ} {x : ℝ}
    (hμ_int : Integrable μ volume)
    (hmbar0 : mbar 0 x = hermiteMoment 0 μ) :
    macroDensity (truncatedDist N μ mN mbar x) =
      (2 * Real.pi) ^ ((1 : ℝ) / 4) * mN 0 x := by
  have hnorm0 : ∀ v : ℝ, normProbHermite 0 v = (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ := by
    intro v
    rw [normProbHermite_def, probHermite_zero, hermiteNormConst_def]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
  have hμ0_int : Integrable (fun v ↦ μ v * normProbHermite 0 v) volume := by
    have hrew : (fun v ↦ μ v * normProbHermite 0 v) =
        fun v ↦ μ v * (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ := by
      ext v; rw [hnorm0]
    rw [hrew]
    exact hμ_int.mul_const _
  have hm0 := hermiteMoment_truncatedDist_eq (mN := mN) (Nat.zero_le N) hμ0_int hmbar0
  rw [hermiteMoment_zero_eq_mass] at hm0
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi4 : Real.sqrt (Real.sqrt (2 * Real.pi)) = (2 * Real.pi) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h2pi_nonneg]
    norm_num
  have hsqrt_ne : Real.sqrt (Real.sqrt (2 * Real.pi)) ≠ 0 := by positivity
  calc
    macroDensity (truncatedDist N μ mN mbar x)
        = Real.sqrt (Real.sqrt (2 * Real.pi)) *
            ((Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ *
              macroDensity (truncatedDist N μ mN mbar x)) := by
          field_simp [hsqrt_ne]
    _ = Real.sqrt (Real.sqrt (2 * Real.pi)) * mN 0 x := by rw [hm0]
    _ = (2 * Real.pi) ^ ((1 : ℝ) / 4) * mN 0 x := by rw [hpi4]

end Papers.arxiv_2508_18412
