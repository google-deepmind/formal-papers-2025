module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.MarkovDefs

import PaperLib.InformationTheory.Entropy.MarkovChain
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Bucket Entropy Lemma, Bucket Repairs, and Impossibility of Almost-Sure Finite-State Tracking

Formalizes Lemma 1, counterexamples and sharp repairs for bucket probabilities
and bucket-shift bounds (`appendix.tex:454-460, 476`), and the disproof of the literal almost-sure
hypothesis in Theorem 2 (`theory.tex:91`) from *From Markov to Laplace: How Mamba
In-Context Learns Markov Chains* (`arXiv:2502.10178v2`).

## Main declarations

- `bucketCount`, `roundBucket`, `roundBucketFin`: `ε`-bucket quantization on `[0, 1]`.
- `lemma1_shannon_entropy_bucket_lower_bound`: Shannon entropy lower bound for `r`-close quantized
  estimators under `dirichletKernelPrior k 1` (`appendix.tex:441-474`).
- `bucket_probs_sum_gt_one`, `roundBucket_shift_counterexample`, `roundBucket_shift_le`: formal
  counterexamples and sharp repair for `appendix.tex:454-460` and `appendix.tex:476`.
- `runRecurrent`, `runRecurrentFrom`, `runRecurrent_add`: general (possibly time-varying) recurrent
  state evolution.
- `finiteStateRecurrent_not_all_close_of_Ioo`, `finiteStateRecurrent_not_ae_close`: disproof of the
  literal `a.s.` pointwise closeness hypothesis (`theory.tex:91`) for every finite-state recurrent
  architecture.

## Source correspondence

From `arXiv:2502.10178`:
- `theory.tex:84-103` (Theorem 2, time-varying remark).
- `appendix.tex:439-474` (Lemma 1, bucket discretization and rounding-shift argument).

## Formalization notes

See `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for formal details on
`theory.tex:91` and `appendix.tex:454-460, 476`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Bucket rounding and Lemma 1 (`appendix.tex:439-474`) -/

/-- Number of `ε`-width buckets covering `[0, 1]`. -/
noncomputable def bucketCount (ε : ℝ) : ℕ := Nat.ceil (1 / ε)

lemma bucketCount_def (ε : ℝ) : bucketCount ε = Nat.ceil (1 / ε) := by rfl

lemma bucketCount_pos {ε : ℝ} (hε : 0 < ε) : 0 < bucketCount ε := by
  rw [bucketCount_def]; exact Nat.ceil_pos.mpr (one_div_pos.mpr hε)

/-- Integer bucket index `min ⌊p / ε⌋ (bucketCount ε - 1)` for `p ∈ [0, 1]`. -/
noncomputable def roundBucket (ε p : ℝ) : ℤ := min ⌊p / ε⌋ ((bucketCount ε : ℤ) - 1)

lemma roundBucket_def (ε p : ℝ) :
    roundBucket ε p = min ⌊p / ε⌋ ((bucketCount ε : ℤ) - 1) := by rfl

lemma roundBucket_nonneg {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) : 0 ≤ roundBucket ε p := by
  rw [roundBucket_def]; have hbc := bucketCount_pos hε
  exact le_min (Int.floor_nonneg.mpr (div_nonneg hp hε.le)) (by omega)

lemma roundBucket_lt {ε p : ℝ} (hε : 0 < ε) : roundBucket ε p < (bucketCount ε : ℤ) := by
  rw [roundBucket_def]; have hbc := bucketCount_pos hε
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

private def capFin (N : ℕ) (hN : 0 < N) (m : ℕ) : Fin N :=
  ⟨min m (N - 1), Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.zero_lt_one)⟩

/-- Clamped `Fin (bucketCount ε)` bucket index agreeing with `roundBucket ε p` for `0 ≤ p`. -/
noncomputable def roundBucketFin (ε : ℝ) (hε : 0 < ε) (p : ℝ) : Fin (bucketCount ε) :=
  capFin (bucketCount ε) (bucketCount_pos hε) (Int.toNat (max 0 (roundBucket ε p)))

lemma roundBucketFin_val {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) :
    ((roundBucketFin ε hε p : ℕ) : ℤ) = roundBucket ε p := by
  have hnn := roundBucket_nonneg hε hp
  have hlt := roundBucket_lt hε (p := p)
  dsimp [roundBucketFin, capFin]
  rw [max_eq_right hnn, min_eq_left (by omega), Int.toNat_of_nonneg hnn]

lemma measurable_roundBucketFin {ε : ℝ} (hε : 0 < ε) : Measurable (roundBucketFin ε hε) := by
  have hrb : Measurable (fun p : ℝ ↦ roundBucket ε p) := by
    simp only [roundBucket_def]
    exact (Int.measurable_floor.comp (measurable_id.div_const ε)).min measurable_const
  exact (Measurable.of_discrete (f := capFin (bucketCount ε) (bucketCount_pos hε))).comp
    ((measurable_from_top (f := Int.toNat)).comp (measurable_const.max hrb))

private lemma uniformMeasure_roundBucketFin_le {ε : ℝ} (hε : 0 < ε)
    (j : Fin (bucketCount ε)) :
    TauCeti.Probability.uniformMeasure 0 1 {p | roundBucketFin ε hε p = j} ≤ ENNReal.ofReal ε := by
  rw [TauCeti.Probability.uniformMeasure_apply, show (ENNReal.ofReal (1 - 0))⁻¹ = 1 by simp,
    one_mul]
  by_cases hj : j.1 + 1 < bucketCount ε
  · refine (measure_mono (t := Set.Ico (ε * (j.1 : ℝ)) (ε * ((j.1 : ℝ) + 1))) ?_).trans ?_
    · intro p ⟨hp_eq, hp0, _⟩
      have hval := roundBucketFin_val hε hp0.le; rw [hp_eq, roundBucket_def] at hval
      have hfl : ⌊p / ε⌋ = (j.1 : ℤ) := by omega
      rw [Int.floor_eq_iff] at hfl
      exact ⟨by simpa [mul_div_cancel₀ _ hε.ne'] using mul_le_mul_of_nonneg_left hfl.1 hε.le,
        by simpa [mul_div_cancel₀ _ hε.ne'] using mul_lt_mul_of_pos_left hfl.2 hε⟩
    · rw [Real.volume_Ico, show ε * ((j.1 : ℝ) + 1) - ε * (j.1 : ℝ) = ε by ring]
  · refine (measure_mono (t := Set.Icc (ε * ((bucketCount ε : ℝ) - 1)) 1) ?_).trans ?_
    · intro p ⟨hp_eq, hp0, hp1⟩
      have hval := roundBucketFin_val hε hp0.le; rw [hp_eq, roundBucket_def] at hval
      have hbc := bucketCount_pos hε
      have hle : ((bucketCount ε : ℝ) - 1) ≤ p / ε := by
        have := Int.le_floor.mp (by omega : (bucketCount ε : ℤ) - 1 ≤ ⌊p / ε⌋); exact_mod_cast this
      exact ⟨by simpa [mul_div_cancel₀ _ hε.ne'] using mul_le_mul_of_nonneg_left hle hε.le, hp1⟩
    · rw [Real.volume_Icc]
      have hceil : 1 / ε ≤ (bucketCount ε : ℝ) := by rw [bucketCount_def]; exact Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_left hceil hε.le
      rw [mul_one_div_cancel hε.ne'] at hmul
      exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma dirichletKernelPrior_measurePreserving_eval (k : ℕ) (u : Fin k → Bool) :
    MeasurePreserving (Function.eval u) (dirichletKernelPrior k 1)
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) := by
  rw [dirichletKernelPrior_def]
  exact @measurePreserving_eval (Fin k → Bool) (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _ _
    (fun _ ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ)))
    (fun _ ↦ TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one) u

private lemma shannonEntropyRVReal_coord_roundBucketFin {k : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (z : Fin k → Bool) :
    Real.log (1 / ε) ≤ InformationTheory.shannonEntropyRVReal
      (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦ roundBucketFin ε hε0 (P z 0))
      (dirichletKernelPrior k 1) := by
  have : IsProbabilityMeasure (dirichletKernelPrior k 1) :=
    isProbabilityMeasure_dirichletKernelPrior k zero_lt_one
  let μ : Measure (Fin (bucketCount ε)) :=
    (dirichletKernelPrior k 1).map (fun P ↦ roundBucketFin ε hε0 (P z 0))
  have hmeas0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  have hmeas_eval : Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦ P z 0) :=
    hmeas0.comp (measurable_pi_apply z)
  have hmap0 :
      (dirichletKernelPrior k 1).map (fun P ↦ P z 0) = TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦ P z 0) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘ Function.eval z from rfl,
      ← Measure.map_map hmeas0 (measurable_pi_apply z),
      (dirichletKernelPrior_measurePreserving_eval k z).map_eq,
      TauCeti.Probability.map_eval_zero_dirichletMeasure_fin_two (fun _ ↦ zero_lt_one),
      TauCeti.Probability.betaMeasure_one_one]
  have hμ_eq : μ = (TauCeti.Probability.uniformMeasure 0 1).map (roundBucketFin ε hε0) := by
    dsimp [μ]; rw [← hmap0, Measure.map_map (measurable_roundBucketFin hε0) hmeas_eval]; rfl
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_roundBucketFin hε0).comp hmeas_eval).aemeasurable).mpr this
  have hsum_one : ∑ j : Fin (bucketCount ε), μ.real {j} = 1 := by
    rw [← MeasureTheory.measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
      (fun _ _ ↦ measurableSet_singleton _)]
    have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin (bucketCount ε))), ({j} : Set _)) =
        Set.univ := by ext j; simp
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
  have hle_eps : ∀ j : Fin (bucketCount ε), μ.real {j} ≤ ε := fun j ↦ by
    rw [hμ_eq, Measure.real, Measure.map_apply (measurable_roundBucketFin hε0)
      (measurableSet_singleton j)]
    exact ENNReal.toReal_le_of_le_ofReal hε0.le (uniformMeasure_roundBucketFin_le hε0 j)
  rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def]
  change Real.log (1 / ε) ≤ ∑ j : Fin (bucketCount ε), Real.negMulLog (μ.real {j})
  calc Real.log (1 / ε)
      = ∑ j : Fin (bucketCount ε), μ.real {j} * Real.log (1 / ε) := by
          rw [← Finset.sum_mul, hsum_one, one_mul]
    _ ≤ ∑ j : Fin (bucketCount ε), Real.negMulLog (μ.real {j}) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := {j})) with hj0 | hjpos
        · rw [← hj0, zero_mul, Real.negMulLog_zero]
        · rw [Real.negMulLog_def]; dsimp only; rw [neg_mul, ← mul_neg]
          refine mul_le_mul_of_nonneg_left ?_ hjpos.le
          rw [one_div, Real.log_inv]; exact neg_le_neg (Real.log_le_log hjpos (hle_eps j))

private lemma shannonEntropyRVReal_roundBucketFin_ge {k : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (2 ^ k : ℝ) * ((1 - 3 * ε) * Real.log (1 / ε)) ≤
      InformationTheory.shannonEntropyRVReal
        (fun (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (z : Fin k → Bool) ↦
          roundBucketFin ε hε0 (P z 0))
        (dirichletKernelPrior k 1) := by
  have : IsProbabilityMeasure (dirichletKernelPrior k 1) :=
    isProbabilityMeasure_dirichletKernelPrior k zero_lt_one
  let X : (Fin k → Bool) → ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) → Fin (bucketCount ε) :=
    fun z P ↦ roundBucketFin ε hε0 (P z 0)
  have hX_meas : ∀ z, Measurable (X z) := fun z ↦ (measurable_roundBucketFin hε0).comp
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp (measurable_pi_apply z))
  have hind_eval : iIndepFun (fun z (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) ↦ P z)
      (dirichletKernelPrior k 1) := by
    rw [dirichletKernelPrior_def]
    exact @ProbabilityTheory.iIndepFun_pi (Fin k → Bool) _ (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _
      (fun _ ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ)))
      (fun _ ↦ TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one)
      (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _ (fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hind_X : iIndepFun X (dirichletKernelPrior k 1) :=
    hind_eval.comp (fun _ x ↦ roundBucketFin ε hε0 (x 0))
      (fun _ ↦ (measurable_roundBucketFin hε0).comp
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable)
  let N := Fintype.card (Fin k → Bool); let e : (Fin k → Bool) ≃ Fin N := Fintype.equivFin _
  let T : Fin N → Finset (Fin k → Bool) := fun r ↦ {e.symm r}
  have hdisj : Pairwise (Function.onFun Disjoint T) := fun r₁ r₂ hne ↦ by
    dsimp [Function.onFun, T]; rw [Finset.disjoint_singleton]; exact e.symm.injective.ne hne
  have hcov : Finset.univ.biUnion T = Finset.univ := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, T, Finset.mem_singleton, true_and]
    exact iff_true_intro ⟨e z, (e.symm_apply_apply z).symm⟩
  have hind_block : iIndepFun (fun r : Fin N ↦ InformationTheory.coordBlock X (T r))
      (dirichletKernelPrior k 1) := by
    have hcomp : (fun r : Fin N ↦ InformationTheory.coordBlock X (T r)) =
        fun r P (_ : T r) ↦ X (e.symm r) P := by
      funext r P ⟨z, hz⟩
      obtain rfl : z = e.symm r := Finset.mem_singleton.mp (show z ∈ {e.symm r} from hz)
      rfl
    rw [hcomp]
    exact (hind_X.precomp e.symm.injective).comp
      (fun r (v : Fin (bucketCount ε)) (_ : T r) ↦ v) fun _ ↦ Measurable.of_discrete
  rw [InformationTheory.shannonEntropyRVReal_eq_sum_of_iIndepFun hX_meas T hdisj hcov hind_block]
  have h13 : (1 - 3 * ε) * Real.log (1 / ε) ≤ Real.log (1 / ε) := by
    have := Real.log_nonneg (one_le_one_div hε0 hε1); nlinarith
  calc (2 ^ k : ℝ) * ((1 - 3 * ε) * Real.log (1 / ε))
      = ∑ _ : Fin N, (1 - 3 * ε) * Real.log (1 / ε) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hcard : (N : ℝ) = (2 ^ k : ℝ) := by dsimp [N]; norm_cast; simp
          rw [hcard]
    _ ≤ ∑ r : Fin N, InformationTheory.shannonEntropyRVReal
          (InformationTheory.coordBlock X (T r)) (dirichletKernelPrior k 1) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        let eqv : (∀ i : T r, Fin (bucketCount ε)) ≃ᵐ Fin (bucketCount ε) :=
          ⟨{ toFun := fun f ↦ f ⟨e.symm r, Finset.mem_singleton_self _⟩
             invFun := fun v _ ↦ v
             left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by
               obtain rfl := Finset.mem_singleton.mp hx; rfl
             right_inv := fun _ ↦ rfl }, Measurable.of_discrete, Measurable.of_discrete⟩
        have hcomp : eqv ∘ InformationTheory.coordBlock X (T r) = X (e.symm r) := rfl
        have heqv := InformationTheory.shannonEntropyRVReal_comp_equiv eqv
          ((InformationTheory.measurable_coordBlock hX_meas (T r)).aemeasurable
            (μ := dirichletKernelPrior k 1))
        rw [← heqv, hcomp]
        exact h13.trans (shannonEntropyRVReal_coord_roundBucketFin hε0 (e.symm r))

/-- **Lemma 1** (`appendix.tex:441-474`): any measurable predictor `f` within
bucket radius `r` of `roundBucket ε (P · 0)` has Shannon entropy at least
`2^k ((1 - 3ε) log(1/ε) - log(2r + 1))` under `dirichletKernelPrior k 1`. -/
theorem lemma1_shannon_entropy_bucket_lower_bound {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (f : ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) → (Fin k → Bool) → Fin (bucketCount ε))
    (hf : Measurable f) (r : ℕ)
    (hr : ∀ᵐ P ∂dirichletKernelPrior k 1,
      ∀ z : Fin k → Bool, |(roundBucket ε (P z 0) : ℤ) - (f P z : ℤ)| ≤ r) :
    InformationTheory.shannonEntropyRVReal f (dirichletKernelPrior k 1) ≥
      (2 ^ k : ℝ) * ((1 - 3 * ε) * Real.log (1 / ε) - Real.log (2 * (r : ℝ) + 1)) := by
  have hprobP : IsProbabilityMeasure (dirichletKernelPrior k 1) :=
    isProbabilityMeasure_dirichletKernelPrior k zero_lt_one
  let R : ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) → (Fin k → Bool) → Fin (bucketCount ε) :=
    fun P z ↦ roundBucketFin ε hε0 (P z 0)
  let errCode :
      ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) → (Fin k → Bool) → Fin (2 * r + 1) :=
    fun P z ↦ capFin (2 * r + 1) (by omega)
      (Int.toNat (max 0 (roundBucket ε (P z 0) - (f P z : ℤ) + r)))
  have herr_meas : Measurable errCode := by
    refine measurable_pi_iff.mpr fun z ↦
      (Measurable.of_discrete (f := capFin (2 * r + 1) (by omega))).comp
        ((measurable_from_top (f := Int.toNat)).comp (measurable_const.max ?_))
    have hrb : Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
        roundBucket ε (P z 0)) := by
      simp only [roundBucket_def]
      exact (Int.measurable_floor.comp (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp
        (measurable_pi_apply z)).div_const ε)).min measurable_const
    have hf_z : Measurable (fun P ↦ (f P z : ℤ)) :=
      (Measurable.of_discrete (f := fun n : Fin (bucketCount ε) ↦ (n : ℤ))).comp
        ((measurable_pi_apply z).comp hf)
    exact (hrb.sub hf_z).add_const (r : ℤ)
  let recon : ((Fin k → Bool) → Fin (bucketCount ε)) × ((Fin k → Bool) → Fin (2 * r + 1)) →
      (Fin k → Bool) → Fin (bucketCount ε) :=
    fun p z ↦ capFin (bucketCount ε) (bucketCount_pos hε0)
      (Int.toNat (max 0 ((p.1 z : ℤ) + (p.2 z : ℤ) - r)))
  have hae_pos : ∀ᵐ P ∂dirichletKernelPrior k 1, ∀ z : Fin k → Bool, 0 ≤ P z 0 := by
    rw [Filter.eventually_all]
    exact fun z ↦ ((dirichletKernelPrior_measurePreserving_eval k z).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_pos_dirichletMeasure).mono fun P hPz ↦ (hPz 0).le
  have hae_eq : R =ᵐ[dirichletKernelPrior k 1] fun P ↦ recon (f P, errCode P) := by
    filter_upwards [hr, hae_pos] with P hPr hPp
    ext z
    have hlo : 0 ≤ roundBucket ε (P z 0) - (f P z : ℤ) + r := by linarith [abs_le.mp (hPr z)]
    have hhi : roundBucket ε (P z 0) - (f P z : ℤ) + r ≤ 2 * (r : ℤ) := by
      linarith [abs_le.mp (hPr z)]
    have herr_val : (errCode P z : ℤ) = roundBucket ε (P z 0) - (f P z : ℤ) + r := by
      dsimp [errCode, capFin]
      rw [max_eq_right hlo, min_eq_left (by omega), Int.toNat_of_nonneg hlo]
    have hnn := roundBucket_nonneg hε0 (hPp z)
    dsimp [R, recon, roundBucketFin]
    rw [herr_val, show (f P z : ℤ) + (roundBucket ε (P z 0) - (f P z : ℤ) + r) - r =
        roundBucket ε (P z 0) by ring, max_eq_right hnn]
  have hR_eq : InformationTheory.shannonEntropyRVReal R (dirichletKernelPrior k 1) =
      InformationTheory.shannonEntropyRVReal (recon ∘ fun P ↦ (f P, errCode P))
        (dirichletKernelPrior k 1) := by
    rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def,
      Measure.map_congr hae_eq]; rfl
  have hcomp_le := InformationTheory.shannonEntropyRVReal_comp_le
    (P := dirichletKernelPrior k 1)
    (hf.prodMk herr_meas).aemeasurable (Measurable.of_discrete (f := recon))
  have hprod_le := InformationTheory.shannonEntropyRVReal_prod_le_add
    (P := dirichletKernelPrior k 1) hf.aemeasurable herr_meas.aemeasurable
  have herr_le : InformationTheory.shannonEntropyRVReal errCode (dirichletKernelPrior k 1) ≤
      (2 ^ k : ℝ) * Real.log (2 * (r : ℝ) + 1) := by
    have : IsProbabilityMeasure ((dirichletKernelPrior k 1).map errCode) :=
      (Measure.isProbabilityMeasure_map_iff herr_meas.aemeasurable).mpr hprobP
    refine (InformationTheory.shannonEntropyReal_le_log_card
      ((dirichletKernelPrior k 1).map errCode)).trans ?_
    have hcard : Fintype.card ((Fin k → Bool) → Fin (2 * r + 1)) = (2 * r + 1) ^ (2 ^ k) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    rw [hcard, Nat.cast_pow, Real.log_pow]; push_cast; rfl
  have hlower := shannonEntropyRVReal_roundBucketFin_ge hε0 hε1 (k := k)
  change (2 ^ k : ℝ) * ((1 - 3 * ε) * Real.log (1 / ε)) ≤
    InformationTheory.shannonEntropyRVReal R (dirichletKernelPrior k 1) at hlower
  linarith [hlower, hR_eq, hcomp_le, hprod_le, herr_le]

/-! ### Bucket counterexamples and repairs (`appendix.tex:454-460, 476`) -/

/-- Counterexample to `appendix.tex:454-460`: the claimed bucket probabilities (`ε` for interior
buckets and `3ε/2` for the two boundary buckets) sum to `1 + ε > 1`. -/
lemma bucket_probs_sum_gt_one {N : ℕ} (hN : 2 ≤ N) :
    let ε : ℝ := 1 / (N : ℝ)
    ((N : ℝ) - 2) * ε + 2 * (3 * ε / 2) = 1 + ε ∧ 1 < 1 + ε := by
  intro ε; have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  exact ⟨by dsimp [ε]; field_simp [hNpos.ne']; ring, by linarith⟩

/-- Counterexample to `appendix.tex:476`: `|pHat - p| ≤ ε + η` does NOT imply
`|roundBucket ε pHat - roundBucket ε p| ≤ ⌈η / ε⌉` (`ε = 1/4, η = 0, p = 1/4, pHat = 1/8`). -/
lemma roundBucket_shift_counterexample :
    let ε : ℝ := 1 / 4
    let η : ℝ := 0
    let p : ℝ := 1 / 4
    let pHat : ℝ := 1 / 8
    |pHat - p| ≤ ε + η ∧ (Nat.ceil (η / ε) : ℤ) = 0 ∧
      |roundBucket ε pHat - roundBucket ε p| = 1 ∧
      (Nat.ceil (η / ε) : ℤ) < |roundBucket ε pHat - roundBucket ε p| := by
  intro ε η p pHat
  have hbc : bucketCount ε = 4 := by
    rw [bucketCount_def, show (1 : ℝ) / ε = 4 by dsimp [ε]; norm_num]; norm_num
  have h1 : roundBucket ε p = 1 := by
    rw [roundBucket_def, hbc, show p / ε = 1 by dsimp [p, ε]; norm_num]; norm_num
  have h2 : roundBucket ε pHat = 0 := by
    have hfl : ⌊pHat / ε⌋ = 0 := (Int.floor_eq_iff (z := 0)).mpr (by
      rw [show pHat / ε = 1 / 2 by dsimp [pHat, ε]; norm_num]; norm_num)
    rw [roundBucket_def, hbc, hfl]; norm_num
  exact ⟨by dsimp [pHat, p, ε, η]; norm_num, by dsimp [η, ε]; norm_num,
    by rw [h1, h2]; norm_num, by rw [h1, h2]; dsimp [η, ε]; norm_num⟩

/-- Sharp bucket-shift bound repairing `appendix.tex:476`:
`|pHat - p| ≤ ε + η` implies `|roundBucket ε pHat - roundBucket ε p| ≤ 1 + ⌈η / ε⌉`. -/
lemma roundBucket_shift_le {p pHat ε η : ℝ} (hε : 0 < ε)
    (hdist : |pHat - p| ≤ ε + η) :
    |roundBucket ε pHat - roundBucket ε p| ≤ 1 + (Nat.ceil (η / ε) : ℤ) := by
  let m : ℤ := 1 + (Nat.ceil (η / ε) : ℤ)
  have hm_real : 1 + η / ε ≤ (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil (η / ε)]
  have hstep : ε + η ≤ ε * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_real hε.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hε.ne'] at this
  have hab : |pHat - p| ≤ ε * (m : ℝ) := hdist.trans hstep
  have h1 : pHat / ε ≤ p / ε + (m : ℝ) := by
    have h1' : pHat ≤ p + ε * (m : ℝ) := by linarith [(abs_le.mp hab).2]
    have hd := div_le_div_of_nonneg_right h1' hε.le
    rwa [add_div, mul_div_cancel_left₀ _ hε.ne'] at hd
  have h2 : p / ε ≤ pHat / ε + (m : ℝ) := by
    have h2' : p ≤ pHat + ε * (m : ℝ) := by linarith [(abs_le.mp hab).1]
    have hd := div_le_div_of_nonneg_right h2' hε.le
    rwa [add_div, mul_div_cancel_left₀ _ hε.ne'] at hd
  have hfl1 : ⌊pHat / ε⌋ ≤ ⌊p / ε⌋ + m := (Int.floor_mono h1).trans_eq (Int.floor_add_intCast _ m)
  have hfl2 : ⌊p / ε⌋ ≤ ⌊pHat / ε⌋ + m := (Int.floor_mono h2).trans_eq (Int.floor_add_intCast _ m)
  rw [roundBucket_def, roundBucket_def, abs_le]
  have hm_nn : 0 ≤ m := by dsimp [m]; positivity
  constructor <;> omega

/-! ### Recurrent evolution and disproof of literal `a.s.` convergence (`theory.tex:91`) -/

/-- Run a (possibly time-varying) recurrent transition map `h : ℕ → S → Bool → S` from initial
state `s₀` on a length-`t` sequence `x : Fin t → Bool`. -/
def runRecurrent {S : Type*} (h : ℕ → S → Bool → S) (s₀ : S) :
    (t : ℕ) → (Fin t → Bool) → S
  | 0, _ => s₀
  | t + 1, x => h t (runRecurrent h s₀ t (fun i : Fin t ↦ x i.castSucc)) (x (Fin.last t))

@[simp]
lemma runRecurrent_zero {S : Type*} (h : ℕ → S → Bool → S) (s₀ : S) (x : Fin 0 → Bool) :
    runRecurrent h s₀ 0 x = s₀ := by rfl

lemma runRecurrent_succ {S : Type*} (h : ℕ → S → Bool → S) (s₀ : S) (t : ℕ)
    (x : Fin (t + 1) → Bool) :
    runRecurrent h s₀ (t + 1) x =
      h t (runRecurrent h s₀ t (fun i : Fin t ↦ x i.castSucc)) (x (Fin.last t)) := by rfl

/-- Continue running `h` starting at step index `t₀` from state `s` over `m` tokens. -/
def runRecurrentFrom {S : Type*} (h : ℕ → S → Bool → S) (s : S) (t₀ : ℕ) :
    (m : ℕ) → (Fin m → Bool) → S
  | 0, _ => s
  | m + 1, y =>
    h (t₀ + m) (runRecurrentFrom h s t₀ m (fun i : Fin m ↦ y i.castSucc)) (y (Fin.last m))

@[simp]
lemma runRecurrentFrom_zero {S : Type*} (h : ℕ → S → Bool → S) (s : S) (t₀ : ℕ)
    (y : Fin 0 → Bool) :
    runRecurrentFrom h s t₀ 0 y = s := by rfl

lemma runRecurrentFrom_succ {S : Type*} (h : ℕ → S → Bool → S) (s : S) (t₀ m : ℕ)
    (y : Fin (m + 1) → Bool) :
    runRecurrentFrom h s t₀ (m + 1) y =
      h (t₀ + m) (runRecurrentFrom h s t₀ m (fun i : Fin m ↦ y i.castSucc)) (y (Fin.last m)) :=
  by rfl

private lemma runRecurrent_cast {S : Type*} (h : ℕ → S → Bool → S) (s₀ : S) {a b : ℕ}
    (hab : a = b) (x : Fin b → Bool) :
    runRecurrent h s₀ b x = runRecurrent h s₀ a (fun i ↦ x (Fin.cast hab i)) := by
  subst hab; rfl

/-- Prefix-suffix factorization of `runRecurrent` across `t + m`. -/
lemma runRecurrent_add {S : Type*} (h : ℕ → S → Bool → S) (s₀ : S) (t m : ℕ)
    (x : Fin (t + m) → Bool) :
    runRecurrent h s₀ (t + m) x =
      runRecurrentFrom h (runRecurrent h s₀ t (fun i : Fin t ↦ x ⟨i.1, by omega⟩))
        t m (fun j : Fin m ↦ x ⟨t + j.1, by omega⟩) := by
  induction m with
  | zero => simp only [Nat.add_zero, runRecurrentFrom_zero]; rfl
  | succ m ih =>
    rw [runRecurrent_cast h s₀ (Nat.add_assoc t m 1) x, runRecurrent_succ, runRecurrentFrom_succ]
    have hpre :
        (fun i : Fin (t + m) ↦ x (Fin.cast (Nat.add_assoc t m 1) i.castSucc)) =
          fun i : Fin (t + m) ↦ x ⟨i.1, by omega⟩ := rfl
    have hlast : x (Fin.cast (Nat.add_assoc t m 1) (Fin.last (t + m))) =
        x ⟨t + m, by omega⟩ := congrArg x (Fin.ext (by simp))
    rw [hpre, ih (fun i : Fin (t + m) ↦ x ⟨i.1, by omega⟩), hlast]
    rfl

private def appendBoolSeq {m n : ℕ} (u : Fin m → Bool) (v : Fin n → Bool) : Fin (m + n) → Bool :=
  fun idx ↦ if hi : idx.1 < m then u ⟨idx.1, hi⟩ else v ⟨idx.1 - m, by omega⟩

private lemma runRecurrent_append {S : Type*} (h : ℕ → S → Bool → S) (s₀ : S) {m n : ℕ}
    (u : Fin m → Bool) (v : Fin n → Bool) :
    runRecurrent h s₀ (m + n) (appendBoolSeq u v) =
      runRecurrentFrom h (runRecurrent h s₀ m u) m n v := by
  rw [runRecurrent_add]
  have hu : (fun i : Fin m ↦ appendBoolSeq u v ⟨i.1, by omega⟩) = u := by
    ext i; dsimp [appendBoolSeq]; split_ifs with hi <;> first | rfl | exact absurd i.2 hi
  have hv : (fun j : Fin n ↦ appendBoolSeq u v ⟨m + j.1, by omega⟩) = v := by
    ext j; dsimp [appendBoolSeq]; split_ifs with hlt
    · omega
    · congr 1; apply Fin.ext; dsimp; omega
  rw [hu, hv]

private lemma markovSeqWeight_pos_of_Ioo {k t : ℕ}
    {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)} (hP : ∀ u, P u 1 ∈ Set.Ioo 0 1)
    (x : Fin t → Bool) :
    0 < markovSeqWeight k (PMF.uniformFintype (Fin k → Bool)) P t x := by
  have hbw : ∀ u b, 0 < boolWeight (P u 1) b := fun u b ↦ by
    rw [boolWeight_eq_of_mem_Icc ⟨(hP u).1.le, (hP u).2.le⟩]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(hP u).1, (hP u).2]
  by_cases hkt : k ≤ t
  · rw [markovSeqWeight_ge hkt]
    have hν : 0 < ((PMF.uniformFintype (Fin k → Bool)) (firstContext k t hkt x)).toReal := by
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, inv_pos]; norm_cast; positivity
    exact mul_pos hν (Finset.prod_pos fun _ _ ↦ hbw _ _)
  · rw [markovSeqWeight_lt (lt_of_not_ge hkt)]
    let u₀ : Fin k → Bool := fun j ↦ if hj : j.1 < t then x ⟨j.1, hj⟩ else false
    have hle := Finset.single_le_sum
      (f := fun u : Fin k → Bool ↦ if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i
        then ((PMF.uniformFintype (Fin k → Bool)) u).toReal else 0)
      (fun u _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (Finset.mem_univ u₀)
    have hcond : ∀ i : Fin t, u₀ ⟨i.1, by omega⟩ = x i := fun i ↦ by dsimp [u₀]; simp [i.2]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
      PMF.uniformFintype_apply, ENNReal.toReal_inv] at hle
    exact lt_of_lt_of_le (by rw [inv_pos]; norm_cast; positivity) hle

private lemma count_pattern_seq {k a t₁ c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c)
    (ht₁ : k + a + k ≤ t₁) :
    have ht : k ≤ t₁ + (c * (k + 1) + k) := by omega
    let y : Fin t₁ → Bool := fun idx ↦ if idx.1 < k + a then false else true
    let z : Fin (c * (k + 1) + k) → Bool :=
      fun idx ↦ if c * (k + 1) ≤ idx.1 then false else decide (idx.1 % (k + 1) = k)
    let x := appendBoolSeq y z
    let u₀ : Fin k → Bool := fun _ ↦ false
    lastContext k (t₁ + (c * (k + 1) + k)) ht x = u₀ ∧
      transitionCount k (t₁ + (c * (k + 1) + k)) x u₀ false = a ∧
      transitionCount k (t₁ + (c * (k + 1) + k)) x u₀ true = 1 + c := by
  intro ht y z x u₀
  have hx_lt1 : ∀ i (hi : i < t₁ + (c * (k + 1) + k)), i < k + a → x ⟨i, hi⟩ = false := fun i _ h ↦
    by dsimp [x, appendBoolSeq, y]; split_ifs <;> first | rfl | omega
  have hx_mid : ∀ i (hi : i < t₁ + (c * (k + 1) + k)), k + a ≤ i → i < t₁ →
      x ⟨i, hi⟩ = true := fun i _ _ _ ↦ by
    dsimp [x, appendBoolSeq, y]; split_ifs <;> first | rfl | omega
  have hx_z1 : ∀ i (hi : i < t₁ + (c * (k + 1) + k)), t₁ ≤ i → i < t₁ + c * (k + 1) →
      x ⟨i, hi⟩ = decide ((i - t₁) % (k + 1) = k) := fun i _ _ _ ↦ by
    dsimp [x, appendBoolSeq, z]; split_ifs <;> first | rfl | omega
  have hx_z2 : ∀ i (hi : i < t₁ + (c * (k + 1) + k)), t₁ + c * (k + 1) ≤ i →
      x ⟨i, hi⟩ = false := fun i _ _ ↦ by
    dsimp [x, appendBoolSeq, z]; split_ifs <;> first | rfl | omega
  have hmod_k : ∀ q : ℕ, (q * (k + 1) + k) % (k + 1) = k := fun q ↦ by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hq_mul : ∀ q < c, q * (k + 1) + (k + 1) ≤ c * (k + 1) := fun q hq ↦ by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) hq
  have hz_true : ∀ q (hq : q < c) (hi : t₁ + q * (k + 1) + k < t₁ + (c * (k + 1) + k)),
      x ⟨t₁ + q * (k + 1) + k, hi⟩ = true := fun q hq hi ↦ by
    have := hq_mul q hq
    have hz := hx_z1 (t₁ + q * (k + 1) + k) hi (by omega) (by omega)
    rwa [show t₁ + q * (k + 1) + k - t₁ = q * (k + 1) + k by omega, hmod_k,
      decide_eq_true rfl] at hz
  have hlast : lastContext k (t₁ + (c * (k + 1) + k)) ht x = u₀ := by
    ext d; rw [lastContext_apply]; exact hx_z2 _ _ (by omega)
  have hctx_iff : ∀ (idx : ℕ) (hik : k ≤ idx) (hit : idx < t₁ + (c * (k + 1) + k)),
      contextAt k (t₁ + (c * (k + 1) + k)) x idx hik hit = u₀ ↔
        idx ≤ k + a ∨ ∃ q < c, idx = t₁ + q * (k + 1) + k := by
    intro idx hik hit; constructor
    · intro hctx
      have hwin : ∀ j (hj : j < t₁ + (c * (k + 1) + k)),
          idx - k ≤ j → j < idx → x ⟨j, hj⟩ = false := fun j hj h1 h2 ↦ by
        let d : Fin k := ⟨j - (idx - k), by omega⟩
        have hd := congrFun hctx d; rw [contextAt_apply] at hd
        have : (⟨idx - k + d.1, by omega⟩ : Fin _) = ⟨j, hj⟩ := Fin.ext (by dsimp [d]; omega)
        rw [this] at hd; simpa [u₀] using hd
      by_cases h1 : idx < t₁
      · refine Or.inl ?_; by_contra hgt
        have htr := hx_mid (max (idx - k) (k + a)) (by omega) (le_max_right _ _) (by omega)
        rw [hwin _ (by omega) (le_max_left _ _) (max_lt (by omega) (by omega))] at htr
        exact Bool.false_ne_true htr
      · refine Or.inr ?_
        by_cases hlt : idx < t₁ + k
        · have htr := hx_mid (t₁ - 1) (by omega) (by omega) (by omega)
          rw [hwin _ (by omega) (by omega) (by omega)] at htr; exact absurd htr Bool.false_ne_true
        · let m := idx - (t₁ + k); let q := m / (k + 1); let rem := m % (k + 1)
          have hm : m = q * (k + 1) + rem := by
            simpa [mul_comm, q, rem] using (Nat.div_add_mod m (k + 1)).symm
          have hrem : rem < k + 1 := Nat.mod_lt m (by positivity)
          by_cases hqc : q < c
          · by_cases hr0 : rem = 0
            · exact ⟨q, hqc, by dsimp [m] at hm; omega⟩
            · have := hq_mul q hqc; have hz := hz_true q hqc (by omega)
              rw [hwin _ (by omega) (by dsimp [m] at hm; omega)
                (by dsimp [m] at hm; omega)] at hz
              exact absurd hz Bool.false_ne_true
          · have hck : c * (k + 1) = (c - 1) * (k + 1) + (k + 1) := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hc]
            have hz := hz_true (c - 1) (by omega) (by omega)
            have hqmul : c * (k + 1) ≤ q * (k + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [hwin _ (by omega) (by dsimp [m] at hm; omega)
              (by dsimp [m] at hm; omega)] at hz
            exact absurd hz Bool.false_ne_true
    · rintro (hle | ⟨q, hq, heq⟩)
      · ext d; rw [contextAt_apply]; exact hx_lt1 _ _ (by omega)
      · ext d; rw [contextAt_apply]; have := hq_mul q hq
        have hz := hx_z1 (idx - k + d.1) (by omega) (by omega) (by omega)
        rw [show idx - k + d.1 - t₁ = q * (k + 1) + d.1 by omega,
          Nat.add_comm (q * (k + 1)), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)] at hz
        simpa [u₀, ne_of_lt d.2] using hz
  have hfalse : transitionCount k (t₁ + (c * (k + 1) + k)) x u₀ false = a := by
    rw [transitionCount_def]
    let fA : Fin a → Fin (t₁ + (c * (k + 1) + k)) := fun m ↦ ⟨k + m.1, by omega⟩
    have hset : (Finset.univ.filter fun idx : Fin (t₁ + (c * (k + 1) + k)) ↦
        ∃ h : k ≤ idx.1, contextAt k _ x idx.1 h idx.2 = u₀ ∧ x idx = false) =
        Finset.univ.image fA := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hik, hctx, hx0⟩
        rcases (hctx_iff idx.1 hik idx.2).mp hctx with hle | ⟨q, hq, heq⟩
        · have hne : idx.1 ≠ k + a := fun he ↦ by
            have := hx_mid idx.1 idx.2 (by omega) (by omega)
            rw [show (⟨idx.1, idx.2⟩ : Fin _) = idx from Fin.ext rfl] at this
            rw [this] at hx0; exact Bool.false_ne_true hx0.symm
          exact ⟨⟨idx.1 - k, by omega⟩, Fin.ext (by dsimp [fA]; omega)⟩
        · have hz := hz_true q hq (by omega)
          rw [show (⟨t₁ + q * (k + 1) + k, _⟩ : Fin _) = idx from Fin.ext heq.symm] at hz
          rw [hz] at hx0; exact absurd hx0.symm Bool.false_ne_true
      · rintro ⟨m, rfl⟩
        refine ⟨by dsimp [fA]; omega,
          (hctx_iff _ (by dsimp [fA]; omega) _).mpr (Or.inl (by dsimp [fA]; omega)),
          hx_lt1 (k + m.1) _ (by omega)⟩
    rw [hset, Finset.card_image_of_injective _ (fun m₁ m₂ hm ↦
        Fin.ext (by have := congrArg Fin.val hm; dsimp [fA] at this; omega)), Finset.card_fin]
  have htrue : transitionCount k (t₁ + (c * (k + 1) + k)) x u₀ true = 1 + c := by
    rw [transitionCount_def]
    let fQ : Fin c → Fin (t₁ + (c * (k + 1) + k)) := fun q ↦ ⟨t₁ + q.1 * (k + 1) + k, by
      have := hq_mul q.1 q.2; omega⟩
    have hset : (Finset.univ.filter fun idx : Fin (t₁ + (c * (k + 1) + k)) ↦
        ∃ h : k ≤ idx.1, contextAt k _ x idx.1 h idx.2 = u₀ ∧ x idx = true) =
        ({⟨k + a, by omega⟩} : Finset _) ∪ Finset.univ.image fQ := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨hik, hctx, hx1⟩
        rcases (hctx_iff idx.1 hik idx.2).mp hctx with hle | ⟨q, hq, heq⟩
        · refine Or.inl (Fin.ext (le_antisymm hle (not_lt.mp fun hlt ↦ ?_)))
          have h0 := hx_lt1 idx.1 idx.2 hlt
          rw [show (⟨idx.1, idx.2⟩ : Fin _) = idx from Fin.ext rfl] at h0
          rw [h0] at hx1; exact Bool.false_ne_true hx1
        · exact Or.inr ⟨⟨q, hq⟩, Fin.ext heq.symm⟩
      · rintro (rfl | ⟨q, rfl⟩)
        · exact ⟨by dsimp; omega, (hctx_iff (k + a) (by omega) (by omega)).mpr (Or.inl le_rfl),
            hx_mid (k + a) (by omega) le_rfl (by omega)⟩
        · have := hq_mul q.1 q.2
          exact ⟨by dsimp [fQ]; omega,
            (hctx_iff _ (by dsimp [fQ]; omega) _).mpr (Or.inr ⟨q.1, q.2, rfl⟩),
            hz_true q.1 q.2 (by omega)⟩
    have hdisj : Disjoint ({⟨k + a, by omega⟩} : Finset _) (Finset.univ.image fQ) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨q, _, hq⟩; have := congrArg Fin.val hq; dsimp [fQ] at this; omega
    have hinj : Function.Injective fQ := fun q₁ q₂ hq ↦ by
      have := congrArg Fin.val hq; dsimp [fQ] at this; ext; nlinarith
    rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      Finset.card_image_of_injective _ hinj, Finset.card_fin]
  exact ⟨hlast, hfalse, htrue⟩

/-- Pointwise disproof of `theory.tex:91`: for every finite-state recurrent model `(h, g, s₀)`,
`k ≥ 1`, `ε ∈ (0, 1/2)`, and `T₀`, there is a single time `t ≥ max T₀ k` at which every
interior Markov kernel `P` (`∀ u, P u 1 ∈ (0, 1)`) assigns strictly positive probability to error
exceeding `ε`. -/
theorem finiteStateRecurrent_not_all_close_of_Ioo {S : Type*} [Finite S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (T₀ : ℕ) :
    ∃ t ≥ T₀, ∃ ht : k ≤ t,
      ∀ P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2),
        (∀ u : Fin k → Bool, P u 1 ∈ Set.Ioo 0 1) →
        0 < (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure
          {x | ε < |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true|} := by
  let _ := Fintype.ofFinite S
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (by linarith : 0 < (1 - 2 * ε) / 2)
  let K : ℕ := max 2 (K₀ + 1); have hK2 : 2 ≤ K := le_max_left _ _
  have hK_eps : (2 : ℝ) / (K : ℝ) < 1 - 2 * ε := by
    have hK₀_le : (K₀ : ℝ) + 1 ≤ (K : ℝ) := by norm_cast; exact le_max_right _ _
    have h1 : 1 / (K : ℝ) ≤ 1 / ((K₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hK₀_le
    rw [show (2 : ℝ) / (K : ℝ) = 2 * (1 / (K : ℝ)) by ring]; linarith
  let B : ℕ := 5 * K * K; let a : ℕ → ℕ := fun r ↦ B ^ (r + 1)
  let M : ℕ := Fintype.card S; let t₁ : ℕ := max T₀ (k + a M + k)
  let ySeq : Fin (M + 1) → Fin t₁ → Bool := fun r idx ↦ if idx.1 < k + a r.1 then false else true
  obtain ⟨r₁, r₂, hne, hstate⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r ↦ runRecurrent h s₀ t₁ (ySeq r)) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self M)
  obtain ⟨i, j, hij, hstate_ij⟩ : ∃ i j : Fin (M + 1), i.1 < j.1 ∧
      runRecurrent h s₀ t₁ (ySeq i) = runRecurrent h s₀ t₁ (ySeq j) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨r₁, r₂, hlt, hstate⟩
    · exact ⟨r₂, r₁, hlt, hstate.symm⟩
  let c : ℕ := K * (a i.1 + 3); have ha_pos : 1 ≤ a i.1 := Nat.one_le_pow _ _ (by positivity)
  have hc1 : 1 ≤ c := by dsimp [c]; nlinarith
  let t₂ : ℕ := c * (k + 1) + k; let t : ℕ := t₁ + t₂
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  have hkt : k ≤ t := le_trans (by omega : k ≤ k + a M + k)
    (le_trans (le_max_right T₀ _) (Nat.le_add_right _ _))
  let zSeq : Fin t₂ → Bool :=
    fun idx ↦ if c * (k + 1) ≤ idx.1 then false else decide (idx.1 % (k + 1) = k)
  let x₀ : Fin t → Bool := appendBoolSeq (ySeq i) zSeq
  let x₁ : Fin t → Bool := appendBoolSeq (ySeq j) zSeq
  have hstate_same : runRecurrent h s₀ t x₀ = runRecurrent h s₀ t x₁ := by
    dsimp [x₀, x₁, t]; rw [runRecurrent_append, runRecurrent_append, hstate_ij]
  have ha_mono : Monotone a := fun m₁ m₂ hm ↦ Nat.pow_le_pow_right (by positivity) (by omega)
  have hci := count_pattern_seq (k := k) (a := a i.1) (t₁ := t₁) (c := c) hk hc1
    (le_trans (by have := ha_mono (by omega : i.1 ≤ M); omega) (le_max_right _ _))
  have hcj := count_pattern_seq (k := k) (a := a j.1) (t₁ := t₁) (c := c) hk hc1
    (le_trans (by have := ha_mono (by omega : j.1 ≤ M); omega) (le_max_right _ _))
  have hpi : laplacianProb k t hkt 1 x₀ true = ((c : ℝ) + 2) / ((a i.1 : ℝ) + (c : ℝ) + 3) := by
    rw [laplacianProb_def, hci.1, contextCount_def, hci.2.1, hci.2.2]; push_cast; ring
  have hpj : laplacianProb k t hkt 1 x₁ true = ((c : ℝ) + 2) / ((a j.1 : ℝ) + (c : ℝ) + 3) := by
    rw [laplacianProb_def, hcj.1, contextCount_def, hcj.2.1, hcj.2.2]; push_cast; ring
  have hpi_gt : 1 - 1 / (K : ℝ) < laplacianProb k t hkt 1 x₀ true := by
    rw [hpi]
    have hc_eq : (c : ℝ) = (K : ℝ) * ((a i.1 : ℝ) + 3) := by dsimp [c]; push_cast; ring
    have hden_pos : 0 < (a i.1 : ℝ) + (c : ℝ) + 3 := by positivity
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    refine (lt_div_iff₀ hden_pos).mpr ?_
    have : (1 - 1 / (K : ℝ)) * ((a i.1 : ℝ) + (c : ℝ) + 3) =
        (a i.1 : ℝ) + (c : ℝ) + 3 - ((a i.1 : ℝ) + (c : ℝ) + 3) / (K : ℝ) := by ring
    nlinarith [div_mul_cancel₀ ((a i.1 : ℝ) + (c : ℝ) + 3) hKpos.ne']
  have hpj_le : laplacianProb k t hkt 1 x₁ true ≤ 1 / (K : ℝ) := by
    rw [hpj]
    have haj_mul : B * a i.1 ≤ a j.1 := by
      calc B * a i.1 = B ^ (i.1 + 1 + 1) := by dsimp [a]; ring
        _ ≤ B ^ (j.1 + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
    have hc_le : c + 2 ≤ 5 * K * a i.1 := by dsimp [c]; nlinarith
    have hmul_nat : (c + 2) * K ≤ a j.1 := by
      have := Nat.mul_le_mul_right K hc_le; have ha_j_nat : 5 * K * K * a i.1 ≤ a j.1 := haj_mul
      nlinarith
    have hmul_real : ((c : ℝ) + 2) * (K : ℝ) ≤ (a j.1 : ℝ) := by exact_mod_cast hmul_nat
    have hden_pos : 0 < (a j.1 : ℝ) + (c : ℝ) + 3 := by positivity
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos hKpos]; linarith [show (0 : ℝ) ≤ (c : ℝ) + 3 by positivity]
  have h2K : (1 : ℝ) / (K : ℝ) + 1 / (K : ℝ) = 2 / (K : ℝ) := by ring
  have hsep : 2 * ε < |laplacianProb k t hkt 1 x₀ true - laplacianProb k t hkt 1 x₁ true| :=
    lt_of_lt_of_le (by linarith) (le_abs_self _)
  refine ⟨t, htT₀, hkt, fun P hP ↦ ?_⟩
  have hbad : ∃ x_bad : Fin t → Bool,
      ε < |g t (runRecurrent h s₀ t x_bad) - laplacianProb k t hkt 1 x_bad true| := by
    by_contra hnone; push Not at hnone
    have h0 := hnone x₀; have h1 := hnone x₁; rw [hstate_same] at h0
    have htri := (abs_sub _ _).trans (add_le_add h1 h0)
    have heq : (g t (runRecurrent h s₀ t x₁) - laplacianProb k t hkt 1 x₁ true) -
        (g t (runRecurrent h s₀ t x₁) - laplacianProb k t hkt 1 x₀ true) =
        laplacianProb k t hkt 1 x₀ true - laplacianProb k t hkt 1 x₁ true := by ring
    rw [heq] at htri; linarith
  obtain ⟨x_bad, hx_bad⟩ := hbad
  have hpos_wt :
      0 < (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure {x_bad} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), markovSeqPMF_apply,
      ENNReal.ofReal_pos]
    exact markovSeqWeight_pos_of_Ioo hP x_bad
  exact lt_of_lt_of_le hpos_wt (measure_mono (Set.singleton_subset_iff.mpr hx_bad))

/-- Disproof of the literal almost-sure hypothesis in `theory.tex:91` under
`dirichletKernelPrior k 1` for every finite-state recurrent model `(h, g, s₀)`. -/
theorem finiteStateRecurrent_not_ae_close {S : Type*} [Finite S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (T₀ : ℕ) :
    ∃ t ≥ T₀, ∃ ht : k ≤ t,
      ∀ᵐ P ∂dirichletKernelPrior k 1,
        0 < (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure
          {x | ε < |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true|} := by
  obtain ⟨t, htT₀, hkt, hall⟩ :=
    finiteStateRecurrent_not_all_close_of_Ioo h g s₀ hk hε0 hε1 T₀
  refine ⟨t, htT₀, hkt, ?_⟩
  have hae_pos : ∀ᵐ P ∂dirichletKernelPrior k 1,
      ∀ u : Fin k → Bool, ∀ i : Fin 2, 0 < P u i := by
    rw [Filter.eventually_all]
    exact fun u ↦ (dirichletKernelPrior_measurePreserving_eval k u).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_pos_dirichletMeasure
  have hae_sum : ∀ᵐ P ∂dirichletKernelPrior k 1,
      ∀ u : Fin k → Bool, ∑ i : Fin 2, P u i = 1 := by
    rw [Filter.eventually_all]
    exact fun u ↦ (dirichletKernelPrior_measurePreserving_eval k u).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure
  filter_upwards [hae_pos, hae_sum] with P hpos hsum
  refine hall P fun u ↦ ?_
  have hs := hsum u; rw [Fin.sum_univ_two] at hs
  exact ⟨hpos u 1, by linarith [hpos u 0]⟩

end Papers.arxiv_2502_10178
