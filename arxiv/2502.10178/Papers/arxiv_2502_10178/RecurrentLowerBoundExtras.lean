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

public import Papers.arxiv_2502_10178.LowerBoundWitness

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Extensions and Corollaries of the Recurrent Hidden-Memory Lower Bound

Formalizes additional corollaries and formulations of Theorem 2 (`thm:lower-bound`,
(`theory.tex:84-103`, `eq:41`) from *From Markov to Laplace: How Mamba In-Context Learns Markov
Chains* (`arXiv:2502.10178v2`):

## Main declarations

- Direct disproof forms of the literal `a.s.` pointwise convergence hypothesis
  (`finiteStateRecurrent_not_literal_ae`, `finiteStateRecurrent_ae_not_eventually_ae`,
  `finiteStateRecurrent_joint_error_pos`, `finiteStateRecurrent_dist_not_literal_ae`).
- Impossibility of high-probability convergence for time-invariant finite-state recurrent models
  (`finiteStateRecurrent_timeInvariant_not_highProb`,
  `finiteStateRecurrent_dist_timeInvariant_not_highProb`), and `p`-bit `d`-dimensional vector
  formulations of `thm:lower-bound` (`recurrent_lower_bound_bit_vec`,
  `recurrent_lower_bound_dist_bit_vec`).
- Full `Bool → ℝ` `ℓ_∞`-norm high-probability convergence
  (`FiniteStateRecurrentDistHighProbConvergence`), its memory lower bound
  (`recurrent_lower_bound_dist_high_prob`), and an explicit normalized witness
  (`exists_high_prob_finiteStateRecurrent_dist_witness`).
- Joint non-vacuity witnesses for all hypotheses of `recurrent_lower_bound_high_prob` and
  `recurrent_lower_bound_dist_high_prob` (`exists_nonvacuous_recurrent_lower_bound_hypotheses`,
  `exists_nonvacuous_recurrent_dist_lower_bound_hypotheses`).
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Direct disproof forms of literal `a.s.` pointwise convergence -/

private lemma measurable_markovSeqPMF_toMeasure (k t : ℕ) (hkt : k ≤ t)
    (ν : PMF (Fin k → Bool)) (s : Set (Fin t → Bool)) :
    Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
      (markovSeqPMF k ν P t).toMeasure s) := by
  classical
  have hwt : ∀ x : Fin t → Bool,
      Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
        markovSeqWeight k ν P t x) := by
    intro x
    simp_rw [markovSeqWeight_ge hkt, boolWeight_def]
    refine Measurable.const_mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) _
    have hcoord : Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
        P (contextAt k t x (k + i.1) (by omega) (by omega)) 1) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable.comp (measurable_pi_apply _)
    have hclamp : Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
        min (max (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1) 0) 1) :=
      (hcoord.max measurable_const).min measurable_const
    cases x ⟨k + i.1, by omega⟩
    · exact measurable_const.sub hclamp
    · simpa using hclamp
  have hterm : ∀ x : Fin t → Bool,
      Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
        s.indicator (markovSeqPMF k ν P t) x) := by
    intro x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_apply, hx, ↓reduceIte, markovSeqPMF_apply]
      exact ENNReal.measurable_ofReal.comp (hwt x)
    · simp only [Set.indicator_apply, hx, ↓reduceIte]
      exact measurable_const
  have hsum : (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
      (markovSeqPMF k ν P t).toMeasure s) =
      fun P ↦ ∑ x : Fin t → Bool, s.indicator (markovSeqPMF k ν P t) x := by
    ext P; exact PMF.toMeasure_apply_fintype _ _
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun x _ ↦ hterm x

/-- Direct negation of the literal `a.s.` pointwise convergence hypothesis (`theory.tex:91-94`,
`eq:41`) for any finite-state (possibly time-varying) recurrent architecture. -/
theorem finiteStateRecurrent_not_literal_ae {S : Type*} [Finite S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ¬ ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t, ∀ᵐ P ∂dirichletKernelPrior k 1,
      ∀ᵐ x ∂(markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure,
        |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true| ≤ ε := by
  rintro ⟨T₀, hT₀⟩
  obtain ⟨t, htT₀, ht, hae_pos⟩ :=
    finiteStateRecurrent_not_ae_close h g s₀ hk hε0 hε1 T₀
  have hae_le := hT₀ t htT₀ ht
  have : IsProbabilityMeasure (dirichletKernelPrior k 1) :=
    isProbabilityMeasure_dirichletKernelPrior k zero_lt_one
  obtain ⟨P, hposP, hleP⟩ := (hae_pos.and hae_le).exists
  have hzero : (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure
      {x | ε < |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true|} = 0 := by
    rw [ae_iff] at hleP
    simpa only [not_le] using hleP
  exact hposP.ne' hzero

/-- Joint prior-and-trajectory error positivity (`theory.tex:91-94`, `eq:41`): for every
finite-state recurrent model and threshold `T₀`, there exists `t ≥ max T₀ k` at which the
prior-expected error probability under `dirichletKernelPrior k 1` is strictly positive. -/
theorem finiteStateRecurrent_joint_error_pos {S : Type*} [Finite S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (T₀ : ℕ) :
    ∃ t ≥ T₀, ∃ ht : k ≤ t,
      0 < ∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure
        {x | ε < |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true|}
        ∂dirichletKernelPrior k 1 := by
  obtain ⟨t, htT₀, ht, hae_pos⟩ :=
    finiteStateRecurrent_not_ae_close h g s₀ hk hε0 hε1 T₀
  refine ⟨t, htT₀, ht, ?_⟩
  let s : Set (Fin t → Bool) :=
    {x | ε < |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true|}
  have hf_meas : Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
      (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure s) :=
    measurable_markovSeqPMF_toMeasure k t ht (PMF.uniformFintype (Fin k → Bool)) s
  rw [lintegral_pos_iff_support hf_meas, pos_iff_ne_zero]
  intro hzero
  have : IsProbabilityMeasure (dirichletKernelPrior k 1) :=
    isProbabilityMeasure_dirichletKernelPrior k zero_lt_one
  have hae_zero : ∀ᵐ P ∂dirichletKernelPrior k 1,
      ¬ (0 < (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure s) := by
    rw [ae_iff]
    convert hzero using 2
    ext P
    simp [Function.support, pos_iff_ne_zero]
  obtain ⟨P, h1, h2⟩ := (hae_pos.and hae_zero).exists
  exact h2 h1

/-! ### Impossibility of time-invariant finite-state high-probability convergence -/

private lemma dirichletKernelPrior_map_eval_one (k : ℕ) :
    (dirichletKernelPrior k 1).map
        (fun (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) u ↦ P u 1) =
      Measure.pi (fun _ : Fin k → Bool ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  have hφ : Measurable φ := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  have h1 : (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map φ =
      TauCeti.Probability.uniformMeasure 0 1 := by
    change (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map
      (fun x ↦ x 1) = _
    rw [TauCeti.Probability.map_eval_dirichletMeasure (fun _ ↦ zero_lt_one) 1]
    have hsum : (∑ j : Fin 2 with j ≠ 1, (1 : ℝ)) = 1 := by
      rw [Finset.sum_filter, Fin.sum_univ_two]; norm_num
    rw [hsum, TauCeti.Probability.betaMeasure_one_one]
  have hsf : ∀ _ : Fin k → Bool,
      SigmaFinite ((TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map φ) :=
    fun _ ↦ by rw [h1]; infer_instance
  rw [dirichletKernelPrior_def]
  have hmp := @Measure.pi_map_pi (Fin k → Bool) _ (fun _ ↦ EuclideanSpace ℝ (Fin 2))
    (fun _ ↦ ℝ) _ (fun _ ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) _
    (fun _ ↦ φ) hsf (fun _ ↦ hφ.aemeasurable)
  simpa [φ, h1] using hmp

private lemma uniformMeasure_Icc_pos {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    0 < TauCeti.Probability.uniformMeasure 0 1 (Set.Icc l r) := by
  rw [TauCeti.Probability.uniformMeasure_apply, show (ENNReal.ofReal (1 - 0))⁻¹ = 1 by simp,
    one_mul]
  have hle : ENNReal.ofReal (r - l) ≤ volume (Set.Icc l r ∩ Set.Ioc 0 1) := by
    have hsub : Set.Ioc l r ⊆ Set.Icc l r ∩ Set.Ioc 0 1 := fun x ⟨hx1, hx2⟩ ↦
      ⟨⟨hx1.le, hx2⟩, ⟨lt_of_le_of_lt hl hx1, hx2.trans hr⟩⟩
    rw [← Real.volume_Ioc]
    exact measure_mono hsub
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)) hle

private lemma markovSeqPMF_toMeasure_apply (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (s : Set (Fin t → Bool)) :
    (markovSeqPMF k ν P t).toMeasure s =
      ENNReal.ofReal (∑ y : Fin t → Bool, s.indicator (markovSeqWeight k ν P t) y) := by
  rw [PMF.toMeasure_apply_fintype]
  have hsum : ∑ y : Fin t → Bool, s.indicator (markovSeqPMF k ν P t) y =
      ∑ y : Fin t → Bool, ENNReal.ofReal (s.indicator (markovSeqWeight k ν P t) y) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ s <;> simp [hy, markovSeqPMF_apply]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
    Set.indicator_nonneg (fun _ _ ↦ markovSeqWeight_nonneg _ _ _ _ _) y)]

private lemma markovSeqWeight_cast {k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (x : Fin b → Bool) :
    markovSeqWeight k ν P b x = markovSeqWeight k ν P a (fun i ↦ x (Fin.cast hab i)) := by
  subst hab; rfl

private def snocLocal {t : ℕ} (y : Fin t → Bool) (b : Bool) : Fin (t + 1) → Bool :=
  fun idx ↦ if hi : idx.1 < t then y ⟨idx.1, hi⟩ else b

private lemma snocLocal_castSucc_last {t : ℕ} (x : Fin (t + 1) → Bool) :
    snocLocal (fun i : Fin t ↦ x i.castSucc) (x (Fin.last t)) = x := by
  ext i; dsimp [snocLocal]; split_ifs with hi
  · rfl
  · exact congrArg x (Fin.ext (by dsimp; omega))

private lemma appendSeq_snoc_cast {t m : ℕ} (y : Fin t → Bool) (z : Fin (m + 1) → Bool) :
    (fun i : Fin (t + m + 1) ↦ appendSeq y z (Fin.cast (Nat.add_assoc t m 1) i)) =
      snocLocal (appendSeq y (fun i : Fin m ↦ z i.castSucc)) (z (Fin.last m)) := by
  ext idx; simp only [appendSeq_apply, Fin.val_cast, snocLocal]; split_ifs with h1 h2 h3
  · rfl
  · exfalso; omega
  · rfl
  · exact congrArg z (Fin.ext (by dsimp; omega))

private lemma markovSeqWeight_snoc {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) (b : Bool) :
    markovSeqWeight k ν P (t + 1) (snocLocal y b) =
      markovSeqWeight k ν P t y * boolWeight (P (lastContext k t hkt y) 1) b := by
  rw [markovSeqWeight_ge hkt, markovSeqWeight_ge (by omega : k ≤ t + 1)]
  have hf : firstContext k (t + 1) (by omega) (snocLocal y b) = firstContext k t hkt y := by
    ext j; rw [firstContext_apply, firstContext_apply]; simp [snocLocal, show j.1 < t by omega]
  rw [hf]
  let e1 : Fin (t + 1 - k) ≃ Fin ((t - k) + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e1.symm, Fin.prod_univ_castSucc]
  have hhead : ∀ i : Fin (t - k),
      boolWeight (P (contextAt k (t + 1) (snocLocal y b) (k + (e1.symm i.castSucc).1)
        (by omega) (by omega)) 1) (snocLocal y b ⟨k + (e1.symm i.castSucc).1, by omega⟩) =
      boolWeight (P (contextAt k t y (k + i.1) (by omega) (by omega)) 1)
        (y ⟨k + i.1, by omega⟩) := fun i ↦ by
    have hi1 : (e1.symm i.castSucc).1 = i.1 := by simp [e1]
    have hctx : contextAt k (t + 1) (snocLocal y b) (k + (e1.symm i.castSucc).1)
        (by omega) (by omega) = contextAt k t y (k + i.1) (by omega) (by omega) := by
      ext j; rw [contextAt_apply, contextAt_apply]
      dsimp only [snocLocal]; rw [dite_eq_left (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    have hbit : snocLocal y b ⟨k + (e1.symm i.castSucc).1, by omega⟩ =
        y ⟨k + i.1, by omega⟩ := by
      dsimp only [snocLocal]; rw [dite_eq_left (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    rw [hctx, hbit]
  have hlast : boolWeight (P (contextAt k (t + 1) (snocLocal y b)
        (k + (e1.symm (Fin.last (t - k))).1) (by omega) (by omega)) 1)
        (snocLocal y b ⟨k + (e1.symm (Fin.last (t - k))).1, by omega⟩) =
      boolWeight (P (lastContext k t hkt y) 1) b := by
    have hil : (e1.symm (Fin.last (t - k))).1 = t - k := by simp [e1]
    have hctx : contextAt k (t + 1) (snocLocal y b) (k + (e1.symm (Fin.last (t - k))).1)
        (by omega) (by omega) = lastContext k t hkt y := by
      ext j; rw [contextAt_apply, lastContext_apply]
      dsimp only [snocLocal]; rw [dite_eq_left (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    rw [hctx, show snocLocal y b ⟨k + (e1.symm (Fin.last (t - k))).1, by omega⟩ = b by
      dsimp only [snocLocal]; rw [dite_eq_right (by omega)]]
  rw [Finset.prod_congr rfl fun i _ ↦ hhead i, hlast]; ring

private lemma markovSeqWeight_append_ge {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha0 : 0 ≤ a)
    (hP : ∀ u, P u 1 ∈ Set.Icc a (1 - a)) (y : Fin t → Bool) :
    ∀ {n : ℕ} (z : Fin n → Bool),
      a ^ n * markovSeqWeight k ν P t y ≤ markovSeqWeight k ν P (t + n) (appendSeq y z)
  | 0, z => by
    have hz : appendSeq y z = fun i : Fin (t + 0) ↦ y (Fin.cast (Nat.add_zero t) i) := by
      ext i; simp [appendSeq_apply]
    rw [pow_zero, one_mul, markovSeqWeight_cast (Nat.add_zero t), hz]
  | n + 1, z => by
    rw [markovSeqWeight_cast (Nat.add_assoc t n 1), appendSeq_snoc_cast,
      markovSeqWeight_snoc (by omega)]
    set z' : Fin n → Bool := fun i ↦ z i.castSucc
    set u := lastContext k (t + n) (by omega) (appendSeq y z')
    have hbw : a ≤ boolWeight (P u 1) (z (Fin.last n)) := by
      rw [boolWeight_eq_of_mem_Icc ⟨ha0.trans (hP u).1, (hP u).2.trans (by linarith)⟩]
      cases z (Fin.last n) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        linarith [(hP u).1, (hP u).2]
    have ih := markovSeqWeight_append_ge hkt ν ha0 hP y z'
    calc a ^ (n + 1) * markovSeqWeight k ν P t y
        = (a ^ n * markovSeqWeight k ν P t y) * a := by ring
      _ ≤ markovSeqWeight k ν P (t + n) (appendSeq y z') * a :=
          mul_le_mul_of_nonneg_right ih ha0
      _ ≤ markovSeqWeight k ν P (t + n) (appendSeq y z') *
            boolWeight (P u 1) (z (Fin.last n)) :=
          mul_le_mul_of_nonneg_left hbw (markovSeqWeight_nonneg _ _ _ _ _)

private lemma sum_markovSeqWeight_append_const {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) :
    ∀ m : ℕ, ∑ z : Fin m → Bool, markovSeqWeight k ν P (t + m) (appendSeq y z) =
      markovSeqWeight k ν P t y
  | 0 => by
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
      (fun z _ hz ↦ absurd (funext fun i ↦ Fin.elim0 i) hz)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hz : appendSeq y (Fin.elim0 : Fin 0 → Bool) =
        fun i : Fin (t + 0) ↦ y (Fin.cast (Nat.add_zero t) i) := by
      ext i; simp [appendSeq_apply]
    rw [markovSeqWeight_cast (Nat.add_zero t), hz]
  | m + 1 => by
    let snocEquivM : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun z ↦ (fun i ↦ z i.castSucc, z (Fin.last m))
        invFun := fun p ↦ snocLocal p.1 p.2
        left_inv := snocLocal_castSucc_last
        right_inv := fun p ↦ Prod.ext
          (funext fun i ↦ by dsimp [snocLocal]; simp [i.2]) (by dsimp [snocLocal]; simp) }
    rw [← Equiv.sum_comp snocEquivM.symm, Fintype.sum_prod_type]
    have hterm : ∀ (z0 : Fin m → Bool) (b : Bool),
        markovSeqWeight k ν P (t + (m + 1)) (appendSeq y (snocEquivM.symm (z0, b))) =
          markovSeqWeight k ν P (t + m) (appendSeq y z0) *
            boolWeight (P (lastContext k (t + m) (by omega) (appendSeq y z0)) 1) b := by
      intro z0 b
      rw [markovSeqWeight_cast (Nat.add_assoc t m 1), appendSeq_snoc_cast,
        markovSeqWeight_snoc (by omega)]
      have h1 : (fun i : Fin m ↦ snocEquivM.symm (z0, b) i.castSucc) = z0 :=
        congrArg Prod.fst (snocEquivM.apply_symm_apply (z0, b))
      have h2 : snocEquivM.symm (z0, b) (Fin.last m) = b :=
        congrArg Prod.snd (snocEquivM.apply_symm_apply (z0, b))
      rw [h1, h2]
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool, add_comm (boolWeight _ true),
      boolWeight_sum, mul_one]
    exact sum_markovSeqWeight_append_const hkt ν P y m

private lemma runRecurrentFrom_timeInvariant {S : Type*} (h : S → Bool → S) (s : S) (t₀ : ℕ) :
    ∀ (m : ℕ) (y : Fin m → Bool),
      runRecurrentFrom (fun _ ↦ h) s t₀ m y = runRecurrent (fun _ ↦ h) s m y
  | 0, _ => by rw [runRecurrentFrom_zero, runRecurrent_zero]
  | m + 1, y => by
    rw [runRecurrentFrom_succ, runRecurrent_succ, runRecurrentFrom_timeInvariant h s t₀ m]

private lemma runRecurrent_cast_timeInvariant {S : Type*} (h : S → Bool → S) (s₀ : S) {a b : ℕ}
    (hab : a = b) (x : Fin b → Bool) :
    runRecurrent (fun _ ↦ h) s₀ b x =
      runRecurrent (fun _ ↦ h) s₀ a (fun i ↦ x (Fin.cast hab i)) := by
  subst hab; rfl

private lemma lastContext_cast {k a b : ℕ} (hab : a = b) (ha : k ≤ a) (hb : k ≤ b)
    (x : Fin b → Bool) :
    lastContext k b hb x = lastContext k a ha (fun i ↦ x (Fin.cast hab i)) := by
  subst hab; rfl

private def stepN {S : Type*} (h : S → Bool → S) {k : ℕ}
    (v : (Fin k → Bool) × S) (n : ℕ) (z : Fin n → Bool) : (Fin k → Bool) × S :=
  (shiftContextN v.1 n z, runRecurrent (fun _ ↦ h) v.2 n z)

private lemma stepN_cast {S : Type*} (h : S → Bool → S) {k a b : ℕ} (hab : a = b)
    (v : (Fin k → Bool) × S) (z : Fin b → Bool) :
    stepN h v b z = stepN h v a (fun i ↦ z (Fin.cast hab i)) := by
  subst hab; rfl

private lemma stepN_add {S : Type*} (h : S → Bool → S) {k a b : ℕ}
    (v : (Fin k → Bool) × S) (y : Fin a → Bool) (z : Fin b → Bool) :
    stepN h v (a + b) (appendSeq y z) = stepN h (stepN h v a y) b z := by
  refine Prod.ext (shiftContextN_add v.1 a b y z) ?_
  dsimp [stepN]
  rw [runRecurrent_appendSeq, runRecurrentFrom_timeInvariant]

private lemma stepN_split {S : Type*} (h : S → Bool → S) {k m n : ℕ} (hm : m ≤ n)
    (v : (Fin k → Bool) × S) (z : Fin n → Bool) :
    stepN h v n z =
      stepN h (stepN h v m (fun i ↦ z ⟨i.1, by omega⟩)) (n - m)
        (fun j ↦ z ⟨m + j.1, by omega⟩) := by
  rw [stepN_cast h (Nat.add_sub_of_le hm) v z, ← stepN_add]
  congr 1; ext idx
  rw [appendSeq_apply]; split_ifs
  · rfl
  · exact congrArg z (Fin.ext (by dsimp; omega))

private def Reach {S : Type*} (h : S → Bool → S) {k : ℕ}
    (v w : (Fin k → Bool) × S) : Prop :=
  ∃ (n : ℕ) (z : Fin n → Bool), stepN h v n z = w

private lemma reach_refl {S : Type*} (h : S → Bool → S) {k : ℕ}
    (v : (Fin k → Bool) × S) : Reach h v v :=
  ⟨0, Fin.elim0,
    Prod.ext (shiftContextN_zero _ Fin.elim0) (runRecurrent_zero _ _ Fin.elim0)⟩

private lemma reach_trans {S : Type*} (h : S → Bool → S) {k : ℕ}
    {v₁ v₂ v₃ : (Fin k → Bool) × S} (h12 : Reach h v₁ v₂) (h23 : Reach h v₂ v₃) :
    Reach h v₁ v₃ := by
  rcases h12 with ⟨n₁, z₁, rfl⟩
  rcases h23 with ⟨n₂, z₂, rfl⟩
  exact ⟨n₁ + n₂, appendSeq z₁ z₂, stepN_add h v₁ z₁ z₂⟩

private lemma reach_le_card {S : Type*} [Fintype S] (h : S → Bool → S) {k : ℕ}
    {v w : (Fin k → Bool) × S} (hr : Reach h v w) :
    ∃ n ≤ Fintype.card ((Fin k → Bool) × S), ∃ z : Fin n → Bool, stepN h v n z = w := by
  classical
  let n := Nat.find hr
  obtain ⟨z, hz⟩ := Nat.find_spec hr
  refine ⟨n, ?_, z, hz⟩
  by_contra hlt
  push Not at hlt
  let f : Fin (n + 1) → (Fin k → Bool) × S :=
    fun t ↦ stepN h v t.1 (fun i : Fin t.1 ↦ z ⟨i.1, by omega⟩)
  obtain ⟨r₁, r₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨i, j, hij, hij_eq⟩ : ∃ i j : Fin (n + 1), i.1 < j.1 ∧ f i = f j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hlt'
    · exact ⟨r₁, r₂, hlt', heq⟩
    · exact ⟨r₂, r₁, hlt', heq.symm⟩
  have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
  have hi_le : i.1 ≤ n := hij.le.trans hj_le
  let z' : Fin (i.1 + (n - j.1)) → Bool :=
    appendSeq (fun a : Fin i.1 ↦ z ⟨a.1, by omega⟩)
      (fun b : Fin (n - j.1) ↦ z ⟨j.1 + b.1, by omega⟩)
  have hreach' : stepN h v (i.1 + (n - j.1)) z' = w := by
    calc stepN h v (i.1 + (n - j.1)) z'
        = stepN h (f i) (n - j.1) (fun b ↦ z ⟨j.1 + b.1, by omega⟩) :=
            stepN_add h v _ _
      _ = stepN h (f j) (n - j.1) (fun b ↦ z ⟨j.1 + b.1, by omega⟩) := by rw [hij_eq]
      _ = stepN h v n z := (stepN_split h hj_le v z).symm
      _ = w := hz
  exact Nat.find_min hr (by omega : i.1 + (n - j.1) < n) ⟨z', hreach'⟩

private lemma exists_terminal_vertex {S : Type*} [Finite S] (h : S → Bool → S) {k : ℕ}
    (v₀ : (Fin k → Bool) × S) :
    ∃ w : (Fin k → Bool) × S,
      Reach h v₀ w ∧ ∀ w' : (Fin k → Bool) × S, Reach h w w' → Reach h w' w := by
  classical
  let _ := Fintype.ofFinite S
  let reachSet : (Fin k → Bool) × S → Finset ((Fin k → Bool) × S) :=
    fun v ↦ Finset.univ.filter (Reach h v ·)
  have hmem_self : ∀ v, v ∈ reachSet v := fun v ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, reach_refl h v⟩
  obtain ⟨w, hw_mem, hw_min⟩ :=
    Finset.exists_min_image (reachSet v₀) (fun v ↦ (reachSet v).card) ⟨v₀, hmem_self v₀⟩
  refine ⟨w, (Finset.mem_filter.mp hw_mem).2, fun w' hww' ↦ ?_⟩
  have hw'_in_v₀ : w' ∈ reachSet v₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_trans h (Finset.mem_filter.mp hw_mem).2 hww'⟩
  have hsub : reachSet w' ⊆ reachSet w := fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_trans h hww' (Finset.mem_filter.mp hu).2⟩
  have heq : reachSet w' = reachSet w :=
    Finset.eq_of_subset_of_card_le hsub (hw_min w' hw'_in_v₀)
  have hw_in_w' : w ∈ reachSet w' := heq ▸ hmem_self w
  exact (Finset.mem_filter.mp hw_in_w').2

/-- No time-invariant finite-state recurrent model satisfies
`FiniteStateRecurrentHighProbConvergence` for `1 ≤ k` and `0 < ε < 1/2`. -/
theorem finiteStateRecurrent_timeInvariant_not_highProb {S : Type*} [Finite S]
    (h : S → Bool → S) (g : S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ¬ FiniteStateRecurrentHighProbConvergence k ε (fun _ ↦ h) (fun _ ↦ g) s₀ := by
  intro hHP
  let _ := Fintype.ofFinite S
  let u₀ : Fin k → Bool := fun _ ↦ false
  let v₀ : (Fin k → Bool) × S := (u₀, runRecurrent (fun _ ↦ h) s₀ k u₀)
  obtain ⟨wStar, hreach_v₀, hreturn⟩ := exists_terminal_vertex h v₀
  let M : ℕ := Fintype.card ((Fin k → Bool) × S)
  obtain ⟨L₀, hL₀_le, z₀, hz₀⟩ := reach_le_card h hreach_v₀
  rcases wStar with ⟨uStar, sStar⟩
  let γ : ℝ := (1 / 2 - ε) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let a : ℝ := (1 / 2 - ε) / 8
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha12 : a ≤ 1 / 2 := by dsimp [a]; linarith
  have ha_le1 : a ≤ 1 := by linarith
  let I_star : Set ℝ :=
    if g sStar ≤ 1 / 2 then Set.Icc (1 - 2 * a) (1 - a) else Set.Icc a (2 * a)
  let Φ : ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) → (Fin k → Bool) → ℝ := fun P u ↦ P u 1
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun u ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable.comp (measurable_pi_apply u)
  let B_coords : Set ((Fin k → Bool) → ℝ) :=
    Set.univ.pi fun u ↦ if u = uStar then I_star else Set.Icc a (1 - a)
  have hBc_meas : MeasurableSet B_coords := MeasurableSet.univ_pi fun u ↦ by
    by_cases hu : u = uStar
    · simp only [hu, ↓reduceIte, I_star]; split_ifs <;> exact measurableSet_Icc
    · simp only [hu, ↓reduceIte]; exact measurableSet_Icc
  let B : Set ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) := Φ ⁻¹' B_coords
  have hB_meas : MeasurableSet B := hΦ_meas hBc_meas
  have hB_pos : 0 < dirichletKernelPrior k 1 B := by
    rw [show B = Φ ⁻¹' B_coords from rfl, ← Measure.map_apply hΦ_meas hBc_meas,
      dirichletKernelPrior_map_eval_one, Measure.pi_pi]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro u _
    rw [← pos_iff_ne_zero]
    by_cases hu : u = uStar
    · simp only [hu, ↓reduceIte, I_star]
      split_ifs
      · exact uniformMeasure_Icc_pos (by dsimp [a]; linarith) (by dsimp [a]; linarith)
          (by dsimp [a]; linarith)
      · exact uniformMeasure_Icc_pos ha0.le (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    · simp only [hu, ↓reduceIte]
      exact uniformMeasure_Icc_pos ha0.le (by dsimp [a]; linarith) (by dsimp [a]; linarith)
  have hB_Icc : ∀ P ∈ B, ∀ u, P u 1 ∈ Set.Icc a (1 - a) := by
    intro P hP u
    have hu := hP u (Set.mem_univ u)
    by_cases heq : u = uStar
    · subst heq
      simp only [↓reduceIte, I_star, Φ] at hu
      split_ifs at hu
      · exact ⟨by dsimp [a] at *; linarith [hu.1], hu.2⟩
      · exact ⟨hu.1, by dsimp [a] at *; linarith [hu.2]⟩
    · simpa [heq] using hu
  have hB_sep : ∀ P ∈ B, ε + 2 * γ ≤ |g sStar - P uStar 1| := by
    intro P hP
    have hu := hP uStar (Set.mem_univ uStar)
    simp only [↓reduceIte, I_star] at hu
    split_ifs at hu with hg
    · have hge : ε + 2 * γ ≤ P uStar 1 - g sStar := by
        dsimp [γ, a] at *; linarith [hu.1]
      exact hge.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hlt : 1 / 2 < g sStar := lt_of_not_ge hg
      have hge : ε + 2 * γ ≤ g sStar - P uStar 1 := by
        dsimp [γ, a] at *; linarith [hu.2]
      exact hge.trans (le_abs_self _)
  have hprob_prior : IsProbabilityMeasure (dirichletKernelPrior k 1) :=
    isProbabilityMeasure_dirichletKernelPrior k zero_lt_one
  have hB_ne_top : dirichletKernelPrior k 1 B ≠ ⊤ := measure_ne_top _ _
  let pB : ℝ := (dirichletKernelPrior k 1 B).toReal
  have hpB_pos : 0 < pB := ENNReal.toReal_pos hB_pos.ne' hB_ne_top
  have hpB_eq : ENNReal.ofReal pB = dirichletKernelPrior k 1 B := ENNReal.ofReal_toReal hB_ne_top
  let c_star : ℝ := (2 ^ k : ℝ)⁻¹ * a ^ (L₀ + M)
  have hc_star_pos : 0 < c_star := by positivity
  let α : ℝ := c_star / (2 * ((M : ℝ) + 1))
  have hα_pos : 0 < α := by positivity
  obtain ⟨T₂, hT₂k, hT₂⟩ := laplacianProb_bad_measure_le hk ha0 ha12 hγ hα_pos
  let δ : ℝ := (pB * c_star) / (4 * ((M : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  rw [finiteStateRecurrentHighProbConvergence_iff] at hHP
  obtain ⟨T₁, hT₁⟩ := hHP δ hδ_pos
  let t₀ : ℕ := max T₁ (max T₂ L₀)
  have ht₀_T₁ : T₁ ≤ t₀ := le_max_left _ _
  have ht₀_T₂ : T₂ ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀_L₀ : L₀ ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have ht₀_k : k ≤ t₀ := hT₂k.trans ht₀_T₂
  let ν := PMF.uniformFintype (Fin k → Bool)
  let x_pre : Fin (k + L₀) → Bool := appendSeq u₀ z₀
  have hx_pre_ctx : lastContext k (k + L₀) (by omega) x_pre = uStar := by
    have h0 : lastContext k k le_rfl u₀ = u₀ := by ext j; simp [lastContext_apply]
    have hsc := shiftContextN_lastContext le_rfl u₀ L₀ z₀
    rw [h0] at hsc
    rw [← hsc]
    exact congrArg Prod.fst hz₀
  have hx_pre_state : runRecurrent (fun _ ↦ h) s₀ (k + L₀) x_pre = sStar := by
    rw [runRecurrent_appendSeq, runRecurrentFrom_timeInvariant]
    exact congrArg Prod.snd hz₀
  have hlen_mid : (k + L₀) + (t₀ - L₀) = t₀ + k := by omega
  let y_fn : (Fin (t₀ - L₀) → Bool) → (Fin (t₀ + k) → Bool) :=
    fun ym i ↦ appendSeq x_pre ym (Fin.cast hlen_mid.symm i)
  have hy_inj : Function.Injective y_fn := fun ym₁ ym₂ heq ↦ by
    ext j
    have h1 : ym₁ j = y_fn ym₁ ⟨k + L₀ + j.1, by omega⟩ := by
      dsimp [y_fn]
      rw [appendSeq_apply, dite_eq_right (by dsimp; omega)]
      exact congrArg ym₁ (Fin.ext (by dsimp; omega))
    have h2 : ym₂ j = y_fn ym₂ ⟨k + L₀ + j.1, by omega⟩ := by
      dsimp [y_fn]
      rw [appendSeq_apply, dite_eq_right (by dsimp; omega)]
      exact congrArg ym₂ (Fin.ext (by dsimp; omega))
    rw [h1, h2, heq]
  have hy_step : ∀ ym : Fin (t₀ - L₀) → Bool,
      (lastContext k (t₀ + k) (by omega) (y_fn ym),
        runRecurrent (fun _ ↦ h) s₀ (t₀ + k) (y_fn ym)) =
      stepN h (uStar, sStar) (t₀ - L₀) ym := by
    intro ym
    refine Prod.ext ?_ ?_
    · dsimp [stepN]
      rw [lastContext_cast hlen_mid (by omega) (by omega) (y_fn ym)]
      have hcast_eq : (fun i : Fin (k + L₀ + (t₀ - L₀)) ↦ y_fn ym (Fin.cast hlen_mid i)) =
          appendSeq x_pre ym := by ext i; rfl
      rw [hcast_eq, ← shiftContextN_lastContext (by omega : k ≤ k + L₀) x_pre (t₀ - L₀) ym,
        hx_pre_ctx]
    · dsimp [stepN]
      rw [runRecurrent_cast_timeInvariant h s₀ hlen_mid (y_fn ym)]
      have hcast_eq : (fun i : Fin (k + L₀ + (t₀ - L₀)) ↦ y_fn ym (Fin.cast hlen_mid i)) =
          appendSeq x_pre ym := by ext i; rfl
      rw [hcast_eq, runRecurrent_appendSeq, runRecurrentFrom_timeInvariant, hx_pre_state]
  have hret_ym : ∀ ym : Fin (t₀ - L₀) → Bool,
      ∃ r ≤ M, ∃ z : Fin r → Bool,
        stepN h (stepN h (uStar, sStar) (t₀ - L₀) ym) r z = (uStar, sStar) := fun ym ↦
    reach_le_card h (hreturn _ ⟨t₀ - L₀, ym, rfl⟩)
  choose r_fn hr_le z_fn hz_ret using hret_ym
  let x_at (r : Fin (M + 1)) (ym : Fin (t₀ - L₀) → Bool) : Fin (t₀ + r.1 + k) → Bool :=
    fun i ↦ if h1 : i.1 < t₀ + k then y_fn ym ⟨i.1, h1⟩
      else if h2 : i.1 - (t₀ + k) < r_fn ym then z_fn ym ⟨i.1 - (t₀ + k), h2⟩
      else false
  have hx_at_inj : ∀ r : Fin (M + 1), Function.Injective (x_at r) := by
    intro r ym₁ ym₂ heq
    refine hy_inj (funext fun i ↦ ?_)
    have h := congrFun heq ⟨i.1, by omega⟩
    have hi : (⟨i.1, by omega⟩ : Fin (t₀ + r.1 + k)).1 < t₀ + k := i.2
    simp only [x_at, hi, ↓reduceDIte] at h
    exact h
  have hx_at_cast : ∀ (r : Fin (M + 1)) (ym : Fin (t₀ - L₀) → Bool) (hym : r_fn ym = r.1)
      (hlen : (t₀ + k) + r_fn ym = t₀ + r.1 + k),
      x_at r ym = fun i ↦ appendSeq (y_fn ym) (z_fn ym) (Fin.cast hlen.symm i) := by
    intro r ym hym hlen
    ext i
    dsimp [x_at]
    rw [appendSeq_apply]
    have hi_lt : i.1 < t₀ + r.1 + k := i.2
    by_cases hi : i.1 < t₀ + k
    · simp only [Fin.val_cast, hi, ↓reduceDIte]
    · have h2 : i.1 - (t₀ + k) < r_fn ym := by rw [hym]; omega
      simp only [Fin.val_cast, hi, h2, ↓reduceDIte]
  let A_set (r : Fin (M + 1)) : Set (Fin (t₀ + r.1 + k) → Bool) :=
    {x | lastContext k (t₀ + r.1 + k) (by omega) x = uStar ∧
      runRecurrent (fun _ ↦ h) s₀ (t₀ + r.1 + k) x = sStar}
  have hx_at_mem : ∀ (r : Fin (M + 1)) (ym : Fin (t₀ - L₀) → Bool),
      r_fn ym = r.1 → x_at r ym ∈ A_set r := by
    intro r ym hym
    have hlen : (t₀ + k) + r_fn ym = t₀ + r.1 + k := by omega
    rw [hx_at_cast r ym hym hlen]
    have hstep_ym := hy_step ym
    have hret := hz_ret ym
    constructor
    · rw [lastContext_cast hlen (by omega) (by omega)]
      have hcast_id : (fun i : Fin ((t₀ + k) + r_fn ym) ↦
          appendSeq (y_fn ym) (z_fn ym) (Fin.cast hlen.symm (Fin.cast hlen i))) =
          appendSeq (y_fn ym) (z_fn ym) := by ext i; rfl
      rw [hcast_id,
        ← shiftContextN_lastContext (by omega : k ≤ t₀ + k) (y_fn ym) (r_fn ym) (z_fn ym)]
      have hfst := congrArg Prod.fst hstep_ym
      dsimp at hfst
      rw [hfst]
      exact congrArg Prod.fst hret
    · rw [runRecurrent_cast_timeInvariant h s₀ hlen]
      have hcast_id : (fun i : Fin ((t₀ + k) + r_fn ym) ↦
          appendSeq (y_fn ym) (z_fn ym) (Fin.cast hlen.symm (Fin.cast hlen i))) =
          appendSeq (y_fn ym) (z_fn ym) := by ext i; rfl
      rw [hcast_id, runRecurrent_appendSeq, runRecurrentFrom_timeInvariant]
      have hsnd := congrArg Prod.snd hstep_ym
      dsimp at hsnd
      rw [hsnd]
      exact congrArg Prod.snd hret
  have hA_sum_ge : ∀ P ∈ B, ENNReal.ofReal c_star ≤
      ∑ r : Fin (M + 1), (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (A_set r) := by
    intro P hP
    have hPIcc := hB_Icc P hP
    have hpre_wt : (2 ^ k : ℝ)⁻¹ * a ^ L₀ ≤ markovSeqWeight k ν P (k + L₀) x_pre := by
      have hk_wt : markovSeqWeight k ν P k u₀ = (2 ^ k : ℝ)⁻¹ := by
        rw [markovSeqWeight_ge le_rfl]
        have hprod : (∏ i : Fin (k - k),
            boolWeight (P (contextAt k k u₀ (k + i.1) (by omega) (by omega)) 1)
              (u₀ ⟨k + i.1, by omega⟩)) = 1 :=
          Finset.prod_eq_one fun i _ ↦ absurd i.2 (by omega)
        rw [hprod, mul_one, PMF.uniformFintype_apply, ENNReal.toReal_inv]
        simp [Fintype.card_bool, Fintype.card_fin]
      have hge := markovSeqWeight_append_ge le_rfl ν ha0.le hPIcc u₀ z₀
      rw [hk_wt] at hge
      linarith
    have hsum_mid : (2 ^ k : ℝ)⁻¹ * a ^ L₀ ≤
        ∑ ym : Fin (t₀ - L₀) → Bool, markovSeqWeight k ν P (t₀ + k) (y_fn ym) := by
      have hcast_sum : ∑ ym : Fin (t₀ - L₀) → Bool, markovSeqWeight k ν P (t₀ + k) (y_fn ym) =
          ∑ ym : Fin (t₀ - L₀) → Bool,
            markovSeqWeight k ν P ((k + L₀) + (t₀ - L₀)) (appendSeq x_pre ym) := by
        refine Finset.sum_congr rfl fun ym _ ↦ ?_
        rw [markovSeqWeight_cast hlen_mid]; rfl
      rw [hcast_sum, sum_markovSeqWeight_append_const (by omega : k ≤ k + L₀) ν P x_pre]
      exact hpre_wt
    have hr_bound : ∀ r : Fin (M + 1),
        (∑ ym ∈ Finset.univ.filter (fun ym ↦ r_fn ym = r.1),
            a ^ M * markovSeqWeight k ν P (t₀ + k) (y_fn ym)) ≤
          ∑ x : Fin (t₀ + r.1 + k) → Bool,
            (A_set r).indicator (markovSeqWeight k ν P (t₀ + r.1 + k)) x := by
      intro r
      classical
      let S_r := Finset.univ.filter (fun ym : Fin (t₀ - L₀) → Bool ↦ r_fn ym = r.1)
      have hle_wt : ∑ ym ∈ S_r, a ^ M * markovSeqWeight k ν P (t₀ + k) (y_fn ym) ≤
          ∑ ym ∈ S_r, markovSeqWeight k ν P (t₀ + r.1 + k) (x_at r ym) := by
        refine Finset.sum_le_sum fun ym hym ↦ ?_
        have hym' : r_fn ym = r.1 := (Finset.mem_filter.mp hym).2
        have hlen : (t₀ + k) + r_fn ym = t₀ + r.1 + k := by omega
        rw [hx_at_cast r ym hym' hlen, markovSeqWeight_cast hlen]
        have happ_eq : (fun i : Fin ((t₀ + k) + r_fn ym) ↦
            appendSeq (y_fn ym) (z_fn ym) (Fin.cast hlen.symm (Fin.cast hlen i))) =
            appendSeq (y_fn ym) (z_fn ym) := by ext i; rfl
        rw [happ_eq]
        have hpow_le : a ^ M ≤ a ^ r_fn ym :=
          pow_le_pow_of_le_one ha0.le ha_le1 (hr_le ym)
        calc a ^ M * markovSeqWeight k ν P (t₀ + k) (y_fn ym)
            ≤ a ^ r_fn ym * markovSeqWeight k ν P (t₀ + k) (y_fn ym) :=
                mul_le_mul_of_nonneg_right hpow_le (markovSeqWeight_nonneg _ _ _ _ _)
          _ ≤ markovSeqWeight k ν P ((t₀ + k) + r_fn ym) (appendSeq (y_fn ym) (z_fn ym)) :=
                markovSeqWeight_append_ge (by omega : k ≤ t₀ + k) ν ha0.le hPIcc
                  (y_fn ym) (z_fn ym)
      refine hle_wt.trans ?_
      rw [← Finset.sum_image (f := fun x ↦ markovSeqWeight k ν P (t₀ + r.1 + k) x)
        (fun ym₁ _ ym₂ _ heq ↦ hx_at_inj r heq)]
      simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ markovSeqWeight_nonneg _ _ _ _ _)
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨ym, hym, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_at_mem r ym (Finset.mem_filter.mp hym).2⟩
    have hsum_all : c_star ≤ ∑ r : Fin (M + 1),
        ∑ x : Fin (t₀ + r.1 + k) → Bool,
          (A_set r).indicator (markovSeqWeight k ν P (t₀ + r.1 + k)) x := by
      have hfib : (∑ r : Fin (M + 1),
            ∑ ym ∈ Finset.univ.filter (fun ym ↦ r_fn ym = r.1),
              a ^ M * markovSeqWeight k ν P (t₀ + k) (y_fn ym)) =
          ∑ ym : Fin (t₀ - L₀) → Bool,
            a ^ M * markovSeqWeight k ν P (t₀ + k) (y_fn ym) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ym _ ↦ ?_
        let r0 : Fin (M + 1) := ⟨r_fn ym, Nat.lt_succ_of_le (hr_le ym)⟩
        rw [Finset.sum_eq_single r0]
        · simp [r0]
        · intro r _ hrne
          rw [ite_eq_right_iff]
          intro heq
          exact absurd (Fin.ext heq) hrne.symm
        · intro hmem
          exact absurd (Finset.mem_univ r0) hmem
      calc c_star
          = a ^ M * ((2 ^ k : ℝ)⁻¹ * a ^ L₀) := by
              dsimp [c_star]; rw [pow_add]; ring
        _ ≤ a ^ M * ∑ ym : Fin (t₀ - L₀) → Bool, markovSeqWeight k ν P (t₀ + k) (y_fn ym) :=
              mul_le_mul_of_nonneg_left hsum_mid (pow_nonneg ha0.le M)
        _ = ∑ ym : Fin (t₀ - L₀) → Bool, a ^ M * markovSeqWeight k ν P (t₀ + k) (y_fn ym) := by
              rw [Finset.mul_sum]
        _ = ∑ r : Fin (M + 1),
              ∑ ym ∈ Finset.univ.filter (fun ym ↦ r_fn ym = r.1),
                a ^ M * markovSeqWeight k ν P (t₀ + k) (y_fn ym) := hfib.symm
        _ ≤ ∑ r : Fin (M + 1), ∑ x : Fin (t₀ + r.1 + k) → Bool,
              (A_set r).indicator (markovSeqWeight k ν P (t₀ + r.1 + k)) x :=
              Finset.sum_le_sum fun r _ ↦ hr_bound r
    simp_rw [markovSeqPMF_toMeasure_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ Finset.sum_nonneg fun x _ ↦
      Set.indicator_nonneg (fun _ _ ↦ markovSeqWeight_nonneg _ _ _ _ _) x)]
    exact ENNReal.ofReal_le_ofReal hsum_all
  let bad_x (r : Fin (M + 1)) : Set (Fin (t₀ + r.1 + k) → Bool) :=
    {x | ε < |g (runRecurrent (fun _ ↦ h) s₀ (t₀ + r.1 + k) x) -
      laplacianProb k (t₀ + r.1 + k) (by omega) 1 x true|}
  have hbad_sum_ge : ∀ P ∈ B, ENNReal.ofReal (c_star / 2) ≤
      ∑ r : Fin (M + 1), (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r) := by
    intro P hP
    have hr_sub : ∀ r : Fin (M + 1),
        (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (A_set r) ≤
          (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r) + ENNReal.ofReal α := by
      intro r
      let bad_y : Set (Fin (t₀ + r.1) → Bool) :=
        {y | ∃ u : Fin k → Bool,
          γ < |laplacianProb k (t₀ + r.1 + k) (by omega) 1 (appendSeq y u) true - P u 1|}
      let bad_pre : Set (Fin (t₀ + r.1 + k) → Bool) :=
        {x | (fun i : Fin (t₀ + r.1) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) ∈ bad_y}
      have hA_sub : A_set r ⊆ bad_x r ∪ bad_pre := by
        intro x ⟨hx_ctx, hx_st⟩
        by_cases hpre : x ∈ bad_pre
        · exact Or.inr hpre
        · refine Or.inl ?_
          let y : Fin (t₀ + r.1) → Bool := fun i ↦ x ⟨i.1, by omega⟩
          have hy_good :
              |laplacianProb k (t₀ + r.1 + k) (by omega) 1 (appendSeq y uStar) true -
                P uStar 1| ≤ γ := by
            by_contra hlt
            exact hpre ⟨uStar, not_le.mp hlt⟩
          have hxy : appendSeq y uStar = x := by
            ext i
            rw [appendSeq_apply]
            split_ifs with hi
            · rfl
            · have hu := congrArg (fun f ↦ f ⟨i.1 - (t₀ + r.1), by omega⟩) hx_ctx
              rw [lastContext_apply] at hu
              rw [← hu]
              exact congrArg x (Fin.ext (by dsimp; omega))
          rw [hxy] at hy_good
          have hsep := hB_sep P hP
          have htri := abs_sub_le (g sStar)
            (laplacianProb k (t₀ + r.1 + k) (by omega) 1 x true) (P uStar 1)
          change ε < |g (runRecurrent (fun _ ↦ h) s₀ (t₀ + r.1 + k) x) -
            laplacianProb k (t₀ + r.1 + k) (by omega) 1 x true|
          rw [hx_st]
          linarith
      have hpre_meas :
          (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure bad_pre ≤ ENNReal.ofReal α := by
        rw [show bad_pre = {x : Fin (t₀ + r.1 + k) → Bool |
            (fun i : Fin (t₀ + r.1) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) ∈ bad_y} from rfl,
          markovSeqPMF_prefix_eq (by omega : k ≤ t₀ + r.1) (by omega : t₀ + r.1 ≤ t₀ + r.1 + k)
            ν P bad_y]
        exact hT₂ (t₀ + r.1) (by omega) (by omega) P (hB_Icc P hP)
      calc (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (A_set r)
          ≤ (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r ∪ bad_pre) :=
              measure_mono hA_sub
        _ ≤ (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r) +
              (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure bad_pre :=
              measure_union_le _ _
        _ ≤ (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r) + ENNReal.ofReal α :=
              add_le_add le_rfl hpre_meas
    have hsum_step : ENNReal.ofReal (c_star / 2) + ENNReal.ofReal (c_star / 2) ≤
        (∑ r : Fin (M + 1), (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r)) +
          ENNReal.ofReal (c_star / 2) := by
      have hcs : ENNReal.ofReal c_star =
          ENNReal.ofReal (c_star / 2) + ENNReal.ofReal (c_star / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      have hα_sum : (∑ _ : Fin (M + 1), ENNReal.ofReal α) = ENNReal.ofReal (c_star / 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [α]
        have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hM1]
      calc ENNReal.ofReal (c_star / 2) + ENNReal.ofReal (c_star / 2)
          = ENNReal.ofReal c_star := hcs.symm
        _ ≤ ∑ r : Fin (M + 1), (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (A_set r) :=
              hA_sum_ge P hP
        _ ≤ ∑ r : Fin (M + 1),
              ((markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r) + ENNReal.ofReal α) :=
              Finset.sum_le_sum fun r _ ↦ hr_sub r
        _ = (∑ r : Fin (M + 1), (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r)) +
              ∑ _ : Fin (M + 1), ENNReal.ofReal α := Finset.sum_add_distrib
        _ = (∑ r : Fin (M + 1), (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r)) +
              ENNReal.ofReal (c_star / 2) := by rw [hα_sum]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_step
  have hmeas_bad : ∀ r : Fin (M + 1),
      Measurable (fun P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2) ↦
        (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r)) := fun r ↦
    measurable_markovSeqPMF_toMeasure k (t₀ + r.1 + k) (by omega) ν (bad_x r)
  have hfinal : ENNReal.ofReal (pB * c_star / 2) ≤ ENNReal.ofReal (pB * c_star / 4) := by
    calc ENNReal.ofReal (pB * c_star / 2)
        = ENNReal.ofReal (c_star / 2) * ENNReal.ofReal pB := by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ = ENNReal.ofReal (c_star / 2) * dirichletKernelPrior k 1 B := by rw [hpB_eq]
      _ = ∫⁻ _ in B, ENNReal.ofReal (c_star / 2) ∂dirichletKernelPrior k 1 := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ P in B, (∑ r : Fin (M + 1),
              (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r))
              ∂dirichletKernelPrior k 1 :=
            setLIntegral_mono' hB_meas hbad_sum_ge
      _ ≤ ∫⁻ P, (∑ r : Fin (M + 1),
              (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r))
              ∂dirichletKernelPrior k 1 :=
            lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑ r : Fin (M + 1), ∫⁻ P,
              (markovSeqPMF k ν P (t₀ + r.1 + k)).toMeasure (bad_x r)
              ∂dirichletKernelPrior k 1 :=
            lintegral_finsetSum Finset.univ fun r _ ↦ hmeas_bad r
      _ ≤ ∑ _ : Fin (M + 1), ENNReal.ofReal δ :=
            Finset.sum_le_sum fun r _ ↦ hT₁ (t₀ + r.1) (by omega) (by omega)
      _ = ENNReal.ofReal (pB * c_star / 4) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [δ]
            have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp [hM1]
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal
  have hprod_pos : 0 < pB * c_star := mul_pos hpB_pos hc_star_pos
  linarith

/-! ### `p`-bit `d`-dimensional vector formulation -/

/-- `p`-bit `d`-dimensional hidden state vector formulation of `thm:lower-bound`
(`theory.tex:84-103`). -/
theorem recurrent_lower_bound_bit_vec {d p : ℕ}
    (h : ℕ → (Fin d → Fin p → Bool) → Bool → (Fin d → Fin p → Bool))
    (g : ℕ → (Fin d → Fin p → Bool) → ℝ) (s₀ : Fin d → Fin p → Bool)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hHP : FiniteStateRecurrentHighProbConvergence k ε h g s₀) :
    (d : ℝ) * (p : ℝ) ≥ (2 ^ k : ℝ) * (1 - 3 * ε) * Real.log (1 / ε) := by
  have hcard : Fintype.card (Fin d → Fin p → Bool) ≤ 2 ^ (d * p) := by
    simp [← pow_mul, mul_comm p d]
  exact recurrent_lower_bound_high_prob h g s₀ hk hε0 hε1 hcard hHP

/-! ### Full `Bool → ℝ` `ℓ_∞`-norm convergence and witness -/

/-- Full next-token distribution (`Bool → ℝ`, `ℓ_∞`-norm) high-probability convergence
hypothesis (`theory.tex:92-94`, `eq:41`) for finite-state recurrent predictors. -/
def FiniteStateRecurrentDistHighProbConvergence {S : Type*} (k : ℕ) (ε : ℝ)
    (h : ℕ → S → Bool → S) (g : ℕ → S → Bool → ℝ) (s₀ : S) : Prop :=
  ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
    (∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
      {x | ∃ b : Bool,
        ε < |g (t + k) (runRecurrent h s₀ (t + k) x) b - laplacianProb k (t + k) ht 1 x b|}
      ∂dirichletKernelPrior k 1) ≤ ENNReal.ofReal δ

/-- Definitional equation for `FiniteStateRecurrentDistHighProbConvergence`. -/
lemma finiteStateRecurrentDistHighProbConvergence_def {S : Type*} (k : ℕ) (ε : ℝ)
    (h : ℕ → S → Bool → S) (g : ℕ → S → Bool → ℝ) (s₀ : S) :
    FiniteStateRecurrentDistHighProbConvergence k ε h g s₀ =
      ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
        (∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
          {x | ∃ b : Bool,
            ε < |g (t + k) (runRecurrent h s₀ (t + k) x) b - laplacianProb k (t + k) ht 1 x b|}
          ∂dirichletKernelPrior k 1) ≤ ENNReal.ofReal δ := by rfl

/-- Characterization of `FiniteStateRecurrentDistHighProbConvergence`. -/
@[simp]
lemma finiteStateRecurrentDistHighProbConvergence_iff {S : Type*} (k : ℕ) (ε : ℝ)
    (h : ℕ → S → Bool → S) (g : ℕ → S → Bool → ℝ) (s₀ : S) :
    FiniteStateRecurrentDistHighProbConvergence k ε h g s₀ ↔
      ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
        (∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
          {x | ∃ b : Bool,
            ε < |g (t + k) (runRecurrent h s₀ (t + k) x) b - laplacianProb k (t + k) ht 1 x b|}
          ∂dirichletKernelPrior k 1) ≤ ENNReal.ofReal δ := by rfl

/-- Memory lower bound (`thm:lower-bound`, `theory.tex:84-103`, `eq:41`) under full `Bool → ℝ`
`ℓ_∞`-norm high-probability convergence. -/
theorem recurrent_lower_bound_dist_high_prob {S : Type*} [Fintype S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → Bool → ℝ) (s₀ : S) {k d p : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hcard : Fintype.card S ≤ 2 ^ (d * p))
    (hHP : FiniteStateRecurrentDistHighProbConvergence k ε h g s₀) :
    (d : ℝ) * (p : ℝ) ≥ (2 ^ k : ℝ) * (1 - 3 * ε) * Real.log (1 / ε) := by
  have hHP_true : FiniteStateRecurrentHighProbConvergence k ε h (fun t s ↦ g t s true) s₀ := by
    rw [finiteStateRecurrentHighProbConvergence_iff]
    rw [finiteStateRecurrentDistHighProbConvergence_iff] at hHP
    intro δ hδ
    obtain ⟨T₀, hT₀⟩ := hHP δ hδ
    refine ⟨T₀, fun t htT₀ ht ↦ ?_⟩
    refine (lintegral_mono fun P ↦ measure_mono
      (t := {x | ∃ b : Bool,
        ε < |g (t + k) (runRecurrent h s₀ (t + k) x) b - laplacianProb k (t + k) ht 1 x b|})
      fun x hx ↦ ⟨true, hx⟩).trans (hT₀ t htT₀ ht)
  exact recurrent_lower_bound_high_prob h (fun t s ↦ g t s true) s₀ hk hε0 hε1 hcard hHP_true

private lemma abs_clamp_sub_le {q p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |max 0 (min q 1) - p| ≤ |q - p| := by
  rcases le_total q 0 with hq0 | hq0
  · rw [min_eq_left (hq0.trans zero_le_one), max_eq_left hq0,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total q 1 with hq1 | hq1
    · rw [min_eq_left hq1, max_eq_right hq0]
    · rw [min_eq_right hq1, max_eq_right zero_le_one,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- Explicit normalized `Bool → ℝ` witness establishing non-vacuity of
`FiniteStateRecurrentDistHighProbConvergence` for every `1 ≤ k` and `0 < ε`. -/
theorem exists_high_prob_finiteStateRecurrent_dist_witness {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (h : ℕ → S → Bool → S)
      (g : ℕ → S → Bool → ℝ) (s₀ : S),
      (∀ t s b, 0 ≤ g t s b) ∧
      (∀ t s, g t s false + g t s true = 1) ∧
      FiniteStateRecurrentDistHighProbConvergence k ε h g s₀ := by
  obtain ⟨S, instS, instNe, h, g, s₀, hHP⟩ :=
    exists_high_prob_finiteStateRecurrent_witness hk hε0
  let q' : ℕ → S → ℝ := fun t s ↦ max 0 (min (g t s) 1)
  have hq0 : ∀ t s, 0 ≤ q' t s := fun t s ↦ le_max_left 0 _
  have hq1 : ∀ t s, q' t s ≤ 1 := fun t s ↦ max_le zero_le_one (min_le_right _ 1)
  let gDist : ℕ → S → Bool → ℝ := fun t s b ↦ if b then q' t s else 1 - q' t s
  refine ⟨S, instS, instNe, h, gDist, s₀, ?_, ?_, ?_⟩
  · intro t s b
    cases b
    · simp only [gDist, Bool.false_eq_true, ↓reduceIte]; linarith [hq1 t s]
    · simp only [gDist, ↓reduceIte]; exact hq0 t s
  · intro t s
    simp only [gDist, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [finiteStateRecurrentDistHighProbConvergence_iff]
    rw [finiteStateRecurrentHighProbConvergence_iff] at hHP
    intro δ hδ
    obtain ⟨T₀, hT₀⟩ := hHP δ hδ
    refine ⟨T₀, fun t htT₀ ht ↦ ?_⟩
    refine (lintegral_mono fun P ↦ measure_mono fun x hx ↦ ?_).trans (hT₀ t htT₀ ht)
    rcases hx with ⟨b, hb⟩
    have hp0 : 0 ≤ laplacianProb k (t + k) ht 1 x true :=
      (laplacianProb_pos ht zero_lt_one x true).le
    have hp1 : laplacianProb k (t + k) ht 1 x true ≤ 1 :=
      (laplacianProb_lt_one ht zero_lt_one x true).le
    have hclamp := abs_clamp_sub_le (q := g (t + k) (runRecurrent h s₀ (t + k) x)) hp0 hp1
    cases b
    · have hfalse : laplacianProb k (t + k) ht 1 x false =
          1 - laplacianProb k (t + k) ht 1 x true :=
        laplacianProb_false_eq ht zero_lt_one x
      have habs : |gDist (t + k) (runRecurrent h s₀ (t + k) x) false -
            laplacianProb k (t + k) ht 1 x false| =
          |q' (t + k) (runRecurrent h s₀ (t + k) x) -
            laplacianProb k (t + k) ht 1 x true| := by
        simp only [gDist, Bool.false_eq_true, ↓reduceIte, hfalse]
        rw [show (1 - q' (t + k) (runRecurrent h s₀ (t + k) x)) -
            (1 - laplacianProb k (t + k) ht 1 x true) =
            -(q' (t + k) (runRecurrent h s₀ (t + k) x) -
              laplacianProb k (t + k) ht 1 x true) by ring, abs_neg]
      exact lt_of_lt_of_le (habs ▸ hb) hclamp
    · simp only [gDist, ↓reduceIte] at hb
      exact lt_of_lt_of_le hb hclamp

/-! ### Joint non-vacuity witness for `recurrent_lower_bound_high_prob` -/

/-- Joint non-vacuity witness establishing that all hypotheses of
`recurrent_lower_bound_high_prob` are simultaneously satisfiable for every `1 ≤ k` and `0 < ε`. -/
theorem exists_nonvacuous_recurrent_lower_bound_hypotheses {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) :
    ∃ (S : Type) (_ : Fintype S) (d p : ℕ) (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S),
      0 < d ∧ 0 < p ∧ Fintype.card S ≤ 2 ^ (d * p) ∧
      (∀ t s, g t s ∈ Set.Icc (0 : ℝ) 1) ∧
      FiniteStateRecurrentHighProbConvergence k ε h g s₀ := by
  obtain ⟨S, instS, instNe, h, g, s₀, hHP⟩ :=
    exists_high_prob_finiteStateRecurrent_witness hk hε0
  let g' : ℕ → S → ℝ := fun t s ↦ max 0 (min (g t s) 1)
  refine ⟨S, instS, 1, Fintype.card S, h, g', s₀, Nat.one_pos, Fintype.card_pos, ?_, ?_, ?_⟩
  · rw [one_mul]
    exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  · intro t s
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_right _ 1)⟩
  · rw [finiteStateRecurrentHighProbConvergence_iff] at hHP ⊢
    intro δ hδ
    obtain ⟨T₀, hT₀⟩ := hHP δ hδ
    refine ⟨T₀, fun t htT₀ ht ↦ ?_⟩
    refine (lintegral_mono fun P ↦ measure_mono fun x hx ↦ ?_).trans (hT₀ t htT₀ ht)
    have hp0 : 0 ≤ laplacianProb k (t + k) ht 1 x true :=
      (laplacianProb_pos ht zero_lt_one x true).le
    have hp1 : laplacianProb k (t + k) ht 1 x true ≤ 1 :=
      (laplacianProb_lt_one ht zero_lt_one x true).le
    exact lt_of_lt_of_le hx (abs_clamp_sub_le hp0 hp1)

/-! ### Additional disproof, distribution-level, and non-vacuity corollaries -/

/-- Almost-sure negation of eventual trajectory-wise `a.s.` pointwise convergence under
`dirichletKernelPrior k 1`. -/
theorem finiteStateRecurrent_ae_not_eventually_ae {S : Type*} [Finite S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᵐ P ∂dirichletKernelPrior k 1,
      ¬ ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t,
        ∀ᵐ x ∂(markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure,
          |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true| ≤ ε := by
  have hall : ∀ᵐ P ∂dirichletKernelPrior k 1, ∀ T₀ : ℕ,
      ∃ t ≥ T₀, ∃ ht : k ≤ t,
        0 < (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure
          {x | ε < |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true|} := by
    rw [ae_all_iff]
    intro T₀
    obtain ⟨t, htT₀, ht, hae_pos⟩ :=
      finiteStateRecurrent_not_ae_close h g s₀ hk hε0 hε1 T₀
    exact hae_pos.mono fun P hP ↦ ⟨t, htT₀, ht, hP⟩
  filter_upwards [hall] with P hP ⟨T₀, hT₀⟩
  obtain ⟨t, htT₀, ht, hpos⟩ := hP T₀
  have hle := hT₀ t htT₀ ht
  have hzero : (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure
      {x | ε < |g t (runRecurrent h s₀ t x) - laplacianProb k t ht 1 x true|} = 0 := by
    rw [ae_iff] at hle
    simpa only [not_le] using hle
  exact hpos.ne' hzero

/-- Direct negation of the literal `a.s.` pointwise convergence hypothesis for full `Bool → ℝ`
next-token predictors. -/
theorem finiteStateRecurrent_dist_not_literal_ae {S : Type*} [Finite S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → Bool → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ¬ ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t, ∀ᵐ P ∂dirichletKernelPrior k 1,
      ∀ᵐ x ∂(markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure,
        ∀ b : Bool, |g t (runRecurrent h s₀ t x) b - laplacianProb k t ht 1 x b| ≤ ε := by
  rintro ⟨T₀, hT₀⟩
  refine finiteStateRecurrent_not_literal_ae h (fun t s ↦ g t s true) s₀ hk hε0 hε1 ⟨T₀, ?_⟩
  intro t htT₀ ht
  exact (hT₀ t htT₀ ht).mono fun P hP ↦ hP.mono fun x hx ↦ hx true

/-- No time-invariant finite-state recurrent model satisfies
`FiniteStateRecurrentDistHighProbConvergence` for `1 ≤ k` and `0 < ε < 1/2`. -/
theorem finiteStateRecurrent_dist_timeInvariant_not_highProb {S : Type*} [Finite S]
    (h : S → Bool → S) (g : S → Bool → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ¬ FiniteStateRecurrentDistHighProbConvergence k ε (fun _ ↦ h) (fun _ ↦ g) s₀ := by
  intro hHP
  refine finiteStateRecurrent_timeInvariant_not_highProb h (fun s ↦ g s true) s₀ hk hε0 hε1 ?_
  rw [finiteStateRecurrentHighProbConvergence_iff]
  rw [finiteStateRecurrentDistHighProbConvergence_iff] at hHP
  intro δ hδ
  obtain ⟨T₀, hT₀⟩ := hHP δ hδ
  refine ⟨T₀, fun t htT₀ ht ↦ ?_⟩
  refine (lintegral_mono fun P ↦ measure_mono
    (t := {x | ∃ b : Bool,
      ε < |g (runRecurrent (fun _ ↦ h) s₀ (t + k) x) b - laplacianProb k (t + k) ht 1 x b|})
    fun x hx ↦ ⟨true, hx⟩).trans (hT₀ t htT₀ ht)

/-- `p`-bit `d`-dimensional hidden state vector formulation of
`recurrent_lower_bound_dist_high_prob`. -/
theorem recurrent_lower_bound_dist_bit_vec {d p : ℕ}
    (h : ℕ → (Fin d → Fin p → Bool) → Bool → (Fin d → Fin p → Bool))
    (g : ℕ → (Fin d → Fin p → Bool) → Bool → ℝ) (s₀ : Fin d → Fin p → Bool)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hHP : FiniteStateRecurrentDistHighProbConvergence k ε h g s₀) :
    (d : ℝ) * (p : ℝ) ≥ (2 ^ k : ℝ) * (1 - 3 * ε) * Real.log (1 / ε) := by
  have hcard : Fintype.card (Fin d → Fin p → Bool) ≤ 2 ^ (d * p) := by
    simp [← pow_mul, mul_comm p d]
  exact recurrent_lower_bound_dist_high_prob h g s₀ hk hε0 hε1 hcard hHP

/-- Joint non-vacuity witness establishing that all hypotheses of
`recurrent_lower_bound_dist_high_prob` are simultaneously satisfiable for every `1 ≤ k` and
`0 < ε`. -/
theorem exists_nonvacuous_recurrent_dist_lower_bound_hypotheses {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) :
    ∃ (S : Type) (_ : Fintype S) (d p : ℕ) (h : ℕ → S → Bool → S)
      (g : ℕ → S → Bool → ℝ) (s₀ : S),
      0 < d ∧ 0 < p ∧ Fintype.card S ≤ 2 ^ (d * p) ∧
      (∀ t s b, 0 ≤ g t s b) ∧ (∀ t s, g t s false + g t s true = 1) ∧
      FiniteStateRecurrentDistHighProbConvergence k ε h g s₀ := by
  obtain ⟨S, instS, instNe, h, g, s₀, hg0, hg1, hHP⟩ :=
    exists_high_prob_finiteStateRecurrent_dist_witness hk hε0
  refine ⟨S, instS, 1, Fintype.card S, h, g, s₀, Nat.one_pos, Fintype.card_pos, ?_, hg0, hg1, hHP⟩
  rw [one_mul]
  exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le

end Papers.arxiv_2502_10178
