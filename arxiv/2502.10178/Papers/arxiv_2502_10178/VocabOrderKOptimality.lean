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

public import Papers.arxiv_2502_10178.VocabConcentration

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# General-Vocabulary Order-`k` Bayesian Cross-Entropy Optimality of Add-`β` Smoothing

Formalizes the arbitrary-order (`k : ℕ`), arbitrary-alphabet (`Fin S`, `0 < S`), arbitrary
kernel-independent initial-distribution (`ν : PMF (Fin k → Fin S)`) Bayesian cross-entropy
optimality of add-`β` Laplacian smoothing (`appendix.tex:6, 16-59`) for `arXiv:2502.10178v2`.

## Main declarations

- Count factorization and transition updates: `vocabTransitionCount_snoc_eq`,
  `vocabContextCount_snoc_eq`, `vocabOrderKSeqWeight_eq_prod_counts`.
- Bayesian marginal weights and product-Gamma formula: `vocabOrderKSeqMarginalWeight`,
  `vocabOrderKSeqMarginalWeight_eq_prod_gamma`, `vocabOrderKSeqMarginalWeight_pos_of_le`,
  `vocabOrderKSeqMarginalWeight_pos_of_pos`, `vocabOrderKSeqMarginalWeight_uniform_pos`,
  `vocabOrderKSeqMarginalWeight_snoc_sum`.
- Posterior predictive distribution and Laplacian identification: `vocabOrderKPosteriorNextPMF`,
  `vocabOrderKPosteriorNextPMF_eq_vocabLaplacianProb`,
  `vocabOrderKPosteriorNextPMF_uniform_eq_vocabLaplacianProb`,
  `vocabOrderKPosteriorNextPMF_uniform_lt_eq`, `uniformVocabLaplacianPredictor`.
- Cross-entropy loss, KL decomposition, and optimality: `vocabOrderKBayesianCrossEntropyLoss`,
  `vocabOrderKBayesianCrossEntropyLoss_eq_integral_orderKChainLaw`,
  `vocabOrderKBayesianCrossEntropyLoss_eq_optimal_add_kl`,
  `vocabOrderKExcessCrossEntropy_eq_expected_kl`, `vocabOrderKAddBeta_minimizes_cross_entropy`,
  `vocabOrderKAddBeta_minimizes_cross_entropy_uniform`,
  `vocabOrderKAddBeta_minimizes_cross_entropy_order_one`,
  `exists_nonvacuous_vocabOrderKLaplacian_optimality`.

## Source correspondence

From `arXiv:2502.10178v2`:
- `background.tex:106-123` (`Eq. (3)` and `Eq. (Laplacian smoothing)`).
- `theory.tex:47` (`Section 4.2` Remark): KL divergence as excess cross-entropy penalty.
- `appendix.tex:6, 16-59` (`Appendix A`, `Theorem 3`, and Remarks): Bayesian optimality of add-`β`
  Laplacian smoothing for arbitrary order `k`, arbitrary kernel-independent initial `ν`,
  and arbitrary finite alphabets `Fin S` (`0 < S`).
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Arbitrary-order count updates and product factorization over `Fin S` -/

private lemma fin_snoc_val_lt {S t : ℕ} (x : Fin t → Fin S) (j₀ : Fin S) {i : ℕ}
    (hi : i < t) :
    Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨i, Nat.lt_succ_of_lt hi⟩ = x ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin S) (p := x) (x := j₀) (i := ⟨i, hi⟩)

private lemma fin_snoc_val_last {S t : ℕ} (x : Fin t → Fin S) (j₀ : Fin S) (h : t < t + 1) :
    Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨t, h⟩ = j₀ :=
  Fin.snoc_last (α := fun _ ↦ Fin S) j₀ x

private lemma vocabSnocSeq_eq_fin_snoc {S t : ℕ} (x : Fin t → Fin S) (j₀ : Fin S) :
    vocabSnocSeq x j₀ = Fin.snoc (α := fun _ ↦ Fin S) x j₀ := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [vocabSnocSeq_last, Fin.snoc_last]
  · rw [vocabSnocSeq_castSucc, Fin.snoc_castSucc]

/-- Updating `vocabFirstContext` under `Fin.snoc` preserves the initial `k`-context when
`k ≤ t`. -/
lemma vocabFirstContext_snoc {S k t : ℕ} (hkt : k ≤ t) (x : Fin t → Fin S) (j₀ : Fin S) :
    vocabFirstContext S k (t + 1) (Nat.le_succ_of_le hkt) (Fin.snoc x j₀) =
      vocabFirstContext S k t hkt x := by
  refine funext fun r ↦ ?_
  rw [vocabFirstContext_apply, vocabFirstContext_apply]
  exact fin_snoc_val_lt x j₀ (lt_of_lt_of_le r.2 hkt)

private lemma vocabContextAt_snoc_of_lt {S k t : ℕ} (x : Fin t → Fin S) (j₀ : Fin S) {i : ℕ}
    (hik : k ≤ i) (hit : i < t) :
    vocabContextAt S k (t + 1) (Fin.snoc x j₀) i hik (Nat.lt_succ_of_lt hit) =
      vocabContextAt S k t x i hik hit := by
  refine funext fun r ↦ ?_
  rw [vocabContextAt_apply, vocabContextAt_apply]
  exact fin_snoc_val_lt x j₀ (by omega)

/-- Transition count update under `Fin.snoc` for arbitrary order `k` (`k ≤ t`). -/
theorem vocabTransitionCount_snoc_eq {S k t : ℕ} (hkt : k ≤ t) (x : Fin t → Fin S) (j₀ : Fin S)
    (u : Fin k → Fin S) (j : Fin S) :
    vocabTransitionCount S k (t + 1) (Fin.snoc x j₀) u j =
      if u = vocabLastContext S k t hkt x ∧ j = j₀ then
        vocabTransitionCount S k t x u j + 1
      else vocabTransitionCount S k t x u j := by
  classical
  rw [vocabTransitionCount_def, vocabTransitionCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]
  have hhead : (∑ i : Fin t,
      if ∃ h : k ≤ i.castSucc.1,
          vocabContextAt S k (t + 1) (Fin.snoc x j₀) i.castSucc.1 h i.castSucc.2 = u ∧
          Fin.snoc (α := fun _ ↦ Fin S) x j₀ i.castSucc = j
      then 1 else 0) =
      ∑ i : Fin t,
        if ∃ h : k ≤ i.1, vocabContextAt S k t x i.1 h i.2 = u ∧ x i = j then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (∃ h : k ≤ i.castSucc.1,
        vocabContextAt S k (t + 1) (Fin.snoc x j₀) i.castSucc.1 h i.castSucc.2 = u ∧
        Fin.snoc (α := fun _ ↦ Fin S) x j₀ i.castSucc = j) ↔
        (∃ h : k ≤ i.1, vocabContextAt S k t x i.1 h i.2 = u ∧ x i = j) := by
      constructor
      · rintro ⟨h, hc, hj⟩
        refine ⟨h, (vocabContextAt_snoc_of_lt x j₀ h i.2).symm.trans hc, ?_⟩
        rwa [Fin.snoc_castSucc (α := fun _ ↦ Fin S) (p := x) (x := j₀) (i := i)] at hj
      · rintro ⟨h, hc, hj⟩
        refine ⟨h, (vocabContextAt_snoc_of_lt x j₀ h i.2).trans hc, ?_⟩
        rwa [Fin.snoc_castSucc (α := fun _ ↦ Fin S) (p := x) (x := j₀) (i := i)]
    simp only [hiff]
  have htail : (if ∃ h : k ≤ (Fin.last t).1,
      vocabContextAt S k (t + 1) (Fin.snoc x j₀) (Fin.last t).1 h (Fin.last t).2 = u ∧
      Fin.snoc (α := fun _ ↦ Fin S) x j₀ (Fin.last t) = j then 1 else 0) =
      if u = vocabLastContext S k t hkt x ∧ j = j₀ then 1 else 0 := by
    have hiff : (∃ h : k ≤ (Fin.last t).1,
        vocabContextAt S k (t + 1) (Fin.snoc x j₀) (Fin.last t).1 h (Fin.last t).2 = u ∧
        Fin.snoc (α := fun _ ↦ Fin S) x j₀ (Fin.last t) = j) ↔
        u = vocabLastContext S k t hkt x ∧ j = j₀ := by
      constructor
      · rintro ⟨_, hc, hj⟩
        rw [Fin.snoc_last (α := fun _ ↦ Fin S) j₀ x] at hj
        refine ⟨?_, hj.symm⟩
        rw [← hc]
        refine funext fun r ↦ ?_
        rw [vocabLastContext_apply, vocabContextAt_apply, fin_snoc_val_lt x j₀ (by dsimp; omega)]
        exact congrArg x (Fin.ext (by dsimp))
      · rintro ⟨hu, hj⟩
        refine ⟨hkt, ?_, ?_⟩
        · rw [hu]
          refine funext fun r ↦ ?_
          rw [vocabContextAt_apply, vocabLastContext_apply, fin_snoc_val_lt x j₀ (by dsimp; omega)]
          exact congrArg x (Fin.ext (by dsimp))
        · rw [Fin.snoc_last (α := fun _ ↦ Fin S) j₀ x, hj]
    simp only [hiff]
  rw [hhead, htail]
  split_ifs <;> ring

/-- Context count update under `Fin.snoc` for arbitrary order `k` (`k ≤ t`). -/
lemma vocabContextCount_snoc_eq {S k t : ℕ} (hkt : k ≤ t) (x : Fin t → Fin S) (j₀ : Fin S)
    (u : Fin k → Fin S) :
    vocabContextCount S k (t + 1) (Fin.snoc x j₀) u =
      if u = vocabLastContext S k t hkt x then vocabContextCount S k t x u + 1
      else vocabContextCount S k t x u := by
  rw [vocabContextCount_def, vocabContextCount_def]
  simp_rw [vocabTransitionCount_snoc_eq hkt x j₀ u]
  by_cases hu : u = vocabLastContext S k t hkt x
  · subst hu
    simp only [true_and, ↓reduceIte]
    have hsplit :
        (∑ j : Fin S,
          if j = j₀ then vocabTransitionCount S k t x (vocabLastContext S k t hkt x) j + 1
          else vocabTransitionCount S k t x (vocabLastContext S k t hkt x) j) =
        ∑ j : Fin S,
          (vocabTransitionCount S k t x (vocabLastContext S k t hkt x) j +
            if j = j₀ then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  · simp [hu]

/-- Factoring `vocabOrderKSeqWeight` by transition counts when `k ≤ t` and every row of `P` lies
in the probability simplex. -/
theorem vocabOrderKSeqWeight_eq_prod_counts {S k t : ℕ} (hkt : k ≤ t)
    (ν : PMF (Fin k → Fin S)) {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)}
    (hpos : ∀ u j, 0 ≤ P u j) (hsum : ∀ u, ∑ j : Fin S, P u j = 1) (x : Fin t → Fin S) :
    vocabOrderKSeqWeight S k ν P t x =
      (ν (vocabFirstContext S k t hkt x)).toReal *
        ∏ u : Fin k → Fin S, ∏ j : Fin S, (P u j) ^ vocabTransitionCount S k t x u j := by
  classical
  rw [vocabOrderKSeqWeight_ge hkt]
  congr 1
  let f : Fin (t - k) → (Fin k → Fin S) × Fin S := fun i ↦
    (vocabContextAt S k t x (k + i.1) (by omega) (by omega), x ⟨k + i.1, by omega⟩)
  have hprod :
      (∏ i : Fin (t - k),
        vocabSimplexWeight S
          (P (vocabContextAt S k t x (k + i.1) (by omega) (by omega))) (x ⟨k + i.1, by omega⟩)) =
      ∏ p : (Fin k → Fin S) × Fin S,
        (P p.1 p.2) ^ (Finset.univ.filter fun i : Fin (t - k) ↦ f i = p).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hcongr :
        (∏ i ∈ Finset.univ.filter (fun i : Fin (t - k) ↦ f i = p),
          vocabSimplexWeight S
            (P (vocabContextAt S k t x (k + i.1) (by omega) (by omega)))
            (x ⟨k + i.1, by omega⟩)) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin (t - k) ↦ f i = p), P p.1 p.2 := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have h1 : vocabContextAt S k t x (k + i.1) (by omega) (by omega) = p.1 :=
        congrArg Prod.fst hi.2
      have h2 : x ⟨k + i.1, by omega⟩ = p.2 := congrArg Prod.snd hi.2
      rw [h1, h2, vocabSimplexWeight_eq_of_mem_simplex (hpos p.1) (hsum p.1)]
    rw [hcongr, Finset.prod_const]
  have hcard : ∀ (u : Fin k → Fin S) (j : Fin S),
      (Finset.univ.filter fun i : Fin (t - k) ↦ f i = (u, j)).card =
        vocabTransitionCount S k t x u j := fun u j ↦ by
    rw [vocabTransitionCount_def]
    refine Finset.card_bij (fun i _ ↦ ⟨k + i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, (by dsimp; omega), by simpa only [f, Prod.ext_iff] using hi.2⟩
    · intro _ _ _ _ h
      exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
    · intro r hr
      rw [Finset.mem_filter] at hr
      obtain ⟨_, hrk, hc, hj⟩ := hr
      have hrv : r.1 < t := r.2
      refine ⟨⟨r.1 - k, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · dsimp only [f]
        rw [← hc]
        refine funext fun q ↦ ?_
        rw [vocabContextAt_apply, vocabContextAt_apply]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · dsimp only [f]
        rw [← hj]
        exact congrArg x (Fin.ext (by dsimp; omega))
  rw [hprod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hcard u j]

/-- Marginalization over `Fin.snoc x j` recovers `vocabOrderKSeqWeight` at length `t`. -/
theorem vocabOrderKSeqWeight_snoc_sum {S k : ℕ} (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) (x : Fin t → Fin S) :
    ∑ j : Fin S, vocabOrderKSeqWeight S k ν P (t + 1) (Fin.snoc x j) =
      vocabOrderKSeqWeight S k ν P t x := by
  by_cases hkt : k ≤ t
  · simp_rw [← vocabSnocSeq_eq_fin_snoc x, fun j ↦ vocabOrderKSeqWeight_snoc hkt ν P x j,
      ← Finset.mul_sum, vocabSimplexWeight_sum hS, mul_one]
  · have hlt : t < k := lt_of_not_ge hkt
    rw [vocabOrderKSeqWeight_lt hlt]
    by_cases htk : t + 1 = k
    · have hkt1 : k ≤ t + 1 := by omega
      have hprod1 : ∀ j : Fin S,
          vocabOrderKSeqWeight S k ν P (t + 1) (Fin.snoc x j) =
            (ν (vocabFirstContext S k (t + 1) hkt1 (Fin.snoc x j))).toReal := fun j ↦ by
        rw [vocabOrderKSeqWeight_ge hkt1,
          Finset.prod_eq_one (fun i _ ↦ absurd i.2 (by omega)), mul_one]
      simp_rw [hprod1]
      let e0 : (Fin (t + 1) → Fin S) ≃ (Fin k → Fin S) :=
        { toFun := vocabFirstContext S k (t + 1) hkt1
          invFun := fun u i ↦ u ⟨i.1, by omega⟩
          left_inv := fun y ↦ funext fun i ↦ by dsimp only; rw [vocabFirstContext_apply]
          right_inv := fun u ↦ funext fun i ↦ by rw [vocabFirstContext_apply] }
      have hpart : ∀ u : Fin k → Fin S,
          (if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0) =
          ∑ j : Fin S, if u = e0 (Fin.snoc x j) then (ν u).toReal else 0 := fun u ↦ by
        by_cases hu : ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i
        · have heq : u = e0 (Fin.snoc x (u ⟨t, hlt⟩)) := by
            refine funext fun r ↦ ?_
            dsimp only [e0, Equiv.coe_fn_mk]
            rw [vocabFirstContext_apply]
            by_cases hr : r.1 < t
            · rw [fin_snoc_val_lt x _ hr]; exact hu ⟨r.1, hr⟩
            · have hrt : r.1 = t := by omega
              have hlast : (⟨r.1, by omega⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ :=
                Fin.ext hrt
              rw [hlast, fin_snoc_val_last]; exact congrArg u (Fin.ext hrt)
          have hinj : ∀ j : Fin S, u = e0 (Fin.snoc x j) ↔ j = u ⟨t, hlt⟩ := fun j ↦ by
            constructor
            · intro hj
              have hlast := congrFun (e0.injective (heq.symm.trans hj)) ⟨t, Nat.lt_succ_self t⟩
              rw [fin_snoc_val_last, fin_snoc_val_last] at hlast
              exact hlast.symm
            · rintro rfl; exact heq
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
          simp_rw [hinj, Finset.sum_ite_eq']
          simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
          have hne_fn : ∀ j : Fin S, u ≠ e0 (Fin.snoc x j) := fun j heq ↦ hu fun i ↦ by
            rw [heq]
            dsimp only [e0, Equiv.coe_fn_mk]
            rw [vocabFirstContext_apply]
            exact fin_snoc_val_lt x j i.2
          exact (Finset.sum_eq_zero fun j _ ↦
            ite_eq_right_iff.mpr (fun h ↦ absurd h (hne_fn j))).symm
      simp_rw [hpart]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_ite_eq']
      simp [e0]
    · have hlt1 : t + 1 < k := by omega
      simp_rw [vocabOrderKSeqWeight_lt hlt1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hext : ∀ j : Fin S,
          (∀ i : Fin (t + 1), u ⟨i.1, by omega⟩ = Fin.snoc (α := fun _ ↦ Fin S) x j i) ↔
            ((∀ i : Fin t, u ⟨i.1, by omega⟩ = x i) ∧ u ⟨t, hlt⟩ = j) := fun j ↦ by
        constructor
        · intro h
          refine ⟨fun i ↦ ?_, ?_⟩
          · have hi := h i.castSucc
            rwa [Fin.snoc_castSucc (α := fun _ ↦ Fin S) (p := x) (x := j) (i := i)] at hi
          · have hl := h (Fin.last t)
            rwa [Fin.snoc_last (α := fun _ ↦ Fin S) j x] at hl
        · rintro ⟨hx, hj⟩ i
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · rw [Fin.snoc_last (α := fun _ ↦ Fin S) j x]; exact hj
          · rw [Fin.snoc_castSucc (α := fun _ ↦ Fin S) (p := x) (x := j) (i := r)]; exact hx r
      simp_rw [hext]
      by_cases hu : ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i
      · have htrue : ∀ j : Fin S,
            ((∀ i : Fin t, u ⟨i.1, by omega⟩ = x i) ∧ u ⟨t, hlt⟩ = j) ↔ u ⟨t, hlt⟩ = j :=
          fun j ↦ and_iff_right hu
        simp_rw [htrue, Finset.sum_ite_eq]
        simp [hu]
      · simp [hu]

/-! ### Measurability, integrability, and Bayesian marginal weights for order `k` -/

private lemma measurable_vocabSimplexWeight (S : ℕ) (j : Fin S) :
    Measurable (fun p : EuclideanSpace ℝ (Fin S) ↦ vocabSimplexWeight S p j) := by
  classical
  by_cases hS : 0 < S
  · let Δ : Set (EuclideanSpace ℝ (Fin S)) :=
      {p | (∀ i : Fin S, 0 ≤ p i) ∧ ∑ i : Fin S, p i = 1}
    have hΔ : MeasurableSet Δ := by
      have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin S) | ∀ i : Fin S, 0 ≤ p i} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
      have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin S) | ∑ i : Fin S, p i = 1} :=
        (measurableSet_singleton 1).preimage (Finset.measurable_sum Finset.univ fun i _ ↦
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable)
      exact h1.inter h2
    have heq : (fun p : EuclideanSpace ℝ (Fin S) ↦ vocabSimplexWeight S p j) =
        fun p ↦ if p ∈ Δ then p j else (S : ℝ)⁻¹ := funext fun p ↦ by
      by_cases hp : p ∈ Δ
      · rw [vocabSimplexWeight_eq_of_mem_simplex hp.1 hp.2,
          ite_eq_left_iff.mpr fun hn ↦ absurd hp hn]
      · rw [vocabSimplexWeight_eq_of_not_mem_simplex hp,
          ite_eq_right_iff.mpr fun hm ↦ absurd hm hp, ite_eq_left_iff.mpr fun hn ↦ absurd hS hn]
    rw [heq]
    exact Measurable.ite hΔ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable measurable_const
  · exact Fin.elim0 ⟨j.1, by omega⟩

lemma measurable_vocabOrderKSeqWeight (S k t : ℕ) (ν : PMF (Fin k → Fin S))
    (x : Fin t → Fin S) :
    Measurable (fun P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) ↦
      vocabOrderKSeqWeight S k ν P t x) := by
  by_cases hkt : k ≤ t
  · have hfn : (fun P ↦ vocabOrderKSeqWeight S k ν P t x) = fun P ↦
        (ν (vocabFirstContext S k t hkt x)).toReal *
          ∏ i : Fin (t - k), vocabSimplexWeight S
            (P (vocabContextAt S k t x (k + i.1) (by omega) (by omega)))
            (x ⟨k + i.1, by omega⟩) :=
      funext fun P ↦ vocabOrderKSeqWeight_ge hkt ν P x
    rw [hfn]
    refine Measurable.const_mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) _
    exact (measurable_vocabSimplexWeight S _).comp (measurable_pi_apply _)
  · have hfn : (fun P ↦ vocabOrderKSeqWeight S k ν P t x) = fun _ ↦
        ∑ u : Fin k → Fin S, if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0 :=
      funext fun P ↦ vocabOrderKSeqWeight_lt (lt_of_not_ge hkt) ν P x
    rw [hfn]
    exact measurable_const

lemma integrable_vocabOrderKSeqWeight {S k : ℕ} (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    {β : ℝ} (hβ : 0 < β) (t : ℕ) (x : Fin t → Fin S) :
    Integrable (fun P ↦ vocabOrderKSeqWeight S k ν P t x) (vocabDirichletKernelPriorK S k β) := by
  have : IsProbabilityMeasure (vocabDirichletKernelPriorK S k β) :=
    isProbabilityMeasure_vocabDirichletKernelPriorK hS hβ
  refine Integrable.of_mem_Icc 0 1 (measurable_vocabOrderKSeqWeight S k t ν x).aemeasurable ?_
  filter_upwards with P
  refine ⟨vocabOrderKSeqWeight_nonneg S k ν P t x, ?_⟩
  calc vocabOrderKSeqWeight S k ν P t x
      ≤ ∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y :=
        Finset.single_le_sum (fun y _ ↦ vocabOrderKSeqWeight_nonneg S k ν P t y)
          (Finset.mem_univ x)
    _ = 1 := sum_vocabOrderKSeqWeight S k hS ν P t

/-- Order-`k` Bayesian marginal sequence weight
`∫ P, vocabOrderKSeqWeight S k ν P t x ∂(vocabDirichletKernelPriorK S k β)`. -/
noncomputable def vocabOrderKSeqMarginalWeight (S k t : ℕ) (ν : PMF (Fin k → Fin S))
    (β : ℝ) (x : Fin t → Fin S) : ℝ :=
  ∫ P, vocabOrderKSeqWeight S k ν P t x ∂(vocabDirichletKernelPriorK S k β)

lemma vocabOrderKSeqMarginalWeight_def (S k t : ℕ) (ν : PMF (Fin k → Fin S))
    (β : ℝ) (x : Fin t → Fin S) :
    vocabOrderKSeqMarginalWeight S k t ν β x =
      ∫ P, vocabOrderKSeqWeight S k ν P t x ∂(vocabDirichletKernelPriorK S k β) := by
  rfl

lemma vocabOrderKSeqMarginalWeight_nonneg (S k t : ℕ) (ν : PMF (Fin k → Fin S))
    (β : ℝ) (x : Fin t → Fin S) :
    0 ≤ vocabOrderKSeqMarginalWeight S k t ν β x :=
  integral_nonneg fun P ↦ vocabOrderKSeqWeight_nonneg S k ν P t x

lemma vocabOrderKSeqMarginalWeight_snoc_sum {S k : ℕ} (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    {β : ℝ} (hβ : 0 < β) (t : ℕ) (x : Fin t → Fin S) :
    ∑ j : Fin S, vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j) =
      vocabOrderKSeqMarginalWeight S k t ν β x := by
  simp_rw [vocabOrderKSeqMarginalWeight_def]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrable_vocabOrderKSeqWeight hS ν hβ (t + 1) (Fin.snoc x j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
  exact vocabOrderKSeqWeight_snoc_sum hS ν P t x

/-- Closed-form product-Gamma formula for `vocabOrderKSeqMarginalWeight` when `k ≤ t`, `0 < S`,
and `0 < β` (`appendix.tex:49-56`). -/
theorem vocabOrderKSeqMarginalWeight_eq_prod_gamma {S k t : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    (ν : PMF (Fin k → Fin S)) {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S) :
    vocabOrderKSeqMarginalWeight S k t ν β x =
      (ν (vocabFirstContext S k t hkt x)).toReal * ∏ u : Fin k → Fin S,
        (Real.Gamma ((S : ℝ) * β) /
          Real.Gamma ((S : ℝ) * β + (vocabContextCount S k t x u : ℝ)) *
        ∏ j : Fin S,
          Real.Gamma (β + (vocabTransitionCount S k t x u j : ℝ)) / Real.Gamma β) := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  have hae : ∀ᵐ P ∂vocabDirichletKernelPriorK S k β,
      vocabOrderKSeqWeight S k ν P t x =
        (ν (vocabFirstContext S k t hkt x)).toReal *
          ∏ u : Fin k → Fin S, ∏ j : Fin S, (P u j) ^ vocabTransitionCount S k t x u j := by
    filter_upwards [ae_pos_vocabDirichletKernelPriorK hS hβ,
      ae_sum_eq_one_vocabDirichletKernelPriorK hS hβ] with P hpos hsum
    exact vocabOrderKSeqWeight_eq_prod_counts hkt ν (fun u j ↦ (hpos u j).le) hsum x
  rw [vocabOrderKSeqMarginalWeight_def, integral_congr_ae hae, integral_const_mul,
    vocabDirichletKernelPriorK_def,
    integral_fintype_prod_eq_prod (fun u (v : EuclideanSpace ℝ (Fin S)) ↦
      ∏ j : Fin S, (v j) ^ vocabTransitionCount S k t x u j)]
  congr 1
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [TauCeti.Probability.integral_prod_pow_dirichletMeasure (a := fun _ : Fin S ↦ β)
    (fun _ ↦ hβ) (fun j ↦ vocabTransitionCount S k t x u j)]
  have hsumβ : (∑ _j : Fin S, β) = (S : ℝ) * β := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumk : (∑ j : Fin S, (vocabTransitionCount S k t x u j : ℝ)) =
      (vocabContextCount S k t x u : ℝ) := by
    rw [vocabContextCount_def, Nat.cast_sum]
  rw [hsumβ, hsumk]

/-- Strict positivity of `vocabOrderKSeqMarginalWeight` when `k ≤ t` and `ν` places positive
mass on `vocabFirstContext`. -/
lemma vocabOrderKSeqMarginalWeight_pos_of_le {S k t : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    (ν : PMF (Fin k → Fin S)) {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S)
    (hν : 0 < (ν (vocabFirstContext S k t hkt x)).toReal) :
    0 < vocabOrderKSeqMarginalWeight S k t ν β x := by
  rw [vocabOrderKSeqMarginalWeight_eq_prod_gamma hS hkt ν hβ x]
  refine mul_pos hν (Finset.prod_pos fun u _ ↦ mul_pos ?_ ?_)
  · exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))
  · exact Finset.prod_pos fun j _ ↦
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hβ)

/-- Strict positivity of `vocabOrderKSeqMarginalWeight` for every length `t` when `ν` has full
support. -/
lemma vocabOrderKSeqMarginalWeight_pos_of_pos {S k : ℕ} (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    (hν : ∀ u : Fin k → Fin S, 0 < (ν u).toReal) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin t → Fin S) :
    0 < vocabOrderKSeqMarginalWeight S k t ν β x := by
  by_cases hkt : k ≤ t
  · exact vocabOrderKSeqMarginalWeight_pos_of_le hS hkt ν hβ x (hν _)
  · have : IsProbabilityMeasure (vocabDirichletKernelPriorK S k β) :=
      isProbabilityMeasure_vocabDirichletKernelPriorK hS hβ
    rw [vocabOrderKSeqMarginalWeight_def]
    simp_rw [fun P ↦ vocabOrderKSeqWeight_lt (lt_of_not_ge hkt) ν P x, integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    let u₀ : Fin k → Fin S := fun j ↦ if hj : j.1 < t then x ⟨j.1, hj⟩ else ⟨0, hS⟩
    have hu₀ : ∀ i : Fin t, u₀ ⟨i.1, by omega⟩ = x i := fun i ↦ by
      dsimp only [u₀]; split_ifs with hj <;> [rfl; exact absurd i.2 hj]
    calc 0 < (ν u₀).toReal := hν u₀
      _ = if ∀ i : Fin t, u₀ ⟨i.1, by omega⟩ = x i then (ν u₀).toReal else 0 :=
          (ite_eq_left_iff.mpr fun h ↦ absurd hu₀ h).symm
      _ ≤ ∑ u : Fin k → Fin S,
            if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0 :=
          Finset.single_le_sum (f := fun u : Fin k → Fin S ↦
            if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0)
            (fun u _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ u₀)

/-- Strict positivity of `vocabOrderKSeqMarginalWeight` under `vocabUniformCtxPMF`. -/
lemma vocabOrderKSeqMarginalWeight_uniform_pos {S k : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin t → Fin S) :
    0 < vocabOrderKSeqMarginalWeight S k t (vocabUniformCtxPMF S k hS) β x := by
  refine vocabOrderKSeqMarginalWeight_pos_of_pos hS _ (fun u ↦ ?_) hβ t x
  rw [vocabUniformCtxPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
    Fintype.card_fin]
  positivity

/-! ### Order-`k` Bayesian posterior predictive distribution and Laplacian identification -/

/-- Order-`k` Bayesian posterior predictive distribution `ℙ(x_{t+1} = j | x_1^t)` under
`Dir(β · 1)`. -/
noncomputable def vocabOrderKPosteriorNextPMF (S k t : ℕ) (ν : PMF (Fin k → Fin S)) (β : ℝ)
    (x : Fin t → Fin S) (j : Fin S) : ℝ :=
  vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j) /
    vocabOrderKSeqMarginalWeight S k t ν β x

lemma vocabOrderKPosteriorNextPMF_def (S k t : ℕ) (ν : PMF (Fin k → Fin S)) (β : ℝ)
    (x : Fin t → Fin S) (j : Fin S) :
    vocabOrderKPosteriorNextPMF S k t ν β x j =
      vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j) /
        vocabOrderKSeqMarginalWeight S k t ν β x := by
  rfl

lemma vocabOrderKPosteriorNextPMF_nonneg (S k t : ℕ) (ν : PMF (Fin k → Fin S)) (β : ℝ)
    (x : Fin t → Fin S) (j : Fin S) :
    0 ≤ vocabOrderKPosteriorNextPMF S k t ν β x j :=
  div_nonneg (vocabOrderKSeqMarginalWeight_nonneg S k (t + 1) ν β _)
    (vocabOrderKSeqMarginalWeight_nonneg S k t ν β x)

lemma vocabOrderKPosteriorNextPMF_sum {S k t : ℕ} (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S)
    (hx : 0 < vocabOrderKSeqMarginalWeight S k t ν β x) :
    ∑ j : Fin S, vocabOrderKPosteriorNextPMF S k t ν β x j = 1 := by
  simp_rw [vocabOrderKPosteriorNextPMF_def, ← Finset.sum_div,
    vocabOrderKSeqMarginalWeight_snoc_sum hS ν hβ t x]
  exact div_self hx.ne'

/-- Exact identification of the order-`k` Bayesian posterior predictive distribution with
`vocabLaplacianProb` for any kernel-independent initial distribution `ν` placing positive mass on
`vocabFirstContext` (`appendix.tex:41-59`). -/
theorem vocabOrderKPosteriorNextPMF_eq_vocabLaplacianProb {S k t : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    (ν : PMF (Fin k → Fin S)) {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S)
    (hν : 0 < (ν (vocabFirstContext S k t hkt x)).toReal) (j₀ : Fin S) :
    vocabOrderKPosteriorNextPMF S k t ν β x j₀ = vocabLaplacianProb S k t hkt β x j₀ := by
  rw [vocabOrderKPosteriorNextPMF_def,
    vocabOrderKSeqMarginalWeight_eq_prod_gamma hS (Nat.le_succ_of_le hkt) ν hβ (Fin.snoc x j₀),
    vocabOrderKSeqMarginalWeight_eq_prod_gamma hS hkt ν hβ x,
    vocabFirstContext_snoc hkt x j₀, mul_div_mul_left _ _ hν.ne', ← Finset.prod_div_distrib]
  let u₀ : Fin k → Fin S := vocabLastContext S k t hkt x
  have hfactor : ∀ u : Fin k → Fin S,
      ((Real.Gamma ((S : ℝ) * β) /
          Real.Gamma ((S : ℝ) * β +
            (vocabContextCount S k (t + 1) (Fin.snoc x j₀) u : ℝ)) *
        ∏ j : Fin S,
          Real.Gamma (β + (vocabTransitionCount S k (t + 1) (Fin.snoc x j₀) u j : ℝ)) /
          Real.Gamma β)) /
      ((Real.Gamma ((S : ℝ) * β) /
          Real.Gamma ((S : ℝ) * β + (vocabContextCount S k t x u : ℝ)) *
        ∏ j : Fin S,
          Real.Gamma (β + (vocabTransitionCount S k t x u j : ℝ)) /
          Real.Gamma β)) =
      if u = u₀ then vocabLaplacianProb S k t hkt β x j₀ else 1 := fun u ↦ by
    have hden_pos :
        0 < Real.Gamma ((S : ℝ) * β) /
            Real.Gamma ((S : ℝ) * β + (vocabContextCount S k t x u : ℝ)) *
          ∏ j : Fin S,
            Real.Gamma (β + (vocabTransitionCount S k t x u j : ℝ)) /
            Real.Gamma β :=
      mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (by positivity)))
        (Finset.prod_pos fun j _ ↦
          div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hβ))
    by_cases hu : u = u₀
    · subst hu
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        vocabContextCount_snoc_eq hkt x j₀ u₀,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hctx_ratio :
          (Real.Gamma ((S : ℝ) * β) /
            Real.Gamma ((S : ℝ) * β + ((vocabContextCount S k t x u₀ + 1 : ℕ) : ℝ))) /
          (Real.Gamma ((S : ℝ) * β) /
            Real.Gamma ((S : ℝ) * β + (vocabContextCount S k t x u₀ : ℝ))) =
          ((vocabContextCount S k t x u₀ : ℝ) + (S : ℝ) * β)⁻¹ := by
        set A : ℝ := (S : ℝ) * β + (vocabContextCount S k t x u₀ : ℝ)
        have hApos : 0 < A := by positivity
        have hG0 : Real.Gamma ((S : ℝ) * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hGA : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hApos).ne'
        rw [show (S : ℝ) * β + ((vocabContextCount S k t x u₀ + 1 : ℕ) : ℝ) =
            A + 1 by push_cast; dsimp [A]; ring,
          Real.Gamma_add_one hApos.ne']
        have hA' : ((vocabContextCount S k t x u₀ : ℝ) + (S : ℝ) * β) = A := by
          dsimp [A]; ring
        rw [hA']
        field_simp [hG0, hGA, hApos.ne']
      have hprod_ratio :
          (∏ j : Fin S,
            Real.Gamma (β + (vocabTransitionCount S k (t + 1) (Fin.snoc x j₀) u₀ j : ℝ)) /
            Real.Gamma β) /
          (∏ j : Fin S,
            Real.Gamma (β + (vocabTransitionCount S k t x u₀ j : ℝ)) /
            Real.Gamma β) =
          (vocabTransitionCount S k t x u₀ j₀ : ℝ) + β := by
        rw [← Finset.prod_div_distrib]
        have hjterm : ∀ j : Fin S,
            (Real.Gamma (β + (vocabTransitionCount S k (t + 1) (Fin.snoc x j₀) u₀ j : ℝ)) /
              Real.Gamma β) /
            (Real.Gamma (β + (vocabTransitionCount S k t x u₀ j : ℝ)) /
              Real.Gamma β) =
            if j = j₀ then (vocabTransitionCount S k t x u₀ j₀ : ℝ) + β else 1 := by
          intro j
          rw [vocabTransitionCount_snoc_eq hkt x j₀ u₀ j]
          by_cases hj : j = j₀
          · subst hj
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            set B : ℝ := β + (vocabTransitionCount S k t x u₀ j : ℝ)
            have hBpos : 0 < B := by positivity
            have hGB : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos hBpos).ne'
            have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
            rw [show β + ((vocabTransitionCount S k t x u₀ j + 1 : ℕ) : ℝ) =
                B + 1 by push_cast; dsimp [B]; ring,
              Real.Gamma_add_one hBpos.ne',
              show (vocabTransitionCount S k t x u₀ j : ℝ) + β = B by dsimp [B]; ring]
            field_simp [hGB, hGβ]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
            have hposj :
                Real.Gamma (β + (vocabTransitionCount S k t x u₀ j : ℝ)) /
                  Real.Gamma β ≠ 0 :=
              (div_pos (Real.Gamma_pos_of_pos (by positivity))
                (Real.Gamma_pos_of_pos hβ)).ne'
            exact div_self hposj
        simp_rw [hjterm, Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [mul_div_mul_comm, hctx_ratio, hprod_ratio, vocabLaplacianProb_def, inv_mul_eq_div]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu),
        vocabContextCount_snoc_eq hkt x j₀ u,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      have hj_eq : ∀ j : Fin S,
          vocabTransitionCount S k (t + 1) (Fin.snoc x j₀) u j =
            vocabTransitionCount S k t x u j := fun j ↦ by
        rw [vocabTransitionCount_snoc_eq hkt x j₀ u j,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hu]
      simp_rw [hj_eq]
      exact div_self hden_pos.ne'
  simp_rw [hfactor, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Under `vocabUniformCtxPMF`, the order-`k` Bayesian posterior equals `vocabLaplacianProb` for
all `k ≤ t`. -/
theorem vocabOrderKPosteriorNextPMF_uniform_eq_vocabLaplacianProb {S k t : ℕ} (hS : 0 < S)
    (hkt : k ≤ t) {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S) (j : Fin S) :
    vocabOrderKPosteriorNextPMF S k t (vocabUniformCtxPMF S k hS) β x j =
      vocabLaplacianProb S k t hkt β x j := by
  refine vocabOrderKPosteriorNextPMF_eq_vocabLaplacianProb hS hkt _ hβ x ?_ j
  rw [vocabUniformCtxPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
    Fintype.card_fin]
  positivity

/-- Under `vocabUniformCtxPMF`, for prefixes shorter than `k` (`t < k`) the Bayesian posterior
predictive probability equals `(S : ℝ)⁻¹`. -/
theorem vocabOrderKPosteriorNextPMF_uniform_lt_eq {S k t : ℕ} (hS : 0 < S) (hlt : t < k)
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S) (j : Fin S) :
    vocabOrderKPosteriorNextPMF S k t (vocabUniformCtxPMF S k hS) β x j = (S : ℝ)⁻¹ := by
  let ν := vocabUniformCtxPMF S k hS
  have heq_wt : ∀ j₁ j₂ : Fin S,
      vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j₁) =
        vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j₂) := by
    intro j₁ j₂
    by_cases htk : t + 1 = k
    · have hconst : ∀ j' P,
          vocabOrderKSeqWeight S k ν P (t + 1) (Fin.snoc x j') =
            (Fintype.card (Fin k → Fin S) : ℝ)⁻¹ := fun j' P ↦ by
        rw [vocabOrderKSeqWeight_ge (by omega : k ≤ t + 1),
          Finset.prod_eq_one (fun i _ ↦ absurd i.2 (by omega)), mul_one,
          vocabUniformCtxPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [vocabOrderKSeqMarginalWeight_def, hconst]
    · let swap : Fin S ≃ Fin S := Equiv.swap j₁ j₂
      let τ : (Fin k → Fin S) ≃ (Fin k → Fin S) :=
        { toFun := fun u r ↦ if r.1 = t then swap (u r) else u r
          invFun := fun u r ↦ if r.1 = t then swap (u r) else u r
          left_inv := fun u ↦ funext fun r ↦ by
            dsimp only; split_ifs <;> simp [swap, Equiv.swap_apply_self]
          right_inv := fun u ↦ funext fun r ↦ by
            dsimp only; split_ifs <;> simp [swap, Equiv.swap_apply_self] }
      have hsum_eq : ∀ P,
          vocabOrderKSeqWeight S k ν P (t + 1) (Fin.snoc x j₁) =
            vocabOrderKSeqWeight S k ν P (t + 1) (Fin.snoc x j₂) := fun P ↦ by
        rw [vocabOrderKSeqWeight_lt (by omega : t + 1 < k),
          vocabOrderKSeqWeight_lt (by omega : t + 1 < k), ← Equiv.sum_comp τ]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hiff : (∀ i : Fin (t + 1),
            τ u ⟨i.1, by omega⟩ = Fin.snoc (α := fun _ ↦ Fin S) x j₁ i) ↔
            (∀ i : Fin (t + 1),
            u ⟨i.1, by omega⟩ = Fin.snoc (α := fun _ ↦ Fin S) x j₂ i) :=
          forall_congr' fun i ↦ by
            refine Fin.lastCases (by
              simp only [τ, Equiv.coe_fn_mk, Fin.snoc_last (α := fun _ ↦ Fin S), Fin.val_last,
                ↓reduceIte, swap]
              exact ⟨fun h ↦ by simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap j₁ j₂) h,
                fun h ↦ by rw [h, Equiv.swap_apply_right]⟩) (fun r ↦ by
              simp only [τ, Equiv.coe_fn_mk, Fin.snoc_castSucc (α := fun _ ↦ Fin S) (p := x),
                Fin.val_castSucc, ne_of_lt r.2, ↓reduceIte]) i
        simp only [hiff, ν, vocabUniformCtxPMF_apply]
      simp_rw [vocabOrderKSeqMarginalWeight_def, hsum_eq]
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hsum :
      vocabOrderKSeqMarginalWeight S k t ν β x =
        (S : ℝ) * vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j) := by
    have hs := (vocabOrderKSeqMarginalWeight_snoc_sum hS ν hβ t x).symm
    have hcon :
        (∑ j' : Fin S, vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j')) =
          (S : ℝ) * vocabOrderKSeqMarginalWeight S k (t + 1) ν β (Fin.snoc x j) := by
      rw [Finset.sum_congr rfl fun j' _ ↦ heq_wt j' j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    exact hs.trans hcon
  dsimp only [ν] at hsum
  rw [vocabOrderKPosteriorNextPMF_def, hsum]
  have hpos :
      0 < vocabOrderKSeqMarginalWeight S k (t + 1) (vocabUniformCtxPMF S k hS) β (Fin.snoc x j) :=
    vocabOrderKSeqMarginalWeight_uniform_pos (k := k) hS hβ (t + 1) (Fin.snoc x j)
  field_simp [hSpos.ne', hpos.ne']

/-- Explicit optimal add-`β` predictor over `Fin S` under the uniform initial distribution:
`vocabLaplacianProb` for `k ≤ t + 1` and `(S : ℝ)⁻¹` for `t + 1 < k`. -/
noncomputable def uniformVocabLaplacianPredictor (S k : ℕ) (β : ℝ) (t : ℕ)
    (x : Fin (t + 1) → Fin S) (j : Fin S) : ℝ :=
  if hkt : k ≤ t + 1 then vocabLaplacianProb S k (t + 1) hkt β x j else (S : ℝ)⁻¹

lemma uniformVocabLaplacianPredictor_def (S k : ℕ) (β : ℝ) (t : ℕ)
    (x : Fin (t + 1) → Fin S) (j : Fin S) :
    uniformVocabLaplacianPredictor S k β t x j =
      if hkt : k ≤ t + 1 then vocabLaplacianProb S k (t + 1) hkt β x j else (S : ℝ)⁻¹ := by
  rfl

lemma uniformVocabLaplacianPredictor_pos {S k : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin (t + 1) → Fin S) (j : Fin S) :
    0 < uniformVocabLaplacianPredictor S k β t x j := by
  rw [uniformVocabLaplacianPredictor_def]
  split_ifs with hkt
  · exact vocabLaplacianProb_pos hS hkt hβ x j
  · positivity

lemma uniformVocabLaplacianPredictor_sum {S k : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin (t + 1) → Fin S) :
    ∑ j : Fin S, uniformVocabLaplacianPredictor S k β t x j = 1 := by
  rw [show (∑ j : Fin S, uniformVocabLaplacianPredictor S k β t x j) =
      if hkt : k ≤ t + 1 then ∑ j : Fin S, vocabLaplacianProb S k (t + 1) hkt β x j
      else ∑ _j : Fin S, (S : ℝ)⁻¹ from by
    split_ifs with hkt
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [uniformVocabLaplacianPredictor_def]; simp only [hkt, ↓reduceDIte]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [uniformVocabLaplacianPredictor_def]; simp only [hkt, ↓reduceDIte]]
  split_ifs with hkt
  · exact vocabLaplacianProb_sum hS hkt hβ x
  · have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hSpos.ne']

lemma vocabOrderKPosteriorNextPMF_uniform_eq {S k : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin (t + 1) → Fin S) (j : Fin S) :
    vocabOrderKPosteriorNextPMF S k (t + 1) (vocabUniformCtxPMF S k hS) β x j =
      uniformVocabLaplacianPredictor S k β t x j := by
  rw [uniformVocabLaplacianPredictor_def]
  split_ifs with hkt
  · exact vocabOrderKPosteriorNextPMF_uniform_eq_vocabLaplacianProb hS hkt hβ x j
  · exact vocabOrderKPosteriorNextPMF_uniform_lt_eq hS (lt_of_not_ge hkt) hβ x j

lemma vocabOrderKPosteriorNextPMF_pos_of_pos {S k : ℕ} (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    (hν : ∀ u : Fin k → Fin S, 0 < (ν u).toReal) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin t → Fin S) (j : Fin S) :
    0 < vocabOrderKPosteriorNextPMF S k t ν β x j :=
  div_pos (vocabOrderKSeqMarginalWeight_pos_of_pos hS ν hν hβ (t + 1) _)
    (vocabOrderKSeqMarginalWeight_pos_of_pos hS ν hν hβ t x)

/-! ### Order-`k` Bayesian cross-entropy loss, path-law bridge, and KL optimality -/

/-- General-`S`, order-`k` Bayesian next-token cross-entropy loss over horizon `T` for an arbitrary
kernel-independent initial distribution `ν` (`Eq. (3)`, `background.tex:109`,
`appendix.tex:16-59`). -/
noncomputable def vocabOrderKBayesianCrossEntropyLoss (S k T : ℕ) (ν : PMF (Fin k → Fin S))
    (β : ℝ) (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) : ℝ :=
  -(1 / (T : ℝ)) * ∑ t : Fin T,
    ∫ P, (∑ x : Fin (t.1 + 1) → Fin S, ∑ j : Fin S,
      vocabOrderKSeqWeight S k ν P (t.1 + 2) (Fin.snoc x j) * Real.log (f t.1 x j))
    ∂(vocabDirichletKernelPriorK S k β)

lemma vocabOrderKBayesianCrossEntropyLoss_def (S k T : ℕ) (ν : PMF (Fin k → Fin S)) (β : ℝ)
    (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) :
    vocabOrderKBayesianCrossEntropyLoss S k T ν β f =
      -(1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ P, (∑ x : Fin (t.1 + 1) → Fin S, ∑ j : Fin S,
          vocabOrderKSeqWeight S k ν P (t.1 + 2) (Fin.snoc x j) * Real.log (f t.1 x j))
        ∂(vocabDirichletKernelPriorK S k β) := by
  rfl

private def vocabOrderKSnocPairEquiv (S n : ℕ) :
    ((Fin n → Fin S) × Fin S) ≃ (Fin (n + 1) → Fin S) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ ↦ Fin S) p.2 p.1)
    (Fin.snoc_last (α := fun _ ↦ Fin S) p.2 p.1)
  right_inv y := Fin.snoc_init_self y

private lemma vocabOrderKChainLaw_map_extractPrefix_all {S k : ℕ} (hS : 0 < S) (hk : 0 < k)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) :
    (vocabOrderKChainLaw S k hS ν.toMeasure P).map (vocabExtractPrefix S k hk t) =
      (vocabOrderKSeqPMF S k hS ν P t).toMeasure := by
  classical
  by_cases hkt : k ≤ t
  · exact vocabOrderKChainLaw_map_extractPrefix hS hk ν P t hkt
  · have hlt : t < k := lt_of_not_ge hkt
    refine Measure.ext_of_singleton fun x ↦ ?_
    let restr : (Fin k → Fin S) → (Fin t → Fin S) := fun u i ↦ u ⟨i.1, by omega⟩
    have hcomp : vocabExtractPrefix S k hk t = restr ∘ (fun z : ℕ → Fin k → Fin S ↦ z 0) := by
      ext z i
      simp only [Function.comp_apply, vocabExtractPrefix_apply, restr]
      split_ifs with hi
      · rfl
      · exact absurd (lt_trans i.2 hlt) hi
    have hmeas0 : Measurable (fun z : ℕ → Fin k → Fin S ↦ z 0) := measurable_pi_apply (0 : ℕ)
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete : Measurable restr) hmeas0,
      vocabOrderKChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.map_apply (Measurable.of_discrete : Measurable restr) (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), vocabOrderKSeqPMF_apply,
      vocabOrderKSeqWeight_lt hlt]
    have hpre : restr ⁻¹' {x} =
        ↑(Finset.univ.filter fun u : Fin k → Fin S ↦ ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i) := by
      ext u; simp [restr, funext_iff]
    rw [hpre, ← sum_measure_singleton, Finset.sum_filter]
    have hsum : (∑ u : Fin k → Fin S,
        if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then ν.toMeasure {u} else 0) =
        ∑ u : Fin k → Fin S,
          if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then ν u else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton ν u (measurableSet_singleton u)]
    rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · exact (ENNReal.ofReal_toReal (ν.apply_ne_top u)).symm
    · exact ENNReal.ofReal_zero.symm

/-- Path-law integral representation of `vocabOrderKBayesianCrossEntropyLoss` in terms of
`vocabOrderKChainLaw` (`TauCeti.Probability.markovChainLaw`) for all `0 < S`, `0 < k`, and
`0 < β`. -/
theorem vocabOrderKBayesianCrossEntropyLoss_eq_integral_orderKChainLaw {S k T : ℕ}
    (hS : 0 < S) (hk : 0 < k) (ν : PMF (Fin k → Fin S)) (β : ℝ)
    (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) :
    vocabOrderKBayesianCrossEntropyLoss S k T ν β f =
      -(1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ P, ∫ z, (let y := vocabExtractPrefix S k hk (t.1 + 2) z
          Real.log (f t.1 (Fin.init y) (y (Fin.last (t.1 + 1)))))
          ∂(vocabOrderKChainLaw S k hS ν.toMeasure P)
        ∂(vocabDirichletKernelPriorK S k β) := by
  rw [vocabOrderKBayesianCrossEntropyLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
  have hmeas : Measurable (vocabExtractPrefix S k hk (t.1 + 2)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [vocabExtractPrefix_apply]
    split_ifs with hi
    · exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin k)).comp (measurable_pi_apply (0 : ℕ))
    · exact (measurable_pi_apply (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k)).comp
        (measurable_pi_apply (i.1 - k + 1))
  let φ : (Fin (t.1 + 2) → Fin S) → ℝ := fun y ↦
    Real.log (f t.1 (Fin.init y) (y (Fin.last (t.1 + 1))))
  change ∑ x : Fin (t.1 + 1) → Fin S, ∑ j : Fin S,
      vocabOrderKSeqWeight S k ν P (t.1 + 2) (Fin.snoc x j) *
        Real.log (f t.1 x j) =
    ∫ z, φ (vocabExtractPrefix S k hk (t.1 + 2) z)
      ∂(vocabOrderKChainLaw S k hS ν.toMeasure P)
  rw [← integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    vocabOrderKChainLaw_map_extractPrefix_all hS hk ν P (t.1 + 2),
    integral_fintype Integrable.of_finite, ← Equiv.sum_comp (vocabOrderKSnocPairEquiv S (t.1 + 1)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [vocabOrderKSnocPairEquiv, Equiv.coe_fn_mk, φ]
  rw [Fin.init_snoc (α := fun _ ↦ Fin S), Fin.snoc_last (α := fun _ ↦ Fin S), smul_eq_mul,
    Measure.real_def, vocabOrderKSeqPMF_toMeasure_apply,
    ENNReal.toReal_ofReal (vocabOrderKSeqWeight_nonneg S k ν P (t.1 + 2) (Fin.snoc x j))]

private lemma integrable_univ_sum {α ι : Type*} [Fintype ι] {m : MeasurableSpace α}
    {μ : Measure α} {g : ι → α → ℝ} (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun a ↦ ∑ i : ι, g i a) μ := by
  classical
  have : ∀ s : Finset ι, Integrable (fun a ↦ ∑ i ∈ s, g i a) μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hg i).add ih
  exact this Finset.univ

/-- Conditioning rewrite of `vocabOrderKBayesianCrossEntropyLoss` via
`vocabOrderKSeqMarginalWeight` and `vocabOrderKPosteriorNextPMF`. -/
lemma vocabOrderKBayesianCrossEntropyLoss_eq_sum_marginal {S k T : ℕ} (hS : 0 < S)
    (ν : PMF (Fin k → Fin S)) {β : ℝ} (hβ : 0 < β)
    (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) :
    vocabOrderKBayesianCrossEntropyLoss S k T ν β f =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x *
          (- ∑ j : Fin S, vocabOrderKPosteriorNextPMF S k (t.1 + 1) ν β x j *
            Real.log (f t.1 x j)) := by
  rw [vocabOrderKBayesianCrossEntropyLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hint_x : ∀ x : Fin (t.1 + 1) → Fin S,
      Integrable (fun P ↦ ∑ j : Fin S,
        vocabOrderKSeqWeight S k ν P (t.1 + 2) (Fin.snoc x j) * Real.log (f t.1 x j))
        (vocabDirichletKernelPriorK S k β) := fun x ↦
    integrable_univ_sum fun j ↦
      (integrable_vocabOrderKSeqWeight hS ν hβ (t.1 + 2) (Fin.snoc x j)).mul_const _
  rw [integral_finsetSum Finset.univ fun x _ ↦ hint_x x, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_vocabOrderKSeqWeight hS ν hβ (t.1 + 2) (Fin.snoc x j)).mul_const _]
  have hterm : ∀ j : Fin S,
      (∫ P, vocabOrderKSeqWeight S k ν P (t.1 + 2) (Fin.snoc x j) * Real.log (f t.1 x j)
          ∂(vocabDirichletKernelPriorK S k β)) =
        vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x *
          (vocabOrderKPosteriorNextPMF S k (t.1 + 1) ν β x j * Real.log (f t.1 x j)) := by
    intro j
    rw [integral_mul_const, ← vocabOrderKSeqMarginalWeight_def]
    rcases eq_or_lt_of_le (vocabOrderKSeqMarginalWeight_nonneg S k (t.1 + 1) ν β x) with
      hx0 | hxpos
    · have hj0 : vocabOrderKSeqMarginalWeight S k (t.1 + 2) ν β (Fin.snoc x j) = 0 := by
        have hsum := vocabOrderKSeqMarginalWeight_snoc_sum hS ν hβ (t.1 + 1) x
        have hle := Finset.single_le_sum
          (f := fun j' : Fin S ↦
            vocabOrderKSeqMarginalWeight S k (t.1 + 2) ν β (Fin.snoc x j'))
          (fun j' _ ↦ vocabOrderKSeqMarginalWeight_nonneg S k (t.1 + 2) ν β (Fin.snoc x j'))
          (Finset.mem_univ j)
        linarith [vocabOrderKSeqMarginalWeight_nonneg S k (t.1 + 2) ν β (Fin.snoc x j)]
      rw [← hx0, hj0, zero_mul, zero_mul]
    · rw [vocabOrderKPosteriorNextPMF_def]
      change vocabOrderKSeqMarginalWeight S k (t.1 + 2) ν β (Fin.snoc x j) *
          Real.log (f t.1 x j) =
        vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x *
          (vocabOrderKSeqMarginalWeight S k (t.1 + 2) ν β (Fin.snoc x j) /
            vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x * Real.log (f t.1 x j))
      rw [← mul_assoc, mul_div_cancel₀ _ hxpos.ne']
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma discreteKLDiv_eq_sum_sub_of_nonneg {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) :
    InformationTheory.discreteKLDiv p q =
      ∑ x : X, (p x * Real.log (p x) - p x * Real.log (q x)) := by
  rw [InformationTheory.discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hp x) with hx0 | hxpos
  · simp [← hx0]
  · rw [Real.log_div hxpos.ne' (hq x).ne']
    ring

private lemma discreteKLDiv_eq_zero_iff_of_nonneg {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    InformationTheory.discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ funext fun x ↦ ?_,
    fun h ↦ by subst h; exact InformationTheory.discreteKLDiv_self p⟩
  let g : X → ℝ := fun y ↦ (if p y = 0 then 0 else p y * Real.log (p y / q y)) - (p y - q y)
  have hg_nn : ∀ y : X, 0 ≤ g y := fun y ↦ by
    dsimp only [g]
    by_cases hy0 : p y = 0
    · simp only [hy0, ↓reduceIte, zero_sub]
      linarith [(hq y).le]
    · simp only [hy0, ↓reduceIte]
      have hypos : 0 < p y := lt_of_le_of_ne (hp y) (Ne.symm hy0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq y) hypos)
      rw [show Real.log (q y / p y) = -Real.log (p y / q y) by rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hypos.le
      have hsimp : p y * (q y / p y - 1) = q y - p y := by field_simp [hypos.ne']
      linarith
  have hg_sum : ∑ y : X, g y = 0 := by
    have hkl' : ∑ y : X, (if p y = 0 then 0 else p y * Real.log (p y / q y)) = 0 := by
      calc (∑ y : X, if p y = 0 then 0 else p y * Real.log (p y / q y))
          = InformationTheory.discreteKLDiv p q := by
              rw [InformationTheory.discreteKLDiv_eq_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              split_ifs <;> simp_all
        _ = 0 := hkl
    simp only [g, Finset.sum_sub_distrib, hkl', hp1, hq1]
    ring
  have hgx : g x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hg_nn y).mp hg_sum x (Finset.mem_univ x)
  by_contra hne
  by_cases hx0 : p x = 0
  · dsimp only [g] at hgx
    simp only [hx0, ↓reduceIte, zero_sub] at hgx
    linarith [hq x]
  · have hxpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx0)
    have hdiv_ne : q x / p x ≠ 1 := fun hd ↦
      hne (by field_simp [hxpos.ne'] at hd; exact hd.symm)
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (hq x) hxpos) hdiv_ne
    rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hxpos
    have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hxpos.ne']
    dsimp only [g] at hgx
    simp only [hx0, ↓reduceIte] at hgx
    linarith

/-- KL excess-loss decomposition of `vocabOrderKBayesianCrossEntropyLoss` for arbitrary order `k`,
alphabet size `S > 0`, and kernel-independent initial distribution `ν` (`Section 4.2` Remark,
`appendix.tex:36-40`). -/
theorem vocabOrderKBayesianCrossEntropyLoss_eq_optimal_add_kl {S k T : ℕ} (hS : 0 < S)
    (ν : PMF (Fin k → Fin S)) {β : ℝ} (hβ : 0 < β)
    {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j) :
    vocabOrderKBayesianCrossEntropyLoss S k T ν β f =
      vocabOrderKBayesianCrossEntropyLoss S k T ν β
          (fun t x j ↦ vocabOrderKPosteriorNextPMF S k (t + 1) ν β x j) +
        (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
          vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x *
            InformationTheory.discreteKLDiv
              (vocabOrderKPosteriorNextPMF S k (t.1 + 1) ν β x) (f t.1 x) := by
  rw [vocabOrderKBayesianCrossEntropyLoss_eq_sum_marginal hS ν hβ f,
    vocabOrderKBayesianCrossEntropyLoss_eq_sum_marginal hS ν hβ
      (fun t x j ↦ vocabOrderKPosteriorNextPMF S k (t + 1) ν β x j),
    ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_add]
  congr 1
  rw [discreteKLDiv_eq_sum_sub_of_nonneg
    (fun j ↦ vocabOrderKPosteriorNextPMF_nonneg S k (t.1 + 1) ν β x j)
    (fun j ↦ hf_pos t.1 t.2 x j)]
  simp only [Finset.sum_sub_distrib]
  ring

/-- Explicit excess cross-entropy loss equals the expected discrete KL divergence for arbitrary
order `k`, alphabet size `S > 0`, and kernel-independent `ν` (`Section 4.2` Remark). -/
theorem vocabOrderKExcessCrossEntropy_eq_expected_kl {S k T : ℕ} (hS : 0 < S)
    (ν : PMF (Fin k → Fin S)) {β : ℝ} (hβ : 0 < β)
    {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j) :
    vocabOrderKBayesianCrossEntropyLoss S k T ν β f -
        vocabOrderKBayesianCrossEntropyLoss S k T ν β
          (fun t x j ↦ vocabOrderKPosteriorNextPMF S k (t + 1) ν β x j) =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x *
          InformationTheory.discreteKLDiv
            (vocabOrderKPosteriorNextPMF S k (t.1 + 1) ν β x) (f t.1 x) := by
  rw [vocabOrderKBayesianCrossEntropyLoss_eq_optimal_add_kl hS ν hβ hf_pos]
  ring

/-- **General-alphabet arbitrary-order optimality of add-`β` Laplacian smoothing** (`appendix.tex:6,
16-59`): for every alphabet size `0 < S`, Markov order `k : ℕ`, kernel-independent initial
distribution `ν : PMF (Fin k → Fin S)`, Dirichlet parameter `0 < β`, and horizon `T : ℕ`, the
Bayesian posterior predictive distribution `vocabOrderKPosteriorNextPMF` (which equals
`vocabLaplacianProb` for all `k ≤ t + 1` with `0 < (ν (vocabFirstContext ... x)).toReal`)
minimizes `vocabOrderKBayesianCrossEntropyLoss` among all valid causal predictors `f`, with
uniqueness on all positive-marginal prefixes when `0 < T`. -/
theorem vocabOrderKAddBeta_minimizes_cross_entropy {S k T : ℕ} (hS : 0 < S)
    (ν : PMF (Fin k → Fin S)) {β : ℝ} (hβ : 0 < β)
    {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j)
    (hf_sum : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S), ∑ j : Fin S, f t x j = 1) :
    vocabOrderKBayesianCrossEntropyLoss S k T ν β
        (fun t x j ↦ vocabOrderKPosteriorNextPMF S k (t + 1) ν β x j) ≤
      vocabOrderKBayesianCrossEntropyLoss S k T ν β f ∧
    (0 < T →
      (vocabOrderKBayesianCrossEntropyLoss S k T ν β f =
        vocabOrderKBayesianCrossEntropyLoss S k T ν β
          (fun t x j ↦ vocabOrderKPosteriorNextPMF S k (t + 1) ν β x j) ↔
      ∀ t < T, ∀ (x : Fin (t + 1) → Fin S),
        0 < vocabOrderKSeqMarginalWeight S k (t + 1) ν β x →
          f t x = vocabOrderKPosteriorNextPMF S k (t + 1) ν β x)) := by
  have hex := vocabOrderKExcessCrossEntropy_eq_expected_kl hS ν hβ hf_pos
  have hterm_nn : ∀ (t : Fin T) (x : Fin (t.1 + 1) → Fin S),
      0 ≤ vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x *
        InformationTheory.discreteKLDiv
          (vocabOrderKPosteriorNextPMF S k (t.1 + 1) ν β x) (f t.1 x) := by
    intro t x
    rcases eq_or_lt_of_le (vocabOrderKSeqMarginalWeight_nonneg S k (t.1 + 1) ν β x) with
      hx0 | hxpos
    · rw [← hx0, zero_mul]
    · refine mul_nonneg hxpos.le ?_
      exact InformationTheory.discreteKLDiv_nonneg
        (fun j ↦ vocabOrderKPosteriorNextPMF_nonneg S k (t.1 + 1) ν β x j)
        (fun j ↦ (hf_pos t.1 t.2 x j).le)
        (vocabOrderKPosteriorNextPMF_sum hS ν hβ x hxpos)
        (hf_sum t.1 t.2 x)
        (fun j hj ↦ absurd hj (hf_pos t.1 t.2 x j).ne')
  have hnn :
      0 ≤ (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabOrderKSeqMarginalWeight S k (t.1 + 1) ν β x *
          InformationTheory.discreteKLDiv
            (vocabOrderKPosteriorNextPMF S k (t.1 + 1) ν β x) (f t.1 x) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦ hterm_nn t x)
  refine ⟨by linarith, fun hT ↦ ?_⟩
  have hTpos : (1 / (T : ℝ)) ≠ 0 := (div_pos one_pos (Nat.cast_pos.mpr hT)).ne'
  rw [← sub_eq_zero, hex, mul_eq_zero, or_iff_right hTpos,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ Finset.sum_nonneg fun x _ ↦ hterm_nn t x)]
  constructor
  · intro h t ht x hxpos
    have htx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn ⟨t, ht⟩ y).mp
      (h ⟨t, ht⟩ (Finset.mem_univ _)) x (Finset.mem_univ x)
    rcases mul_eq_zero.mp htx with hx0 | hkl
    · exact absurd hx0 hxpos.ne'
    · exact ((discreteKLDiv_eq_zero_iff_of_nonneg
        (fun j ↦ vocabOrderKPosteriorNextPMF_nonneg S k (t + 1) ν β x j)
        (fun j ↦ hf_pos t ht x j)
        (vocabOrderKPosteriorNextPMF_sum hS ν hβ x hxpos)
        (hf_sum t ht x)).mp hkl).symm
  · intro h t _
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases eq_or_lt_of_le (vocabOrderKSeqMarginalWeight_nonneg S k (t.1 + 1) ν β x) with
      hx0 | hxpos
    · rw [← hx0, zero_mul]
    · rw [h t.1 t.2 x hxpos, InformationTheory.discreteKLDiv_self, mul_zero]

/-- Explicit optimality of `uniformVocabLaplacianPredictor` (matching `vocabLaplacianProb` at
every step `k ≤ t + 1`) under the uniform initial distribution `vocabUniformCtxPMF`
(`appendix.tex:6, 16-57`). -/
theorem vocabOrderKAddBeta_minimizes_cross_entropy_uniform {S k T : ℕ} (hS : 0 < S)
    {β : ℝ} (hβ : 0 < β) {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j)
    (hf_sum : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S), ∑ j : Fin S, f t x j = 1) :
    vocabOrderKBayesianCrossEntropyLoss S k T (vocabUniformCtxPMF S k hS) β
        (uniformVocabLaplacianPredictor S k β) ≤
      vocabOrderKBayesianCrossEntropyLoss S k T (vocabUniformCtxPMF S k hS) β f ∧
    (0 < T →
      (vocabOrderKBayesianCrossEntropyLoss S k T (vocabUniformCtxPMF S k hS) β f =
        vocabOrderKBayesianCrossEntropyLoss S k T (vocabUniformCtxPMF S k hS) β
          (uniformVocabLaplacianPredictor S k β) ↔
      ∀ t < T, ∀ (x : Fin (t + 1) → Fin S),
        f t x = uniformVocabLaplacianPredictor S k β t x)) := by
  have hmain := vocabOrderKAddBeta_minimizes_cross_entropy hS
    (vocabUniformCtxPMF S k hS) hβ hf_pos hf_sum
  have hpost :
      (fun t (x : Fin (t + 1) → Fin S) (j : Fin S) ↦
        vocabOrderKPosteriorNextPMF S k (t + 1) (vocabUniformCtxPMF S k hS) β x j) =
      uniformVocabLaplacianPredictor S k β := by
    funext t x j
    exact vocabOrderKPosteriorNextPMF_uniform_eq hS hβ t x j
  have hpost_xy : ∀ t (x : Fin (t + 1) → Fin S),
      vocabOrderKPosteriorNextPMF S k (t + 1) (vocabUniformCtxPMF S k hS) β x =
        uniformVocabLaplacianPredictor S k β t x := fun t x ↦ funext fun j ↦
    vocabOrderKPosteriorNextPMF_uniform_eq hS hβ t x j
  rw [hpost] at hmain
  refine ⟨hmain.1, fun hT ↦ ?_⟩
  rw [hmain.2 hT]
  exact ⟨fun h t ht x ↦ by
      rw [← hpost_xy t x]
      exact h t ht x (vocabOrderKSeqMarginalWeight_uniform_pos hS hβ (t + 1) x),
    fun h t ht x _ ↦ by
      rw [hpost_xy t x]
      exact h t ht x⟩

/-- Order-1 specialization (`k = 1`): for any full-support initial distribution `ν`,
`vocabLaplacianProb` minimizes `vocabOrderKBayesianCrossEntropyLoss` at every step
(`appendix.tex:16-59`). -/
theorem vocabOrderKAddBeta_minimizes_cross_entropy_order_one {S T : ℕ} (hS : 0 < S)
    (ν : PMF (Fin 1 → Fin S)) (hν : ∀ u : Fin 1 → Fin S, 0 < (ν u).toReal)
    {β : ℝ} (hβ : 0 < β) {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j)
    (hf_sum : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S), ∑ j : Fin S, f t x j = 1) :
    vocabOrderKBayesianCrossEntropyLoss S 1 T ν β
        (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) ≤
      vocabOrderKBayesianCrossEntropyLoss S 1 T ν β f ∧
    (0 < T →
      (vocabOrderKBayesianCrossEntropyLoss S 1 T ν β f =
        vocabOrderKBayesianCrossEntropyLoss S 1 T ν β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) ↔
      ∀ t < T, ∀ (x : Fin (t + 1) → Fin S),
        f t x = vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x)) := by
  have hmain := vocabOrderKAddBeta_minimizes_cross_entropy hS ν hβ hf_pos hf_sum
  have hpost :
      (fun t (x : Fin (t + 1) → Fin S) (j : Fin S) ↦
        vocabOrderKPosteriorNextPMF S 1 (t + 1) ν β x j) =
      (fun t (x : Fin (t + 1) → Fin S) (j : Fin S) ↦
        vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) := by
    funext t x j
    exact vocabOrderKPosteriorNextPMF_eq_vocabLaplacianProb hS (Nat.succ_pos t) ν hβ x (hν _) j
  have hpost_xy : ∀ t (x : Fin (t + 1) → Fin S),
      vocabOrderKPosteriorNextPMF S 1 (t + 1) ν β x =
        vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x := fun t x ↦ funext fun j ↦
    vocabOrderKPosteriorNextPMF_eq_vocabLaplacianProb hS (Nat.succ_pos t) ν hβ x (hν _) j
  rw [hpost] at hmain
  refine ⟨hmain.1, fun hT ↦ ?_⟩
  rw [hmain.2 hT]
  exact ⟨fun h t ht x ↦ by
      rw [← hpost_xy t x]
      exact h t ht x (vocabOrderKSeqMarginalWeight_pos_of_pos hS ν hν hβ (t + 1) x),
    fun h t ht x _ ↦ by
      rw [hpost_xy t x]
      exact h t ht x⟩

/-! ### Non-vacuity witness for higher-order general-alphabet optimality -/

/-- Non-vacuity witness for higher-order general-`S` optimality (`S = 3`, `k = 2`, `T = 3`,
`β = 1`): `uniformVocabLaplacianPredictor` achieves strictly smaller cross-entropy loss than the
uniform predictor `1 / 3`. -/
theorem exists_nonvacuous_vocabOrderKLaplacian_optimality :
    ∃ (S k T : ℕ) (β : ℝ) (ν : PMF (Fin k → Fin S))
      (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ),
      2 ≤ S ∧ 2 ≤ k ∧ 0 < T ∧ 0 < β ∧
      (∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j) ∧
      (∀ t < T, ∀ (x : Fin (t + 1) → Fin S), ∑ j : Fin S, f t x j = 1) ∧
      vocabOrderKBayesianCrossEntropyLoss S k T ν β (uniformVocabLaplacianPredictor S k β) <
        vocabOrderKBayesianCrossEntropyLoss S k T ν β f := by
  refine ⟨3, 2, 3, 1, vocabUniformCtxPMF 3 2 (by decide),
    fun _ _ _ ↦ (3 : ℝ)⁻¹, by decide, by decide, by decide, one_pos,
    fun _ _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, ?_⟩
  have hopt := vocabOrderKAddBeta_minimizes_cross_entropy_uniform (S := 3) (k := 2) (T := 3)
    (by decide) one_pos (f := fun _ _ _ ↦ (3 : ℝ)⁻¹)
    (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
  refine lt_of_le_of_ne hopt.1 fun heq ↦ ?_
  have hiff := (hopt.2 (by decide)).mp heq.symm 2 (by decide) (fun _ : Fin 3 ↦ (0 : Fin 3))
  have hval := congrFun hiff 0
  rw [uniformVocabLaplacianPredictor_def] at hval
  simp only [show 2 ≤ 2 + 1 by decide, ↓reduceDIte] at hval
  rw [vocabLaplacianProb_def] at hval
  let x0 : Fin (2 + 1) → Fin 3 := fun _ ↦ 0
  have hfilt : (Finset.univ.filter fun i : Fin (2 + 1) ↦
      ∃ h : 2 ≤ i.1, vocabContextAt 3 2 (2 + 1) x0 i.1 h i.2 =
        vocabLastContext 3 2 (2 + 1) (by decide) x0 ∧ x0 i = (0 : Fin 3)) =
      {⟨2, by decide⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, _, _⟩
      have hlt3 : i.1 < 3 := i.2
      exact Fin.ext (by dsimp; omega)
    · rintro rfl
      refine ⟨by decide, funext fun r ↦ ?_, rfl⟩
      rw [vocabContextAt_apply, vocabLastContext_apply]
  have hfilt2 : (Finset.univ.filter fun i : Fin (2 + 1) ↦
      ∃ h : 2 ≤ i.1, vocabContextAt 3 2 (2 + 1) x0 i.1 h i.2 =
        vocabLastContext 3 2 (2 + 1) (by decide) x0) = {⟨2, by decide⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, _⟩
      have hlt3 : i.1 < 3 := i.2
      exact Fin.ext (by dsimp; omega)
    · rintro rfl
      refine ⟨by decide, funext fun r ↦ ?_⟩
      rw [vocabContextAt_apply, vocabLastContext_apply]
  have htc :
      vocabTransitionCount 3 2 (2 + 1) x0 (vocabLastContext 3 2 (2 + 1) (by decide) x0) 0 = 1 := by
    rw [vocabTransitionCount_def, hfilt, Finset.card_singleton]
  have hcc :
      vocabContextCount 3 2 (2 + 1) x0 (vocabLastContext 3 2 (2 + 1) (by decide) x0) = 1 := by
    rw [vocabContextCount_eq_card, hfilt2, Finset.card_singleton]
  change (3 : ℝ)⁻¹ =
      ((vocabTransitionCount 3 2 (2 + 1) x0
          (vocabLastContext 3 2 (2 + 1) (by decide) x0) 0 : ℝ) + 1) /
        ((vocabContextCount 3 2 (2 + 1) x0
          (vocabLastContext 3 2 (2 + 1) (by decide) x0) : ℝ) + (3 : ℝ) * 1) at hval
  rw [htc, hcc] at hval
  norm_num at hval

end Papers.arxiv_2502_10178
