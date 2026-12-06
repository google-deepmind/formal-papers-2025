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

public import Papers.arxiv_2502_10178.VocabMambaDefs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# General-Vocabulary Bayesian Cross-Entropy Optimality of Add-`β` Laplacian Smoothing

Formalizes the finite-alphabet (`Fin S`, `0 < S`) order-`1` Markov chain Bayesian prediction setup
under an i.i.d. `Dir(β · 1)` transition-kernel prior (`β > 0`) and uniform initial distribution,
establishes the exact equivalence with `TauCeti.Probability.markovChainLaw` and the product-Gamma
marginal formula, identifies the Bayesian posterior predictive distribution with
`vocabLaplacianProb`, proves the `InformationTheory.discreteKLDiv` excess-loss identity for
`vocabBayesianCrossEntropyLoss` (`eq:loss`), and derives optimality of add-`β` Laplacian smoothing
over all valid causal predictors as well as `mambaVocabCrossEntropyLoss` and
`mambaZeroVocabCrossEntropyLoss`.

All definitions and theorems live in `namespace Papers.arxiv_2502_10178` and compile under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Dirichlet prior and transition counts: `vocabDirichletKernelPrior`,
  `isProbabilityMeasure_vocabDirichletKernelPrior`, `vocabSeqTransitionCounts`,
  `vocabSeqTransitionCounts_eq_vocabTransitionCount`.
- Markov path weight, `TauCeti` chain law bridge, and marginals: `vocabMarkovSeqWeight`,
  `vocabMarkovSeqWeight_eq_prod_transitions`, `vocabMarkovKernel`,
  `vocabMarkovSeqWeight_ae_eq_markovChainLaw`, `vocabSeqMarginalWeight`,
  `vocabSeqMarginalWeight_eq_prod_gamma`, `vocabSeqMarginalWeight_pos`,
  `vocabSeqMarginalWeight_snoc_div_eq_vocabLaplacianProb`, `vocabPosteriorNextPMF`,
  `vocabPosteriorNextPMF_eq_vocabLaplacianProb`.
- General-`S` Bayesian cross-entropy loss and optimality: `vocabBayesianCrossEntropyLoss`,
  `seqExtend`, `mambaVocabCrossEntropyLoss`, `mambaZeroVocabCrossEntropyLoss`,
  `vocabBayesianCrossEntropyLoss_eq_optimal_add_kl`, `vocabExcessCrossEntropy_eq_expected_kl`,
  `vocabAddBeta_minimizes_cross_entropy`, `vocabAddBeta_minimizes_cross_entropy_iff`,
  `mambaVocabCrossEntropyLoss_ge_optimal`, `mambaZeroVocabCrossEntropyLoss_ge_optimal`,
  `exists_nonvacuous_vocabLaplacian_optimality`, `exists_nonvacuous_mambaZeroVocab_optimality`.

## Source correspondence

From `arXiv:2502.10178`:
- `background.tex`:
  general-alphabet next-token Bayesian cross-entropy loss and add-`β` Laplacian smoothing.
- `theory.tex` (`sec:main_thm` Remark): KL divergence as excess cross-entropy penalty
  for general finite state space `Fin S`.
- `appendix.tex`: Bayesian optimality of add-`β` Laplacian smoothing
  extended from binary sequences to arbitrary finite alphabets (`0 < S`) for order `k = 1` and
  uniform initial distribution (see `VocabOrderKOptimality.lean` for arbitrary order `k : ℕ`
  and arbitrary kernel-independent initial distribution `ν : PMF (Fin k → Fin S)`).
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Product Dirichlet prior and order-1 transition counts -/

/-- Product `Dir(β · 1)` prior over the `S` transition-kernel rows of a first-order Markov chain
on `Fin S`. -/
noncomputable def vocabDirichletKernelPrior (S : ℕ) (β : ℝ) :
    Measure (Fin S → EuclideanSpace ℝ (Fin S)) :=
  Measure.pi fun _ : Fin S ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)

lemma vocabDirichletKernelPrior_def (S : ℕ) (β : ℝ) :
    vocabDirichletKernelPrior S β =
      Measure.pi fun _ : Fin S ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β) := by
  rfl

lemma isProbabilityMeasure_vocabDirichletKernelPrior {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (vocabDirichletKernelPrior S β) := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have : ∀ _ : Fin S,
      IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  rw [vocabDirichletKernelPrior_def]
  infer_instance

lemma isProbabilityMeasure_vocabDirichletKernelPrior_neZero (S : ℕ) [NeZero S] {β : ℝ}
    (hβ : 0 < β) : IsProbabilityMeasure (vocabDirichletKernelPrior S β) :=
  isProbabilityMeasure_vocabDirichletKernelPrior (NeZero.pos S) hβ

lemma ae_pos_vocabDirichletKernelPrior {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ P ∂vocabDirichletKernelPrior S β, ∀ u j : Fin S, 0 < P u j := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  let μrow := TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)
  have : IsProbabilityMeasure μrow :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  rw [vocabDirichletKernelPrior_def, ae_all_iff]
  intro u
  exact (measurePreserving_eval (fun _ : Fin S ↦ μrow) u).quasiMeasurePreserving.ae
    TauCeti.Probability.ae_pos_dirichletMeasure

lemma ae_sum_eq_one_vocabDirichletKernelPrior {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ P ∂vocabDirichletKernelPrior S β, ∀ u : Fin S, ∑ j : Fin S, P u j = 1 := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  let μrow := TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)
  have : IsProbabilityMeasure μrow :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  rw [vocabDirichletKernelPrior_def, ae_all_iff]
  intro u
  exact (measurePreserving_eval (fun _ : Fin S ↦ μrow) u).quasiMeasurePreserving.ae
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure

/-- Number of transitions `u → j` in `x : Fin t → Fin S` over indices `τ : Fin (t - 1)`. -/
def vocabSeqTransitionCounts {S t : ℕ} (x : Fin t → Fin S) (u j : Fin S) : ℕ :=
  Finset.card (Finset.univ.filter fun τ : Fin (t - 1) ↦
    x ⟨τ.1, by omega⟩ = u ∧ x ⟨τ.1 + 1, by omega⟩ = j)

lemma vocabSeqTransitionCounts_def {S t : ℕ} (x : Fin t → Fin S) (u j : Fin S) :
    vocabSeqTransitionCounts x u j =
      Finset.card (Finset.univ.filter fun τ : Fin (t - 1) ↦
        x ⟨τ.1, by omega⟩ = u ∧ x ⟨τ.1 + 1, by omega⟩ = j) := by
  rfl

/-- Exact equality between `vocabSeqTransitionCounts` and `vocabTransitionCount S 1 t`. -/
lemma vocabSeqTransitionCounts_eq_vocabTransitionCount {S t : ℕ} (x : Fin t → Fin S)
    (u j : Fin S) :
    vocabSeqTransitionCounts x u j = vocabTransitionCount S 1 t x (fun _ ↦ u) j := by
  cases t with
  | zero =>
    rw [vocabSeqTransitionCounts_def, vocabTransitionCount_def]
    simp
  | succ s =>
    rw [vocabSeqTransitionCounts_def, vocabTransitionCount_one_eq_sum_fin, Finset.card_filter]
    rfl

lemma vocabLastContext_one_eq {S t : ℕ} (ht : 1 ≤ t) (x : Fin t → Fin S) :
    vocabLastContext S 1 t ht x = fun _ ↦ x ⟨t - 1, by omega⟩ := by
  ext r
  rw [vocabLastContext_apply]
  congr 1
  ext
  simp

private lemma fin_snoc_castSucc_val {S t : ℕ} (x : Fin t → Fin S) (j₀ : Fin S) {i : ℕ}
    (hi : i < t) :
    Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨i, Nat.lt_succ_of_lt hi⟩ = x ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin S) (p := x) (x := j₀) (i := ⟨i, hi⟩)

private lemma fin_snoc_last_val {S t : ℕ} (x : Fin t → Fin S) (j₀ : Fin S) (h : t < t + 1) :
    Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨t, h⟩ = j₀ :=
  Fin.snoc_last (α := fun _ ↦ Fin S) j₀ x

/-- Transition count update under `Fin.snoc` for `1 ≤ t`. -/
lemma vocabSeqTransitionCounts_snoc {S t : ℕ} (ht : 1 ≤ t) (x : Fin t → Fin S)
    (j₀ u j : Fin S) :
    vocabSeqTransitionCounts (Fin.snoc x j₀) u j =
      if u = x ⟨t - 1, by omega⟩ ∧ j = j₀ then vocabSeqTransitionCounts x u j + 1
      else vocabSeqTransitionCounts x u j := by
  rw [vocabSeqTransitionCounts_def, vocabSeqTransitionCounts_def,
    Finset.card_filter, Finset.card_filter]
  let e : Fin (t + 1 - 1) ≃ Fin ((t - 1) + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  have hhead :
      (∑ τ : Fin (t - 1),
        if Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨(e.symm τ.castSucc).1, by omega⟩ = u ∧
           Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨(e.symm τ.castSucc).1 + 1, by omega⟩ = j
        then 1 else 0) =
      ∑ τ : Fin (t - 1),
        if x ⟨τ.1, by omega⟩ = u ∧ x ⟨τ.1 + 1, by omega⟩ = j then 1 else 0 := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hτ : (e.symm τ.castSucc).1 = τ.1 := by simp [e]
    have hlt0 : (e.symm τ.castSucc).1 < t := by rw [hτ]; omega
    have hlt1 : (e.symm τ.castSucc).1 + 1 < t := by rw [hτ]; omega
    have h0 : Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨(e.symm τ.castSucc).1, by omega⟩ =
        x ⟨τ.1, by omega⟩ := by
      rw [fin_snoc_castSucc_val x j₀ hlt0]
      exact congrArg x (Fin.ext (by dsimp; rw [hτ]))
    have h1 : Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨(e.symm τ.castSucc).1 + 1, by omega⟩ =
        x ⟨τ.1 + 1, by omega⟩ := by
      rw [fin_snoc_castSucc_val x j₀ hlt1]
      exact congrArg x (Fin.ext (by dsimp; rw [hτ]))
    rw [h0, h1]
  have htail :
      (if Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨(e.symm (Fin.last (t - 1))).1, by omega⟩ = u ∧
          Fin.snoc (α := fun _ ↦ Fin S) x j₀ ⟨(e.symm (Fin.last (t - 1))).1 + 1, by omega⟩ = j
       then 1 else 0) =
      if u = x ⟨t - 1, by omega⟩ ∧ j = j₀ then 1 else 0 := by
    have hil : (e.symm (Fin.last (t - 1))).1 = t - 1 := by simp [e]
    have h0 : Fin.snoc (α := fun _ ↦ Fin S) x j₀
        ⟨(e.symm (Fin.last (t - 1))).1, by omega⟩ = x ⟨t - 1, by omega⟩ := by
      have hlt : (e.symm (Fin.last (t - 1))).1 < t := by rw [hil]; omega
      rw [fin_snoc_castSucc_val x j₀ hlt]
      exact congrArg x (Fin.ext (by dsimp; rw [hil]))
    have h1 : Fin.snoc (α := fun _ ↦ Fin S) x j₀
        ⟨(e.symm (Fin.last (t - 1))).1 + 1, by omega⟩ = j₀ := by
      have hidx : (⟨(e.symm (Fin.last (t - 1))).1 + 1, by omega⟩ : Fin (t + 1)) =
          ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp; rw [hil]; omega)
      rw [hidx]
      exact fin_snoc_last_val x j₀ (Nat.lt_succ_self t)
    rw [h0, h1]
    simp only [eq_comm]
  rw [hhead, htail]
  split_ifs <;> ring

lemma vocabTransitionCount_one_snoc_eq {S t : ℕ} (ht : 1 ≤ t) (x : Fin t → Fin S)
    (j₀ u j : Fin S) :
    vocabTransitionCount S 1 (t + 1) (Fin.snoc x j₀) (fun _ ↦ u) j =
      if u = x ⟨t - 1, by omega⟩ ∧ j = j₀ then
        vocabTransitionCount S 1 t x (fun _ ↦ u) j + 1
      else vocabTransitionCount S 1 t x (fun _ ↦ u) j := by
  simp_rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount]
  exact vocabSeqTransitionCounts_snoc ht x j₀ u j

lemma vocabContextCount_one_snoc_eq {S t : ℕ} (ht : 1 ≤ t) (x : Fin t → Fin S) (j₀ u : Fin S) :
    vocabContextCount S 1 (t + 1) (Fin.snoc x j₀) (fun _ ↦ u) =
      if u = x ⟨t - 1, by omega⟩ then vocabContextCount S 1 t x (fun _ ↦ u) + 1
      else vocabContextCount S 1 t x (fun _ ↦ u) := by
  rw [vocabContextCount_def, vocabContextCount_def]
  simp_rw [vocabTransitionCount_one_snoc_eq ht x j₀ u]
  by_cases hu : u = x ⟨t - 1, by omega⟩
  · subst hu
    simp only [true_and, ↓reduceIte]
    have hsplit :
        (∑ j : Fin S,
          if j = j₀ then vocabTransitionCount S 1 t x (fun _ ↦ x ⟨t - 1, by omega⟩) j + 1
          else vocabTransitionCount S 1 t x (fun _ ↦ x ⟨t - 1, by omega⟩) j) =
        ∑ j : Fin S,
          (vocabTransitionCount S 1 t x (fun _ ↦ x ⟨t - 1, by omega⟩) j +
            if j = j₀ then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  · simp [hu]

/-! ### Finite-horizon Markov path weight and `TauCeti` chain law bridge -/

/-- Finite-horizon sequence probability weight for a first-order Markov chain on `Fin S` with
uniform initial distribution and transition matrix `P`. -/
noncomputable def vocabMarkovSeqWeight (S t : ℕ) (P : Fin S → EuclideanSpace ℝ (Fin S))
    (x : Fin t → Fin S) : ℝ :=
  if t = 0 then 1
  else (S : ℝ)⁻¹ * ∏ u : Fin S, ∏ j : Fin S,
    (P u j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j

lemma vocabMarkovSeqWeight_def (S t : ℕ) (P : Fin S → EuclideanSpace ℝ (Fin S))
    (x : Fin t → Fin S) :
    vocabMarkovSeqWeight S t P x =
      if t = 0 then 1
      else (S : ℝ)⁻¹ * ∏ u : Fin S, ∏ j : Fin S,
        (P u j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j := by
  rfl

@[simp]
lemma vocabMarkovSeqWeight_zero (S : ℕ) (P : Fin S → EuclideanSpace ℝ (Fin S))
    (x : Fin 0 → Fin S) :
    vocabMarkovSeqWeight S 0 P x = 1 := by
  simp [vocabMarkovSeqWeight_def]

lemma vocabMarkovSeqWeight_succ (S s : ℕ) (P : Fin S → EuclideanSpace ℝ (Fin S))
    (x : Fin (s + 1) → Fin S) :
    vocabMarkovSeqWeight S (s + 1) P x =
      (S : ℝ)⁻¹ * ∏ u : Fin S, ∏ j : Fin S,
        (P u j) ^ vocabTransitionCount S 1 (s + 1) x (fun _ ↦ u) j := by
  simp [vocabMarkovSeqWeight_def]

/-- Product-over-transitions factorization of `vocabMarkovSeqWeight` for `1 ≤ t`. -/
theorem vocabMarkovSeqWeight_eq_prod_transitions (S t : ℕ) (ht : 1 ≤ t)
    (P : Fin S → EuclideanSpace ℝ (Fin S)) (x : Fin t → Fin S) :
    vocabMarkovSeqWeight S t P x =
      (S : ℝ)⁻¹ * ∏ τ : Fin (t - 1), P (x ⟨τ.1, by omega⟩) (x ⟨τ.1 + 1, by omega⟩) := by
  rw [vocabMarkovSeqWeight_def, ite_eq_right_iff.mpr (by omega)]
  congr 1
  let f : Fin (t - 1) → Fin S × Fin S := fun τ ↦
    (x ⟨τ.1, by omega⟩, x ⟨τ.1 + 1, by omega⟩)
  have hprod :
      (∏ τ : Fin (t - 1), P (x ⟨τ.1, by omega⟩) (x ⟨τ.1 + 1, by omega⟩)) =
      ∏ p : Fin S × Fin S, (P p.1 p.2) ^ (Finset.univ.filter fun τ : Fin (t - 1) ↦ f τ =
        p).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hcongr :
        (∏ τ ∈ Finset.univ.filter (fun τ : Fin (t - 1) ↦ f τ = p),
          P (x ⟨τ.1, by omega⟩) (x ⟨τ.1 + 1, by omega⟩)) =
        ∏ _τ ∈ Finset.univ.filter (fun τ : Fin (t - 1) ↦ f τ = p), P p.1 p.2 := by
      refine Finset.prod_congr rfl fun τ hτ ↦ ?_
      rw [Finset.mem_filter] at hτ
      have h1 : x ⟨τ.1, by omega⟩ = p.1 := congrArg Prod.fst hτ.2
      have h2 : x ⟨τ.1 + 1, by omega⟩ = p.2 := congrArg Prod.snd hτ.2
      rw [h1, h2]
    rw [hcongr, Finset.prod_const]
  rw [hprod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount, vocabSeqTransitionCounts_def]
  congr 2

lemma vocabMarkovSeqWeight_snoc (S t : ℕ) (ht : 1 ≤ t) (P : Fin S → EuclideanSpace ℝ (Fin S))
    (x : Fin t → Fin S) (j : Fin S) :
    vocabMarkovSeqWeight S (t + 1) P (Fin.snoc x j) =
      vocabMarkovSeqWeight S t P x * P (x ⟨t - 1, by omega⟩) j := by
  rw [vocabMarkovSeqWeight_eq_prod_transitions S (t + 1) (by omega),
    vocabMarkovSeqWeight_eq_prod_transitions S t ht]
  let e : Fin (t + 1 - 1) ≃ Fin ((t - 1) + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
  have hhead :
      (∏ τ : Fin (t - 1),
        P (Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm τ.castSucc).1, by omega⟩)
          (Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm τ.castSucc).1 + 1, by omega⟩)) =
      ∏ τ : Fin (t - 1), P (x ⟨τ.1, by omega⟩) (x ⟨τ.1 + 1, by omega⟩) := by
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have hτ : (e.symm τ.castSucc).1 = τ.1 := by simp [e]
    have hlt0 : (e.symm τ.castSucc).1 < t := by rw [hτ]; omega
    have hlt1 : (e.symm τ.castSucc).1 + 1 < t := by rw [hτ]; omega
    have h0 : Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm τ.castSucc).1, by omega⟩ =
        x ⟨τ.1, by omega⟩ := by
      rw [fin_snoc_castSucc_val x j hlt0]
      exact congrArg x (Fin.ext (by dsimp; rw [hτ]))
    have h1 : Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm τ.castSucc).1 + 1, by omega⟩ =
        x ⟨τ.1 + 1, by omega⟩ := by
      rw [fin_snoc_castSucc_val x j hlt1]
      exact congrArg x (Fin.ext (by dsimp; rw [hτ]))
    rw [h0, h1]
  have htail :
      P (Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm (Fin.last (t - 1))).1, by omega⟩)
        (Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm (Fin.last (t - 1))).1 + 1, by omega⟩) =
      P (x ⟨t - 1, by omega⟩) j := by
    have hil : (e.symm (Fin.last (t - 1))).1 = t - 1 := by simp [e]
    have hlt : (e.symm (Fin.last (t - 1))).1 < t := by rw [hil]; omega
    have h0 : Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm (Fin.last (t - 1))).1, by omega⟩ =
        x ⟨t - 1, by omega⟩ := by
      rw [fin_snoc_castSucc_val x j hlt]
      exact congrArg x (Fin.ext (by dsimp; rw [hil]))
    have h1 : Fin.snoc (α := fun _ ↦ Fin S) x j ⟨(e.symm (Fin.last (t - 1))).1 + 1, by omega⟩ =
        j := by
      have hidx : (⟨(e.symm (Fin.last (t - 1))).1 + 1, by omega⟩ : Fin (t + 1)) =
          ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp; rw [hil]; omega)
      rw [hidx]
      exact fin_snoc_last_val x j (Nat.lt_succ_self t)
    rw [h0, h1]
  rw [hhead, htail]
  ring

private noncomputable def vocabRowPMF {S : ℕ} (hS : 0 < S) (r : EuclideanSpace ℝ (Fin S)) :
    PMF (Fin S) := by
  classical
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  exact if h : (∀ j : Fin S, 0 ≤ r j) ∧ ∑ j : Fin S, r j = 1 then
    PMF.ofFintype (fun j ↦ ENNReal.ofReal (r j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ h.1 j), h.2, ENNReal.ofReal_one])
  else PMF.uniformFintype (Fin S)

/-- Transition kernel on `Fin S` induced by `P` (coinciding with `P` whenever each row lies in the
standard simplex). -/
noncomputable def vocabMarkovKernel {S : ℕ} (hS : 0 < S)
    (P : Fin S → EuclideanSpace ℝ (Fin S)) : ProbabilityTheory.Kernel (Fin S) (Fin S) where
  toFun u := (vocabRowPMF hS (P u)).toMeasure
  measurable' := Measurable.of_discrete

instance instIsMarkovKernel_vocabMarkovKernel {S : ℕ} (hS : 0 < S)
    (P : Fin S → EuclideanSpace ℝ (Fin S)) :
    ProbabilityTheory.IsMarkovKernel (vocabMarkovKernel hS P) := by
  refine ⟨fun u ↦ ?_⟩
  change IsProbabilityMeasure (vocabRowPMF hS (P u)).toMeasure
  infer_instance

private lemma vocabMarkovKernel_singleton_of_mem_simplex {S : ℕ} (hS : 0 < S)
    {P : Fin S → EuclideanSpace ℝ (Fin S)}
    (hpos : ∀ u j : Fin S, 0 ≤ P u j) (hsum : ∀ u : Fin S, ∑ j : Fin S, P u j = 1)
    (u j : Fin S) :
    vocabMarkovKernel hS P u {j} = ENNReal.ofReal (P u j) := by
  change (vocabRowPMF hS (P u)).toMeasure {j} = ENNReal.ofReal (P u j)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  dsimp only [vocabRowPMF]
  split_ifs with h
  · rw [PMF.ofFintype_apply]
  · exact absurd ⟨hpos u, hsum u⟩ h

/-- Pointwise equivalence between `vocabMarkovSeqWeight` and the finite-prefix marginal of
`TauCeti.Probability.markovChainLaw` when every row of `P` lies on the probability simplex. -/
theorem vocabMarkovSeqWeight_eq_markovChainLaw {S : ℕ} (hS : 0 < S)
    {P : Fin S → EuclideanSpace ℝ (Fin S)}
    (hpos : ∀ u j : Fin S, 0 ≤ P u j) (hsum : ∀ u : Fin S, ∑ j : Fin S, P u j = 1)
    (t₀ : ℕ) (x : Fin (t₀ + 1) → Fin S) :
    vocabMarkovSeqWeight S (t₀ + 1) P x =
      ((TauCeti.Probability.markovChainLaw
          (@PMF.uniformFintype (Fin S) _ ⟨⟨0, hS⟩⟩).toMeasure
          (vocabMarkovKernel hS P)).map (fun y (i : Fin (t₀ + 1)) ↦ y i.1) {x}).toReal := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  change vocabMarkovSeqWeight S (t₀ + 1) P x =
    ((TauCeti.Probability.markovChainLaw (PMF.uniformFintype (Fin S)).toMeasure
      (vocabMarkovKernel hS P)).map (fun y (i : Fin (t₀ + 1)) ↦ y i.1) {x}).toReal
  rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    Fintype.card_fin]
  simp_rw [vocabMarkovKernel_singleton_of_mem_simplex hS hpos hsum]
  rw [← ENNReal.ofReal_natCast S, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hS),
    ← ENNReal.ofReal_prod_of_nonneg (fun τ _ ↦ hpos _ _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg S)),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S))
      (Finset.prod_nonneg fun τ _ ↦ hpos _ _)),
    vocabMarkovSeqWeight_eq_prod_transitions S (t₀ + 1) (Nat.succ_pos t₀)]
  congr 1

/-- Almost-everywhere equivalence between `vocabMarkovSeqWeight` and the finite-prefix marginal of
`TauCeti.Probability.markovChainLaw` under `vocabDirichletKernelPrior S β`. -/
theorem vocabMarkovSeqWeight_ae_eq_markovChainLaw {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (t₀ : ℕ) (x : Fin (t₀ + 1) → Fin S) :
    ∀ᵐ P ∂vocabDirichletKernelPrior S β,
      vocabMarkovSeqWeight S (t₀ + 1) P x =
        ((TauCeti.Probability.markovChainLaw
            (@PMF.uniformFintype (Fin S) _ ⟨⟨0, hS⟩⟩).toMeasure
            (vocabMarkovKernel hS P)).map (fun y (i : Fin (t₀ + 1)) ↦ y i.1) {x}).toReal := by
  filter_upwards [ae_pos_vocabDirichletKernelPrior hS hβ,
    ae_sum_eq_one_vocabDirichletKernelPrior hS hβ] with P hpos hsum
  exact vocabMarkovSeqWeight_eq_markovChainLaw hS (fun u j ↦ (hpos u j).le) hsum t₀ x

lemma measurable_vocabMarkovSeqWeight (S t : ℕ) (x : Fin t → Fin S) :
    Measurable (fun P : Fin S → EuclideanSpace ℝ (Fin S) ↦ vocabMarkovSeqWeight S t P x) := by
  refine Continuous.measurable ?_
  by_cases ht : t = 0
  · subst ht
    simp_rw [vocabMarkovSeqWeight_zero]
    exact continuous_const
  · have hfn : (fun P : Fin S → EuclideanSpace ℝ (Fin S) ↦ vocabMarkovSeqWeight S t P x) =
        fun P ↦ (S : ℝ)⁻¹ * ∏ u : Fin S, ∏ j : Fin S,
          (P u j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j :=
      funext fun P ↦ by rw [vocabMarkovSeqWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    rw [hfn]
    refine continuous_const.mul (continuous_finsetProd Finset.univ fun u _ ↦
      continuous_finsetProd Finset.univ fun j _ ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin S ↦ ℝ) j).comp (continuous_apply u)).pow _

lemma integrable_vocabMarkovSeqWeight {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin t → Fin S) :
    Integrable (fun P ↦ vocabMarkovSeqWeight S t P x) (vocabDirichletKernelPrior S β) := by
  have : IsProbabilityMeasure (vocabDirichletKernelPrior S β) :=
    isProbabilityMeasure_vocabDirichletKernelPrior hS hβ
  refine Integrable.of_mem_Icc 0 1 (measurable_vocabMarkovSeqWeight S t x).aemeasurable ?_
  filter_upwards [ae_pos_vocabDirichletKernelPrior hS hβ,
    ae_sum_eq_one_vocabDirichletKernelPrior hS hβ] with P hpos hsum
  by_cases ht : t = 0
  · subst ht
    rw [vocabMarkovSeqWeight_zero]
    norm_num
  · rw [vocabMarkovSeqWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    have hle1 : ∀ u j : Fin S, P u j ≤ 1 := fun u j ↦ by
      calc P u j ≤ ∑ j' : Fin S, P u j' :=
            Finset.single_le_sum (fun j' _ ↦ (hpos u j').le) (Finset.mem_univ j)
        _ = 1 := hsum u
    have hprod_le :
        (∏ u : Fin S, ∏ j : Fin S, (P u j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j) ≤ 1 :=
      Finset.prod_le_one₀ (fun u _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hpos u j).le _)
        fun u _ ↦ Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hpos u j).le _)
          fun j _ ↦ pow_le_one₀ (hpos u j).le (hle1 u j)
    have hprod_nn :
        0 ≤ ∏ u : Fin S, ∏ j : Fin S, (P u j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j :=
      Finset.prod_nonneg fun u _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hpos u j).le _
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hinv_le : (S : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
    have hinv_nn : (0 : ℝ) ≤ (S : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg S)
    refine ⟨mul_nonneg hinv_nn hprod_nn, ?_⟩
    calc (S : ℝ)⁻¹ * ∏ u : Fin S, ∏ j : Fin S,
            (P u j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j
        ≤ (S : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod_le hinv_nn
      _ = (S : ℝ)⁻¹ := mul_one _
      _ ≤ 1 := hinv_le

/-! ### Bayesian marginal weights, closed-form Gamma formula, and posterior predictive PMF -/

/-- Bayesian marginal probability weight `∫ P, vocabMarkovSeqWeight S t P x ∂prior`. -/
noncomputable def vocabSeqMarginalWeight (S t : ℕ) (β : ℝ) (x : Fin t → Fin S) : ℝ :=
  ∫ P, vocabMarkovSeqWeight S t P x ∂(vocabDirichletKernelPrior S β)

lemma vocabSeqMarginalWeight_def (S t : ℕ) (β : ℝ) (x : Fin t → Fin S) :
    vocabSeqMarginalWeight S t β x =
      ∫ P, vocabMarkovSeqWeight S t P x ∂(vocabDirichletKernelPrior S β) := by
  rfl

lemma vocabSeqMarginalWeight_zero {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (x : Fin 0 → Fin S) :
    vocabSeqMarginalWeight S 0 β x = 1 := by
  have : IsProbabilityMeasure (vocabDirichletKernelPrior S β) :=
    isProbabilityMeasure_vocabDirichletKernelPrior hS hβ
  rw [vocabSeqMarginalWeight_def]
  simp_rw [vocabMarkovSeqWeight_zero]
  simp

lemma vocabSeqMarginalWeight_nonneg {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin t → Fin S) :
    0 ≤ vocabSeqMarginalWeight S t β x := by
  rw [vocabSeqMarginalWeight_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_pos_vocabDirichletKernelPrior hS hβ] with P hpos
  by_cases ht : t = 0
  · subst ht; simp
  · rw [vocabMarkovSeqWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S))
      (Finset.prod_nonneg fun u _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hpos u j).le _)

/-- Closed-form product-Gamma formula for `vocabSeqMarginalWeight` via `Measure.pi` factorization
and `TauCeti.Probability.integral_prod_pow_dirichletMeasure`. -/
theorem vocabSeqMarginalWeight_eq_prod_gamma {S t : ℕ} (hS : 0 < S) (ht : 1 ≤ t) {β : ℝ}
    (hβ : 0 < β) (x : Fin t → Fin S) :
    vocabSeqMarginalWeight S t β x =
      (S : ℝ)⁻¹ * ∏ u : Fin S,
        (Real.Gamma ((S : ℝ) * β) /
          Real.Gamma ((S : ℝ) * β + (vocabContextCount S 1 t x (fun _ ↦ u) : ℝ)) *
        ∏ j : Fin S,
          Real.Gamma (β + (vocabTransitionCount S 1 t x (fun _ ↦ u) j : ℝ)) / Real.Gamma β) := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  have hfn : (fun P ↦ vocabMarkovSeqWeight S t P x) =
      fun P ↦ (S : ℝ)⁻¹ * ∏ u : Fin S, ∏ j : Fin S,
        (P u j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j :=
    funext fun P ↦ by rw [vocabMarkovSeqWeight_def, ite_eq_right_iff.mpr (by omega)]
  rw [vocabSeqMarginalWeight_def, hfn, integral_const_mul, vocabDirichletKernelPrior_def,
    integral_fintype_prod_eq_prod (fun u (v : EuclideanSpace ℝ (Fin S)) ↦
      ∏ j : Fin S, (v j) ^ vocabTransitionCount S 1 t x (fun _ ↦ u) j)]
  congr 1
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [TauCeti.Probability.integral_prod_pow_dirichletMeasure (a := fun _ : Fin S ↦ β)
    (fun _ ↦ hβ) (fun j ↦ vocabTransitionCount S 1 t x (fun _ ↦ u) j)]
  have hsumβ : (∑ _j : Fin S, β) = (S : ℝ) * β := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumk : (∑ j : Fin S, (vocabTransitionCount S 1 t x (fun _ ↦ u) j : ℝ)) =
      (vocabContextCount S 1 t x (fun _ ↦ u) : ℝ) := by
    rw [vocabContextCount_def, Nat.cast_sum]
  rw [hsumβ, hsumk]

/-- Strict positivity of `vocabSeqMarginalWeight` for all `0 < S`, `0 < β`, and lengths `t`. -/
lemma vocabSeqMarginalWeight_pos {S t : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Fin S) :
    0 < vocabSeqMarginalWeight S t β x := by
  cases t with
  | zero =>
    rw [vocabSeqMarginalWeight_zero hS hβ x]
    exact one_pos
  | succ s =>
    rw [vocabSeqMarginalWeight_eq_prod_gamma hS (Nat.succ_pos s) hβ x]
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    refine mul_pos (inv_pos.mpr hSpos) (Finset.prod_pos fun u _ ↦ mul_pos ?_ ?_)
    · exact div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (by positivity))
    · exact Finset.prod_pos fun j _ ↦
        div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hβ)

/-- Step-ratio theorem: dividing `vocabSeqMarginalWeight` at `Fin.snoc x j` by
`vocabSeqMarginalWeight` at `x` recovers `vocabLaplacianProb` (`appendix.tex:44-56`). -/
theorem vocabSeqMarginalWeight_snoc_div_eq_vocabLaplacianProb {S t : ℕ} (hS : 0 < S)
    (ht : 1 ≤ t) {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S) (j₀ : Fin S) :
    vocabSeqMarginalWeight S (t + 1) β (Fin.snoc x j₀) / vocabSeqMarginalWeight S t β x =
      vocabLaplacianProb S 1 t ht β x j₀ := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [vocabSeqMarginalWeight_eq_prod_gamma hS (by omega) hβ (Fin.snoc x j₀),
    vocabSeqMarginalWeight_eq_prod_gamma hS ht hβ x,
    mul_div_mul_left _ _ (inv_pos.mpr hSpos).ne', ← Finset.prod_div_distrib]
  let u₀ : Fin S := x ⟨t - 1, by omega⟩
  have hu₀ : u₀ = x ⟨t - 1, by omega⟩ := rfl
  have hlast : vocabLastContext S 1 t ht x = fun _ ↦ u₀ := vocabLastContext_one_eq ht x
  have hfactor : ∀ u : Fin S,
      ((Real.Gamma ((S : ℝ) * β) /
          Real.Gamma ((S : ℝ) * β +
            (vocabContextCount S 1 (t + 1) (Fin.snoc x j₀) (fun _ ↦ u) : ℝ)) *
        ∏ j : Fin S,
          Real.Gamma (β +
            (vocabTransitionCount S 1 (t + 1) (Fin.snoc x j₀) (fun _ ↦ u) j : ℝ)) /
          Real.Gamma β)) /
      ((Real.Gamma ((S : ℝ) * β) /
          Real.Gamma ((S : ℝ) * β + (vocabContextCount S 1 t x (fun _ ↦ u) : ℝ)) *
        ∏ j : Fin S,
          Real.Gamma (β + (vocabTransitionCount S 1 t x (fun _ ↦ u) j : ℝ)) /
          Real.Gamma β)) =
      if u = u₀ then vocabLaplacianProb S 1 t ht β x j₀ else 1 := fun u ↦ by
    have hden_pos :
        0 < Real.Gamma ((S : ℝ) * β) /
            Real.Gamma ((S : ℝ) * β + (vocabContextCount S 1 t x (fun _ ↦ u) : ℝ)) *
          ∏ j : Fin S,
            Real.Gamma (β + (vocabTransitionCount S 1 t x (fun _ ↦ u) j : ℝ)) /
            Real.Gamma β :=
      mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (by positivity)))
        (Finset.prod_pos fun j _ ↦
          div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hβ))
    by_cases hu : u = u₀
    · subst hu
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        vocabContextCount_one_snoc_eq ht x j₀ u₀,
        ite_eq_left_iff.mpr (fun h ↦ absurd hu₀ h)]
      have hctx_ratio :
          (Real.Gamma ((S : ℝ) * β) /
            Real.Gamma ((S : ℝ) * β + ((vocabContextCount S 1 t x (fun _ ↦ u₀) + 1 : ℕ) : ℝ))) /
          (Real.Gamma ((S : ℝ) * β) /
            Real.Gamma ((S : ℝ) * β + (vocabContextCount S 1 t x (fun _ ↦ u₀) : ℝ))) =
          ((vocabContextCount S 1 t x (fun _ ↦ u₀) : ℝ) + (S : ℝ) * β)⁻¹ := by
        set A : ℝ := (S : ℝ) * β + (vocabContextCount S 1 t x (fun _ ↦ u₀) : ℝ)
        have hApos : 0 < A := by positivity
        have hG0 : Real.Gamma ((S : ℝ) * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hGA : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hApos).ne'
        rw [show (S : ℝ) * β + ((vocabContextCount S 1 t x (fun _ ↦ u₀) + 1 : ℕ) : ℝ) =
            A + 1 by push_cast; dsimp [A]; ring,
          Real.Gamma_add_one hApos.ne']
        have hA' : ((vocabContextCount S 1 t x (fun _ ↦ u₀) : ℝ) + (S : ℝ) * β) = A := by
          dsimp [A]; ring
        rw [hA']
        field_simp [hG0, hGA, hApos.ne']
      have hprod_ratio :
          (∏ j : Fin S,
            Real.Gamma (β +
              (vocabTransitionCount S 1 (t + 1) (Fin.snoc x j₀) (fun _ ↦ u₀) j : ℝ)) /
            Real.Gamma β) /
          (∏ j : Fin S,
            Real.Gamma (β + (vocabTransitionCount S 1 t x (fun _ ↦ u₀) j : ℝ)) /
            Real.Gamma β) =
          (vocabTransitionCount S 1 t x (fun _ ↦ u₀) j₀ : ℝ) + β := by
        rw [← Finset.prod_div_distrib]
        have hjterm : ∀ j : Fin S,
            (Real.Gamma (β +
              (vocabTransitionCount S 1 (t + 1) (Fin.snoc x j₀) (fun _ ↦ u₀) j : ℝ)) /
              Real.Gamma β) /
            (Real.Gamma (β + (vocabTransitionCount S 1 t x (fun _ ↦ u₀) j : ℝ)) /
              Real.Gamma β) =
            if j = j₀ then (vocabTransitionCount S 1 t x (fun _ ↦ u₀) j₀ : ℝ) + β else 1 := by
          intro j
          rw [vocabTransitionCount_one_snoc_eq ht x j₀ u₀ j]
          by_cases hj : j = j₀
          · subst hj
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu₀, rfl⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            set B : ℝ := β + (vocabTransitionCount S 1 t x (fun _ ↦ u₀) j : ℝ)
            have hBpos : 0 < B := by positivity
            have hGB : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos hBpos).ne'
            have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
            rw [show β + ((vocabTransitionCount S 1 t x (fun _ ↦ u₀) j + 1 : ℕ) : ℝ) =
                B + 1 by push_cast; dsimp [B]; ring,
              Real.Gamma_add_one hBpos.ne',
              show (vocabTransitionCount S 1 t x (fun _ ↦ u₀) j : ℝ) + β = B by
                dsimp [B]; ring]
            field_simp [hGB, hGβ]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
            have hposj :
                Real.Gamma (β + (vocabTransitionCount S 1 t x (fun _ ↦ u₀) j : ℝ)) /
                  Real.Gamma β ≠ 0 :=
              (div_pos (Real.Gamma_pos_of_pos (by positivity))
                (Real.Gamma_pos_of_pos hβ)).ne'
            exact div_self hposj
        simp_rw [hjterm, Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [mul_div_mul_comm, hctx_ratio, hprod_ratio, vocabLaplacianProb_def, hlast,
        inv_mul_eq_div]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu),
        vocabContextCount_one_snoc_eq ht x j₀ u,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      have hj_eq : ∀ j : Fin S,
          vocabTransitionCount S 1 (t + 1) (Fin.snoc x j₀) (fun _ ↦ u) j =
            vocabTransitionCount S 1 t x (fun _ ↦ u) j := fun j ↦ by
        rw [vocabTransitionCount_one_snoc_eq ht x j₀ u j,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hu]
      simp_rw [hj_eq]
      exact div_self hden_pos.ne'
  simp_rw [hfactor, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Bayesian posterior next-token probability `ℙ(x_{t+1} = j | x_1^t)` under `Dir(β · 1)`. -/
noncomputable def vocabPosteriorNextPMF (S t : ℕ) (_ht : 1 ≤ t) (β : ℝ) (x : Fin t → Fin S)
    (j : Fin S) : ℝ :=
  vocabSeqMarginalWeight S (t + 1) β (Fin.snoc x j) / vocabSeqMarginalWeight S t β x

lemma vocabPosteriorNextPMF_def (S t : ℕ) (ht : 1 ≤ t) (β : ℝ) (x : Fin t → Fin S) (j : Fin S) :
    vocabPosteriorNextPMF S t ht β x j =
      vocabSeqMarginalWeight S (t + 1) β (Fin.snoc x j) / vocabSeqMarginalWeight S t β x := by
  rfl

/-- Exact identification of the Bayesian posterior predictive distribution with add-`β` Laplacian
smoothing `vocabLaplacianProb`. -/
theorem vocabPosteriorNextPMF_eq_vocabLaplacianProb {S t : ℕ} (hS : 0 < S) (ht : 1 ≤ t)
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S) (j : Fin S) :
    vocabPosteriorNextPMF S t ht β x j = vocabLaplacianProb S 1 t ht β x j := by
  rw [vocabPosteriorNextPMF_def]
  exact vocabSeqMarginalWeight_snoc_div_eq_vocabLaplacianProb hS ht hβ x j

lemma vocabPosteriorNextPMF_pos {S t : ℕ} (hS : 0 < S) (ht : 1 ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Fin S) (j : Fin S) :
    0 < vocabPosteriorNextPMF S t ht β x j := by
  rw [vocabPosteriorNextPMF_eq_vocabLaplacianProb hS ht hβ x j]
  exact vocabLaplacianProb_pos hS ht hβ x j

lemma vocabPosteriorNextPMF_sum {S t : ℕ} (hS : 0 < S) (ht : 1 ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Fin S) :
    ∑ j : Fin S, vocabPosteriorNextPMF S t ht β x j = 1 := by
  simp_rw [vocabPosteriorNextPMF_eq_vocabLaplacianProb hS ht hβ x]
  exact vocabLaplacianProb_sum hS ht hβ x

lemma vocabSeqMarginalWeight_snoc_eq {S t : ℕ} (hS : 0 < S) (ht : 1 ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Fin S) (j : Fin S) :
    vocabSeqMarginalWeight S (t + 1) β (Fin.snoc x j) =
      vocabSeqMarginalWeight S t β x * vocabPosteriorNextPMF S t ht β x j := by
  rw [vocabPosteriorNextPMF_def, mul_div_cancel₀ _ (vocabSeqMarginalWeight_pos hS hβ x).ne']

lemma vocabSeqMarginalWeight_snoc_eq_laplacian {S t : ℕ} (hS : 0 < S) (ht : 1 ≤ t)
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Fin S) (j : Fin S) :
    vocabSeqMarginalWeight S (t + 1) β (Fin.snoc x j) =
      vocabSeqMarginalWeight S t β x * vocabLaplacianProb S 1 t ht β x j := by
  rw [vocabSeqMarginalWeight_snoc_eq hS ht hβ x j,
    vocabPosteriorNextPMF_eq_vocabLaplacianProb hS ht hβ x j]

/-! ### General-`S` Bayesian cross-entropy loss, causal prefix extension, and optimality -/

/-- General-`S` Bayesian next-token cross-entropy loss over horizon `T` (`eq:loss`,
`background.tex:109`). -/
noncomputable def vocabBayesianCrossEntropyLoss (S T : ℕ) (β : ℝ)
    (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) : ℝ :=
  -(1 / (T : ℝ)) * ∑ t : Fin T,
    ∫ P, (∑ x : Fin (t.1 + 1) → Fin S, ∑ j : Fin S,
      vocabMarkovSeqWeight S (t.1 + 2) P (Fin.snoc x j) * Real.log (f t.1 x j))
    ∂(vocabDirichletKernelPrior S β)

lemma vocabBayesianCrossEntropyLoss_def (S T : ℕ) (β : ℝ)
    (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) :
    vocabBayesianCrossEntropyLoss S T β f =
      -(1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ P, (∑ x : Fin (t.1 + 1) → Fin S, ∑ j : Fin S,
          vocabMarkovSeqWeight S (t.1 + 2) P (Fin.snoc x j) * Real.log (f t.1 x j))
        ∂(vocabDirichletKernelPrior S β) := by
  rfl

/-- Extend a nonempty finite sequence `x : Fin (t + 1) → Fin S` to an infinite sequence
`ℕ → Fin S` by repeating `x 0` beyond index `t`. -/
def seqExtend {S t : ℕ} (x : Fin (t + 1) → Fin S) : ℕ → Fin S :=
  fun i ↦ if h : i < t + 1 then x ⟨i, h⟩ else x 0

lemma seqExtend_def {S t : ℕ} (x : Fin (t + 1) → Fin S) :
    seqExtend x = fun i ↦ if h : i < t + 1 then x ⟨i, h⟩ else x 0 := by
  rfl

@[simp]
lemma seqExtend_lt {S t : ℕ} (x : Fin (t + 1) → Fin S) {i : ℕ} (hi : i < t + 1) :
    seqExtend x i = x ⟨i, hi⟩ := by
  simp only [seqExtend_def, hi, ↓reduceDIte]

lemma seqExtend_eq_self {S t : ℕ} (x : Fin (t + 1) → Fin S) :
    (fun i : Fin (t + 1) ↦ seqExtend x i.1) = x :=
  funext fun i ↦ seqExtend_lt x i.2

/-- Causality well-definedness: `mambaVocabLMProb θ (seqExtend x) (t + 1)` depends only
on the prefix `x` and matches `mambaVocabLMProb θ y (t + 1)` for every infinite extension `y`
of `x`. -/
lemma mambaVocabLMProb_seqExtend_eq {S d e N w t : ℕ} (θ : MambaVocabParams S d e N w)
    (x : Fin (t + 1) → Fin S) {y : ℕ → Fin S} (hy : ∀ i : Fin (t + 1), y i.1 = x i) :
    mambaVocabLMProb θ (seqExtend x) (t + 1) = mambaVocabLMProb θ y (t + 1) :=
  mambaVocabLMProb_eq_of_prefix_eq θ fun i hi ↦ by
    rw [seqExtend_lt x hi, ← hy ⟨i, hi⟩]

/-- Causality well-definedness: `mambaZeroVocabProb θ (seqExtend x) (t + 1)` depends only
on the prefix `x` and matches `mambaZeroVocabProb θ y (t + 1)` for every infinite extension `y`
of `x`. -/
lemma mambaZeroVocabProb_seqExtend_eq {S d e N w t : ℕ} (θ : MambaZeroVocabParams S d e N w)
    (x : Fin (t + 1) → Fin S) {y : ℕ → Fin S} (hy : ∀ i : Fin (t + 1), y i.1 = x i) :
    mambaZeroVocabProb θ (seqExtend x) (t + 1) = mambaZeroVocabProb θ y (t + 1) :=
  mambaZeroVocabProb_eq_of_prefix_eq θ fun i hi ↦ by
    rw [seqExtend_lt x hi, ← hy ⟨i, hi⟩]

/-- Horizon-`T` Bayesian cross-entropy loss of a full `Fin S` Mamba language model. -/
noncomputable def mambaVocabCrossEntropyLoss {S d e N w : ℕ}
    (θ : MambaVocabParams S d e N w) (T : ℕ) (β : ℝ) : ℝ :=
  vocabBayesianCrossEntropyLoss S T β
    (fun t x j ↦ mambaVocabLMProb θ (seqExtend x) (t + 1) j)

lemma mambaVocabCrossEntropyLoss_def {S d e N w : ℕ}
    (θ : MambaVocabParams S d e N w) (T : ℕ) (β : ℝ) :
    mambaVocabCrossEntropyLoss θ T β =
      vocabBayesianCrossEntropyLoss S T β
        (fun t x j ↦ mambaVocabLMProb θ (seqExtend x) (t + 1) j) := by
  rfl

/-- Horizon-`T` Bayesian cross-entropy loss of a `Fin S` `MambaZero` model. -/
noncomputable def mambaZeroVocabCrossEntropyLoss {S d e N w : ℕ}
    (θ : MambaZeroVocabParams S d e N w) (T : ℕ) (β : ℝ) : ℝ :=
  vocabBayesianCrossEntropyLoss S T β
    (fun t x j ↦ mambaZeroVocabProb θ (seqExtend x) (t + 1) j)

lemma mambaZeroVocabCrossEntropyLoss_def {S d e N w : ℕ}
    (θ : MambaZeroVocabParams S d e N w) (T : ℕ) (β : ℝ) :
    mambaZeroVocabCrossEntropyLoss θ T β =
      vocabBayesianCrossEntropyLoss S T β
        (fun t x j ↦ mambaZeroVocabProb θ (seqExtend x) (t + 1) j) := by
  rfl

private def vocabSnocPairEquiv (S n : ℕ) :
    ((Fin n → Fin S) × Fin S) ≃ (Fin (n + 1) → Fin S) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ ↦ Fin S) p.2 p.1)
    (Fin.snoc_last (α := fun _ ↦ Fin S) p.2 p.1)
  right_inv y := Fin.snoc_init_self y

/-- Path-law integral representation of `vocabBayesianCrossEntropyLoss` in terms of
`TauCeti.Probability.markovChainLaw`. -/
theorem vocabBayesianCrossEntropyLoss_eq_integral_markovChainLaw {S T : ℕ} (hS : 0 < S)
    {β : ℝ} (hβ : 0 < β) (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) :
    vocabBayesianCrossEntropyLoss S T β f =
      -(1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ P, ∫ y,
          Real.log (f t.1 (fun i : Fin (t.1 + 1) ↦ y i.1) (y (t.1 + 1)))
          ∂(TauCeti.Probability.markovChainLaw
              (@PMF.uniformFintype (Fin S) _ ⟨⟨0, hS⟩⟩).toMeasure
              (vocabMarkovKernel hS P))
        ∂(vocabDirichletKernelPrior S β) := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  rw [vocabBayesianCrossEntropyLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_vocabDirichletKernelPrior hS hβ,
    ae_sum_eq_one_vocabDirichletKernelPrior hS hβ] with P hpos hsum
  let π : (ℕ → Fin S) → (Fin (t.1 + 2) → Fin S) := fun y i ↦ y i.1
  have hπ : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  let φ : (Fin (t.1 + 2) → Fin S) → ℝ := fun w ↦
    Real.log (f t.1 (Fin.init w) (w (Fin.last (t.1 + 1))))
  have hcomp : (fun y : ℕ → Fin S ↦
      Real.log (f t.1 (fun i : Fin (t.1 + 1) ↦ y i.1) (y (t.1 + 1)))) =
      fun y ↦ φ (π y) := by
    ext y
    dsimp only [φ, π]
    congr 2
  rw [hcomp, ← integral_map hπ.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have : IsProbabilityMeasure
      ((TauCeti.Probability.markovChainLaw (PMF.uniformFintype (Fin S)).toMeasure
        (vocabMarkovKernel hS P)).map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  rw [integral_fintype Integrable.of_finite, ← Equiv.sum_comp (vocabSnocPairEquiv S (t.1 + 1)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hwt := vocabMarkovSeqWeight_eq_markovChainLaw hS (fun u k ↦ (hpos u k).le) hsum (t.1 + 1)
    (Fin.snoc x j)
  dsimp only [vocabSnocPairEquiv, Equiv.coe_fn_mk, φ]
  rw [Fin.init_snoc (α := fun _ ↦ Fin S), Fin.snoc_last (α := fun _ ↦ Fin S), smul_eq_mul,
    Measure.real_def, ← hwt]

private lemma integrable_univ_sum {α ι : Type*} [Fintype ι] {m : MeasurableSpace α}
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i : ι, f i a) μ := by
  classical
  have : ∀ s : Finset ι, Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  exact this Finset.univ

/-- Conditioning rewrite of `vocabBayesianCrossEntropyLoss` via `vocabSeqMarginalWeight` and
`vocabLaplacianProb`. -/
lemma vocabBayesianCrossEntropyLoss_eq_sum_marginal {S T : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ) :
    vocabBayesianCrossEntropyLoss S T β f =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabSeqMarginalWeight S (t.1 + 1) β x *
          (- ∑ j : Fin S, vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t.1) β x j *
            Real.log (f t.1 x j)) := by
  rw [vocabBayesianCrossEntropyLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hint_x : ∀ x : Fin (t.1 + 1) → Fin S,
      Integrable (fun P ↦ ∑ j : Fin S,
        vocabMarkovSeqWeight S (t.1 + 2) P (Fin.snoc x j) * Real.log (f t.1 x j))
        (vocabDirichletKernelPrior S β) := fun x ↦
    integrable_univ_sum fun j ↦
      (integrable_vocabMarkovSeqWeight hS hβ (t.1 + 2) (Fin.snoc x j)).mul_const _
  rw [integral_finsetSum Finset.univ fun x _ ↦ hint_x x, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_vocabMarkovSeqWeight hS hβ (t.1 + 2) (Fin.snoc x j)).mul_const _]
  have hterm : ∀ j : Fin S,
      (∫ P, vocabMarkovSeqWeight S (t.1 + 2) P (Fin.snoc x j) * Real.log (f t.1 x j)
          ∂(vocabDirichletKernelPrior S β)) =
        vocabSeqMarginalWeight S (t.1 + 1) β x *
          (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t.1) β x j * Real.log (f t.1 x j)) :=
    fun j ↦ by
      rw [integral_mul_const, ← vocabSeqMarginalWeight_def,
        vocabSeqMarginalWeight_snoc_eq_laplacian hS (Nat.succ_pos t.1) hβ x j, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma discreteKLDiv_eq_sum_sub_of_pos {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) :
    InformationTheory.discreteKLDiv p q =
      ∑ x : X, (p x * Real.log (p x) - p x * Real.log (q x)) := by
  rw [InformationTheory.discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.log_div (hp x).ne' (hq x).ne']
  ring

private lemma discreteKLDiv_eq_zero_iff_of_pos {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    InformationTheory.discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ funext fun x ↦ ?_,
    fun h ↦ by subst h; exact InformationTheory.discreteKLDiv_self p⟩
  let g : X → ℝ := fun y ↦ p y * Real.log (p y / q y) - (p y - q y)
  have hg_nn : ∀ y : X, 0 ≤ g y := fun y ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq y) (hp y))
    rw [show Real.log (q y / p y) = -Real.log (p y / q y) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hp y).le
    have hsimp : p y * (q y / p y - 1) = q y - p y := by field_simp [(hp y).ne']
    dsimp only [g]
    linarith
  have hg_sum : ∑ y : X, g y = 0 := by
    simp only [g, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum, hkl, hp1, hq1]
    ring
  have hgx : g x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hg_nn y).mp hg_sum x (Finset.mem_univ x)
  by_contra hne
  have hdiv_ne : q x / p x ≠ 1 := by
    intro hd
    exact hne (by field_simp [(hp x).ne'] at hd; exact hd.symm)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos (hq x) (hp x)) hdiv_ne
  rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog (hp x)
  have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [(hp x).ne']
  dsimp only [g] at hgx
  linarith

/-- KL excess-loss decomposition of `vocabBayesianCrossEntropyLoss` (`theory.tex:47` Remark,
`appendix.tex:40-42`). -/
theorem vocabBayesianCrossEntropyLoss_eq_optimal_add_kl {S T : ℕ} (hS : 0 < S) {β : ℝ}
    (hβ : 0 < β) {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j) :
    vocabBayesianCrossEntropyLoss S T β f =
      vocabBayesianCrossEntropyLoss S T β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) +
        (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
          vocabSeqMarginalWeight S (t.1 + 1) β x *
            InformationTheory.discreteKLDiv
              (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t) β x) (f t.1 x) := by
  rw [vocabBayesianCrossEntropyLoss_eq_sum_marginal hS hβ f,
    vocabBayesianCrossEntropyLoss_eq_sum_marginal hS hβ
      (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j),
    ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_add]
  congr 1
  rw [discreteKLDiv_eq_sum_sub_of_pos
    (fun j ↦ vocabLaplacianProb_pos hS (Nat.succ_pos t.1) hβ x j)
    (fun j ↦ hf_pos t.1 t.2 x j)]
  simp only [Finset.sum_sub_distrib]
  ring

/-- Explicit excess cross-entropy loss equals the expected discrete KL divergence
(`theory.tex:47` Remark). -/
theorem vocabExcessCrossEntropy_eq_expected_kl {S T : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j) :
    vocabBayesianCrossEntropyLoss S T β f -
        vocabBayesianCrossEntropyLoss S T β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabSeqMarginalWeight S (t.1 + 1) β x *
          InformationTheory.discreteKLDiv
            (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t) β x) (f t.1 x) := by
  rw [vocabBayesianCrossEntropyLoss_eq_optimal_add_kl hS hβ hf_pos]
  ring

/-- General-alphabet optimality of add-`β` Laplacian smoothing: among all valid causal predictors
`f` (`f t x j > 0`, `∑ j, f t x j = 1`), `vocabLaplacianProb` minimizes
`vocabBayesianCrossEntropyLoss` (`appendix.tex:6, 16-57`). -/
theorem vocabAddBeta_minimizes_cross_entropy {S T : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j)
    (hf_sum : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S), ∑ j : Fin S, f t x j = 1) :
    vocabBayesianCrossEntropyLoss S T β
        (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) ≤
      vocabBayesianCrossEntropyLoss S T β f := by
  have hex := vocabExcessCrossEntropy_eq_expected_kl hS hβ hf_pos
  have hnn :
      0 ≤ (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabSeqMarginalWeight S (t.1 + 1) β x *
          InformationTheory.discreteKLDiv
            (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t) β x) (f t.1 x) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦ ?_)
    refine mul_nonneg (vocabSeqMarginalWeight_nonneg hS hβ (t.1 + 1) x) ?_
    exact InformationTheory.discreteKLDiv_nonneg
      (fun j ↦ (vocabLaplacianProb_pos hS (Nat.succ_pos t.1) hβ x j).le)
      (fun j ↦ (hf_pos t.1 t.2 x j).le)
      (vocabLaplacianProb_sum hS (Nat.succ_pos t.1) hβ x)
      (hf_sum t.1 t.2 x)
      (fun j hj ↦ absurd hj (hf_pos t.1 t.2 x j).ne')
  linarith

/-- Uniqueness characterization of the Bayes-optimal predictor for `0 < S`, `0 < T`, `0 < β`. -/
theorem vocabAddBeta_minimizes_cross_entropy_iff {S T : ℕ} (hS : 0 < S) (hT : 0 < T)
    {β : ℝ} (hβ : 0 < β) {f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ}
    (hf_pos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j)
    (hf_sum : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S), ∑ j : Fin S, f t x j = 1) :
    vocabBayesianCrossEntropyLoss S T β f =
        vocabBayesianCrossEntropyLoss S T β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) ↔
      ∀ t < T, ∀ (x : Fin (t + 1) → Fin S),
        f t x = vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x := by
  have hex := vocabExcessCrossEntropy_eq_expected_kl hS hβ hf_pos
  have hterm_nn : ∀ (t : Fin T) (x : Fin (t.1 + 1) → Fin S),
      0 ≤ vocabSeqMarginalWeight S (t.1 + 1) β x *
        InformationTheory.discreteKLDiv
          (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t) β x) (f t.1 x) :=
    fun t x ↦ mul_nonneg (vocabSeqMarginalWeight_nonneg hS hβ (t.1 + 1) x)
      (InformationTheory.discreteKLDiv_nonneg
        (fun j ↦ (vocabLaplacianProb_pos hS (Nat.succ_pos t.1) hβ x j).le)
        (fun j ↦ (hf_pos t.1 t.2 x j).le)
        (vocabLaplacianProb_sum hS (Nat.succ_pos t.1) hβ x)
        (hf_sum t.1 t.2 x)
        (fun j hj ↦ absurd hj (hf_pos t.1 t.2 x j).ne'))
  have hTpos : (1 / (T : ℝ)) ≠ 0 := (div_pos one_pos (Nat.cast_pos.mpr hT)).ne'
  rw [← sub_eq_zero, hex, mul_eq_zero, or_iff_right hTpos,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ Finset.sum_nonneg fun x _ ↦ hterm_nn t x)]
  constructor
  · intro h t ht x
    have htx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn ⟨t, ht⟩ y).mp
      (h ⟨t, ht⟩ (Finset.mem_univ _)) x (Finset.mem_univ x)
    rcases mul_eq_zero.mp htx with hx0 | hkl
    · exact absurd hx0 (vocabSeqMarginalWeight_pos hS hβ x).ne'
    · exact ((discreteKLDiv_eq_zero_iff_of_pos
        (fun j ↦ vocabLaplacianProb_pos hS (Nat.succ_pos t) hβ x j)
        (fun j ↦ hf_pos t ht x j)
        (vocabLaplacianProb_sum hS (Nat.succ_pos t) hβ x)
        (hf_sum t ht x)).mp hkl).symm
  · intro h t _
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [h t.1 t.2 x, InformationTheory.discreteKLDiv_self, mul_zero]

/-- Specialization: any full `Fin S` Mamba LM has Bayesian cross-entropy loss at least that of
add-`β` Laplacian smoothing. -/
theorem mambaVocabCrossEntropyLoss_ge_optimal {S d e N w : ℕ} (hS : 0 < S)
    (θ : MambaVocabParams S d e N w) (T : ℕ) {β : ℝ} (hβ : 0 < β) :
    vocabBayesianCrossEntropyLoss S T β
        (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) ≤
      mambaVocabCrossEntropyLoss θ T β := by
  rw [mambaVocabCrossEntropyLoss_def]
  exact vocabAddBeta_minimizes_cross_entropy hS hβ
    (fun t _ x j ↦ mambaVocabLMProb_pos θ (seqExtend x) (t + 1) j)
    (fun t _ x ↦ mambaVocabLMProb_sum θ hS (seqExtend x) (t + 1))

/-- Excess cross-entropy loss of a full `Fin S` Mamba LM over add-`β` Laplacian smoothing. -/
theorem mambaVocabExcessCrossEntropy_eq_expected_kl {S d e N w : ℕ} (hS : 0 < S)
    (θ : MambaVocabParams S d e N w) (T : ℕ) {β : ℝ} (hβ : 0 < β) :
    mambaVocabCrossEntropyLoss θ T β -
        vocabBayesianCrossEntropyLoss S T β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabSeqMarginalWeight S (t.1 + 1) β x *
          InformationTheory.discreteKLDiv
            (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t) β x)
            (mambaVocabLMProb θ (seqExtend x) (t.1 + 1)) := by
  rw [mambaVocabCrossEntropyLoss_def]
  exact vocabExcessCrossEntropy_eq_expected_kl hS hβ
    (fun t _ x j ↦ mambaVocabLMProb_pos θ (seqExtend x) (t + 1) j)

/-- Specialization: any `Fin S` `MambaZero` model with strictly positive logits on horizon `T`
has Bayesian cross-entropy loss at least that of add-`β` Laplacian smoothing. -/
theorem mambaZeroVocabCrossEntropyLoss_ge_optimal {S d e N w : ℕ} (hS : 0 < S)
    (θ : MambaZeroVocabParams S d e N w) (T : ℕ) {β : ℝ} (hβ : 0 < β)
    (hpos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (i : Fin S),
      0 < mambaZeroVocabLogit θ (seqExtend x) (t + 1) i) :
    vocabBayesianCrossEntropyLoss S T β
        (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) ≤
      mambaZeroVocabCrossEntropyLoss θ T β := by
  rw [mambaZeroVocabCrossEntropyLoss_def]
  exact vocabAddBeta_minimizes_cross_entropy hS hβ
    (fun t ht x j ↦ mambaZeroVocabProb_pos θ (seqExtend x) (hpos t ht x) j)
    (fun t ht x ↦ mambaZeroVocabProb_sum θ hS (seqExtend x) (hpos t ht x))

/-- Excess cross-entropy loss of a `Fin S` `MambaZero` model over add-`β` Laplacian smoothing. -/
theorem mambaZeroVocabExcessCrossEntropy_eq_expected_kl {S d e N w : ℕ} (hS : 0 < S)
    (θ : MambaZeroVocabParams S d e N w) (T : ℕ) {β : ℝ} (hβ : 0 < β)
    (hpos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (i : Fin S),
      0 < mambaZeroVocabLogit θ (seqExtend x) (t + 1) i) :
    mambaZeroVocabCrossEntropyLoss θ T β -
        vocabBayesianCrossEntropyLoss S T β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabSeqMarginalWeight S (t.1 + 1) β x *
          InformationTheory.discreteKLDiv
            (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t) β x)
            (mambaZeroVocabProb θ (seqExtend x) (t.1 + 1)) := by
  rw [mambaZeroVocabCrossEntropyLoss_def]
  exact vocabExcessCrossEntropy_eq_expected_kl hS hβ
    (fun t ht x j ↦ mambaZeroVocabProb_pos θ (seqExtend x) (hpos t ht x) j)

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for general-`S` optimality (`S = 3`, `T = 2`, `β = 1`): the add-`1`
Laplacian predictor achieves strictly smaller cross-entropy loss than the constant uniform
predictor `1 / 3`. -/
theorem exists_nonvacuous_vocabLaplacian_optimality :
    ∃ (S T : ℕ) (β : ℝ) (f : ∀ t : ℕ, (Fin (t + 1) → Fin S) → Fin S → ℝ),
      0 < S ∧ 0 < T ∧ 0 < β ∧
      (∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S), 0 < f t x j) ∧
      (∀ t < T, ∀ (x : Fin (t + 1) → Fin S), ∑ j : Fin S, f t x j = 1) ∧
      vocabBayesianCrossEntropyLoss S T β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) <
        vocabBayesianCrossEntropyLoss S T β f := by
  refine ⟨3, 2, 1, fun _ _ _ ↦ (3 : ℝ)⁻¹, by decide, by decide, one_pos,
    fun _ _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, ?_⟩
  have hle := vocabAddBeta_minimizes_cross_entropy (S := 3) (T := 2) (by decide) one_pos
    (f := fun _ _ _ ↦ (3 : ℝ)⁻¹) (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hiff := (vocabAddBeta_minimizes_cross_entropy_iff (S := 3) (T := 2) (by decide)
    (by decide) one_pos (f := fun _ _ _ ↦ (3 : ℝ)⁻¹)
    (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)).mp heq.symm
  have hval := congrFun (hiff 1 (by decide) (fun _ : Fin 2 ↦ (0 : Fin 3))) 0
  rw [vocabLaplacianProb_def, vocabLastContext_one_eq (by omega)] at hval
  have htc : vocabTransitionCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) 0 = 1 := by
    rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount, vocabSeqTransitionCounts_def]
    decide
  have hcc : vocabContextCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) = 1 := by
    rw [vocabContextCount_def, Fin.sum_univ_three]
    have h0 : vocabTransitionCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) 0 = 1 := htc
    have h1 : vocabTransitionCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) 1 = 0 := by
      rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount, vocabSeqTransitionCounts_def]
      decide
    have h2 : vocabTransitionCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) 2 = 0 := by
      rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount, vocabSeqTransitionCounts_def]
      decide
    rw [h0, h1, h2]
  rw [htc, hcc] at hval
  norm_num at hval

private noncomputable def nonnegWitnessMambaZeroParams : MambaZeroVocabParams 3 3 1 3 2 where
  emb := fun j i ↦ if i = j then 1 else 0
  wO := 1
  aParam := 1
  wDelta := fun _ ↦ 1
  delta := 0
  wX := 1
  wB := 1
  wC := 1
  convX := fun _ _ ↦ 1
  convB := fun _ _ ↦ 1
  convC := fun _ _ ↦ 1
  wL := Matrix.of fun _ _ ↦ 1

private lemma causalConv_nonneg {m w : ℕ} {K : Fin m → Fin w → ℝ} (hK : ∀ i ℓ, 0 ≤ K i ℓ)
    {u : ℕ → Fin m → ℝ} (hu : ∀ τ i, 0 ≤ u τ i) (s : ℕ) (i : Fin m) :
    0 ≤ causalConv K u s i := by
  rw [causalConv_def]
  exact Finset.sum_nonneg fun ℓ _ ↦ by
    split_ifs <;> [exact mul_nonneg (hK i ℓ) (hu (s - ℓ.1) i); exact le_rfl]

private lemma nonnegWitnessMambaZero_state_nonneg (x : ℕ → Fin 3) (t : ℕ) (i j : Fin 3) :
    0 ≤ mambaZeroVocabState nonnegWitnessMambaZeroParams x t i j := by
  induction t generalizing i j with
  | zero => simp [mambaZeroVocabState_zero]
  | succ s ih =>
    rw [mambaZeroVocabState_succ]
    refine add_nonneg (mul_nonneg ?_ (ih i j)) (mul_nonneg ?_ ?_)
    · rw [mambaZeroVocabDecay_def]
      exact (Real.exp_pos _).le
    · rw [mambaZeroVocabXTilde_def]
      refine mul_nonneg ?_ (causalConv_nonneg (fun _ _ ↦ zero_le_one) (fun τ r ↦ ?_) s i)
      · rw [mambaZeroVocabDelta_def]
        exact Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
        · dsimp [nonnegWitnessMambaZeroParams]
          rw [Matrix.one_apply]
          split_ifs <;> norm_num
        · dsimp [nonnegWitnessMambaZeroParams]
          split_ifs <;> norm_num
    · rw [mambaZeroVocabB_def]
      refine causalConv_nonneg (fun _ _ ↦ zero_le_one) (fun τ r ↦ ?_) s j
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
      · dsimp [nonnegWitnessMambaZeroParams]
        rw [Matrix.one_apply]
        split_ifs <;> norm_num
      · dsimp [nonnegWitnessMambaZeroParams]
        split_ifs <;> norm_num

private lemma nonnegWitnessMambaZero_logit_pos (x : ℕ → Fin 3) (s : ℕ) (i : Fin 3) :
    0 < mambaZeroVocabLogit nonnegWitnessMambaZeroParams x (s + 1) i := by
  rw [mambaZeroVocabLogit_succ, Matrix.mulVec, dotProduct]
  have hout_nn : ∀ k : Fin 3, 0 ≤
    mambaZeroVocabOutput nonnegWitnessMambaZeroParams x (s + 1) k := by
    intro k
    rw [mambaZeroVocabOutput_succ, Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ?_ ?_
    · dsimp [nonnegWitnessMambaZeroParams]
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    · rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun c _ ↦
        mul_nonneg (nonnegWitnessMambaZero_state_nonneg x (s + 1) r c) ?_
      rw [mambaZeroVocabC_def]
      refine causalConv_nonneg (fun _ _ ↦ zero_le_one) (fun τ a ↦ ?_) s c
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ ?_
      · dsimp [nonnegWitnessMambaZeroParams]
        rw [Matrix.one_apply]
        split_ifs <;> norm_num
      · dsimp [nonnegWitnessMambaZeroParams]
        split_ifs <;> norm_num
  have hemb_nn : ∀ k : Fin 3, 0 ≤ nonnegWitnessMambaZeroParams.emb (x s) k := fun k ↦ by
    dsimp [nonnegWitnessMambaZeroParams]; split_ifs <;> norm_num
  have hsum_ge : 1 ≤ ∑ k : Fin 3,
      nonnegWitnessMambaZeroParams.wL i k *
        (nonnegWitnessMambaZeroParams.emb (x s) +
          mambaZeroVocabOutput nonnegWitnessMambaZeroParams x (s + 1)) k := by
    calc (1 : ℝ) ≤ nonnegWitnessMambaZeroParams.wL i (x s) *
          (nonnegWitnessMambaZeroParams.emb (x s) +
            mambaZeroVocabOutput nonnegWitnessMambaZeroParams x (s + 1)) (x s) := by
          have h0 := hout_nn (x s)
          rw [Pi.add_apply]
          dsimp [nonnegWitnessMambaZeroParams]
          simp only [↓reduceIte, one_mul]
          exact le_add_of_nonneg_right h0
      _ ≤ ∑ k : Fin 3, nonnegWitnessMambaZeroParams.wL i k *
            (nonnegWitnessMambaZeroParams.emb (x s) +
              mambaZeroVocabOutput nonnegWitnessMambaZeroParams x (s + 1)) k := by
          refine Finset.single_le_sum (f := fun k : Fin 3 ↦
            nonnegWitnessMambaZeroParams.wL i k *
              (nonnegWitnessMambaZeroParams.emb (x s) +
                mambaZeroVocabOutput nonnegWitnessMambaZeroParams x (s + 1)) k)
            (fun k _ ↦ mul_nonneg (by dsimp [nonnegWitnessMambaZeroParams]; norm_num)
              (by rw [Pi.add_apply]; exact add_nonneg (hemb_nn k) (hout_nn k)))
            (Finset.mem_univ (x s))
  linarith

/-- Non-vacuity witness for `mambaZeroVocabCrossEntropyLoss_ge_optimal` (`S = 3`, `T = 2`,
`β = 1`): constructs an explicit `MambaZeroVocabParams 3 3 1 3 2` with injective embeddings,
strictly positive logits everywhere, and strictly suboptimal cross-entropy loss. -/
theorem exists_nonvacuous_mambaZeroVocab_optimality :
    ∃ θ : MambaZeroVocabParams 3 3 1 3 2,
      Function.Injective θ.emb ∧
      (∀ t < 2, ∀ (x : Fin (t + 1) → Fin 3) (i : Fin 3),
        0 < mambaZeroVocabLogit θ (seqExtend x) (t + 1) i) ∧
      vocabBayesianCrossEntropyLoss 3 2 1
          (fun t x j ↦ vocabLaplacianProb 3 1 (t + 1) (Nat.succ_pos t) 1 x j) <
        mambaZeroVocabCrossEntropyLoss θ 2 1 := by
  refine ⟨nonnegWitnessMambaZeroParams, fun j₁ j₂ h ↦ ?_,
    fun t _ x i ↦ nonnegWitnessMambaZero_logit_pos (seqExtend x) t i, ?_⟩
  · have hj := congrFun h j₁
    dsimp [nonnegWitnessMambaZeroParams] at hj
    simp only [↓reduceIte] at hj
    by_contra hne
    simp only [hne, ↓reduceIte] at hj
    norm_num at hj
  · have hprob : ∀ (y : ℕ → Fin 3) (s : ℕ) (j : Fin 3),
        mambaZeroVocabProb nonnegWitnessMambaZeroParams y (s + 1) j = (3 : ℝ)⁻¹ := by
      intro y s j
      rw [mambaZeroVocabProb_def]
      have hconst : ∀ i : Fin 3,
          mambaZeroVocabLogit nonnegWitnessMambaZeroParams y (s + 1) i =
            mambaZeroVocabLogit nonnegWitnessMambaZeroParams y (s + 1) j := fun i ↦ by
        rw [mambaZeroVocabLogit_succ, Matrix.mulVec, dotProduct]
        rfl
      have hposj := nonnegWitnessMambaZero_logit_pos y s j
      simp_rw [hconst, abs_of_pos hposj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hposj.ne']
      norm_num
    have hle := mambaZeroVocabCrossEntropyLoss_ge_optimal (S := 3) (by decide)
      nonnegWitnessMambaZeroParams 2 one_pos
      (fun t _ x i ↦ nonnegWitnessMambaZero_logit_pos (seqExtend x) t i)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [mambaZeroVocabCrossEntropyLoss_def] at heq
    have hiff := (vocabAddBeta_minimizes_cross_entropy_iff (S := 3) (T := 2) (by decide)
      (by decide) one_pos
      (f := fun t x j ↦ mambaZeroVocabProb nonnegWitnessMambaZeroParams (seqExtend x) (t + 1) j)
      (fun t _ x j ↦ mambaZeroVocabProb_pos _ _ (nonnegWitnessMambaZero_logit_pos _ t) j)
      (fun t _ x ↦ mambaZeroVocabProb_sum _ (by decide) _
        (nonnegWitnessMambaZero_logit_pos _ t))).mp heq.symm
    have hval := congrFun (hiff 1 (by decide) (fun _ : Fin 2 ↦ (0 : Fin 3))) 0
    rw [hprob, vocabLaplacianProb_def, vocabLastContext_one_eq (by omega)] at hval
    have htc : vocabTransitionCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) 0 = 1 := by
      rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount, vocabSeqTransitionCounts_def]
      decide
    have hcc : vocabContextCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) = 1 := by
      rw [vocabContextCount_def, Fin.sum_univ_three]
      have h1 : vocabTransitionCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) 1 = 0 := by
        rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount, vocabSeqTransitionCounts_def]
        decide
      have h2 : vocabTransitionCount 3 1 2 (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ ↦ 0) 2 = 0 := by
        rw [← vocabSeqTransitionCounts_eq_vocabTransitionCount, vocabSeqTransitionCounts_def]
        decide
      rw [htc, h1, h2]
    rw [htc, hcc] at hval
    norm_num at hval

end Papers.arxiv_2502_10178
