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

public import Papers.arxiv_2502_10178.LowerBoundLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Repaired Lower Bound on Recurrent Hidden Memory Capacity

Formalizes the repaired high-probability version of Theorem 2 (`theory.tex:84-103`
and `appendix.tex:408-492`) from *From Markov to Laplace: How Mamba In-Context Learns Markov
Chains* (`arXiv:2502.10178v2`):

- `FiniteStateRecurrentHighProbConvergence`: joint high-probability convergence under
  `dirichletKernelPrior k 1` and `markovSeqPMF`, replacing the impossible literal `a.s.`
  quantifier (`theory.tex:91`).
- `appendSeq`, `runRecurrent_appendSeq`, `laplacianProb_bad_measure_le`: sequence concatenation
  and finite-horizon Chebyshev second-moment concentration of `laplacianProb` on `markovSeqPMF`.
- `recurrent_card_state_lower_bound`: `ℓ_∞`-cube Lebesgue volume covering bound
  `(1 / (2 * ε)) ^ (2 ^ k) ≤ Fintype.card S`.
- `recurrent_lower_bound_high_prob`: repaired memory-capacity lower bound
  `d * p ≥ 2^k * (1 - 3 * ε) * Real.log (1 / ε)`. While Lemma 1 (`appendix.tex:441-474`) incurs
  a `- Real.log (2 * r + 1)` bucket-shift loss (`- Real.log 3` as `η → 0`), the direct cube
  covering proved here establishes `Real.log (1 / (2 * ε)) / Real.log 2 ≥ (1 - 3 * ε) * log(1/ε)`
  without `- Real.log 3`.

## Source correspondence

From `arXiv:2502.10178`:
- `theory.tex:84-103` (Theorem 2, time-varying remark).
- `appendix.tex:408-492`.

## Formalization notes

See `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for the literal `a.s.`
quantifier in `theory.tex:91` and the bucket-shift `r = 0` vs `r = 1` discrepancy in
`appendix.tex:476-491`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-- Repaired high-probability convergence hypothesis for finite-state (possibly time-varying)
recurrent predictors `(h, g, s₀)` under `dirichletKernelPrior k 1` and `markovSeqPMF`. -/
def FiniteStateRecurrentHighProbConvergence {S : Type*} (k : ℕ) (ε : ℝ)
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) : Prop :=
  ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
    (∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
      {x | ε < |g (t + k) (runRecurrent h s₀ (t + k) x) - laplacianProb k (t + k) ht 1 x true|}
      ∂dirichletKernelPrior k 1) ≤ ENNReal.ofReal δ

lemma finiteStateRecurrentHighProbConvergence_def {S : Type*} (k : ℕ) (ε : ℝ)
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) :
    FiniteStateRecurrentHighProbConvergence k ε h g s₀ =
      ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
        (∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
          {x | ε < |g (t + k) (runRecurrent h s₀ (t + k) x) -
            laplacianProb k (t + k) ht 1 x true|}
          ∂dirichletKernelPrior k 1) ≤ ENNReal.ofReal δ := by rfl

@[simp]
lemma finiteStateRecurrentHighProbConvergence_iff {S : Type*} (k : ℕ) (ε : ℝ)
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) :
    FiniteStateRecurrentHighProbConvergence k ε h g s₀ ↔
      ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
        (∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
          {x | ε < |g (t + k) (runRecurrent h s₀ (t + k) x) -
            laplacianProb k (t + k) ht 1 x true|}
          ∂dirichletKernelPrior k 1) ≤ ENNReal.ofReal δ := by rfl

/-! ### Sequence concatenation, snoc factorization, and prefix marginalization -/

/-- Concatenate `u : Fin m → Bool` and `v : Fin n → Bool` into `Fin (m + n) → Bool`. -/
def appendSeq {m n : ℕ} (u : Fin m → Bool) (v : Fin n → Bool) : Fin (m + n) → Bool :=
  fun idx ↦ if hi : idx.1 < m then u ⟨idx.1, hi⟩ else v ⟨idx.1 - m, by omega⟩

lemma appendSeq_def {m n : ℕ} (u : Fin m → Bool) (v : Fin n → Bool) :
    appendSeq u v = fun idx ↦ if hi : idx.1 < m then u ⟨idx.1, hi⟩ else v ⟨idx.1 - m, by omega⟩ :=
  by rfl

@[simp]
lemma appendSeq_apply {m n : ℕ} (u : Fin m → Bool) (v : Fin n → Bool) (idx : Fin (m + n)) :
    appendSeq u v idx = if hi : idx.1 < m then u ⟨idx.1, hi⟩ else v ⟨idx.1 - m, by omega⟩ := by
  rfl

/-- Factor `runRecurrent` over `appendSeq u v`. -/
lemma runRecurrent_appendSeq {S : Type*} (h : ℕ → S → Bool → S) (s₀ : S) {m n : ℕ}
    (u : Fin m → Bool) (v : Fin n → Bool) :
    runRecurrent h s₀ (m + n) (appendSeq u v) =
      runRecurrentFrom h (runRecurrent h s₀ m u) m n v := by
  rw [runRecurrent_add]
  have hu : (fun i : Fin m ↦ appendSeq u v ⟨i.1, by omega⟩) = u := by
    ext i; simp only [appendSeq_apply, i.2, ↓reduceDIte]
  have hv : (fun j : Fin n ↦ appendSeq u v ⟨m + j.1, by omega⟩) = v := by
    ext j; simp only [appendSeq_apply]; split_ifs with hlt
    · omega
    · congr 1; exact Fin.ext (by dsimp; omega)
  rw [hu, hv]

private def snocSeq {t : ℕ} (y : Fin t → Bool) (b : Bool) : Fin (t + 1) → Bool :=
  fun idx ↦ if hi : idx.1 < t then y ⟨idx.1, hi⟩ else b

private def snocEquiv (t : ℕ) : (Fin (t + 1) → Bool) ≃ (Fin t → Bool) × Bool where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last t))
  invFun p := snocSeq p.1 p.2
  left_inv x := by
    ext i; dsimp [snocSeq]; split_ifs with hi
    · rfl
    · have : i = Fin.last t := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i.2) (not_lt.mp hi))
      subst this; rfl
  right_inv p := Prod.ext
    (funext fun i ↦ by dsimp [snocSeq]; simp [i.2]) (by dsimp [snocSeq]; simp)

private lemma markovSeqWeight_cast {k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (x : Fin b → Bool) :
    markovSeqWeight k ν P b x = markovSeqWeight k ν P a (fun i ↦ x (Fin.cast hab i)) := by
  subst hab; rfl

private lemma transitionCount_cast {k a b : ℕ} (hab : a = b) (x : Fin b → Bool)
    (u : Fin k → Bool) (c : Bool) :
    transitionCount k b x u c = transitionCount k a (fun i ↦ x (Fin.cast hab i)) u c := by
  subst hab; rfl

private lemma transitionCount_cast_symm {k a b : ℕ} (hab : a = b) (x : Fin a → Bool)
    (u : Fin k → Bool) (c : Bool) :
    transitionCount k b (fun i ↦ x (Fin.cast hab.symm i)) u c = transitionCount k a x u c := by
  subst hab; rfl

private lemma contextCount_cast {k a b : ℕ} (hab : a = b) (x : Fin b → Bool)
    (u : Fin k → Bool) :
    contextCount k b x u = contextCount k a (fun i ↦ x (Fin.cast hab i)) u := by
  subst hab; rfl

private lemma contextCount_cast_symm {k a b : ℕ} (hab : a = b) (x : Fin a → Bool)
    (u : Fin k → Bool) :
    contextCount k b (fun i ↦ x (Fin.cast hab.symm i)) u = contextCount k a x u := by
  subst hab; rfl

private lemma sum_markovSeqWeight_cast {k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (f : (Fin b → Bool) → ℝ) :
    ∑ x : Fin b → Bool, markovSeqWeight k ν P b x * f x =
      ∑ x : Fin a → Bool, markovSeqWeight k ν P a x * f (fun i ↦ x (Fin.cast hab.symm i)) := by
  subst hab; rfl

private lemma appendSeq_snoc_cast {t m : ℕ} (y : Fin t → Bool) (z : Fin (m + 1) → Bool) :
    (fun i : Fin (t + m + 1) ↦ appendSeq y z (Fin.cast (Nat.add_assoc t m 1) i)) =
      snocSeq (appendSeq y (fun i : Fin m ↦ z i.castSucc)) (z (Fin.last m)) := by
  ext idx; simp only [appendSeq_apply, Fin.val_cast, snocSeq]; split_ifs with h1 h2 h3
  · rfl
  · exfalso; omega
  · rfl
  · exact congrArg z (Fin.ext (by dsimp; omega))

private lemma markovSeqWeight_snoc {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) (b : Bool) :
    markovSeqWeight k ν P (t + 1) (snocSeq y b) =
      markovSeqWeight k ν P t y * boolWeight (P (lastContext k t hkt y) 1) b := by
  rw [markovSeqWeight_ge hkt, markovSeqWeight_ge (by omega : k ≤ t + 1)]
  have hf : firstContext k (t + 1) (by omega) (snocSeq y b) = firstContext k t hkt y := by
    ext j; rw [firstContext_apply, firstContext_apply]
    dsimp [snocSeq]; split_ifs with hj
    · rfl
    · exfalso; omega
  rw [hf]
  let e1 : Fin (t + 1 - k) ≃ Fin ((t - k) + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e1.symm, Fin.prod_univ_castSucc]
  have hhead : ∏ i : Fin (t - k),
      boolWeight (P (contextAt k (t + 1) (snocSeq y b) (k + (e1.symm i.castSucc).1)
        (by omega) (by omega)) 1) (snocSeq y b ⟨k + (e1.symm i.castSucc).1, by omega⟩) =
      ∏ i : Fin (t - k), boolWeight (P (contextAt k t y (k + i.1)
        (by omega) (by omega)) 1) (y ⟨k + i.1, by omega⟩) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi1 : (e1.symm i.castSucc).1 = i.1 := by simp [e1]
    have hctx : contextAt k (t + 1) (snocSeq y b) (k + (e1.symm i.castSucc).1)
        (by omega) (by omega) = contextAt k t y (k + i.1) (by omega) (by omega) := by
      ext j; rw [contextAt_apply, contextAt_apply]; dsimp [snocSeq]; split_ifs with hj
      · exact congrArg y (Fin.ext (by dsimp; omega))
      · exfalso; omega
    have hbit : snocSeq y b ⟨k + (e1.symm i.castSucc).1, by omega⟩ =
        y ⟨k + i.1, by omega⟩ := by
      dsimp [snocSeq]; split_ifs with hlt
      · exact congrArg y (Fin.ext (by dsimp; omega))
      · exfalso; omega
    rw [hctx, hbit]
  have hlast : boolWeight (P (contextAt k (t + 1) (snocSeq y b) (k + (e1.symm (Fin.last (t - k))).1)
      (by omega) (by omega)) 1) (snocSeq y b ⟨k + (e1.symm (Fin.last (t - k))).1, by omega⟩) =
      boolWeight (P (lastContext k t hkt y) 1) b := by
    have hil : (e1.symm (Fin.last (t - k))).1 = t - k := by simp [e1]
    have hctx : contextAt k (t + 1) (snocSeq y b) (k + (e1.symm (Fin.last (t - k))).1)
        (by omega) (by omega) = lastContext k t hkt y := by
      ext j; rw [contextAt_apply, lastContext_apply]; dsimp [snocSeq]; split_ifs with hj
      · exact congrArg y (Fin.ext (by dsimp; omega))
      · exfalso; omega
    have hbit : snocSeq y b ⟨k + (e1.symm (Fin.last (t - k))).1, by omega⟩ = b := by
      dsimp [snocSeq]; split_ifs with hlt
      · exfalso; omega
      · rfl
    rw [hctx, hbit]
  rw [hhead, hlast]; ring

private noncomputable def appendBlockWeight (k t : ℕ) (hkt : k ≤ t)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) :
    (m : ℕ) → (Fin m → Bool) → ℝ
  | 0, _ => 1
  | m + 1, z =>
    appendBlockWeight k t hkt P y m (fun i ↦ z i.castSucc) *
      boolWeight (P (lastContext k (t + m) (by omega)
        (appendSeq y (fun i : Fin m ↦ z i.castSucc))) 1) (z (Fin.last m))

private lemma markovSeqWeight_appendSeq {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) :
    ∀ {m : ℕ} (z : Fin m → Bool),
      markovSeqWeight k ν P (t + m) (appendSeq y z) =
        markovSeqWeight k ν P t y * appendBlockWeight k t hkt P y m z
  | 0, z => by
    have hz : appendSeq y z = fun i : Fin (t + 0) ↦ y (Fin.cast (Nat.add_zero t) i) := by
      ext i; simp [appendSeq_apply]
    rw [markovSeqWeight_cast (Nat.add_zero t), hz, appendBlockWeight, mul_one]
  | m + 1, z => by
    rw [markovSeqWeight_cast (Nat.add_assoc t m 1), appendSeq_snoc_cast,
      markovSeqWeight_snoc (by omega),
      markovSeqWeight_appendSeq hkt ν P y (fun i : Fin m ↦ z i.castSucc), mul_assoc]
    rfl

private lemma sum_appendBlockWeight {k t : ℕ} (hkt : k ≤ t)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) :
    ∀ m : ℕ, ∑ z : Fin m → Bool, appendBlockWeight k t hkt P y m z = 1
  | 0 => by simp [appendBlockWeight]
  | m + 1 => by
    rw [← Equiv.sum_comp (snocEquiv m).symm, Fintype.sum_prod_type]
    have hstep : ∀ (z0 : Fin m → Bool) (b : Bool),
        appendBlockWeight k t hkt P y (m + 1) ((snocEquiv m).symm (z0, b)) =
          appendBlockWeight k t hkt P y m z0 *
            boolWeight (P (lastContext k (t + m) (by omega) (appendSeq y z0)) 1) b := by
      intro z0 b
      have h1 : (fun i : Fin m ↦ (snocEquiv m).symm (z0, b) i.castSucc) = z0 :=
        congrArg Prod.fst ((snocEquiv m).apply_symm_apply (z0, b))
      have h2 : (snocEquiv m).symm (z0, b) (Fin.last m) = b :=
        congrArg Prod.snd ((snocEquiv m).apply_symm_apply (z0, b))
      dsimp [appendBlockWeight]; rw [h1, h2]
    simp_rw [hstep, ← Finset.mul_sum, Fintype.sum_bool, add_comm (boolWeight _ true),
      boolWeight_sum, mul_one]
    exact sum_appendBlockWeight hkt P y m

private lemma appendBlockWeight_nonneg {k t : ℕ} (hkt : k ≤ t)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) :
    ∀ {m : ℕ} (z : Fin m → Bool), 0 ≤ appendBlockWeight k t hkt P y m z
  | 0, _ => by simp [appendBlockWeight]
  | m + 1, z => mul_nonneg (appendBlockWeight_nonneg hkt P y _) (boolWeight_nonneg _ _)

private lemma appendBlockWeight_ge_pow {k t : ℕ} (hkt : k ≤ t)
    {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc0 : 0 ≤ c)
    (hP : ∀ u, P u 1 ∈ Set.Icc c (1 - c)) (y : Fin t → Bool) :
    ∀ {m : ℕ} (z : Fin m → Bool), c ^ m ≤ appendBlockWeight k t hkt P y m z
  | 0, _ => by simp [appendBlockWeight]
  | m + 1, z => by
    have hbw : c ≤ boolWeight (P (lastContext k (t + m) (by omega)
        (appendSeq y (fun i : Fin m ↦ z i.castSucc))) 1) (z (Fin.last m)) := by
      set u := lastContext k (t + m) (by omega) (appendSeq y (fun i : Fin m ↦ z i.castSucc))
      rw [boolWeight_eq_of_mem_Icc ⟨hc0.trans (hP u).1, (hP u).2.trans (by linarith)⟩]
      cases z (Fin.last m) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        linarith [(hP u).1, (hP u).2]
    calc c ^ (m + 1) = c ^ m * c := by ring
      _ ≤ appendBlockWeight k t hkt P y m (fun i ↦ z i.castSucc) * _ :=
          mul_le_mul (appendBlockWeight_ge_pow hkt hc0 hP y _) hbw hc0
            (appendBlockWeight_nonneg hkt P y _)

private lemma sum_markovSeqWeight_snoc {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (f : (Fin t → Bool) → ℝ) :
    ∑ x : Fin (t + 1) → Bool, markovSeqWeight k ν P (t + 1) x * f (fun i ↦ x i.castSucc) =
      ∑ y : Fin t → Bool, markovSeqWeight k ν P t y * f y := by
  rw [← Equiv.sum_comp (snocEquiv t).symm, Fintype.sum_prod_type]
  have hterm : ∀ (y : Fin t → Bool) (b : Bool),
      markovSeqWeight k ν P (t + 1) ((snocEquiv t).symm (y, b)) *
          f (fun i ↦ (snocEquiv t).symm (y, b) i.castSucc) =
        (markovSeqWeight k ν P t y * f y) * boolWeight (P (lastContext k t hkt y) 1) b := by
    intro y b
    have hpre := congrArg Prod.fst ((snocEquiv t).apply_symm_apply (y, b))
    dsimp [snocEquiv] at hpre ⊢; rw [hpre, markovSeqWeight_snoc hkt]; ring
  simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool, add_comm (boolWeight _ true),
    boolWeight_sum, mul_one]

private lemma sum_markovSeqWeight_append_prefix {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (f : (Fin t → Bool) → ℝ) :
    ∀ m : ℕ, ∑ x : Fin (t + m) → Bool,
        markovSeqWeight k ν P (t + m) x * f (fun i : Fin t ↦ x ⟨i.1, by omega⟩) =
      ∑ y : Fin t → Bool, markovSeqWeight k ν P t y * f y
  | 0 => Finset.sum_congr rfl fun y _ ↦ rfl
  | m + 1 => by
    rw [sum_markovSeqWeight_cast (Nat.add_assoc t m 1)]
    have hstep : ∑ x : Fin (t + m + 1) → Bool, markovSeqWeight k ν P (t + m + 1) x *
          f (fun i ↦ x (Fin.cast (Nat.add_assoc t m 1).symm ⟨i.1, by omega⟩)) =
        ∑ x : Fin (t + m) → Bool, markovSeqWeight k ν P (t + m) x *
          f (fun i : Fin t ↦ x ⟨i.1, by omega⟩) :=
      sum_markovSeqWeight_snoc (by omega) ν P
        (fun y : Fin (t + m) → Bool ↦ f (fun i : Fin t ↦ y ⟨i.1, by omega⟩))
    exact hstep.trans (sum_markovSeqWeight_append_prefix hkt ν P f m)

/-! ### Finite-sum Chebyshev second-moment LLN for `laplacianProb` -/

private lemma transitionCount_snoc {k t : ℕ} (hkt : k ≤ t) (y : Fin t → Bool) (b : Bool)
    (u : Fin k → Bool) (c : Bool) :
    transitionCount k (t + 1) (snocSeq y b) u c =
      transitionCount k t y u c + if lastContext k t hkt y = u ∧ b = c then 1 else 0 := by
  classical
  simp only [transitionCount_def, Finset.card_filter, Fin.sum_univ_castSucc]
  have hhead : ∑ i : Fin t,
      (if ∃ h : k ≤ i.castSucc.1, contextAt k (t + 1) (snocSeq y b) i.castSucc.1 h
          i.castSucc.2 = u ∧ snocSeq y b i.castSucc = c then 1 else 0) =
      ∑ i : Fin t, (if ∃ h : k ≤ i.1, contextAt k t y i.1 h i.2 = u ∧ y i = c then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbit : snocSeq y b i.castSucc = y i := by simp [snocSeq, i.2]
    have hctx : ∀ h : k ≤ i.1,
        contextAt k (t + 1) (snocSeq y b) i.1 h i.castSucc.2 = contextAt k t y i.1 h i.2 :=
      fun h ↦ by
        ext j; rw [contextAt_apply, contextAt_apply]; dsimp [snocSeq]; split_ifs with hj
        · rfl
        · exfalso; omega
    simp only [Fin.val_castSucc, hbit]
    by_cases hk : k ≤ i.1 <;> simp [hk, hctx]
  have hlast_ctx : contextAt k (t + 1) (snocSeq y b) t hkt (by omega) =
      lastContext k t hkt y := by
    ext j; rw [contextAt_apply, lastContext_apply]; dsimp [snocSeq]; split_ifs with hj
    · rfl
    · exfalso; omega
  have hlast_bit : snocSeq y b (Fin.last t) = b := by simp [snocSeq]
  rw [hhead]; congr 1
  simp only [Fin.val_last, hkt, exists_true_left, hlast_ctx, hlast_bit]

private lemma contextCount_snoc {k t : ℕ} (hkt : k ≤ t) (y : Fin t → Bool) (b : Bool)
    (u : Fin k → Bool) :
    contextCount k (t + 1) (snocSeq y b) u =
      contextCount k t y u + if lastContext k t hkt y = u then 1 else 0 := by
  rw [contextCount_def, contextCount_def, transitionCount_snoc hkt, transitionCount_snoc hkt]
  cases b <;> split_ifs <;> simp_all <;> omega

private lemma transitionCount_appendSeq_le {k t : ℕ} (hkt : k ≤ t) (y : Fin t → Bool)
    (u : Fin k → Bool) (c : Bool) :
    ∀ {m : ℕ} (z : Fin m → Bool),
      transitionCount k t y u c ≤ transitionCount k (t + m) (appendSeq y z) u c
  | 0, z => by
    have hz : appendSeq y z = fun i : Fin (t + 0) ↦ y (Fin.cast (Nat.add_zero t) i) := by
      ext i; simp [appendSeq_apply]
    rw [transitionCount_cast (Nat.add_zero t), hz]
  | m + 1, z => by
    rw [transitionCount_cast (Nat.add_assoc t m 1), appendSeq_snoc_cast,
      transitionCount_snoc (by omega)]
    exact (transitionCount_appendSeq_le hkt y u c _).trans (Nat.le_add_right _ _)

private lemma contextCount_appendSeq_bounds {k t : ℕ} (hkt : k ≤ t) (y : Fin t → Bool)
    (u : Fin k → Bool) :
    ∀ {m : ℕ} (z : Fin m → Bool),
      contextCount k t y u ≤ contextCount k (t + m) (appendSeq y z) u ∧
        contextCount k (t + m) (appendSeq y z) u ≤ contextCount k t y u + m
  | 0, z => by
    have hz : appendSeq y z = fun i : Fin (t + 0) ↦ y (Fin.cast (Nat.add_zero t) i) := by
      ext i; simp [appendSeq_apply]
    rw [contextCount_cast (Nat.add_zero t), hz]; exact ⟨le_rfl, le_rfl⟩
  | m + 1, z => by
    rw [contextCount_cast (Nat.add_assoc t m 1), appendSeq_snoc_cast, contextCount_snoc (by omega)]
    have ih := contextCount_appendSeq_bounds hkt y u (fun i : Fin m ↦ z i.castSucc)
    split_ifs <;> omega

private lemma laplacianProb_sub_empirical_le {k t m : ℕ} (hkt : k ≤ t) (y : Fin t → Bool)
    (z : Fin m → Bool) (u : Fin k → Bool) (hn : 0 < contextCount k t y u) :
    |((transitionCount k (t + m) (appendSeq y z) u true : ℝ) + 1) /
        ((contextCount k (t + m) (appendSeq y z) u : ℝ) + 2) -
        (transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ)| ≤
      ((m : ℝ) + 1) / (contextCount k t y u : ℝ) := by
  set n := contextCount k t y u; set n₁ := transitionCount k t y u true
  set n' := contextCount k (t + m) (appendSeq y z) u
  set n₁' := transitionCount k (t + m) (appendSeq y z) u true
  have h1le := transitionCount_appendSeq_le hkt y u true z
  have h0le := transitionCount_appendSeq_le hkt y u false z
  have hcb := contextCount_appendSeq_bounds hkt y u z
  have hn_eq : n = transitionCount k t y u false + n₁ := contextCount_def k t y u
  have hn'_eq : n' = transitionCount k (t + m) (appendSeq y z) u false + n₁' :=
    contextCount_def k (t + m) (appendSeq y z) u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < ((n' : ℝ) + 2) := by positivity
  rw [div_sub_div _ _ hden_pos.ne' hn_pos.ne', abs_div, abs_of_pos (mul_pos hden_pos hn_pos)]
  have hnum_abs : |((n₁' : ℝ) + 1) * (n : ℝ) - ((n' : ℝ) + 2) * (n₁ : ℝ)| ≤
      ((m : ℝ) + 1) * (n : ℝ) := by
    have hn1_le_n : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n₁ ≤ n)
    have hdiff1 : (n₁' : ℝ) - (n₁ : ℝ) ≤ (m : ℝ) := by
      have : (n₁' : ℝ) ≤ (n₁ : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : n₁' ≤ n₁ + m)
      linarith
    have hdiff0 : 0 ≤ (n' : ℝ) - (n : ℝ) := by
      have : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hcb.1
      linarith
    have hdiff0' : (n' : ℝ) - (n : ℝ) - ((n₁' : ℝ) - (n₁ : ℝ)) ≤ (m : ℝ) := by
      have : (n' : ℝ) + (n₁ : ℝ) ≤ (n : ℝ) + (n₁' : ℝ) + (m : ℝ) := by
        exact_mod_cast (by omega : n' + n₁ ≤ n + n₁' + m)
      linarith
    have hid : ((n₁' : ℝ) + 1) * (n : ℝ) - ((n' : ℝ) + 2) * (n₁ : ℝ) =
        ((n₁' : ℝ) - (n₁ : ℝ) + 1) * (n : ℝ) - (n₁ : ℝ) * (((n' : ℝ) - (n : ℝ)) + 2) := by ring
    rw [hid, abs_le]; constructor <;> nlinarith
  calc |((n₁' : ℝ) + 1) * (n : ℝ) - ((n' : ℝ) + 2) * (n₁ : ℝ)| / (((n' : ℝ) + 2) * (n : ℝ))
      ≤ (((m : ℝ) + 1) * (n : ℝ)) / (((n' : ℝ) + 2) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum_abs (by positivity)
    _ = ((m : ℝ) + 1) / ((n' : ℝ) + 2) := mul_div_mul_right _ _ hn_pos.ne'
    _ ≤ ((m : ℝ) + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos
            (by exact_mod_cast (by omega : n ≤ n' + 2))

private lemma weighted_martingale_step_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (u : α) (D : ℝ) :
    ∑ a, w a * (D + ((if a = u then (1 : ℝ) else 0) - w u)) ^ 2 ≤ D ^ 2 + 1 := by
  have hu0 : 0 ≤ w u := hw0 u
  have hu1 : w u ≤ 1 := hw1 ▸ Finset.single_le_sum (fun a _ ↦ hw0 a) (Finset.mem_univ u)
  have hexp : ∀ a : α, w a * (D + ((if a = u then (1 : ℝ) else 0) - w u)) ^ 2 =
      w a * (D - w u) ^ 2 + (if a = u then 2 * (D - w u) * w a + w a else 0) := fun a ↦ by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp only [↓reduceIte]
  nlinarith [sq_nonneg (1 - w u)]

private lemma sum_sq_transitionDev_le (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (hP01 : ∀ v, P v 1 ∈ Set.Icc 0 1)
    (u : Fin k → Bool) :
    ∀ m : ℕ, ∑ y : Fin (k + m) → Bool, markovSeqWeight k ν P (k + m) y *
      ((transitionCount k (k + m) y u true : ℝ) - P u 1 * (contextCount k (k + m) y u : ℝ)) ^ 2 ≤
        (m : ℝ)
  | 0 => by
    have hz : ∀ y : Fin (k + 0) → Bool,
        transitionCount k (k + 0) y u true = 0 ∧ contextCount k (k + 0) y u = 0 := fun y ↦ by
      have ht : transitionCount k (k + 0) y u true = 0 := by
        rw [transitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro i _ ⟨h, _⟩; exact absurd h (by omega)
      have hf : transitionCount k (k + 0) y u false = 0 := by
        rw [transitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro i _ ⟨h, _⟩; exact absurd h (by omega)
      rw [contextCount_def, ht, hf]; exact ⟨rfl, rfl⟩
    simp_rw [fun y ↦ (hz y).1, fun y ↦ (hz y).2]; simp
  | m + 1 => by
    rw [sum_markovSeqWeight_cast (Nat.add_assoc k m 1)]
    simp_rw [transitionCount_cast_symm (Nat.add_assoc k m 1),
      contextCount_cast_symm (Nat.add_assoc k m 1)]
    rw [← Equiv.sum_comp (snocEquiv (k + m)).symm, Fintype.sum_prod_type]
    let D : (Fin (k + m) → Bool) → ℝ := fun y ↦
      (transitionCount k (k + m) y u true : ℝ) - P u 1 * (contextCount k (k + m) y u : ℝ)
    have hstep : ∀ y : Fin (k + m) → Bool,
        ∑ b : Bool, markovSeqWeight k ν P (k + m + 1) ((snocEquiv (k + m)).symm (y, b)) *
          ((transitionCount k (k + m + 1) ((snocEquiv (k + m)).symm (y, b)) u true : ℝ) -
            P u 1 * (contextCount k (k + m + 1) ((snocEquiv (k + m)).symm (y, b)) u : ℝ)) ^ 2 ≤
        markovSeqWeight k ν P (k + m) y * (D y ^ 2 + 1) := by
      intro y
      have hkm : k ≤ k + m := by omega
      have hsn : ∀ b : Bool, (snocEquiv (k + m)).symm (y, b) = snocSeq y b := fun _ ↦ rfl
      simp_rw [hsn, markovSeqWeight_snoc hkm, transitionCount_snoc hkm, contextCount_snoc hkm]
      have hsum_w : ∑ b : Bool, boolWeight (P (lastContext k (k + m) hkm y) 1) b = 1 := by
        rw [Fintype.sum_bool, add_comm, boolWeight_sum]
      by_cases hctx : lastContext k (k + m) hkm y = u
      · have hbt : boolWeight (P u 1) true = P u 1 := by
          rw [boolWeight_eq_of_mem_Icc (hP01 u)]; simp
        have hrew : ∀ b : Bool,
            markovSeqWeight k ν P (k + m) y * boolWeight (P (lastContext k (k + m) hkm y) 1) b *
              (((transitionCount k (k + m) y u true + if lastContext k (k + m) hkm y = u ∧
                  b = true then 1 else 0 : ℕ) : ℝ) - P u 1 * ((contextCount k (k + m) y u +
                  if lastContext k (k + m) hkm y = u then 1 else 0 : ℕ) : ℝ)) ^ 2 =
            markovSeqWeight k ν P (k + m) y * (boolWeight (P (lastContext k (k + m) hkm y) 1) b *
              (D y + ((if b = true then (1 : ℝ) else 0) -
                boolWeight (P (lastContext k (k + m) hkm y) 1) true)) ^ 2) := fun b ↦ by
          simp only [hctx, true_and, hbt, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
            ↓reduceIte, D]
          ring
        simp_rw [hrew, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (weighted_martingale_step_sq_le _ (boolWeight_nonneg _)
          hsum_w true (D y)) (markovSeqWeight_nonneg _ _ _ _ _)
      · have hzero : ∀ b : Bool,
            ((transitionCount k (k + m) y u true + if lastContext k (k + m) hkm y = u ∧ b = true
                then 1 else 0 : ℕ) : ℝ) -
              P u 1 * ((contextCount k (k + m) y u + if lastContext k (k + m) hkm y = u
                then 1 else 0 : ℕ) : ℝ) = D y := fun b ↦ by simp [hctx, D]
        simp_rw [hzero, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum_w, one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (markovSeqWeight_nonneg _ _ _ _ _)
    have htot := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hstep y
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_markovSeqWeight] at htot
    have ih := sum_sq_transitionDev_le k ν P hP01 u m
    push_cast; linarith

private lemma block_end_le {k m : ℕ} (r : Fin m) : k + (r.1 + 1) * k ≤ k + m * k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right k r.2) k

private lemma block_succ_le {k m : ℕ} : k + m * k ≤ k + (m + 1) * k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.le_succ m)) k

private def blockHits (k m : ℕ) (u : Fin k → Bool) (y : Fin (k + m * k) → Bool) : ℕ :=
  ∑ r : Fin m, if lastContext k (k + (r.1 + 1) * k) (by omega)
    (fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 (block_end_le r)⟩) = u then 1 else 0

private lemma blockHits_le_contextCount {k m t : ℕ} (hk : 1 ≤ k) (hmt : k + m * k + 1 ≤ t)
    (u : Fin k → Bool) (x : Fin t → Bool) :
    blockHits k m u (fun i : Fin (k + m * k) ↦ x ⟨i.1, by omega⟩) ≤ contextCount k t x u := by
  classical
  rw [contextCount_eq_card]
  let f : Fin m → Fin t := fun r ↦ ⟨k + (r.1 + 1) * k, lt_of_le_of_lt (block_end_le r) hmt⟩
  have hinj : Function.Injective f := fun r₁ r₂ hr ↦ by
    have := congrArg Fin.val hr; dsimp [f] at this
    have : (r₁.1 + 1) * k = (r₂.1 + 1) * k := by omega
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hk this; omega)
  let s_sub := Finset.univ.filter fun r : Fin m ↦
    lastContext k (k + (r.1 + 1) * k) (by omega)
      (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 ((block_end_le r).trans (by omega))⟩) = u
  have hhits : blockHits k m u (fun i : Fin (k + m * k) ↦ x ⟨i.1, by omega⟩) = s_sub.card := by
    rw [blockHits, Finset.card_filter]
  have hsub : s_sub.image f ⊆ Finset.univ.filter fun i : Fin t ↦
      ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u := by
    intro idx hidx; rw [Finset.mem_image] at hidx; rcases hidx with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, by dsimp [f]; omega, ?_⟩
    ext j; rw [contextAt_apply, ← hr.2, lastContext_apply]
  rw [hhits, ← Finset.card_image_of_injective s_sub hinj]
  exact Finset.card_le_card hsub

private noncomputable def blockExpSum (k : ℕ) (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (u : Fin k → Bool) : (m : ℕ) → (Fin (k + m * k) → Bool) → ℝ
  | 0, _ => 0
  | m + 1, y =>
    let y0 : Fin (k + m * k) → Bool := fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 block_succ_le⟩
    blockExpSum k P u m y0 + appendBlockWeight k (k + m * k) (by omega) P y0 k u

private lemma blockExpSum_ge {k : ℕ} {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hc0 : 0 ≤ c) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c)) (u : Fin k → Bool) :
    ∀ (m : ℕ) (y : Fin (k + m * k) → Bool), (m : ℝ) * c ^ k ≤ blockExpSum k P u m y
  | 0, _ => by simp [blockExpSum]
  | m + 1, y => by
    have ih := blockExpSum_ge hc0 hP u m (fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 block_succ_le⟩)
    have hbw := appendBlockWeight_ge_pow (by omega : k ≤ k + m * k) hc0 hP
      (fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 block_succ_le⟩) u
    dsimp [blockExpSum]; push_cast; linarith

private lemma sum_sq_blockVisitDev_le (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (u : Fin k → Bool) :
    ∀ m : ℕ, ∑ y : Fin (k + m * k) → Bool, markovSeqWeight k ν P (k + m * k) y *
      ((blockHits k m u y : ℝ) - blockExpSum k P u m y) ^ 2 ≤ (m : ℝ)
  | 0 => by simp [blockHits, blockExpSum]
  | m + 1 => by
    have hlen : k + (m + 1) * k = (k + m * k) + k := by ring
    let e : (Fin (k + (m + 1) * k) → Bool) ≃ (Fin (k + m * k) → Bool) × (Fin k → Bool) :=
      { toFun := fun x ↦ (fun i ↦ x ⟨i.1, by omega⟩, fun j ↦ x ⟨k + m * k + j.1, by omega⟩)
        invFun := fun p i ↦ appendSeq p.1 p.2 ⟨i.1, by omega⟩
        left_inv := fun x ↦ funext fun i ↦ by
          dsimp only; rw [appendSeq_apply]
          by_cases hlt : i.1 < k + m * k
          · rw [dite_eq_left hlt]
          · rw [dite_eq_right hlt]
            exact congrArg x (Fin.ext (by dsimp; omega))
        right_inv := fun p ↦ Prod.ext
          (funext fun i ↦ by dsimp only; rw [appendSeq_apply, dite_eq_left i.2])
          (funext fun j ↦ by
            have hkm1 : (m + 1) * k = m * k + k := Nat.succ_mul m k
            dsimp only; rw [appendSeq_apply, dite_eq_right (by dsimp; omega)]
            exact congrArg p.2 (Fin.ext (by dsimp; omega))) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ y : Fin (k + m * k) → Bool,
        ∑ z : Fin k → Bool, markovSeqWeight k ν P (k + (m + 1) * k) (e.symm (y, z)) *
          ((blockHits k (m + 1) u (e.symm (y, z)) : ℝ) -
            blockExpSum k P u (m + 1) (e.symm (y, z))) ^ 2 ≤
        markovSeqWeight k ν P (k + m * k) y *
          (((blockHits k m u y : ℝ) - blockExpSum k P u m y) ^ 2 + 1) := by
      intro y
      have hkm : k ≤ k + m * k := by omega
      have hwt : ∀ z : Fin k → Bool,
          markovSeqWeight k ν P (k + (m + 1) * k) (e.symm (y, z)) =
            markovSeqWeight k ν P (k + m * k) y * appendBlockWeight k (k + m * k) hkm P y k z := by
        intro z
        rw [markovSeqWeight_cast hlen.symm]
        have heq : (fun i : Fin ((k + m * k) + k) ↦ e.symm (y, z) (Fin.cast hlen.symm i)) =
            appendSeq y z := by ext i; rfl
        rw [heq, markovSeqWeight_appendSeq hkm]
      have hdev : ∀ z : Fin k → Bool,
          ((blockHits k (m + 1) u (e.symm (y, z)) : ℝ) -
            blockExpSum k P u (m + 1) (e.symm (y, z))) =
          ((blockHits k m u y : ℝ) - blockExpSum k P u m y) +
            ((if z = u then (1 : ℝ) else 0) - appendBlockWeight k (k + m * k) hkm P y k u) := by
        intro z
        have hhits : blockHits k (m + 1) u (e.symm (y, z)) =
            blockHits k m u y + (if z = u then 1 else 0) := by
          rw [blockHits, blockHits, Fin.sum_univ_castSucc]
          have hpre : ∑ r : Fin m, (if lastContext k (k + (r.castSucc.1 + 1) * k) (by omega)
                (fun i ↦ e.symm (y, z) ⟨i.1, Nat.lt_of_lt_of_le i.2 (block_end_le r.castSucc)⟩) =
                u then 1 else 0) =
              ∑ r : Fin m, (if lastContext k (k + (r.1 + 1) * k) (by omega)
                (fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 (block_end_le r)⟩) = u then 1 else 0) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hy_eq : (fun i : Fin (k + (r.1 + 1) * k) ↦
                  e.symm (y, z) ⟨i.1, Nat.lt_of_lt_of_le i.2 (block_end_le r.castSucc)⟩) =
                fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 (block_end_le r)⟩ := by
              ext i; change appendSeq y z ⟨i.1, _⟩ = _
              rw [appendSeq_apply, dite_eq_left (Nat.lt_of_lt_of_le i.2 (block_end_le r))]
            simp only [Fin.val_castSucc, hy_eq]
          have hlast : lastContext k (k + ((Fin.last m).1 + 1) * k) (by omega)
              (fun i ↦ e.symm (y, z)
                ⟨i.1, Nat.lt_of_lt_of_le i.2 (block_end_le (Fin.last m))⟩) = z := by
            have hkm1 : (m + 1) * k = m * k + k := Nat.succ_mul m k
            have hval : (Fin.last m).1 = m := Fin.val_last m
            ext j; change lastContext k (k + ((Fin.last m).1 + 1) * k) (by omega)
              (fun i ↦ appendSeq y z ⟨i.1, _⟩) j = z j
            have hnlt : ¬ (k + ((Fin.last m).1 + 1) * k - k + j.1 < k + m * k) := by
              rw [hval, hkm1]; omega
            rw [lastContext_apply, appendSeq_apply, dite_eq_right hnlt]
            exact congrArg z (Fin.ext (by dsimp; rw [hkm1]; omega))
          rw [hpre, hlast]
        have hexp : blockExpSum k P u (m + 1) (e.symm (y, z)) =
            blockExpSum k P u m y + appendBlockWeight k (k + m * k) hkm P y k u := by
          have hy0 : (fun i : Fin (k + m * k) ↦
              e.symm (y, z) ⟨i.1, Nat.lt_of_lt_of_le i.2 block_succ_le⟩) = y := by
            ext i; change appendSeq y z ⟨i.1, _⟩ = y i; rw [appendSeq_apply, dite_eq_left i.2]
          dsimp [blockExpSum]; rw [hy0]
        rw [hhits, hexp]; push_cast; ring
      simp_rw [hwt, hdev, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_martingale_step_sq_le _
        (appendBlockWeight_nonneg hkm P y) (sum_appendBlockWeight hkm P y k) u _)
        (markovSeqWeight_nonneg _ _ _ _ _)
    have htot := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hstep y
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_markovSeqWeight] at htot
    have ih := sum_sq_blockVisitDev_le k ν P u m
    push_cast; linarith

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

/-- Uniform finite-horizon Chebyshev concentration of `laplacianProb` around `P u 1` under
`markovSeqPMF` for all Markov kernels `P` with entries in `[c, 1 - c]`. -/
lemma laplacianProb_bad_measure_le {k : ℕ} (hk : 1 ≤ k) {c γ α : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1 / 2) (hγ : 0 < γ) (hα : 0 < α) :
    ∃ T₀ : ℕ, k ≤ T₀ ∧ ∀ (t : ℕ) (_ : T₀ ≤ t) (ht : k ≤ t + k)
      (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)),
      (∀ u, P u 1 ∈ Set.Icc c (1 - c)) →
      (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P t).toMeasure
        {y : Fin t → Bool | ∃ u : Fin k → Bool,
          γ < |laplacianProb k (t + k) ht 1 (appendSeq y u) true - P u 1|} ≤
        ENNReal.ofReal α := by
  let B := max (4 * ((k : ℝ) + 1) / (c ^ k * γ))
    (max ((2 ^ k : ℝ) * 8 / (c ^ (2 * k) * α))
      ((2 ^ k : ℝ) * 64 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * α)))
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 1 B)
  have hm₀_pos : 1 ≤ m₀ := by
    have : (1 : ℝ) < m₀ := lt_of_le_of_lt (le_max_left _ _) hm₀
    exact_mod_cast this.le
  have hB_lt : B < m₀ := lt_of_le_of_lt (le_max_right _ _) hm₀
  refine ⟨max (4 * k) (k + 1 + k * m₀), le_trans (by omega : k ≤ 4 * k) (le_max_left _ _), ?_⟩
  intro t ht0 ht P hP
  have ht4k : 4 * k ≤ t := le_trans (le_max_left _ _) ht0
  have ht_m₀ : k + 1 + k * m₀ ≤ t := le_trans (le_max_right _ _) ht0
  have hkt : k ≤ t := by omega
  let m := (t - k - 1) / k
  have hm_ge : m₀ ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; omega)
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmt : k + m * k + 1 ≤ t := by
    have := Nat.div_mul_le_self (t - k - 1) k
    dsimp [m]; omega
  have ht_le_m : (t : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
    have hlt : t - k - 1 < (m + 1) * k := by
      simpa [Nat.succ_mul] using Nat.lt_div_mul_add hk (a := t - k - 1)
    have hkm1 : (m + 1) * k = m * k + k := Nat.succ_mul m k
    have hmk : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm2
    have ht2 : t ≤ 2 * (m * k) := by omega
    exact_mod_cast (by linarith [show m * k = k * m from mul_comm m k] : t ≤ 2 * k * m)
  let M : ℝ := (c ^ k / 2) * (m : ℝ)
  have hM_pos : 0 < M := by positivity
  have hm_r1 : 4 * ((k : ℝ) + 1) ≤ c ^ k * γ * (m : ℝ) := by
    have h1 : 4 * ((k : ℝ) + 1) / (c ^ k * γ) ≤ (m : ℝ) :=
      (le_max_left _ _).trans (hB_lt.le.trans (by exact_mod_cast hm_ge))
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hkm_M : ((k : ℝ) + 1) / M ≤ γ / 2 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
    have hid : γ * M = (c ^ k * γ * (m : ℝ)) / 2 := by dsimp [M]; ring
    linarith
  have hm_r2 : (2 ^ k : ℝ) * 8 ≤ c ^ (2 * k) * α * (m : ℝ) := by
    have h1 : (2 ^ k : ℝ) * 8 / (c ^ (2 * k) * α) ≤ (m : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans
        (hB_lt.le.trans (by exact_mod_cast hm_ge))
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hm_r3 : (2 ^ k : ℝ) * 64 * (k : ℝ) ≤ c ^ (2 * k) * γ ^ 2 * α * (m : ℝ) := by
    have h1 : (2 ^ k : ℝ) * 64 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * α) ≤ (m : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans
        (hB_lt.le.trans (by exact_mod_cast hm_ge))
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  let ν := PMF.uniformFintype (Fin k → Bool)
  let s := {y : Fin t → Bool | ∃ u : Fin k → Bool,
    γ < |laplacianProb k (t + k) ht 1 (appendSeq y u) true - P u 1|}
  have hP01 : ∀ v, P v 1 ∈ Set.Icc 0 1 := fun v ↦
    ⟨hc0.le.trans (hP v).1, (hP v).2.trans (by linarith)⟩
  classical
  rw [markovSeqPMF_toMeasure_apply]
  simp_rw [Set.indicator_apply]
  refine ENNReal.ofReal_le_ofReal ?_
  have hper_u1 : ∀ u : Fin k → Bool,
      ∑ y : Fin t → Bool,
          (if (contextCount k t y u : ℝ) < M then markovSeqWeight k ν P t y else 0) ≤
        4 / (c ^ (2 * k) * (m : ℝ)) := by
    intro u
    have hmk : ∑ y : Fin t → Bool,
          (if (contextCount k t y u : ℝ) < M then markovSeqWeight k ν P t y else 0) ≤
        ∑ y : Fin t → Bool, markovSeqWeight k ν P t y *
          ((blockHits k m u (fun i : Fin (k + m * k) ↦ y ⟨i.1, by omega⟩) : ℝ) -
            blockExpSum k P u m (fun i : Fin (k + m * k) ↦ y ⟨i.1, by omega⟩)) ^ 2 /
          M ^ 2 := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hw := markovSeqWeight_nonneg k ν P t y
      split_ifs with hlt
      · have hbh : (blockHits k m u (fun i ↦ y ⟨i.1, by omega⟩) : ℝ) ≤
            (contextCount k t y u : ℝ) := by
          exact_mod_cast blockHits_le_contextCount hk hmt u y
        have hex : (m : ℝ) * c ^ k ≤ blockExpSum k P u m (fun i ↦ y ⟨i.1, by omega⟩) :=
          blockExpSum_ge hc0.le hP u m _
        have hgap : M ≤ blockExpSum k P u m (fun i ↦ y ⟨i.1, by omega⟩) -
            (blockHits k m u (fun i ↦ y ⟨i.1, by omega⟩) : ℝ) := by dsimp [M] at *; linarith
        have hsq : M ^ 2 ≤ ((blockHits k m u (fun i ↦ y ⟨i.1, by omega⟩) : ℝ) -
            blockExpSum k P u m (fun i ↦ y ⟨i.1, by omega⟩)) ^ 2 := by
          nlinarith [sq_nonneg ((blockHits k m u (fun i ↦ y ⟨i.1, by omega⟩) : ℝ) -
            blockExpSum k P u m (fun i ↦ y ⟨i.1, by omega⟩) + M)]
        rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
        exact mul_le_mul_of_nonneg_left hsq hw
      · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (sq_nonneg M)
    refine hmk.trans ?_
    simp_rw [← Finset.sum_div]
    have hsum_cast : (∑ y : Fin t → Bool, markovSeqWeight k ν P t y *
          ((blockHits k m u (fun i : Fin (k + m * k) ↦ y ⟨i.1, by omega⟩) : ℝ) -
            blockExpSum k P u m (fun i : Fin (k + m * k) ↦ y ⟨i.1, by omega⟩)) ^ 2) =
        ∑ y : Fin (k + m * k) → Bool, markovSeqWeight k ν P (k + m * k) y *
          ((blockHits k m u y : ℝ) - blockExpSum k P u m y) ^ 2 := by
      rw [sum_markovSeqWeight_cast (show (k + m * k) + (t - (k + m * k)) = t by omega)]
      exact sum_markovSeqWeight_append_prefix (by omega : k ≤ k + m * k) ν P
        (fun y ↦ ((blockHits k m u y : ℝ) - blockExpSum k P u m y) ^ 2) (t - (k + m * k))
    rw [hsum_cast]
    have hbound := sum_sq_blockVisitDev_le k ν P u m
    calc (∑ y : Fin (k + m * k) → Bool, markovSeqWeight k ν P (k + m * k) y *
            ((blockHits k m u y : ℝ) - blockExpSum k P u m y) ^ 2) / M ^ 2
        ≤ (m : ℝ) / M ^ 2 := div_le_div_of_nonneg_right hbound (sq_nonneg M)
      _ = 4 / (c ^ (2 * k) * (m : ℝ)) := by
          dsimp [M]; rw [mul_pow, div_pow, ← pow_mul, show k * 2 = 2 * k by ring]
          field_simp [hm_pos.ne', hc0.ne']; ring
  have hper_u2 : ∀ u : Fin k → Bool,
      ∑ y : Fin t → Bool,
          (if M ≤ (contextCount k t y u : ℝ) ∧
              γ / 2 < |(transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ) - P u 1|
            then markovSeqWeight k ν P t y else 0) ≤
        32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ)) := by
    intro u
    let A := M * (γ / 2)
    have hA_pos : 0 < A := by positivity
    have hmk : ∑ y : Fin t → Bool,
          (if M ≤ (contextCount k t y u : ℝ) ∧
              γ / 2 < |(transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ) - P u 1|
            then markovSeqWeight k ν P t y else 0) ≤
        ∑ y : Fin t → Bool, markovSeqWeight k ν P t y *
          ((transitionCount k t y u true : ℝ) - P u 1 * (contextCount k t y u : ℝ)) ^ 2 /
          A ^ 2 := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hw := markovSeqWeight_nonneg k ν P t y
      split_ifs with hcond
      · have hn_pos : 0 < (contextCount k t y u : ℝ) := lt_of_lt_of_le hM_pos hcond.1
        have hdiff : |(transitionCount k t y u true : ℝ) - P u 1 * (contextCount k t y u : ℝ)| =
            (contextCount k t y u : ℝ) *
              |(transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ) - P u 1| := by
          conv_rhs => lhs; rw [← abs_of_pos hn_pos]
          rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
          congr 1; ring
        have hge : A ≤ |(transitionCount k t y u true : ℝ) -
            P u 1 * (contextCount k t y u : ℝ)| := by
          rw [hdiff]; exact mul_le_mul hcond.1 hcond.2.le (by positivity) hn_pos.le
        have hsq : A ^ 2 ≤ ((transitionCount k t y u true : ℝ) -
            P u 1 * (contextCount k t y u : ℝ)) ^ 2 := by
          calc A ^ 2 ≤ |((transitionCount k t y u true : ℝ) -
                P u 1 * (contextCount k t y u : ℝ))| ^ 2 := pow_le_pow_left₀ hA_pos.le hge 2
            _ = _ := sq_abs _
        rw [le_div_iff₀ (sq_pos_of_pos hA_pos)]
        exact mul_le_mul_of_nonneg_left hsq hw
      · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (sq_nonneg A)
    refine hmk.trans ?_
    simp_rw [← Finset.sum_div]
    have heq_t : ∑ y : Fin t → Bool, markovSeqWeight k ν P t y *
          ((transitionCount k t y u true : ℝ) - P u 1 * (contextCount k t y u : ℝ)) ^ 2 ≤
        (t : ℝ) := by
      have hcast_eq : ∑ y : Fin t → Bool, markovSeqWeight k ν P t y *
            ((transitionCount k t y u true : ℝ) - P u 1 * (contextCount k t y u : ℝ)) ^ 2 =
          ∑ y : Fin (k + (t - k)) → Bool, markovSeqWeight k ν P (k + (t - k)) y *
            ((transitionCount k (k + (t - k)) y u true : ℝ) -
              P u 1 * (contextCount k (k + (t - k)) y u : ℝ)) ^ 2 := by
        rw [sum_markovSeqWeight_cast (show k + (t - k) = t by omega)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← transitionCount_cast_symm (show k + (t - k) = t by omega),
          ← contextCount_cast_symm (show k + (t - k) = t by omega)]
      rw [hcast_eq]
      exact (sum_sq_transitionDev_le k ν P hP01 u (t - k)).trans
        (by exact_mod_cast Nat.sub_le t k)
    calc (∑ y : Fin t → Bool, markovSeqWeight k ν P t y *
            ((transitionCount k t y u true : ℝ) - P u 1 * (contextCount k t y u : ℝ)) ^ 2) /
          A ^ 2
        ≤ (t : ℝ) / A ^ 2 := div_le_div_of_nonneg_right heq_t (sq_nonneg A)
      _ ≤ (2 * (k : ℝ) * (m : ℝ)) / A ^ 2 := div_le_div_of_nonneg_right ht_le_m (sq_nonneg A)
      _ = 32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ)) := by
          dsimp [A, M]
          rw [mul_pow, mul_pow, div_pow, div_pow, ← pow_mul, show k * 2 = 2 * k by ring]
          field_simp [hm_pos.ne', hc0.ne', hγ.ne']; ring
  have hpoint : ∀ y : Fin t → Bool, (if y ∈ s then markovSeqWeight k ν P t y else 0) ≤
      ∑ u : Fin k → Bool,
        ((if (contextCount k t y u : ℝ) < M then markovSeqWeight k ν P t y else 0) +
          (if M ≤ (contextCount k t y u : ℝ) ∧
              γ / 2 < |(transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ) - P u 1|
            then markovSeqWeight k ν P t y else 0)) := by
    intro y
    have hw := markovSeqWeight_nonneg k ν P t y
    split_ifs with hys
    · rcases hys with ⟨u, hu⟩
      have hbad : (contextCount k t y u : ℝ) < M ∨
          (M ≤ (contextCount k t y u : ℝ) ∧
            γ / 2 < |(transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ) - P u 1|) := by
        by_contra hgood; push Not at hgood
        have hn_ge : M ≤ (contextCount k t y u : ℝ) := hgood.1
        have hn_pos_real : 0 < (contextCount k t y u : ℝ) := lt_of_lt_of_le hM_pos hn_ge
        have hn_pos : 0 < contextCount k t y u := by exact_mod_cast hn_pos_real
        have hlast : lastContext k (t + k) ht (appendSeq y u) = u := by
          ext j; rw [lastContext_apply, appendSeq_apply]
          have hnlt : ¬ (t + k - k + j.1 < t) := by omega
          simp only [hnlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        have hlap : laplacianProb k (t + k) ht 1 (appendSeq y u) true =
            ((transitionCount k (t + k) (appendSeq y u) u true : ℝ) + 1) /
              ((contextCount k (t + k) (appendSeq y u) u : ℝ) + 2) := by
          rw [laplacianProb_def, hlast]; norm_num
        have h1 := (laplacianProb_sub_empirical_le hkt y u u hn_pos).trans
          ((div_le_div_of_nonneg_left (by positivity) hM_pos hn_ge).trans hkm_M)
        have h2 := hgood.2 hn_ge
        rw [hlap] at hu
        have htri := (abs_sub_le _
          ((transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ)) _).trans
          (add_le_add h1 h2)
        linarith
      refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ by split_ifs <;> linarith)
        (Finset.mem_univ u))
      rcases hbad with h1 | h2 <;> split_ifs <;> linarith
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  calc ∑ y : Fin t → Bool, (if y ∈ s then markovSeqWeight k ν P t y else 0)
      ≤ ∑ y : Fin t → Bool, ∑ u : Fin k → Bool, _ := Finset.sum_le_sum fun y _ ↦ hpoint y
    _ = ∑ u : Fin k → Bool,
          ((∑ y : Fin t → Bool,
              if (contextCount k t y u : ℝ) < M then markovSeqWeight k ν P t y else 0) +
            (∑ y : Fin t → Bool, if M ≤ (contextCount k t y u : ℝ) ∧
                γ / 2 < |(transitionCount k t y u true : ℝ) / (contextCount k t y u : ℝ) - P u 1|
              then markovSeqWeight k ν P t y else 0)) := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib]
    _ ≤ ∑ _ : Fin k → Bool, (4 / (c ^ (2 * k) * (m : ℝ)) +
          32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ))) :=
        Finset.sum_le_sum fun u _ ↦ add_le_add (hper_u1 u) (hper_u2 u)
    _ = (2 ^ k : ℝ) * (4 / (c ^ (2 * k) * (m : ℝ))) +
          (2 ^ k : ℝ) * (32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ α / 2 + α / 2 := add_le_add
        (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith)
        (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith)
    _ = α := add_halves α

/-! ### Cube covering and repaired `thm:lower-bound` (`theory.tex:84-103`) -/

private lemma dirichletKernelPrior_map_eval_one (k : ℕ) :
    (dirichletKernelPrior k 1).map
        (fun (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) u ↦ P u 1) =
      Measure.pi (fun _ : Fin k → Bool ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  have hφ : Measurable φ := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  have h1 : (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map φ =
      TauCeti.Probability.uniformMeasure 0 1 := by
    change (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map (fun x ↦ x 1) = _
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

private lemma recurrent_card_state_covering_ineq {S : Type*} [Fintype S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε c γ η : ℝ}
    (hε0 : 0 < ε) (hc0 : 0 < c) (hc1 : c < 1 / 4) (hγ : 0 < γ) (hη : 0 < η)
    (hHP : FiniteStateRecurrentHighProbConvergence k ε h g s₀) :
    (1 - 2 * c) ^ (2 ^ k) ≤ η + (Fintype.card S : ℝ) * (2 * (ε + γ)) ^ (2 ^ k) := by
  let δ := η * (c ^ k / 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨T₁, hT₁⟩ := hHP δ hδ
  obtain ⟨T₂, hT₂k, hT₂⟩ := laplacianProb_bad_measure_le hk hc0 (by linarith : c ≤ 1 / 2) hγ
    (by norm_num : (0 : ℝ) < 1 / 2)
  let t := max T₁ T₂
  have ht1 : T₁ ≤ t := le_max_left _ _
  have ht2 : T₂ ≤ t := le_max_right _ _
  have hkt : k ≤ t := hT₂k.trans ht2
  have ht_k : k ≤ t + k := by omega
  let Φ : ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) → (Fin k → Bool) → ℝ := fun P u ↦ P u 1
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun u ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable.comp (measurable_pi_apply u)
  let Ec : Set ((Fin k → Bool) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc c (1 - c)
  have hEc_meas : MeasurableSet Ec := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let C : S → Set ((Fin k → Bool) → ℝ) := fun s ↦
    Set.univ.pi fun u ↦ Set.Icc (g (t + k) (runRecurrentFrom h s t k u) - (ε + γ))
      (g (t + k) (runRecurrentFrom h s t k u) + (ε + γ))
  have hC_meas : ∀ s, MeasurableSet (C s) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let U : Set ((Fin k → Bool) → ℝ) := ⋃ s : S, C s
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hC_meas
  let E_uncov := Φ ⁻¹' (Ec \ U)
  have hEu_meas : MeasurableSet E_uncov := hΦ_meas (hEc_meas.diff hU_meas)
  have hlower : ∀ P ∈ E_uncov, ENNReal.ofReal (c ^ k / 2) ≤
      (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
        {x | ε < |g (t + k) (runRecurrent h s₀ (t + k) x) -
          laplacianProb k (t + k) ht_k 1 x true|} := by
    intro P hP
    rcases hP with ⟨hPEc, hPU⟩
    have hP_Icc : ∀ u, P u 1 ∈ Set.Icc c (1 - c) := fun u ↦ hPEc u (Set.mem_univ u)
    have hlln := hT₂ t ht2 ht_k P hP_Icc
    let ν := PMF.uniformFintype (Fin k → Bool)
    let bad_y := {y : Fin t → Bool | ∃ u : Fin k → Bool,
      γ < |laplacianProb k (t + k) ht_k 1 (appendSeq y u) true - P u 1|}
    have hgood_half : ENNReal.ofReal (1 / 2) ≤ (markovSeqPMF k ν P t).toMeasure bad_yᶜ := by
      have : IsProbabilityMeasure (markovSeqPMF k ν P t).toMeasure := inferInstance
      have htot := measure_add_measure_compl (μ := (markovSeqPMF k ν P t).toMeasure)
        (s := bad_y) MeasurableSet.of_discrete
      rw [measure_univ] at htot
      have h1 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      by_contra hlt
      push Not at hlt
      have hsum : (markovSeqPMF k ν P t).toMeasure bad_y +
          (markovSeqPMF k ν P t).toMeasure bad_yᶜ < 1 := by
        rw [← h1]
        exact ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hlln hlt
      exact absurd htot hsum.ne
    have hchoose : ∀ s : S, ∃ u : Fin k → Bool,
        ε + γ < |P u 1 - g (t + k) (runRecurrentFrom h s t k u)| := by
      intro s
      have hns : Φ P ∉ C s := fun hs ↦ hPU (Set.mem_iUnion.mpr ⟨s, hs⟩)
      simp only [C, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hns
      rcases hns with ⟨u, hu⟩; refine ⟨u, ?_⟩
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hlt | hgt <;> rw [abs_sub_comm, lt_abs]
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    choose u_bad hu_bad using hchoose
    let bad_x := {x : Fin (t + k) → Bool |
      ε < |g (t + k) (runRecurrent h s₀ (t + k) x) - laplacianProb k (t + k) ht_k 1 x true|}
    let φ : (Fin t → Bool) → (Fin (t + k) → Bool) := fun y ↦
      appendSeq y (u_bad (runRecurrent h s₀ t y))
    have hφ_inj : Function.Injective φ := fun y₁ y₂ heq ↦ by
      ext i
      have := congrFun heq ⟨i.1, by omega⟩
      simpa [φ, appendSeq_apply, i.2] using this
    have hφ_sub : ∀ y ∈ bad_yᶜ, φ y ∈ bad_x := by
      intro y hy
      set s := runRecurrent h s₀ t y; set u := u_bad s
      have hy_good : |laplacianProb k (t + k) ht_k 1 (appendSeq y u) true - P u 1| ≤ γ := by
        by_contra hlt; exact hy ⟨u, not_le.mp hlt⟩
      have hstate : runRecurrent h s₀ (t + k) (φ y) = runRecurrentFrom h s t k u :=
        runRecurrent_appendSeq h s₀ y u
      have h1 : ε + γ < |P u 1 - g (t + k) (runRecurrentFrom h s t k u)| := hu_bad s
      have htri := abs_sub_le (P u 1) (laplacianProb k (t + k) ht_k 1 (appendSeq y u) true)
        (g (t + k) (runRecurrentFrom h s t k u))
      have heq_abs : |laplacianProb k (t + k) ht_k 1 (appendSeq y u) true -
            g (t + k) (runRecurrentFrom h s t k u)| =
          |g (t + k) (runRecurrentFrom h s t k u) -
            laplacianProb k (t + k) ht_k 1 (appendSeq y u) true| := abs_sub_comm _ _
      change ε < |g (t + k) (runRecurrent h s₀ (t + k) (φ y)) -
        laplacianProb k (t + k) ht_k 1 (φ y) true|
      rw [hstate]; change ε < |g (t + k) (runRecurrentFrom h s t k u) -
        laplacianProb k (t + k) ht_k 1 (appendSeq y u) true|
      rw [abs_sub_comm (laplacianProb k (t + k) ht_k 1 (appendSeq y u) true)] at hy_good
      rw [heq_abs] at htri; linarith
    have hsum_le : ENNReal.ofReal (c ^ k) * (markovSeqPMF k ν P t).toMeasure bad_yᶜ ≤
        (markovSeqPMF k ν P (t + k)).toMeasure bad_x := by
      classical
      rw [markovSeqPMF_toMeasure_apply, markovSeqPMF_toMeasure_apply,
        ← ENNReal.ofReal_mul (by positivity)]
      simp_rw [Set.indicator_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
      have hle_img : ∑ y ∈ Finset.univ.filter (· ∈ bad_yᶜ), c ^ k * markovSeqWeight k ν P t y ≤
          ∑ y ∈ Finset.univ.filter (· ∈ bad_yᶜ), markovSeqWeight k ν P (t + k) (φ y) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [show φ y = appendSeq y (u_bad (runRecurrent h s₀ t y)) from rfl,
          markovSeqWeight_appendSeq hkt, mul_comm (c ^ k)]
        exact mul_le_mul_of_nonneg_left (appendBlockWeight_ge_pow hkt hc0.le hP_Icc y _)
          (markovSeqWeight_nonneg _ _ _ _ _)
      refine hle_img.trans ?_
      rw [← Finset.sum_image (f := fun x ↦ markovSeqWeight k ν P (t + k) x)
        (fun y₁ _ y₂ _ heq ↦ hφ_inj heq)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ markovSeqWeight_nonneg _ _ _ _ _)
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨y, hy, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_sub y (Finset.mem_filter.mp hy).2⟩
    calc ENNReal.ofReal (c ^ k / 2)
        = ENNReal.ofReal (c ^ k) * ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), show c ^ k * (1 / 2) = c ^ k / 2 by ring]
      _ ≤ ENNReal.ofReal (c ^ k) * (markovSeqPMF k ν P t).toMeasure bad_yᶜ :=
            mul_le_mul_of_nonneg_left hgood_half zero_le
      _ ≤ (markovSeqPMF k ν P (t + k)).toMeasure bad_x := hsum_le
  have hE_uncov_le : dirichletKernelPrior k 1 E_uncov ≤ ENNReal.ofReal η := by
    have hmul : ENNReal.ofReal (c ^ k / 2) * dirichletKernelPrior k 1 E_uncov ≤
        ENNReal.ofReal (c ^ k / 2) * ENNReal.ofReal η := by
      calc ENNReal.ofReal (c ^ k / 2) * dirichletKernelPrior k 1 E_uncov
          = ∫⁻ _ in E_uncov, ENNReal.ofReal (c ^ k / 2) ∂dirichletKernelPrior k 1 := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ P in E_uncov, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P
                (t + k)).toMeasure {x | ε < |g (t + k) (runRecurrent h s₀ (t + k) x) -
                laplacianProb k (t + k) ht_k 1 x true|} ∂dirichletKernelPrior k 1 :=
              setLIntegral_mono' hEu_meas hlower
        _ ≤ ∫⁻ P, (markovSeqPMF k (PMF.uniformFintype (Fin k → Bool)) P (t + k)).toMeasure
                {x | ε < |g (t + k) (runRecurrent h s₀ (t + k) x) -
                  laplacianProb k (t + k) ht_k 1 x true|} ∂dirichletKernelPrior k 1 :=
              lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ENNReal.ofReal δ := hT₁ t ht1 ht_k
        _ = ENNReal.ofReal (c ^ k / 2) * ENNReal.ofReal η := by
              rw [← ENNReal.ofReal_mul (by positivity)]; dsimp [δ]; ring_nf
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).mp hmul
  have hEc_meas_eq :
      dirichletKernelPrior k 1 (Φ ⁻¹' Ec) = ENNReal.ofReal ((1 - 2 * c) ^ (2 ^ k)) := by
    rw [← Measure.map_apply hΦ_meas hEc_meas, dirichletKernelPrior_map_eval_one, Measure.pi_pi]
    have hcoord : TauCeti.Probability.uniformMeasure 0 1 (Set.Icc c (1 - c)) =
        ENNReal.ofReal (1 - 2 * c) := by
      rw [TauCeti.Probability.uniformMeasure_apply, show (ENNReal.ofReal (1 - 0))⁻¹ = 1 by simp,
        one_mul]
      have hsub : Set.Icc c (1 - c) ∩ Set.Ioc 0 1 = Set.Icc c (1 - c) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, and_iff_left_iff_imp]
        intro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le hc0 h1, h2.trans (by linarith)⟩
      rw [hsub, Real.volume_Icc]; ring_nf
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - 2 * c)]
  have hU_le : dirichletKernelPrior k 1 (Φ ⁻¹' U) ≤
      ENNReal.ofReal ((Fintype.card S : ℝ) * (2 * (ε + γ)) ^ (2 ^ k)) := by
    have hC_le : ∀ s : S, dirichletKernelPrior k 1 (Φ ⁻¹' C s) ≤
        ENNReal.ofReal ((2 * (ε + γ)) ^ (2 ^ k)) := fun s ↦ by
      rw [← Measure.map_apply hΦ_meas (hC_meas s), dirichletKernelPrior_map_eval_one, Measure.pi_pi]
      calc ∏ u : Fin k → Bool, TauCeti.Probability.uniformMeasure 0 1
              (Set.Icc (g (t + k) (runRecurrentFrom h s t k u) - (ε + γ))
                (g (t + k) (runRecurrentFrom h s t k u) + (ε + γ)))
          ≤ ∏ u : Fin k → Bool, volume
              (Set.Icc (g (t + k) (runRecurrentFrom h s t k u) - (ε + γ))
                (g (t + k) (runRecurrentFrom h s t k u) + (ε + γ))) := by
              refine Finset.prod_le_prod fun u _ ↦ ?_
              rw [TauCeti.Probability.uniformMeasure_apply,
                show (ENNReal.ofReal (1 - 0))⁻¹ = 1 by simp, one_mul]
              exact measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal ((2 * (ε + γ)) ^ (2 ^ k)) := by
              simp_rw [Real.volume_Icc,
                show ∀ a : ℝ, a + (ε + γ) - (a - (ε + γ)) = 2 * (ε + γ) by intro a; ring]
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
    have hpre : Φ ⁻¹' U = ⋃ s : S, Φ ⁻¹' C s := Set.preimage_iUnion
    calc dirichletKernelPrior k 1 (Φ ⁻¹' U)
        = dirichletKernelPrior k 1 (⋃ s : S, Φ ⁻¹' C s) := by rw [hpre]
      _ ≤ ∑' s : S, dirichletKernelPrior k 1 (Φ ⁻¹' C s) := measure_iUnion_le _
      _ = ∑ s : S, dirichletKernelPrior k 1 (Φ ⁻¹' C s) := tsum_fintype _
      _ ≤ ∑ _ : S, ENNReal.ofReal ((2 * (ε + γ)) ^ (2 ^ k)) := Finset.sum_le_sum fun s _ ↦ hC_le s
      _ = ENNReal.ofReal ((Fintype.card S : ℝ) * (2 * (ε + γ)) ^ (2 ^ k)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast (Fintype.card S), ← ENNReal.ofReal_mul (by positivity)]
  have hcov : Φ ⁻¹' Ec ⊆ E_uncov ∪ Φ ⁻¹' U := fun P hP ↦ by
    by_cases hU : P ∈ Φ ⁻¹' U
    · exact Or.inr hU
    · exact Or.inl ⟨hP, hU⟩
  have htot := calc ENNReal.ofReal ((1 - 2 * c) ^ (2 ^ k))
      = dirichletKernelPrior k 1 (Φ ⁻¹' Ec) := hEc_meas_eq.symm
    _ ≤ dirichletKernelPrior k 1 (E_uncov ∪ Φ ⁻¹' U) := measure_mono hcov
    _ ≤ dirichletKernelPrior k 1 E_uncov + dirichletKernelPrior k 1 (Φ ⁻¹' U) :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal ((Fintype.card S : ℝ) * (2 * (ε + γ)) ^ (2 ^ k)) :=
          add_le_add hE_uncov_le hU_le
    _ = ENNReal.ofReal (η + (Fintype.card S : ℝ) * (2 * (ε + γ)) ^ (2 ^ k)) :=
          (ENNReal.ofReal_add hη.le (by positivity)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

/-- **State-cardinality lower bound** (`appendix.tex:480-492`): any finite-state (possibly
time-varying) recurrent architecture achieving `FiniteStateRecurrentHighProbConvergence` at
error `0 < ε` requires at least `(1 / (2 * ε)) ^ (2 ^ k)` hidden states. -/
theorem recurrent_card_state_lower_bound {S : Type*} [Fintype S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε)
    (hHP : FiniteStateRecurrentHighProbConvergence k ε h g s₀) :
    (1 / (2 * ε)) ^ (2 ^ k) ≤ (Fintype.card S : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hM : (Fintype.card S : ℝ) * (2 * ε) ^ (2 ^ k) < 1 := by
    have hpow_pos : 0 < (2 * ε) ^ (2 ^ k) := by positivity
    rw [one_div_pow] at hlt
    calc (Fintype.card S : ℝ) * (2 * ε) ^ (2 ^ k)
        < (1 / (2 * ε) ^ (2 ^ k)) * (2 * ε) ^ (2 ^ k) := mul_lt_mul_of_pos_right hlt hpow_pos
      _ = 1 := one_div_mul_cancel hpow_pos.ne'
  let F : ℝ → ℝ := fun x ↦
    (1 - 2 * x) ^ (2 ^ k) - (Fintype.card S : ℝ) * (2 * (ε + x)) ^ (2 ^ k)
  have hF_cont : Continuous F := by fun_prop
  have hF0 : 0 < F 0 := by dsimp [F]; norm_num; linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp hF_cont 0 (F 0 / 2) (by positivity)
  let x := min (δ / 2) (1 / 8)
  have hx0 : 0 < x := lt_min (half_pos hδ) (by norm_num)
  have hx14 : x < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hx_dist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hFx_pos : 0 < F x := by
    have habs := abs_lt.mp (by simpa [Real.dist_eq] using hclose x hx_dist)
    linarith
  have hineq :=
    recurrent_card_state_covering_ineq h g s₀ hk hε0 hx0 hx14 hx0 (half_pos hFx_pos) hHP
  dsimp [F] at hFx_pos hineq; linarith

private lemma log_div_log_two_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    (1 - 3 * ε) * Real.log (1 / ε) ≤ Real.log (1 / (2 * ε)) / Real.log 2 := by
  set x := 1 / ε
  have hx3 : 3 < x := (lt_div_iff₀ hε0).mpr (by linarith)
  have hx_pos : 0 < x := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog_eq : Real.log (1 / (2 * ε)) = Real.log x - Real.log 2 := by
    rw [show 1 / (2 * ε) = x / 2 by dsimp [x]; ring, Real.log_div hx_pos.ne' (by norm_num)]
  have hkey : Real.log 2 ≤ ((1 - Real.log 2) + 3 * Real.log 2 / x) * Real.log x := by
    have h1_lt_log3 : 1 < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
    by_cases hx4 : x ≤ 4
    · have hlogx : 1 < Real.log x := h1_lt_log3.trans (Real.log_lt_log (by norm_num) hx3)
      have hcoef : (1 - Real.log 2) + 3 * Real.log 2 / x ≥ 1 - Real.log 2 / 4 := by
        have : 3 * Real.log 2 / 4 ≤ 3 * Real.log 2 / x :=
          div_le_div_of_nonneg_left (by positivity) hx_pos hx4
        linarith
      nlinarith
    · push Not at hx4
      by_cases hx8 : x ≤ 8
      · have hlogx : 2 * Real.log 2 ≤ Real.log x := by
          rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
            ← Real.log_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
          exact Real.log_le_log (by norm_num) hx4.le
        have hcoef : (1 - Real.log 2) + 3 * Real.log 2 / x ≥ 1 - 5 / 8 * Real.log 2 := by
          have : 3 * Real.log 2 / 8 ≤ 3 * Real.log 2 / x :=
            div_le_div_of_nonneg_left (by positivity) hx_pos hx8
          linarith
        nlinarith
      · push Not at hx8
        by_cases hx16 : x ≤ 16
        · have hlogx : 3 * Real.log 2 ≤ Real.log x := by
            rw [show (3 : ℝ) * Real.log 2 = ((3 : ℕ) : ℝ) * Real.log 2 by norm_num,
              ← Real.log_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
            exact Real.log_le_log (by norm_num) hx8.le
          have hcoef : (1 - Real.log 2) + 3 * Real.log 2 / x ≥ 1 - 13 / 16 * Real.log 2 := by
            have : 3 * Real.log 2 / 16 ≤ 3 * Real.log 2 / x :=
              div_le_div_of_nonneg_left (by positivity) hx_pos hx16
            linarith
          nlinarith
        · push Not at hx16
          have hlogx : 4 * Real.log 2 ≤ Real.log x := by
            rw [show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
              ← Real.log_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
            exact Real.log_le_log (by norm_num) hx16.le
          have hcoef : (1 - Real.log 2) + 3 * Real.log 2 / x ≥ 1 - Real.log 2 := by
            have : 0 ≤ 3 * Real.log 2 / x := by positivity
            linarith
          nlinarith
  have heq_lhs : (1 - 3 * ε) * Real.log (1 / ε) * Real.log 2 =
      Real.log 2 * (1 - 3 / x) * Real.log x := by
    dsimp [x]; field_simp [hε0.ne']
  have heq_key : ((1 - Real.log 2) + 3 * Real.log 2 / x) * Real.log x =
      Real.log x - Real.log 2 * (1 - 3 / x) * Real.log x := by ring
  rw [le_div_iff₀ hlog2_pos, hlog_eq, heq_lhs]
  linarith

/-- **Repaired Theorem 2** (`theory.tex:84-103`): any finite-state
(possibly time-varying) recurrent architecture with at most `2 ^ (d * p)` states satisfying
`FiniteStateRecurrentHighProbConvergence` at error `ε ∈ (0, 1)` obeys
`(d : ℝ) * (p : ℝ) ≥ (2 ^ k : ℝ) * (1 - 3 * ε) * Real.log (1 / ε)`. -/
theorem recurrent_lower_bound_high_prob {S : Type*} [Fintype S]
    (h : ℕ → S → Bool → S) (g : ℕ → S → ℝ) (s₀ : S) {k d p : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hcard : Fintype.card S ≤ 2 ^ (d * p))
    (hHP : FiniteStateRecurrentHighProbConvergence k ε h g s₀) :
    (d : ℝ) * (p : ℝ) ≥ (2 ^ k : ℝ) * (1 - 3 * ε) * Real.log (1 / ε) := by
  by_cases hε3 : ε < 1 / 3
  · have hcard_lb := recurrent_card_state_lower_bound h g s₀ hk hε0 hHP
    have hcard_ub : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (d * p) := by exact_mod_cast hcard
    have hpow_le : (1 / (2 * ε)) ^ (2 ^ k) ≤ (2 : ℝ) ^ (d * p) := hcard_lb.trans hcard_ub
    have hlog := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : (2 ^ k : ℝ) * (Real.log (1 / (2 * ε)) / Real.log 2) ≤ (d : ℝ) * (p : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hlog2_pos]; exact hlog
    have hgeo := log_div_log_two_ge hε0 hε3
    have h2k_nn : (0 : ℝ) ≤ 2 ^ k := by positivity
    calc (2 ^ k : ℝ) * (1 - 3 * ε) * Real.log (1 / ε)
        = (2 ^ k : ℝ) * ((1 - 3 * ε) * Real.log (1 / ε)) := by ring
      _ ≤ (2 ^ k : ℝ) * (Real.log (1 / (2 * ε)) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hgeo h2k_nn
      _ ≤ (d : ℝ) * (p : ℝ) := hdiv
  · push Not at hε3
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
    have hrhs_le : (2 ^ k : ℝ) * (1 - 3 * ε) * Real.log (1 / ε) ≤ 0 := by
      have h13 : 1 - 3 * ε ≤ 0 := by linarith
      have h2k_nn : (0 : ℝ) ≤ 2 ^ k := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2k_nn h13) hlog_nn
    exact hrhs_le.trans (by positivity)

end Papers.arxiv_2502_10178
