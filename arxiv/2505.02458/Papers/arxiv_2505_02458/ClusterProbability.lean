module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Chokri Manai, Simone
   Warzel, "The Quantum Random Energy Model is the Limit of Quantum $ p $-Spin Glasses",
   arXiv:2505.02458 (v2), https://arxiv.org/abs/2505.02458. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02458.Defs
public import Papers.arxiv_2505_02458.ExtremeDeviations

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exponential Tail Bound for Large Extreme Negative Clusters

Path-counting and Gaussian union bound for well-separated sequences of extreme negative energy
configurations, yielding exponential decay in volume $N$ of the probability that any maximal
$r$-connected component of $\mathcal{L}_\varepsilon^+$ has diameter exceeding $N r L$ for
Kouraich, Manai, and Warzel, *The Quantum Random Energy Model is the Limit of Quantum $p$-Spin
Glasses* (`arXiv:2505.02458v2`), under standard Lean axioms.

## Main declarations

- `prob_exists_separated_extremeNeg_path_le`: exponential union bound over well-separated paths of
  extreme negative energy sites via Hamming ball volume entropy bounds, separated-path covariance
  estimates, and lower-tail Gaussian concentration.
- `exists_cluster_scale_prob_bound`: existence of scale parameters $r_p \in (0, 1/2)$, $L_p \ge 2$,
  and rate $c_p(\varepsilon) > 0$ with $L_p r_p \to 0$ as $p \to \infty$ such that the probability
  of any maximal $r_p$-connected component of $\mathcal{L}_\varepsilon^+$ having diameter greater
  than $N r_p L_p$ is bounded by $\exp(-N c_p(\varepsilon))$ for all sufficiently large $N$.

## Source correspondence

`PSpinLimit_v2.tex`, Section 2.2:
- Equations (2.7)–(2.10): `prob_exists_separated_extremeNeg_path_le`.
- Lemma 2.4 (`\label{lem:prob}`, lines 329–401): `exists_cluster_scale_prob_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset MeasureTheory ProbabilityTheory ProbabilityTheory.ConfigurationModel
open Real Topology

noncomputable section

/-! ### 1. Integration and Path-Counting Helpers -/

private lemma integrable_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ENNReal}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) q P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def stepBoundedPaths (N : ℕ) (r : ℝ) :
    ∀ m : ℕ, Finset (Fin (m + 1) → SpinConfig N)
  | m =>
    Finset.univ.filter fun σ : Fin (m + 1) → SpinConfig N ↦
      ∀ j : Fin m, (hammingDist (σ j.castSucc) (σ j.succ) : ℝ) ≤ (N : ℝ) * r

private lemma mem_stepBoundedPaths_iff {N m : ℕ} {r : ℝ} {σ : Fin (m + 1) → SpinConfig N} :
    σ ∈ stepBoundedPaths N r m ↔
      ∀ j : Fin m, (hammingDist (σ j.castSucc) (σ j.succ) : ℝ) ≤ (N : ℝ) * r := by
  simp [stepBoundedPaths]

private lemma card_stepBoundedPaths_le {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1 / 2) (m : ℕ) :
    ((stepBoundedPaths N r m).card : ℝ) ≤
      (2 : ℝ) ^ N * (Real.exp ((N : ℝ) * binaryEntropy r)) ^ m := by
  induction m with
  | zero =>
    have huniv : stepBoundedPaths N r 0 = Finset.univ := by
      ext σ
      simp [mem_stepBoundedPaths_iff]
    have hcard : Fintype.card (Fin 1 → SpinConfig N) = 2 ^ N := by simp
    rw [huniv, Finset.card_univ, hcard]
    simp
  | succ m ih =>
    let ball : SpinConfig N → Finset (SpinConfig N) := fun σ₀ ↦
      Finset.univ.filter fun σ : SpinConfig N ↦ (hammingDist σ σ₀ : ℝ) ≤ (N : ℝ) * r
    let embed : (Fin (m + 2) → SpinConfig N) → (Fin (m + 1) → SpinConfig N) × SpinConfig N :=
      fun σ ↦ (fun j : Fin (m + 1) ↦ σ j.castSucc, σ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    let target : Finset ((Fin (m + 1) → SpinConfig N) × SpinConfig N) :=
      (stepBoundedPaths N r m).biUnion fun τ ↦
        (ball (τ ⟨m, Nat.lt_succ_self m⟩)).image fun x ↦ (τ, x)
    have hembed_inj : Set.InjOn embed (stepBoundedPaths N r (m + 1) : Set _) := by
      intro σ₁ _ σ₂ _ heq
      have hfst : (fun j : Fin (m + 1) ↦ σ₁ j.castSucc) = (fun j : Fin (m + 1) ↦ σ₂ j.castSucc) :=
        congrArg Prod.fst heq
      have hsnd : σ₁ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = σ₂ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
        congrArg Prod.snd heq
      funext i
      by_cases hi : i.1 < m + 1
      · have hi_eq : i = (⟨i.1, hi⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rw [hi_eq]
        exact congrFun hfst ⟨i.1, hi⟩
      · have hi2 := i.2
        have hi_eq : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext (by change i.1 = m + 1; omega)
        rw [hi_eq]
        exact hsnd
    have hembed_maps :
        Set.MapsTo embed (stepBoundedPaths N r (m + 1) : Set _) (target : Set _) := by
      intro σ hσ
      have hsteps := mem_stepBoundedPaths_iff.mp hσ
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨fun j : Fin (m + 1) ↦ σ j.castSucc, mem_stepBoundedPaths_iff.mpr fun j ↦ ?_, ?_⟩
      · exact hsteps j.castSucc
      · rw [Finset.mem_image]
        refine ⟨σ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hammingDist_comm]
        exact hsteps ⟨m, Nat.lt_succ_self m⟩
    have hcard_nat : (stepBoundedPaths N r (m + 1)).card ≤
        ∑ τ ∈ stepBoundedPaths N r m, (ball (τ ⟨m, Nat.lt_succ_self m⟩)).card := by
      calc (stepBoundedPaths N r (m + 1)).card
          ≤ target.card := Finset.card_le_card_of_injOn embed hembed_maps hembed_inj
        _ ≤ ∑ τ ∈ stepBoundedPaths N r m,
              ((ball (τ ⟨m, Nat.lt_succ_self m⟩)).image fun x ↦ (τ, x)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ τ ∈ stepBoundedPaths N r m, (ball (τ ⟨m, Nat.lt_succ_self m⟩)).card :=
            Finset.sum_le_sum fun τ _ ↦ Finset.card_image_le
    have hcard_real : ((stepBoundedPaths N r (m + 1)).card : ℝ) ≤
        ((stepBoundedPaths N r m).card : ℝ) * Real.exp ((N : ℝ) * binaryEntropy r) := by
      calc ((stepBoundedPaths N r (m + 1)).card : ℝ)
          ≤ ∑ τ ∈ stepBoundedPaths N r m, ((ball (τ ⟨m, Nat.lt_succ_self m⟩)).card : ℝ) := by
            exact_mod_cast hcard_nat
        _ ≤ ∑ _τ ∈ stepBoundedPaths N r m, Real.exp ((N : ℝ) * binaryEntropy r) :=
            Finset.sum_le_sum fun τ _ ↦
              card_closedBall_le_exp_binaryEntropy (by omega : 0 < N) _ hr0 hr1
        _ = ((stepBoundedPaths N r m).card : ℝ) * Real.exp ((N : ℝ) * binaryEntropy r) := by
            simp
    calc ((stepBoundedPaths N r (m + 1)).card : ℝ)
        ≤ ((stepBoundedPaths N r m).card : ℝ) * Real.exp ((N : ℝ) * binaryEntropy r) := hcard_real
      _ ≤ ((2 : ℝ) ^ N * (Real.exp ((N : ℝ) * binaryEntropy r)) ^ m) *
            Real.exp ((N : ℝ) * binaryEntropy r) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = (2 : ℝ) ^ N * (Real.exp ((N : ℝ) * binaryEntropy r)) ^ (m + 1) := by
          rw [pow_succ, mul_assoc]

private lemma card_separatedStepPaths_le {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    (((Finset.univ.filter fun σ : Fin L → SpinConfig N ↦
        (∀ j : Fin (L - 1),
          (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
            (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r) ∧
        (∀ j k : Fin L, j ≠ k →
          (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ))).card : ℝ)) ≤
      Real.exp ((N : ℝ) * (Real.log 2 + (L : ℝ) * binaryEntropy r)) := by
  let validPaths : Finset (Fin L → SpinConfig N) :=
    Finset.univ.filter fun σ : Fin L → SpinConfig N ↦
      (∀ j : Fin (L - 1),
        (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
          (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r) ∧
      (∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ))
  let reindex : (Fin L → SpinConfig N) → (Fin ((L - 1) + 1) → SpinConfig N) :=
    fun σ i ↦ σ (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))
  have hreindex_inj : Set.InjOn reindex (validPaths : Set _) := by
    intro σ₁ _ σ₂ _ heq
    funext j
    have hj : j = (j.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)).symm).cast
        (Nat.sub_add_cancel (by omega : 1 ≤ L)) := Fin.ext rfl
    rw [hj]
    exact congrFun heq _
  have hreindex_maps :
      Set.MapsTo reindex (validPaths : Set _) (stepBoundedPaths N r (L - 1) : Set _) := by
    intro σ hσ
    rw [Finset.mem_coe, mem_stepBoundedPaths_iff]
    exact ((Finset.mem_filter.mp hσ).2).1
  have hcard_le : validPaths.card ≤ (stepBoundedPaths N r (L - 1)).card :=
    Finset.card_le_card_of_injOn reindex hreindex_maps hreindex_inj
  have hcard_real : (validPaths.card : ℝ) ≤
      (2 : ℝ) ^ N * (Real.exp ((N : ℝ) * binaryEntropy r)) ^ (L - 1) :=
    (Nat.cast_le.mpr hcard_le).trans (card_stepBoundedPaths_le hN hr0 hr1 (L - 1))
  have h2pow : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp_pow : (Real.exp ((N : ℝ) * binaryEntropy r)) ^ (L - 1) =
      Real.exp (((L - 1 : ℕ) : ℝ) * ((N : ℝ) * binaryEntropy r)) :=
    (Real.exp_nat_mul _ (L - 1)).symm
  have hH_nonneg : 0 ≤ binaryEntropy r := binaryEntropy_nonneg hr0.le (by linarith)
  have hLm1_le : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
  have hexp_mon :
      ((L - 1 : ℕ) : ℝ) * ((N : ℝ) * binaryEntropy r) ≤ (L : ℝ) * ((N : ℝ) * binaryEntropy r) :=
    mul_le_mul_of_nonneg_right hLm1_le (by positivity)
  calc (validPaths.card : ℝ)
      ≤ (2 : ℝ) ^ N * (Real.exp ((N : ℝ) * binaryEntropy r)) ^ (L - 1) := hcard_real
    _ = Real.exp ((N : ℝ) * Real.log 2 + ((L - 1 : ℕ) : ℝ) * ((N : ℝ) * binaryEntropy r)) := by
        rw [h2pow, hexp_pow, ← Real.exp_add]
    _ ≤ Real.exp ((N : ℝ) * (Real.log 2 + (L : ℝ) * binaryEntropy r)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith

private lemma hammingDist_le_of_stepBounded {N L : ℕ} (hL : 2 ≤ L) {r : ℝ} (hr0 : 0 < r)
    (hLr : (L : ℝ) * r ≤ 1) (σ : Fin L → SpinConfig N)
    (hsteps : ∀ j : Fin (L - 1),
      (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
        (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r)
    (j k : Fin L) :
    (hammingDist (σ j) (σ k) : ℝ) ≤ (N : ℝ) * (1 - r / 3) := by
  have hNr_nonneg : 0 ≤ (N : ℝ) * r := by positivity
  have hdiff_bound : ∀ d : ℕ, ∀ a b : Fin L, a.1 ≤ b.1 → b.1 - a.1 ≤ d →
      (hammingDist (σ a) (σ b) : ℝ) ≤ (d : ℝ) * ((N : ℝ) * r) := by
    intro d
    induction d with
    | zero =>
      intro a b hab hdiff
      have heq : a = b := Fin.ext (by omega)
      subst heq
      simp
    | succ d ih =>
      intro a b hab hdiff
      by_cases hle : b.1 - a.1 ≤ d
      · calc (hammingDist (σ a) (σ b) : ℝ)
            ≤ (d : ℝ) * ((N : ℝ) * r) := ih a b hab hle
          _ ≤ ((d + 1 : ℕ) : ℝ) * ((N : ℝ) * r) := by
              push_cast
              nlinarith
      · have hba : b.1 = a.1 + d + 1 := by omega
        let mid : Fin L := ⟨a.1 + d, by omega⟩
        let stepIdx : Fin (L - 1) := ⟨a.1 + d, by omega⟩
        have hmid_eq : mid = stepIdx.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)) :=
          Fin.ext rfl
        have hb_eq : b = stepIdx.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)) :=
          Fin.ext (by simp [stepIdx, hba])
        have htri : (hammingDist (σ a) (σ b) : ℝ) ≤
            (hammingDist (σ a) (σ mid) : ℝ) + (hammingDist (σ mid) (σ b) : ℝ) := by
          exact_mod_cast hammingDist_triangle (σ a) (σ mid) (σ b)
        have h1 : (hammingDist (σ a) (σ mid) : ℝ) ≤ (d : ℝ) * ((N : ℝ) * r) :=
          ih a mid (by simp [mid]) (by simp [mid])
        have h2 : (hammingDist (σ mid) (σ b) : ℝ) ≤ (N : ℝ) * r := by
          rw [hmid_eq, hb_eq]
          exact hsteps stepIdx
        have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := Nat.cast_succ d
        rw [hcast]
        nlinarith
  have hpair : (hammingDist (σ j) (σ k) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * ((N : ℝ) * r) := by
    rcases le_total j.1 k.1 with hjk | hkj
    · exact hdiff_bound (L - 1) j k hjk (by omega)
    · rw [hammingDist_comm]
      exact hdiff_bound (L - 1) k j hkj (by omega)
  have hcastL : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hscale : ((L : ℝ) - 1) * r ≤ 1 - r / 3 := by linarith
  calc (hammingDist (σ j) (σ k) : ℝ)
      ≤ ((L - 1 : ℕ) : ℝ) * ((N : ℝ) * r) := hpair
    _ = (N : ℝ) * (((L : ℝ) - 1) * r) := by rw [hcastL]; ring
    _ ≤ (N : ℝ) * (1 - r / 3) :=
        mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg N)

private lemma integral_sum_sq_pSpin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N L : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (hL : 2 ≤ L)
    {r η : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (hLr : (L : ℝ) * r ≤ 1) (hη : 0 ≤ η)
    (hc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |c p N x - x ^ p| ≤ η)
    (σ : Fin L → SpinConfig N)
    (hsteps : ∀ j : Fin (L - 1),
      (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
        (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r)
    (hsep : ∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ)) :
    ∫ ω, (∑ j : Fin L, U p N (σ j) ω) ^ 2 ∂P ≤
      (L : ℝ) * (N : ℝ) * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)) := by
  have hmem2 : ∀ j : Fin L, MemLp (U p N (σ j)) 2 P := fun j ↦
    ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval (σ j)).memLp_two
  have hint_prod : ∀ j k : Fin L, Integrable (fun ω ↦ U p N (σ j) ω * U p N (σ k) ω) P :=
    fun j k ↦ (hmem2 j).integrable_mul (hmem2 k)
  have hexpand : ∀ ω, (∑ j : Fin L, U p N (σ j) ω) ^ 2 =
      ∑ j : Fin L, ∑ k : Fin L, U p N (σ j) ω * U p N (σ k) ω := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hint_inner : ∀ j : Fin L,
      Integrable (fun ω ↦ ∑ k : Fin L, U p N (σ j) ω * U p N (σ k) ω) P := fun j ↦
    integrable_sum_of_mem Finset.univ fun k _ ↦ hint_prod j k
  have hint_eq : ∫ ω, (∑ j : Fin L, U p N (σ j) ω) ^ 2 ∂P =
      ∑ j : Fin L, ∑ k : Fin L, (N : ℝ) * c p N (overlap N (σ j) (σ k)) := by
    simp_rw [hexpand]
    rw [integral_sum_of_mem Finset.univ fun j _ ↦ hint_inner j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sum_of_mem Finset.univ fun k _ ↦ hint_prod j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact hU.cov_eq p hp N hN (σ j) (σ k)
  rw [hint_eq]
  exact sum_cov_separated_path_le hN (by omega : 1 ≤ L) hp hη hc hr0 (by linarith) σ hsep
    (hammingDist_le_of_stepBounded hL hr0 hLr σ hsteps)

private lemma isGaussianProcess_sum_tail_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hmean : ∀ σ, ∫ ω, X σ ω ∂P = 0) (σs : Finset ι)
    (hvar : 0 < ∫ ω, (∑ i ∈ σs, X i ω) ^ 2 ∂P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∑ i ∈ σs, X i ω ≤ -a} ≤
      Real.exp (-a ^ 2 / (2 * ∫ ω, (∑ i ∈ σs, X i ω) ^ 2 ∂P)) := by
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ σs, X i ω
  have hS : HasGaussianLaw S P := hX.hasGaussianLaw_fun_sum (I := σs)
  have hS_mean : P[S] = 0 := by
    change ∫ ω, ∑ i ∈ σs, X i ω ∂P = 0
    rw [integral_sum_of_mem σs fun i _ ↦ (hX.hasGaussianLaw_eval i).integrable]
    simp [hmean]
  have hS_var : Var[S; P] = ∫ ω, (S ω) ^ 2 ∂P := by
    rw [variance_eq_integral hS.aemeasurable, hS_mean]; simp
  let v : NNReal := Var[S; P].toNNReal
  have hv_coe : (v : ℝ) = ∫ ω, (S ω) ^ 2 ∂P := by
    rw [Real.coe_toNNReal _ (hS_var ▸ hvar.le), hS_var]
  have hv_pos : 0 < (v : ℝ) := hv_coe ▸ hvar
  have hmap : P.map S = gaussianReal 0 v := by
    simpa [hS_mean, v] using hS.map_eq_gaussianReal
  have hreal_eq : P.real {ω | S ω ≤ -a} = (gaussianReal 0 v).real (Set.Iic (-a)) := by
    rw [← hmap, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hS.aemeasurable measurableSet_Iic]
    rfl
  let Y : ℝ → ℝ := -id
  have hY : HasLaw Y (gaussianReal 0 v) (gaussianReal 0 v) := by
    have h0 : HasLaw (-id) (gaussianReal (-0) v) (gaussianReal 0 v) :=
      gaussianReal_neg (μ := 0) (v := v) (P := gaussianReal 0 v)
        { aemeasurable := aemeasurable_id, map_eq := Measure.map_id }
    simpa [Y] using h0
  let t : ℝ := a / (v : ℝ)
  have hchernoff := measure_ge_le_exp_cgf (μ := gaussianReal 0 v) (X := Y) a
    (div_nonneg ha hv_pos.le) (hY.integrable_comp (integrable_exp_mul_gaussianReal t))
  rw [cgf_gaussianReal hY t] at hchernoff
  have hexp_eq : -t * a + (0 * t + (v : ℝ) * t ^ 2 / 2) = -a ^ 2 / (2 * (v : ℝ)) := by
    dsimp [t]; field_simp [hv_pos.ne']; ring
  have hset : Set.Iic (-a) = {x : ℝ | a ≤ Y x} := by ext x; simp [Y, le_neg]
  rw [hreal_eq, ← hv_coe, hset]
  exact hchernoff.trans (le_of_eq (congrArg Real.exp hexp_eq))

private lemma prob_all_extremeNeg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N L : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (hL : 2 ≤ L)
    {r ε η : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (hLr : (L : ℝ) * r ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (hc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |c p N x - x ^ p| ≤ η)
    (σ : Fin L → SpinConfig N)
    (hsteps : ∀ j : Fin (L - 1),
      (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
        (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r)
    (hsep : ∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ)) :
    P.real {ω | ∀ j : Fin L, σ j ∈ extremeNegSet N (U p N · ω) ε} ≤
      Real.exp (-((N : ℝ) * (((L : ℝ) * ε ^ 2) /
        (2 * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)))))) := by
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin L, U p N (σ j) ω
  let a : ℝ := (L : ℝ) * ε * (N : ℝ)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha_pos : 0 < a := by positivity
  have hsub : {ω | ∀ j : Fin L, σ j ∈ extremeNegSet N (U p N · ω) ε} ⊆ {ω | S ω ≤ -a} := by
    intro ω hω
    change ∑ j : Fin L, U p N (σ j) ω ≤ -((L : ℝ) * ε * (N : ℝ))
    calc ∑ j : Fin L, U p N (σ j) ω
        ≤ ∑ _j : Fin L, (-ε * (N : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ (mem_extremeNegSet_iff.mp (hω j)).le
      _ = (L : ℝ) * (-ε * (N : ℝ)) := by simp
      _ = -((L : ℝ) * ε * (N : ℝ)) := by ring
  let V : ℝ := ∫ ω, (S ω) ^ 2 ∂P
  have hV_nonneg : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hV_nonneg with hV_zero | hV_pos
  · have hmem2 : MemLp S 2 P :=
      memLp_sum_of_mem Finset.univ fun j _ ↦
        ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval (σ j)).memLp_two
    have hint_sq : Integrable (fun ω ↦ (S ω) ^ 2) P := hmem2.integrable_sq
    have hae_sq : (fun ω ↦ (S ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_sq).mp hV_zero.symm
    have hae_S : S =ᵐ[P] 0 := by
      filter_upwards [hae_sq] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hnull_set : P {ω | S ω ≠ 0} = 0 := ae_iff.mp hae_S
    have hsub_ne : {ω | S ω ≤ -a} ⊆ {ω | S ω ≠ 0} := fun ω hω h0 ↦ by
      change S ω ≤ -a at hω
      linarith
    have hreal_zero : P.real {ω | S ω ≤ -a} = 0 := by
      rw [Measure.real, measure_mono_null hsub_ne hnull_set, ENNReal.toReal_zero]
    calc P.real {ω | ∀ j : Fin L, σ j ∈ extremeNegSet N (U p N · ω) ε}
        ≤ P.real {ω | S ω ≤ -a} := measureReal_mono hsub (measure_ne_top P _)
      _ = 0 := hreal_zero
      _ ≤ Real.exp _ := (Real.exp_pos _).le
  · let V_max : ℝ :=
      (L : ℝ) * (N : ℝ) * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η))
    have hV_le : V ≤ V_max :=
      integral_sum_sq_pSpin_le hU hp hN hL hr0 hr1 hLr hη hc σ hsteps hsep
    have hbase_nonneg : 0 ≤ 1 - 2 * r / 3 := by linarith
    have hLm1_nonneg : 0 ≤ (L : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
    have hdenom_pos : 0 < 2 * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)) := by
      have : 0 ≤ ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η) := by positivity
      linarith
    have hV_max_pos : 0 < V_max := by
      dsimp [V_max]
      positivity
    have hquot_le : -a ^ 2 / (2 * V) ≤ -a ^ 2 / (2 * V_max) := by
      have hdiv : a ^ 2 / (2 * V_max) ≤ a ^ 2 / (2 * V) :=
        div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
      rw [neg_div, neg_div]
      linarith
    have hquot_eq : -a ^ 2 / (2 * V_max) =
        -((N : ℝ) * (((L : ℝ) * ε ^ 2) /
          (2 * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η))))) := by
      dsimp [a, V_max]
      have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hd_ne : 2 * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)) ≠ 0 :=
        hdenom_pos.ne'
      field_simp [hL_ne, hN_ne, hd_ne]
    have hGP_path : IsGaussianProcess (fun j : Fin L ↦ U p N (σ j)) P := by
      refine ⟨fun I ↦ ?_⟩
      let proj : (∀ _ : I.image σ, ℝ) →L[ℝ] (∀ _ : I, ℝ) :=
        { toLinearMap :=
            { toFun := fun y j ↦ y ⟨σ j.1, Finset.mem_image_of_mem σ j.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          cont := continuous_pi fun j ↦ continuous_apply _ }
      have hcomp : (fun ω ↦ I.restrict (fun j : Fin L ↦ U p N (σ j) ω)) =
          proj ∘ (fun ω ↦ (I.image σ).restrict (U p N · ω)) := rfl
      rw [hcomp]
      exact ((hU.isGaussianProcess p hp N hN).hasGaussianLaw (I.image σ)).map proj
    have htail : P.real {ω | S ω ≤ -a} ≤ Real.exp (-a ^ 2 / (2 * V)) :=
      isGaussianProcess_sum_tail_le hGP_path
        (fun j ↦ hU.mean_zero p hp N hN (σ j)) Finset.univ hV_pos ha_pos.le
    calc P.real {ω | ∀ j : Fin L, σ j ∈ extremeNegSet N (U p N · ω) ε}
        ≤ P.real {ω | S ω ≤ -a} := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ Real.exp (-a ^ 2 / (2 * V)) := htail
      _ ≤ Real.exp (-a ^ 2 / (2 * V_max)) := Real.exp_le_exp.mpr hquot_le
      _ = Real.exp (-((N : ℝ) * (((L : ℝ) * ε ^ 2) /
            (2 * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)))))) := by rw [hquot_eq]

private lemma measureReal_biUnion_finset_le_sum {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset α) (A : α → Set Ω) :
    P.real (⋃ x ∈ s, A x) ≤ ∑ x ∈ s, P.real (A x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hunion : (⋃ x ∈ insert a s, A x) = A a ∪ ⋃ x ∈ s, A x := by
      ext ω
      simp [Finset.mem_insert]
    rw [hunion, Finset.sum_insert ha]
    exact (measureReal_union_le (A a) _).trans (add_le_add_right ih _)

/-! ### 2. Main Union Bound and Cluster Diameter Probability Bound -/

/-- Union bound over well-separated paths of extreme negative energy configurations: the
probability that there exists a sequence $\sigma^0, \dots, \sigma^{L-1} \in \mathcal{L}_\varepsilon$
with consecutive Hamming steps $\le N r$ and pairwise separation $\ge N r / 3$ is exponentially
bounded in $N$ in terms of the binary entropy $H(r)$ and the separated-path covariance bound. -/
theorem prob_exists_separated_extremeNeg_path_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N L : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (hL : 2 ≤ L)
    {r ε η : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (hLr : (L : ℝ) * r ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (hc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |c p N x - x ^ p| ≤ η) :
    P.real {ω | ∃ σ : Fin L → SpinConfig N,
      (∀ j : Fin L, σ j ∈ extremeNegSet N (U p N · ω) ε) ∧
      (∀ j : Fin (L - 1),
        (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
          (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r) ∧
      (∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ))} ≤
      Real.exp ((N : ℝ) * (Real.log 2 +
        (L : ℝ) * ProbabilityTheory.ConfigurationModel.binaryEntropy r -
        ((L : ℝ) * ε ^ 2) / (2 * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η))))) := by
  let validPaths : Finset (Fin L → SpinConfig N) :=
    Finset.univ.filter fun σ : Fin L → SpinConfig N ↦
      (∀ j : Fin (L - 1),
        (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
          (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r) ∧
      (∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ))
  let pathEvent : (Fin L → SpinConfig N) → Set Ω := fun σ ↦
    {ω | ∀ j : Fin L, σ j ∈ extremeNegSet N (U p N · ω) ε}
  let rateLoss : ℝ :=
    ((L : ℝ) * ε ^ 2) / (2 * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)))
  have hsub : {ω | ∃ σ : Fin L → SpinConfig N,
      (∀ j : Fin L, σ j ∈ extremeNegSet N (U p N · ω) ε) ∧
      (∀ j : Fin (L - 1),
        (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L))))
          (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L)))) : ℝ) ≤ (N : ℝ) * r) ∧
      (∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ))} ⊆
      ⋃ σ ∈ validPaths, pathEvent σ := by
    intro ω ⟨σ, hmem, hsteps, hsep⟩
    rw [Set.mem_iUnion₂]
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsteps, hsep⟩, hmem⟩
  have hterm_le : ∀ σ ∈ validPaths, P.real (pathEvent σ) ≤ Real.exp (-((N : ℝ) * rateLoss)) := by
    intro σ hσ
    obtain ⟨hsteps, hsep⟩ := (Finset.mem_filter.mp hσ).2
    exact prob_all_extremeNeg_le hU hp hN hL hr0 hr1 hLr hε hη hc σ hsteps hsep
  calc P.real _
      ≤ P.real (⋃ σ ∈ validPaths, pathEvent σ) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ σ ∈ validPaths, P.real (pathEvent σ) := measureReal_biUnion_finset_le_sum validPaths _
    _ ≤ ∑ _σ ∈ validPaths, Real.exp (-((N : ℝ) * rateLoss)) := Finset.sum_le_sum hterm_le
    _ = (validPaths.card : ℝ) * Real.exp (-((N : ℝ) * rateLoss)) := by simp
    _ ≤ Real.exp ((N : ℝ) * (Real.log 2 + (L : ℝ) * binaryEntropy r)) *
          Real.exp (-((N : ℝ) * rateLoss)) :=
        mul_le_mul_of_nonneg_right (card_separatedStepPaths_le hN hL hr0 hr1) (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * (Real.log 2 + (L : ℝ) * binaryEntropy r - rateLoss)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- For any $\varepsilon > 0$, there exist scale sequences $r_p \in (0, 1/2)$, $L_p \ge 2$, and
rates $c_p > 0$ with $L_p r_p \to 0$ as $p \to \infty$ such that for all sufficiently large $p$
and $N$, the probability that any maximal $r_p$-connected component of $\mathcal{L}_\varepsilon^+$
has Hamming diameter exceeding $N r_p L_p$ is bounded by $\exp(-N c_p)$. -/
theorem exists_cluster_scale_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P₀ : ℕ) (r : ℕ → ℝ) (L : ℕ → ℕ) (c_rate : ℕ → ℝ),
      Filter.Tendsto (fun p ↦ (L p : ℝ) * r p) Filter.atTop (nhds 0) ∧
      ∀ p : ℕ, P₀ ≤ p →
        0 < r p ∧ r p < 1 / 2 ∧ 2 ≤ L p ∧ 0 < c_rate p ∧ (L p : ℝ) * r p < 1 / 2 ∧
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ((r p) * (L p : ℝ))⁻¹ < (N : ℝ) ∧
          P.real {ω | ∃ C ∈ maximalRConnectedComponents (extremeNegNbhd N (U p N · ω) ε) (r p),
            ∃ τ₀ ∈ C, ∃ τ₁ ∈ C, (N : ℝ) * r p * (L p : ℝ) < (hammingDist τ₀ τ₁ : ℝ)} ≤
            Real.exp (-(N : ℝ) * c_rate p) := by
  obtain ⟨P₀', r, L, c_rate, hLr_tendsto, hparams⟩ := exists_cluster_scale_params hε
  have hev_half : ∀ᶠ p in Filter.atTop, (L p : ℝ) * r p < 1 / 2 :=
    hLr_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_atTop] at hev_half
  obtain ⟨P₁, hP₁⟩ := hev_half
  refine ⟨max P₀' P₁ + 2, r, L, c_rate, hLr_tendsto, fun p hp ↦ ?_⟩
  have hp2 : 2 ≤ p := by omega
  obtain ⟨hr0, hr1, hL2, hc_pos, hrate_le⟩ := hparams p (by omega)
  have hLr_lt : (L p : ℝ) * r p < 1 / 2 := hP₁ p (by omega)
  refine ⟨hr0, hr1, hL2, hc_pos, hLr_lt, ?_⟩
  have hL_pos : (0 : ℝ) < L p := by exact_mod_cast (by omega : 0 < L p)
  let η : ℝ := (L p : ℝ)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr hL_pos
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hU.tendstoUniformlyOn p hp2) η hη_pos
  rw [Filter.eventually_atTop] at hunif
  obtain ⟨N_unif, hN_unif⟩ := hunif
  let N_step : ℕ := Nat.ceil (12 / r p)
  let N_inv : ℕ := Nat.floor ((r p * (L p : ℝ))⁻¹) + 1
  refine ⟨max 1 (max N_step (max N_inv N_unif)), by omega, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : 12 ≤ (N : ℝ) * r p := by
    have hceil : 12 / r p ≤ (N : ℝ) :=
      (Nat.le_ceil (12 / r p)).trans (Nat.cast_le.mpr (by omega : N_step ≤ N))
    exact (div_le_iff₀ hr0).mp hceil
  have hinv_lt : (r p * (L p : ℝ))⁻¹ < (N : ℝ) := by
    have hfl : (r p * (L p : ℝ))⁻¹ < (N_inv : ℝ) := by
      dsimp [N_inv]
      push_cast
      exact Nat.lt_floor_add_one ((r p * (L p : ℝ))⁻¹)
    exact hfl.trans_le (Nat.cast_le.mpr (by omega : N_inv ≤ N))
  refine ⟨hinv_lt, ?_⟩
  have hc_close : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |c p N x - x ^ p| ≤ η := by
    intro x hx
    rw [← Real.dist_eq, dist_comm]
    exact (hN_unif N (by omega) x hx).le
  have hsub_bad :
      {ω | ∃ C ∈ maximalRConnectedComponents (extremeNegNbhd N (U p N · ω) ε) (r p),
        ∃ τ₀ ∈ C, ∃ τ₁ ∈ C, (N : ℝ) * r p * (L p : ℝ) < (hammingDist τ₀ τ₁ : ℝ)} ⊆
      {ω | ∃ σ : Fin (L p) → SpinConfig N,
        (∀ j : Fin (L p), σ j ∈ extremeNegSet N (U p N · ω) ε) ∧
        (∀ j : Fin (L p - 1),
          (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel (by omega : 1 ≤ L p))))
            (σ (j.succ.cast (Nat.sub_add_cancel (by omega : 1 ≤ L p)))) : ℝ) ≤ (N : ℝ) * r p) ∧
        (∀ j k : Fin (L p), j ≠ k → (N : ℝ) * r p / 3 ≤ (hammingDist (σ j) (σ k) : ℝ))} := by
    intro ω ⟨C, hC, hdiam⟩
    exact exists_separated_extremeNeg_path (by omega : 1 ≤ L p) hr0 hNr hC hdiam
  have hunion_bound := prob_exists_separated_extremeNeg_path_le hU hp2 hN1 hL2 hr0 hr1
    (by linarith) hε hη_pos.le hc_close
  let δ : ℝ := (1 - 2 * r p / 3) ^ p
  have hδ_nonneg : 0 ≤ δ := pow_nonneg (by linarith) p
  let D : ℝ := 2 * ((1 + η) + ((L p : ℝ) - 1) * (δ + η))
  let D₀ : ℝ := 4 * (1 + (L p : ℝ) * δ)
  have hD_pos : 0 < D := by
    have : 0 ≤ ((L p : ℝ) - 1) * (δ + η) := by
      have : 0 ≤ (L p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (L p : ℝ) by exact_mod_cast hL2]
      positivity
    dsimp [D]
    linarith
  have hD_le : D ≤ D₀ := by
    have hLη : (L p : ℝ) * η = 1 := mul_inv_cancel₀ hL_pos.ne'
    have hD_eq : D = 4 + 2 * ((L p : ℝ) - 1) * δ := by
      dsimp [D]
      calc 2 * ((1 + η) + ((L p : ℝ) - 1) * (δ + η))
          = 2 + 2 * ((L p : ℝ) * η) + 2 * ((L p : ℝ) - 1) * δ := by ring
        _ = 4 + 2 * ((L p : ℝ) - 1) * δ := by rw [hLη]; ring
    dsimp [D₀]
    rw [hD_eq]
    nlinarith
  have hfrac_ge : ((L p : ℝ) * ε ^ 2) / D₀ ≤ ((L p : ℝ) * ε ^ 2) / D :=
    div_le_div_of_nonneg_left (by positivity) hD_pos hD_le
  have hexp_mon :
      (N : ℝ) * (Real.log 2 + (L p : ℝ) * binaryEntropy (r p) - ((L p : ℝ) * ε ^ 2) / D) ≤
        -(N : ℝ) * c_rate p := by
    have hbr : Real.log 2 + (L p : ℝ) * binaryEntropy (r p) - ((L p : ℝ) * ε ^ 2) / D ≤
        -c_rate p := by
      dsimp [D₀, δ] at hfrac_ge
      linarith
    calc (N : ℝ) * (Real.log 2 + (L p : ℝ) * binaryEntropy (r p) - ((L p : ℝ) * ε ^ 2) / D)
        ≤ (N : ℝ) * (-c_rate p) := mul_le_mul_of_nonneg_left hbr hN_pos.le
      _ = -(N : ℝ) * c_rate p := by ring
  calc P.real {ω | ∃ C ∈ maximalRConnectedComponents (extremeNegNbhd N (U p N · ω) ε) (r p),
          ∃ τ₀ ∈ C, ∃ τ₁ ∈ C, (N : ℝ) * r p * (L p : ℝ) < (hammingDist τ₀ τ₁ : ℝ)}
      ≤ P.real _ := measureReal_mono hsub_bad (measure_ne_top P _)
    _ ≤ Real.exp ((N : ℝ) * (Real.log 2 + (L p : ℝ) * binaryEntropy (r p) -
          ((L p : ℝ) * ε ^ 2) / D)) := hunion_bound
    _ ≤ Real.exp (-(N : ℝ) * c_rate p) := Real.exp_le_exp.mpr hexp_mon

end

end Papers.arxiv_2505_02458
