module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2508_03826.TolerantL1Bins
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Sublinear `O(k / (ε² log k))` Tolerant `ℓ₁` Identity Testing on Finite Domains

Formalization of the Valiant–Valiant / Jiao–Han–Weissman Poissonized Chebyshev–Jackson
polynomial-approximation estimator for tolerant `ℓ₁` identity testing on any finite domain `α`
of size `k = |α|`:

- `Papers.arxiv_2508_03826.valiantSamples`: sample budget `O(k / ((ε₂ - ε₁)² log k))`
  (`valiantSamples_le`).
- `Papers.arxiv_2508_03826.valiantL1Tester`: finite-domain `(ε₁, ε₂)`-tolerant `ℓ₁` identity
  tester combining sample-splitting Poissonization (`TolerantL1Poisson`), weighted
  Chebyshev–Jackson approximation (`TolerantL1Jackson`), and per-bin moment/tail analysis
  (`TolerantL1Moments`, `TolerantL1Tails`, `TolerantL1SmallBin`, `TolerantL1Bins`).
- `Papers.arxiv_2508_03826.valiantL1Tester_tolerant`: unconditional correctness at confidence
  `4 / 5 = 0.8` for every `ε₁ < ε₂`.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal Polynomial
open Cslib.DistributionTesting Cslib.Probability.PMF Filter

public section

section ValiantTolerantTesterDefs

/-- Sample count per Poissonized half for a domain of size `k` and tolerance gap `(ε₁, ε₂)`.
For `0 < ε₁ < ε₂ ≤ 2` and `2 ^ 150 ≤ k`, this equals `⌈2 λ⌉ + 1` where
`λ = 10 ^ 16 * k / ((ε₂ - ε₁) ^ 2 * log k)`. -/
noncomputable def valiantBlockSamples (k : ℕ) (ε₁ ε₂ : ℝ) : ℕ :=
  if ε₁ ≤ 0 ∨ 2 < ε₂ ∨ ε₂ ≤ ε₁ then 0
  else if k < 2 ^ 150 then
    Nat.ceil ((20 : ℝ) * (k : ℝ) / (ε₂ - ε₁) ^ 2) + 1
  else
    Nat.ceil ((2 : ℝ) * ((10 ^ 16 : ℝ) * (k : ℝ) / ((ε₂ - ε₁) ^ 2 * Real.log (k : ℝ)))) + 1

/-- Total sample count `2 * valiantBlockSamples |α| ε₁ ε₂ = O(k / ((ε₂ - ε₁)² log k))`. -/
noncomputable def valiantSamples (α : Type*) [Fintype α] (ε₁ ε₂ : ℝ) : ℕ :=
  2 * valiantBlockSamples (Fintype.card α) ε₁ ε₂

/-- Core sublinear Poissonized tolerant `ℓ₁` tester on `Fin k` using sample splitting into two
independent `N₀ = valiantBlockSamples k ε₁ ε₂` blocks. -/
noncomputable def valiantCoreFinTester (k : ℕ) (q : PMF (Fin k)) (ε₁ ε₂ : ℝ) :
    (Fin (2 * valiantBlockSamples k ε₁ ε₂) → Fin k) → PMF Bool :=
  let N₀ := valiantBlockSamples k ε₁ ε₂
  let η := ε₂ - ε₁
  let lam := (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ))
  let h0 : 0 ≤ lam := by positivity
  let m := Nat.floor (Real.log (k : ℝ) / 100)
  let Δ₀ := (14400 : ℝ) * Real.log (k : ℝ) / lam
  fun x ↦
    (poissonCounts N₀ lam h0 fun i : Fin N₀ ↦ x ⟨i.1, by omega⟩).bind fun o₁ ↦
      (poissonCounts N₀ lam h0 fun i : Fin N₀ ↦ x ⟨N₀ + i.1, by omega⟩).map fun o₂ ↦
        match o₁, o₂ with
        | some c₁, some c₂ =>
            decide ((∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) ≤
              (ε₁ + ε₂) / 2)
        | _, _ => false

/-- Sublinear `O(k / ((ε₂ - ε₁)² log k))` tolerant `ℓ₁` identity tester on any finite domain `α`.
Uses trivial rejection when `ε₁ ≤ 0` (completeness vacuous), trivial acceptance when `2 < ε₂`
(soundness vacuous), `empL1Tester` for small domains `|α| < 2 ^ 150`, and `valiantCoreFinTester`
via `Fintype.equivFin α` for `2 ^ 150 ≤ |α|`. -/
noncomputable def valiantL1Tester {α : Type*} [Fintype α] [DecidableEq α]
    (q : PMF α) (ε₁ ε₂ : ℝ) : (Fin (valiantSamples α ε₁ ε₂) → α) → PMF Bool :=
  if ε₁ ≤ 0 ∨ ε₂ ≤ ε₁ then
    fun _ ↦ PMF.pure false
  else if 2 < ε₂ then
    fun _ ↦ PMF.pure true
  else if Fintype.card α < 2 ^ 150 then
    empL1Tester q (valiantSamples α ε₁ ε₂) ((ε₁ + ε₂) / 2)
  else
    fun x ↦
      valiantCoreFinTester (Fintype.card α) (q.map (Fintype.equivFin α)) ε₁ ε₂
        fun i ↦ Fintype.equivFin α (x i)

end ValiantTolerantTesterDefs

section CouplingAndChebyshevProofs

private def splitBlockFin (N₀ k : ℕ) :
    (Fin (2 * N₀) → Fin k) ≃ (Fin N₀ → Fin k) × (Fin N₀ → Fin k) where
  toFun x := (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨N₀ + i.1, by omega⟩)
  invFun yz t := if ht : t.1 < N₀ then yz.1 ⟨t.1, ht⟩ else yz.2 ⟨t.1 - N₀, by omega⟩
  left_inv x := by
    ext t
    by_cases ht : t.1 < N₀
    · simp [ht]
    · simp only [ht, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp [Nat.add_sub_cancel' (not_lt.mp ht)])
  right_inv yz := by
    ext i
    · simp [i.2]
    · have hnot : ¬ N₀ + i.1 < N₀ := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)

private theorem iid_two_mul_eq_bind {k N₀ : ℕ} (p : PMF (Fin k)) :
    iid p (2 * N₀) =
      (iid p N₀).bind fun a ↦ (iid p N₀).map fun b ↦ (splitBlockFin N₀ k).symm (a, b) := by
  ext x
  rw [PMF.bind_apply]
  have hinner : ∀ a : Fin N₀ → Fin k,
      ((iid p N₀).map fun b ↦ (splitBlockFin N₀ k).symm (a, b)) x =
        if a = (splitBlockFin N₀ k x).1 then iid p N₀ (splitBlockFin N₀ k x).2 else 0 := by
    intro a
    rw [PMF.map_apply]
    by_cases ha : a = (splitBlockFin N₀ k x).1
    · subst ha
      rw [tsum_eq_single (splitBlockFin N₀ k x).2]
      · simp
      · intro b hb
        have hne : x ≠ (splitBlockFin N₀ k).symm ((splitBlockFin N₀ k x).1, b) := by
          intro h
          have := congrArg (fun y ↦ (splitBlockFin N₀ k y).2) h
          simp only [Equiv.apply_symm_apply] at this
          exact hb this.symm
        simp [hne]
    · rw [tsum_eq_zero_iff.mpr]
      · simp [ha]
      · intro b
        have hne : x ≠ (splitBlockFin N₀ k).symm (a, b) := by
          intro h
          have := congrArg (fun y ↦ (splitBlockFin N₀ k y).1) h
          simp only [Equiv.apply_symm_apply] at this
          exact ha this.symm
        simp [hne]
  simp_rw [hinner]
  rw [tsum_eq_single (splitBlockFin N₀ k x).1]
  · simp only [↓reduceIte, iid_apply]
    let eIdx : Fin N₀ ⊕ Fin N₀ ≃ Fin (2 * N₀) :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨N₀ + i.1, by omega⟩)
        invFun := fun t ↦ if ht : t.1 < N₀ then Sum.inl ⟨t.1, ht⟩ else Sum.inr ⟨t.1 - N₀, by omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl i => simp [i.2]
          | inr i =>
            have hnot : ¬ N₀ + i.1 < N₀ := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
            exact Fin.ext (by simp)
        right_inv := fun t ↦ by
          by_cases ht : t.1 < N₀
          · simp [ht]
          · simp only [ht, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by simp [Nat.add_sub_cancel' (not_lt.mp ht)]) }
    rw [← Fintype.prod_equiv eIdx (fun s ↦ p (x (eIdx s))) (fun t ↦ p (x t)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    rfl
  · intro a ha; simp [ha]

private theorem ennreal_tsum_option {β : Type*} (f : Option β → ℝ≥0∞) :
    (∑' o : Option β, f o) = f none + ∑' x : β, f (some x) := by
  let e : Unit ⊕ β ≃ Option β :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := Option.elim' (Sum.inl ()) Sum.inr
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }
  rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp [e, tsum_fintype]

private theorem valiantCore_bind_eq {k N₀ : ℕ} (lam : ℝ) (h0 : 0 ≤ lam) (p : PMF (Fin k))
    (f : Option (Fin k → ℕ) → Option (Fin k → ℕ) → Bool) :
    (iid p (2 * N₀)).bind (fun x ↦
      (poissonCounts N₀ lam h0 (splitBlockFin N₀ k x).1).bind fun o₁ ↦
        (poissonCounts N₀ lam h0 (splitBlockFin N₀ k x).2).map fun o₂ ↦ f o₁ o₂) =
      ((iid p N₀).bind (poissonCounts N₀ lam h0)).bind fun o₁ ↦
        ((iid p N₀).bind (poissonCounts N₀ lam h0)).map fun o₂ ↦ f o₁ o₂ := by
  rw [iid_two_mul_eq_bind, PMF.bind_bind]
  have hstep1 : (fun a : Fin N₀ → Fin k ↦
      ((iid p N₀).map fun b ↦ (splitBlockFin N₀ k).symm (a, b)).bind fun x ↦
        (poissonCounts N₀ lam h0 (splitBlockFin N₀ k x).1).bind fun o₁ ↦
          (poissonCounts N₀ lam h0 (splitBlockFin N₀ k x).2).map fun o₂ ↦ f o₁ o₂) =
      fun a ↦ (poissonCounts N₀ lam h0 a).bind fun o₁ ↦
        ((iid p N₀).bind (poissonCounts N₀ lam h0)).map fun o₂ ↦ f o₁ o₂ := by
    funext a
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    have hsimp : (fun b : Fin N₀ → Fin k ↦
        (poissonCounts N₀ lam h0 (splitBlockFin N₀ k ((splitBlockFin N₀ k).symm (a, b))).1).bind
          fun o₁ ↦
          (poissonCounts N₀ lam h0 (splitBlockFin N₀ k ((splitBlockFin N₀ k).symm (a, b))).2).map
            fun o₂ ↦ f o₁ o₂) =
        fun b ↦ (poissonCounts N₀ lam h0 a).bind fun o₁ ↦
          (poissonCounts N₀ lam h0 b).map fun o₂ ↦ f o₁ o₂ := by
      ext b; simp only [Equiv.apply_symm_apply]
    rw [hsimp, PMF.bind_comm]
    refine congrArg (PMF.bind (poissonCounts N₀ lam h0 a)) (funext fun o₁ ↦ ?_)
    exact (PMF.map_bind _ _ _).symm
  rw [hstep1, ← PMF.bind_bind]

private theorem piFin_indicator_tsum_le {k : ℕ} (P : Fin k → PMF ℕ)
    (pred₁ pred₂ : (Fin k → ℕ) → (Fin k → ℕ) → Prop)
    [DecidableRel pred₁] [DecidableRel pred₂]
    (himp : ∀ c₁ c₂, pred₁ c₁ c₂ → pred₂ c₁ c₂) :
    (∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
      (if pred₁ c₁ c₂ then (1 : ℝ) else 0) * (piFin P c₁).toReal * (piFin P c₂).toReal) ≤
    ∑' p_pair : (Fin k → ℕ) × (Fin k → ℕ),
      (if pred₂ p_pair.1 p_pair.2 then (1 : ℝ) else 0) *
        (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal := by
  have hpi_s : Summable (fun c : Fin k → ℕ ↦ (piFin P c).toReal) :=
    ENNReal.summable_toReal (by rw [(piFin P).tsum_coe]; exact ENNReal.one_ne_top)
  have hprod_pi : Summable (fun p_pair : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal) :=
    hpi_s.mul_of_nonneg hpi_s (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
  have hdom1 : Summable (fun p_pair : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (if pred₁ p_pair.1 p_pair.2 then (1 : ℝ) else 0) *
        (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨c₁, c₂⟩ ↦ ?_) hprod_pi
    by_cases h1 : pred₁ c₁ c₂
    · simp only [h1, ↓reduceIte, one_mul, le_refl]
    · simp only [h1, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hdom2 : Summable (fun p_pair : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (if pred₂ p_pair.1 p_pair.2 then (1 : ℝ) else 0) *
        (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨c₁, c₂⟩ ↦ ?_) hprod_pi
    by_cases h2 : pred₂ c₁ c₂
    · simp only [h2, ↓reduceIte, one_mul, le_refl]
    · simp only [h2, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [← Summable.tsum_prod hdom1]
  refine hdom1.tsum_le_tsum (fun ⟨c₁, c₂⟩ ↦ ?_) hdom2
  by_cases h1 : pred₁ c₁ c₂
  · simp only [h1, himp c₁ c₂ h1, ↓reduceIte, one_mul, le_refl]
  · simp only [h1, ↓reduceIte, zero_mul]
    exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg

private theorem valiantCoreFinTester_chebyshev {k : ℕ} (hk : 2 ^ 150 ≤ k) (p q : PMF (Fin k))
    {ε₁ ε₂ : ℝ} (hgap : ε₁ < ε₂) (hη2 : ε₂ - ε₁ ≤ 2) :
    let η : ℝ := ε₂ - ε₁
    let lam : ℝ := (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ))
    let m : ℕ := Nat.floor (Real.log (k : ℝ) / 100)
    let Δ₀ : ℝ := (14400 : ℝ) * Real.log (k : ℝ) / lam
    let P : Fin k → PMF ℕ :=
      fun i ↦ poissonPMF (lam * (p i).toReal) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    let S : (Fin k → ℕ) → (Fin k → ℕ) → ℝ :=
      fun c₁ c₂ ↦ ∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)
    let μ_tot : ℝ := ∑ i : Fin k, ∑' y : ℕ, ∑' z : ℕ,
      binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal
    abs (μ_tot - 2 * dist p q) ≤ (3 / 100 : ℝ) * η ∧
    (∑' p_pair : (Fin k → ℕ) × (Fin k → ℕ),
      (if η / 4 ≤ |S p_pair.1 p_pair.2 - μ_tot| then (1 : ℝ) else 0) *
        (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal) ≤ 48 / 1000 := by
  intro η lam m Δ₀ P S μ_tot
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have h103 := log_ge_103_of_ge_pow150 hk
  have hη : 0 < η := sub_pos.mpr hgap
  have hlam : 0 < lam := by positivity
  have hΔ0 : 0 ≤ Δ₀ := by positivity
  let μ_i : Fin k → ℝ := fun i ↦ ∑' y : ℕ, ∑' z : ℕ,
    binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal
  let v_i : Fin k → ℝ := fun i ↦
    (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + (p i).toReal + (q i).toReal)
  have hbin : ∀ i : Fin k,
      abs (μ_i i - |(p i).toReal - (q i).toReal|) ≤
        (1 / 100 : ℝ) * η * ((q i).toReal + (k : ℝ)⁻¹ + (p i).toReal) ∧
      (∑' y : ℕ, ∑' z : ℕ,
        (binEst k m lam Δ₀ (q i).toReal y z - μ_i i) ^ 2 * (P i y).toReal * (P i z).toReal) ≤
        v_i i := fun i ↦ by
    have hp0 : 0 ≤ (p i).toReal := ENNReal.toReal_nonneg
    have hp1 : (p i).toReal ≤ 1 := by
      simpa using (ENNReal.toReal_le_toReal (p.apply_ne_top i) ENNReal.one_ne_top).mpr
        (PMF.coe_le_one p i)
    have hq0 : 0 ≤ (q i).toReal := ENNReal.toReal_nonneg
    have hq1 : (q i).toReal ≤ 1 := by
      simpa using (ENNReal.toReal_le_toReal (q.apply_ne_top i) ENNReal.one_ne_top).mpr
        (PMF.coe_le_one q i)
    exact binEst_moments hk hη hη2 rfl rfl rfl hp0 hp1 hq0 hq1
  have hdist_eq : 2 * dist p q = ∑ i : Fin k, |(p i).toReal - (q i).toReal| := by
    rw [Cslib.Probability.PMF.dist_eq]; ring
  have hsum_kinv : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne']
  have hbias : abs (μ_tot - 2 * dist p q) ≤ (3 / 100 : ℝ) * η := by
    rw [hdist_eq]
    calc abs (μ_tot - ∑ i : Fin k, |(p i).toReal - (q i).toReal|)
        = |∑ i : Fin k, (μ_i i - |(p i).toReal - (q i).toReal|)| := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin k, abs (μ_i i - |(p i).toReal - (q i).toReal|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, (1 / 100 : ℝ) * η * ((q i).toReal + (k : ℝ)⁻¹ + (p i).toReal) :=
          Finset.sum_le_sum fun i _ ↦ (hbin i).1
      _ = (1 / 100 : ℝ) * η *
            ((∑ i : Fin k, (q i).toReal) + (∑ _i : Fin k, (k : ℝ)⁻¹) +
              (∑ i : Fin k, (p i).toReal)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (1 / 100 : ℝ) * η * (1 + 1 + 1) := by
          rw [sum_toReal_pmf q, hsum_kinv, sum_toReal_pmf p]
      _ = (3 / 100 : ℝ) * η := by ring
  refine ⟨hbias, ?_⟩
  let g : Fin k → ℕ → ℕ → ℝ := fun i y z ↦ binEst k m lam Δ₀ (q i).toReal y z - μ_i i
  let C₀ : Fin k → ℝ := fun i ↦
    max ((k : ℝ) * Δ₀) ((k : ℝ) * (60 * Real.sqrt ((q i).toReal * Real.log (k : ℝ) / lam))) +
      (q i).toReal + |μ_i i|
  let C₁ : Fin k → ℝ := fun _ ↦ lam⁻¹
  have hbound : ∀ i y z, |g i y z| ≤ C₀ i + C₁ i * (z : ℝ) := fun i y z ↦ by
    have hbl := binEst_linear_bound k m hlam hΔ0 (q₀ := (q i).toReal) ENNReal.toReal_nonneg
      hk_pos.le (by linarith) y z
    have htri : |binEst k m lam Δ₀ (q i).toReal y z - μ_i i| ≤
        |binEst k m lam Δ₀ (q i).toReal y z| + |μ_i i| := abs_sub _ _
    dsimp only [g, C₀, C₁]
    linarith
  have hpow0 : ∀ i, Summable (fun z : ℕ ↦ (P i z).toReal) := fun i ↦ by
    simpa [P] using poissonPMF_summable_pow (lam * (p i).toReal)
      (mul_nonneg hlam.le ENNReal.toReal_nonneg) 0
  have hpow1 : ∀ i, Summable (fun z : ℕ ↦ (z : ℝ) * (P i z).toReal) := fun i ↦ by
    simpa [P] using poissonPMF_summable_pow (lam * (p i).toReal)
      (mul_nonneg hlam.le ENNReal.toReal_nonneg) 1
  have hpow2 : ∀ i, Summable (fun z : ℕ ↦ (z : ℝ) ^ 2 * (P i z).toReal) := fun i ↦
    poissonPMF_summable_pow (lam * (p i).toReal) (mul_nonneg hlam.le ENNReal.toReal_nonneg) 2
  have hmean0 : ∀ i : Fin k,
      ∑' y : ℕ, ∑' z : ℕ, g i y z * (P i y).toReal * (P i z).toReal = 0 := fun i ↦ by
    have hg_s : ∀ y, Summable (fun z : ℕ ↦ binEst k m lam Δ₀ (q i).toReal y z * (P i z).toReal) :=
      fun y ↦ by
        have hdom : Summable (fun z : ℕ ↦
            C₀ i * (P i z).toReal + C₁ i * ((z : ℝ) * (P i z).toReal)) :=
          ((hpow0 i).mul_left _).add ((hpow1 i).mul_left _)
        refine Summable.of_norm_bounded hdom fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hbl := binEst_linear_bound k m hlam hΔ0 (q₀ := (q i).toReal) ENNReal.toReal_nonneg
          hk_pos.le (by linarith) y z
        calc |binEst k m lam Δ₀ (q i).toReal y z| * (P i z).toReal
            ≤ (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal := by
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              dsimp only [C₀, C₁]
              linarith [abs_nonneg (μ_i i)]
          _ = C₀ i * (P i z).toReal + C₁ i * ((z : ℝ) * (P i z).toReal) := by ring
    have hcongr1 : (fun y : ℕ ↦ ∑' z : ℕ, g i y z * (P i y).toReal * (P i z).toReal) =
        fun y : ℕ ↦ (∑' z : ℕ, binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal *
          (P i z).toReal) - μ_i i * (P i y).toReal := by
      ext y
      have h1 : (fun z : ℕ ↦ g i y z * (P i y).toReal * (P i z).toReal) =
          fun z : ℕ ↦ binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal -
            (μ_i i * (P i y).toReal) * (P i z).toReal := by
        ext z; dsimp only [g]; ring
      have hP1 : ∑' z : ℕ, (P i z).toReal = 1 :=
        poisson_tsum_one (mul_nonneg hlam.le ENNReal.toReal_nonneg)
      rw [h1, ((hg_s y).mul_right _ |>.congr fun z ↦ by ring).tsum_sub ((hpow0 i).mul_left _),
        tsum_mul_left, hP1, mul_one]
    have houter_s : Summable (fun y : ℕ ↦ ∑' z : ℕ,
        binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal) := by
      have hbound_y : ∀ y : ℕ,
          |∑' z : ℕ, binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal| ≤
            (∑' z : ℕ, (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal) * (P i y).toReal := by
        intro y
        have hnorm_s : Summable (fun z : ℕ ↦
            |binEst k m lam Δ₀ (q i).toReal y z| * (P i y).toReal * (P i z).toReal) := by
          have hdom : Summable (fun z : ℕ ↦
              ((C₀ i + C₁ i * (z : ℝ)) * (P i y).toReal) * (P i z).toReal) := by
            have heq :
                (fun z : ℕ ↦ ((C₀ i + C₁ i * (z : ℝ)) * (P i y).toReal) * (P i z).toReal) =
                fun z : ℕ ↦ (C₀ i * (P i y).toReal) * (P i z).toReal +
                  (C₁ i * (P i y).toReal) * ((z : ℝ) * (P i z).toReal) := by ext z; ring
            rw [heq]; exact ((hpow0 i).mul_left _).add ((hpow1 i).mul_left _)
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) hdom
          have hbl := binEst_linear_bound k m hlam hΔ0 (q₀ := (q i).toReal) ENNReal.toReal_nonneg
            hk_pos.le (by linarith) y z
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
          dsimp only [C₀, C₁]; linarith [abs_nonneg (μ_i i)]
        have hle1 :
            |∑' z : ℕ, binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal| ≤
            ∑' z : ℕ, |binEst k m lam Δ₀ (q i).toReal y z| * (P i y).toReal * (P i z).toReal := by
          calc |∑' z : ℕ, binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal|
              = ‖∑' z : ℕ, binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ∑' z : ℕ, ‖binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal‖ :=
                norm_tsum_le_tsum_norm <| by
                  refine hnorm_s.congr fun z ↦ ?_
                  rw [Real.norm_eq_abs, abs_mul, abs_mul,
                    abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
            _ = ∑' z : ℕ, |binEst k m lam Δ₀ (q i).toReal y z| * (P i y).toReal * (P i z).toReal :=
                tsum_congr fun z ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul,
                    abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
        refine hle1.trans ?_
        have hdom2 : Summable (fun z : ℕ ↦ (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal) := by
          have heq : (fun z : ℕ ↦ (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal) =
              fun z : ℕ ↦ C₀ i * (P i z).toReal + C₁ i * ((z : ℝ) * (P i z).toReal) := by
            ext z; ring
          rw [heq]; exact ((hpow0 i).mul_left _).add ((hpow1 i).mul_left _)
        rw [← tsum_mul_right]
        refine hnorm_s.tsum_le_tsum (fun z ↦ ?_) (hdom2.mul_right _)
        have hbl := binEst_linear_bound k m hlam hΔ0 (q₀ := (q i).toReal) ENNReal.toReal_nonneg
          hk_pos.le (by linarith) y z
        have hle_pt : |binEst k m lam Δ₀ (q i).toReal y z| ≤ C₀ i + C₁ i * (z : ℝ) := by
          dsimp only [C₀, C₁]; linarith [abs_nonneg (μ_i i)]
        calc |binEst k m lam Δ₀ (q i).toReal y z| * (P i y).toReal * (P i z).toReal
            ≤ (C₀ i + C₁ i * (z : ℝ)) * (P i y).toReal * (P i z).toReal := by gcongr
          _ = (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal * (P i y).toReal := by ring
      refine Summable.of_norm_bounded ((hpow0 i).mul_left
        (∑' z : ℕ, (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal)) fun y ↦ ?_
      rw [Real.norm_eq_abs]; exact hbound_y y
    have hP1 : ∑' y : ℕ, (P i y).toReal = 1 :=
      poisson_tsum_one (mul_nonneg hlam.le ENNReal.toReal_nonneg)
    rw [hcongr1, houter_s.tsum_sub ((hpow0 i).mul_left _), tsum_mul_left, hP1, mul_one]
    exact sub_self _
  have hvar := piFin_pair_var_sum_le P g v_i C₀ C₁ hbound hpow0 hpow1 hpow2 hmean0
    (fun i ↦ (hbin i).2)
  have hsum_v : ∑ i : Fin k, v_i i = (3 / 1000 : ℝ) * η ^ 2 := by
    dsimp only [v_i]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_kinv,
      sum_toReal_pmf p, sum_toReal_pmf q]
    ring
  have hvar_tot : (∑' p_pair : (Fin k → ℕ) × (Fin k → ℕ),
      (S p_pair.1 p_pair.2 - μ_tot) ^ 2 * (piFin P p_pair.1).toReal *
        (piFin P p_pair.2).toReal) ≤ (3 / 1000 : ℝ) * η ^ 2 := by
    have hdiff_eq : ∀ c₁ c₂ : Fin k → ℕ,
        S c₁ c₂ - μ_tot = ∑ i : Fin k, g i (c₁ i) (c₂ i) := fun c₁ c₂ ↦ by
      dsimp only [S, μ_tot, g]
      rw [Finset.sum_sub_distrib]
    simpa only [hdiff_eq, hsum_v] using hvar.2
  have hvar_s : Summable (fun p_pair : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (S p_pair.1 p_pair.2 - μ_tot) ^ 2 * (piFin P p_pair.1).toReal *
        (piFin P p_pair.2).toReal) := by
    have hdiff_eq : ∀ c₁ c₂ : Fin k → ℕ,
        S c₁ c₂ - μ_tot = ∑ i : Fin k, g i (c₁ i) (c₂ i) := fun c₁ c₂ ↦ by
      dsimp only [S, μ_tot, g]
      rw [Finset.sum_sub_distrib]
    simpa only [hdiff_eq] using hvar.1
  have hcheb_pt : ∀ c₁ c₂ : Fin k → ℕ,
      (η / 4) ^ 2 * ((if η / 4 ≤ |S c₁ c₂ - μ_tot| then (1 : ℝ) else 0) *
        (piFin P c₁).toReal * (piFin P c₂).toReal) ≤
      (S c₁ c₂ - μ_tot) ^ 2 * (piFin P c₁).toReal * (piFin P c₂).toReal := fun c₁ c₂ ↦ by
    split_ifs with hle
    · rw [one_mul]
      have hsq : (η / 4) ^ 2 ≤ (S c₁ c₂ - μ_tot) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hle 2
        linarith [sq_abs (S c₁ c₂ - μ_tot)]
      calc (η / 4) ^ 2 * ((piFin P c₁).toReal * (piFin P c₂).toReal)
          ≤ (S c₁ c₂ - μ_tot) ^ 2 * ((piFin P c₁).toReal * (piFin P c₂).toReal) :=
            mul_le_mul_of_nonneg_right hsq
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = (S c₁ c₂ - μ_tot) ^ 2 * (piFin P c₁).toReal * (piFin P c₂).toReal := by ring
    · rw [zero_mul, zero_mul, mul_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hpi_s : Summable (fun c : Fin k → ℕ ↦ (piFin P c).toReal) :=
    ENNReal.summable_toReal (by rw [(piFin P).tsum_coe]; exact ENNReal.one_ne_top)
  have hprod_pi : Summable (fun p_pair : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal) :=
    hpi_s.mul_of_nonneg hpi_s (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
  have hdom_ind : Summable (fun p_pair : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (if η / 4 ≤ |S p_pair.1 p_pair.2 - μ_tot| then (1 : ℝ) else 0) *
        (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨c₁, c₂⟩ ↦ ?_) hprod_pi
    by_cases hle : η / 4 ≤ |S c₁ c₂ - μ_tot|
    · simp only [hle, ↓reduceIte, one_mul, le_refl]
    · simp only [hle, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have htsum_cheb : (η / 4) ^ 2 * (∑' p_pair : (Fin k → ℕ) × (Fin k → ℕ),
      (if η / 4 ≤ |S p_pair.1 p_pair.2 - μ_tot| then (1 : ℝ) else 0) *
        (piFin P p_pair.1).toReal * (piFin P p_pair.2).toReal) ≤ (3 / 1000 : ℝ) * η ^ 2 := by
    rw [← tsum_mul_left]
    exact (hdom_ind.mul_left ((η / 4) ^ 2)).tsum_le_tsum (fun ⟨c₁, c₂⟩ ↦ hcheb_pt c₁ c₂)
      hvar_s |>.trans hvar_tot
  have hη_sq_pos : 0 < (η / 4) ^ 2 := by positivity
  have h48 : (3 / 1000 : ℝ) * η ^ 2 / (η / 4) ^ 2 = 48 / 1000 := by
    have := hη.ne'; field_simp; norm_num
  rw [← le_div_iff₀' hη_sq_pos, h48] at htsum_cheb
  exact htsum_cheb

theorem valiantCoreFinTester_tolerant {k : ℕ} (hk : 2 ^ 150 ≤ k) (q : PMF (Fin k))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hgap : ε₁ < ε₂) (hε₂ : ε₂ ≤ 2) :
    (∀ p : PMF (Fin k), 2 * dist p q < ε₁ →
      4 / 5 ≤ acceptProb (valiantCoreFinTester k q ε₁ ε₂) p) ∧
    (∀ p : PMF (Fin k), ε₂ ≤ 2 * dist p q →
      acceptProb (valiantCoreFinTester k q ε₁ ε₂) p ≤ 1 / 5) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have h103 := log_ge_103_of_ge_pow150 hk
  set η : ℝ := ε₂ - ε₁
  have hη : 0 < η := sub_pos.mpr hgap
  have hη2 : η ≤ 2 := by dsimp only [η]; linarith
  set lam : ℝ := (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ))
  have hlam : 0 < lam := by positivity
  set m : ℕ := Nat.floor (Real.log (k : ℝ) / 100)
  set Δ₀ : ℝ := (14400 : ℝ) * Real.log (k : ℝ) / lam
  set N₀ : ℕ := valiantBlockSamples k ε₁ ε₂
  have hN₀_eq : N₀ = Nat.ceil (2 * lam) + 1 := by
    have hnot1 : ¬ (ε₁ ≤ 0 ∨ 2 < ε₂ ∨ ε₂ ≤ ε₁) := by
      push Not; exact ⟨hε₁, hε₂, hgap⟩
    have hnot2 : ¬ k < 2 ^ 150 := not_lt.mpr hk
    dsimp only [N₀, valiantBlockSamples]
    simp only [hnot1, hnot2, ↓reduceIte]
    rfl
  have hN₀_ge : 2 * lam ≤ (N₀ : ℝ) := by
    rw [hN₀_eq]
    have hc : 2 * lam ≤ (Nat.ceil (2 * lam) : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have hlam_lt_N₀ : lam < (N₀ : ℝ) := by linarith
  have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
  have hlam_inv_le : lam⁻¹ ≤ 10 ^ (-16 : ℤ) * η ^ 2 := by
    have heq : lam⁻¹ = 10 ^ (-16 : ℤ) * η ^ 2 * (Real.log (k : ℝ) / (k : ℝ)) := by
      dsimp only [lam]
      have := hk_pos.ne'; have := hη.ne'; have : Real.log (k : ℝ) ≠ 0 := by linarith
      norm_num; field_simp
    calc lam⁻¹ = 10 ^ (-16 : ℤ) * η ^ 2 * (Real.log (k : ℝ) / (k : ℝ)) := heq
      _ ≤ 10 ^ (-16 : ℤ) * η ^ 2 * 1 := by gcongr; exact (div_le_one hk_pos).mpr hlog_le_k
      _ = 10 ^ (-16 : ℤ) * η ^ 2 := mul_one _
  let good : (Fin k → ℕ) → (Fin k → ℕ) → Prop :=
    fun c₁ c₂ ↦ (∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) ≤ (ε₁ + ε₂) / 2
  let decidePred : Option (Fin k → ℕ) → Option (Fin k → ℕ) → Bool
    | some c₁, some c₂ => decide (good c₁ c₂)
    | _, _ => false
  have htester_eq : ∀ p : PMF (Fin k),
      (iid p (2 * N₀)).bind (valiantCoreFinTester k q ε₁ ε₂) =
        ((iid p N₀).bind (poissonCounts N₀ lam hlam.le)).bind fun o₁ ↦
          ((iid p N₀).bind (poissonCounts N₀ lam hlam.le)).map fun o₂ ↦ decidePred o₁ o₂ := by
    intro p
    rw [← valiantCore_bind_eq lam hlam.le p decidePred]
    rfl
  constructor
  · intro p hp
    let μ₁ := (iid p N₀).bind (poissonCounts N₀ lam hlam.le)
    let P : Fin k → PMF ℕ :=
      fun i ↦ poissonPMF (lam * (p i).toReal) (mul_nonneg hlam.le ENNReal.toReal_nonneg)
    have hfalse_le : (((iid p (2 * N₀)).bind (valiantCoreFinTester k q ε₁ ε₂)) false).toReal ≤
        1 / 5 := by
      rw [htester_eq]
      have hfalse_enn : ((μ₁.bind fun o₁ ↦ μ₁.map fun o₂ ↦ decidePred o₁ o₂) false) ≤
          2 * μ₁ none + ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
            (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂) := by
        rw [PMF.bind_apply, ennreal_tsum_option]
        have hnone : μ₁ none * (μ₁.map fun o₂ ↦ decidePred none o₂) false = μ₁ none := by
          have hmap : (μ₁.map fun o₂ ↦ decidePred none o₂) false = 1 := by
            rw [PMF.map_apply]
            have hpt : ∀ a : Option (Fin k → ℕ),
                (@ite ℝ≥0∞ (false = decidePred none a) (Classical.propDecidable _) (μ₁ a) 0) =
                  μ₁ a := fun a ↦ by cases a <;> simp [decidePred]
            rw [tsum_congr hpt, μ₁.tsum_coe]
          rw [hmap, mul_one]
        have hsome : ∑' c₁ : Fin k → ℕ,
            μ₁ (some c₁) * (μ₁.map fun o₂ ↦ decidePred (some c₁) o₂) false ≤
            (∑' c₁ : Fin k → ℕ, μ₁ (some c₁)) * μ₁ none +
              ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
                (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂) := by
          have hterm : ∀ c₁ : Fin k → ℕ,
              μ₁ (some c₁) * (μ₁.map fun o₂ ↦ decidePred (some c₁) o₂) false =
                μ₁ (some c₁) * μ₁ none + ∑' c₂ : Fin k → ℕ,
                  (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (μ₁ (some c₁) * μ₁ (some c₂)) := by
            intro c₁
            rw [PMF.map_apply, ennreal_tsum_option]
            simp only [decidePred, ↓reduceIte, mul_add, ← ENNReal.tsum_mul_left]
            congr 1
            refine tsum_congr fun c₂ ↦ ?_
            by_cases hg : good c₁ c₂ <;> simp [hg]
          simp_rw [hterm]
          rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
            ENNReal.tsum_mul_right]
          refine add_le_add le_rfl (tsum_le_tsum fun c₁ ↦ tsum_le_tsum fun c₂ ↦ ?_)
          by_cases hg : good c₁ c₂
          · simp only [hg, not_true_eq_false, ↓reduceIte, zero_mul, le_refl]
          · simp only [hg, not_false_eq_true, ↓reduceIte, one_mul]
            exact mul_le_mul' (bind_poissonCounts_some_le_piFin N₀ lam hlam.le p c₁)
              (bind_poissonCounts_some_le_piFin N₀ lam hlam.le p c₂)
        have hsum_some : ∑' c₁ : Fin k → ℕ, μ₁ (some c₁) ≤ 1 := by
          calc ∑' c₁ : Fin k → ℕ, μ₁ (some c₁) ≤ μ₁ none + ∑' c₁ : Fin k → ℕ, μ₁ (some c₁) :=
                le_add_self
            _ = ∑' o₁ : Option (Fin k → ℕ), μ₁ o₁ := (ennreal_tsum_option μ₁).symm
            _ = 1 := μ₁.tsum_coe
        calc μ₁ none * (μ₁.map fun o₂ ↦ decidePred none o₂) false +
              ∑' c₁ : Fin k → ℕ, μ₁ (some c₁) * (μ₁.map fun o₂ ↦ decidePred (some c₁) o₂) false
            ≤ μ₁ none + ((∑' c₁ : Fin k → ℕ, μ₁ (some c₁)) * μ₁ none +
                ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
                  (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂)) := by
              rw [hnone]; exact add_le_add le_rfl hsome
          _ ≤ μ₁ none + (1 * μ₁ none + ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
                (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂)) := by
              gcongr
          _ = 2 * μ₁ none + _ := by rw [one_mul, two_mul, add_assoc]
      have hsum_pi_one : ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ, piFin P c₁ * piFin P c₂ = 1 := by
        simp_rw [ENNReal.tsum_mul_left, (piFin P).tsum_coe, mul_one, (piFin P).tsum_coe]
      have hrhs_ne_top : 2 * μ₁ none + ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
          (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂) ≠ ⊤ := by
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _), ?_⟩
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
              (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂)
            ≤ ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ, piFin P c₁ * piFin P c₂ :=
              tsum_le_tsum fun c₁ ↦ tsum_le_tsum fun c₂ ↦ by split_ifs <;> simp
          _ = 1 := hsum_pi_one
      have htoReal : (((μ₁.bind fun o₁ ↦ μ₁.map fun o₂ ↦ decidePred o₁ o₂) false).toReal) ≤
          2 * (μ₁ none).toReal + (∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
            (if ¬ good c₁ c₂ then (1 : ℝ) else 0) *
              (piFin P c₁).toReal * (piFin P c₂).toReal) := by
        have h1 := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hrhs_ne_top).mpr hfalse_enn
        have hsum_ne_top : ∀ c₁ : Fin k → ℕ,
            ∑' c₂ : Fin k → ℕ, (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) *
              (piFin P c₁ * piFin P c₂) ≠ ⊤ := fun c₁ ↦
          ne_top_of_le_ne_top ENNReal.one_ne_top (calc
            ∑' c₂ : Fin k → ℕ, (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) *
                (piFin P c₁ * piFin P c₂)
              ≤ ∑' c₂ : Fin k → ℕ, piFin P c₁ * piFin P c₂ := tsum_le_tsum fun c₂ ↦ by
                  split_ifs <;> simp
            _ = piFin P c₁ := by rw [ENNReal.tsum_mul_left, (piFin P).tsum_coe, mul_one]
            _ ≤ 1 := PMF.coe_le_one _ _)
        have houter_eq : (∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
            (if ¬ good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂)).toReal =
            ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ, (if ¬ good c₁ c₂ then (1 : ℝ) else 0) *
              (piFin P c₁).toReal * (piFin P c₂).toReal := by
          rw [ENNReal.tsum_toReal_eq hsum_ne_top]
          refine tsum_congr fun c₁ ↦ ?_
          rw [ENNReal.tsum_toReal_eq (fun c₂ ↦ by
            by_cases hg : good c₁ c₂
            · simp only [hg, not_true_eq_false, ↓reduceIte, zero_mul, ne_eq, ENNReal.zero_ne_top,
                not_false_eq_true]
            · simp only [hg, not_false_eq_true, ↓reduceIte, one_mul]
              exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
          refine tsum_congr fun c₂ ↦ ?_
          by_cases hg : good c₁ c₂ <;> simp [hg, ENNReal.toReal_mul]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (by
            calc _ ≤ ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ, piFin P c₁ * piFin P c₂ :=
                  tsum_le_tsum fun c₁ ↦ tsum_le_tsum fun c₂ ↦ by split_ifs <;> simp
              _ = 1 := hsum_pi_one)), ENNReal.toReal_mul, ENNReal.toReal_ofNat, houter_eq] at h1
        exact h1
      have hnone_le : (μ₁ none).toReal ≤ 4 * 10 ^ (-16 : ℤ) := by
        have h1 := bind_poissonCounts_none_le N₀ lam hlam.le hlam_lt_N₀ p
        have h2 : lam / ((N₀ : ℝ) - lam) ^ 2 ≤ lam⁻¹ := by
          have hden : lam ≤ (N₀ : ℝ) - lam := by linarith
          have hden2 : lam ^ 2 ≤ ((N₀ : ℝ) - lam) ^ 2 :=
            pow_le_pow_left₀ hlam.le hden 2
          calc lam / ((N₀ : ℝ) - lam) ^ 2 ≤ lam / lam ^ 2 := by gcongr
            _ = lam⁻¹ := by have := hlam.ne'; field_simp
        have hη4 : η ^ 2 ≤ 4 := by nlinarith [sq_nonneg η]
        calc (μ₁ none).toReal ≤ lam⁻¹ := h1.trans h2
          _ ≤ 10 ^ (-16 : ℤ) * η ^ 2 := hlam_inv_le
          _ ≤ 4 * 10 ^ (-16 : ℤ) := by nlinarith [show 0 ≤ (10 : ℝ) ^ (-16 : ℤ) by positivity]
      have hcb := valiantCoreFinTester_chebyshev hk p q hgap hη2
      dsimp only at hcb
      set μ_tot : ℝ := ∑ i : Fin k, ∑' y : ℕ, ∑' z : ℕ,
        binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal
      have hcheb_le : (∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
          (if ¬ good c₁ c₂ then (1 : ℝ) else 0) * (piFin P c₁).toReal * (piFin P c₂).toReal) ≤
          48 / 1000 := by
        refine (piFin_indicator_tsum_le P (fun c₁ c₂ ↦ ¬ good c₁ c₂)
          (fun c₁ c₂ ↦ η / 4 ≤
            |(∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) - μ_tot|)
          fun c₁ c₂ hg ↦ ?_).trans hcb.2
        have hnot : ¬ (∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) ≤
            (ε₁ + ε₂) / 2 := hg
        push Not at hnot
        have hμ_up : μ_tot ≤ 2 * dist p q + (3 / 100 : ℝ) * η := by
          linarith [(abs_le.mp hcb.1).2]
        have hmid : (ε₁ + ε₂) / 2 = ε₁ + η / 2 := by dsimp only [η]; ring
        have h1 : η / 4 ≤
            (∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) - μ_tot := by
          linarith
        exact h1.trans (le_abs_self _)
      norm_num at hnone_le
      linarith
    have hsum_tf : acceptProb (valiantCoreFinTester k q ε₁ ε₂) p +
        (((iid p (2 * N₀)).bind (valiantCoreFinTester k q ε₁ ε₂)) false).toReal = 1 := by
      rw [acceptProb_eq]
      have hts := ((iid p (2 * N₀)).bind (valiantCoreFinTester k q ε₁ ε₂)).tsum_coe
      rw [tsum_bool, add_comm] at hts
      rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hts,
        ENNReal.toReal_one]
    linarith
  · intro p hp
    let μ₁ := (iid p N₀).bind (poissonCounts N₀ lam hlam.le)
    let P : Fin k → PMF ℕ :=
      fun i ↦ poissonPMF (lam * (p i).toReal) (mul_nonneg hlam.le ENNReal.toReal_nonneg)
    rw [acceptProb_eq, htester_eq]
    have htrue_enn : ((μ₁.bind fun o₁ ↦ μ₁.map fun o₂ ↦ decidePred o₁ o₂) true) ≤
        ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
          (if good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂) := by
      rw [PMF.bind_apply, ennreal_tsum_option]
      have hnone : μ₁ none * (μ₁.map fun o₂ ↦ decidePred none o₂) true = 0 := by
        have hmap : (μ₁.map fun o₂ ↦ decidePred none o₂) true = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun a ↦ ?_
          cases a <;> simp [decidePred]
        rw [hmap, mul_zero]
      rw [hnone, zero_add]
      refine tsum_le_tsum fun c₁ ↦ ?_
      rw [PMF.map_apply, ennreal_tsum_option]
      simp only [decidePred, Bool.true_eq_false, ↓reduceIte, zero_add, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun c₂ ↦ ?_
      by_cases hg : good c₁ c₂
      · simp only [hg, ↓reduceIte, one_mul]
        exact mul_le_mul' (bind_poissonCounts_some_le_piFin N₀ lam hlam.le p c₁)
          (bind_poissonCounts_some_le_piFin N₀ lam hlam.le p c₂)
      · simp only [hg, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, le_refl]
    have hsum_pi_one : ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ, piFin P c₁ * piFin P c₂ = 1 := by
      simp_rw [ENNReal.tsum_mul_left, (piFin P).tsum_coe, mul_one, (piFin P).tsum_coe]
    have hrhs_ne_top : ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
        (if good c₁ c₂ then (1 : ℝ≥0∞) else 0) * (piFin P c₁ * piFin P c₂) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc _ ≤ ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ, piFin P c₁ * piFin P c₂ :=
            tsum_le_tsum fun c₁ ↦ tsum_le_tsum fun c₂ ↦ by split_ifs <;> simp
        _ = 1 := hsum_pi_one
    have htoReal : (((μ₁.bind fun o₁ ↦ μ₁.map fun o₂ ↦ decidePred o₁ o₂) true).toReal) ≤
        ∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
          (if good c₁ c₂ then (1 : ℝ) else 0) * (piFin P c₁).toReal * (piFin P c₂).toReal := by
      have h1 := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hrhs_ne_top).mpr htrue_enn
      have hsum_ne_top : ∀ c₁ : Fin k → ℕ,
          ∑' c₂ : Fin k → ℕ, (if good c₁ c₂ then (1 : ℝ≥0∞) else 0) *
            (piFin P c₁ * piFin P c₂) ≠ ⊤ := fun c₁ ↦
        ne_top_of_le_ne_top ENNReal.one_ne_top (calc
          _ ≤ ∑' c₂ : Fin k → ℕ, piFin P c₁ * piFin P c₂ :=
              tsum_le_tsum fun c₂ ↦ by split_ifs <;> simp
          _ = piFin P c₁ := by rw [ENNReal.tsum_mul_left, (piFin P).tsum_coe, mul_one]
          _ ≤ 1 := PMF.coe_le_one _ _)
      rw [ENNReal.tsum_toReal_eq hsum_ne_top] at h1
      refine h1.trans_eq (tsum_congr fun c₁ ↦ ?_)
      rw [ENNReal.tsum_toReal_eq (fun c₂ ↦ by
        by_cases hg : good c₁ c₂
        · simp only [hg, ↓reduceIte, one_mul]
          exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
        · simp only [hg, ↓reduceIte, zero_mul, ne_eq, ENNReal.zero_ne_top, not_false_eq_true])]
      refine tsum_congr fun c₂ ↦ ?_
      by_cases hg : good c₁ c₂ <;> simp [hg, ENNReal.toReal_mul]
    have hcb := valiantCoreFinTester_chebyshev hk p q hgap hη2
    dsimp only at hcb
    set μ_tot : ℝ := ∑ i : Fin k, ∑' y : ℕ, ∑' z : ℕ,
      binEst k m lam Δ₀ (q i).toReal y z * (P i y).toReal * (P i z).toReal
    have hcheb_le : (∑' c₁ : Fin k → ℕ, ∑' c₂ : Fin k → ℕ,
        (if good c₁ c₂ then (1 : ℝ) else 0) * (piFin P c₁).toReal * (piFin P c₂).toReal) ≤
        48 / 1000 := by
      refine (piFin_indicator_tsum_le P good
        (fun c₁ c₂ ↦ η / 4 ≤
          |(∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) - μ_tot|)
        fun c₁ c₂ hg ↦ ?_).trans hcb.2
      have hle : (∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) ≤ (ε₁ + ε₂) / 2 :=
        hg
      have hμ_dn : 2 * dist p q - (3 / 100 : ℝ) * η ≤ μ_tot := by
        linarith [(abs_le.mp hcb.1).1]
      have hmid : (ε₁ + ε₂) / 2 = ε₂ - η / 2 := by dsimp only [η]; ring
      have h1 : η / 4 ≤
          μ_tot - (∑ i : Fin k, binEst k m lam Δ₀ (q i).toReal (c₁ i) (c₂ i)) := by
        linarith
      exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    linarith [htoReal, hcheb_le]

end CouplingAndChebyshevProofs

section PublicCorrectnessAndSampleBound

private theorem dist_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : PMF α) : dist (p.map e) (q.map e) = dist p q := by
  rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
  congr 1
  refine (Fintype.sum_equiv e (fun a ↦ |(p a).toReal - (q a).toReal|)
    (fun b ↦ |((p.map e) b).toReal - ((q.map e) b).toReal|) fun a ↦ ?_).symm
  have hp : (p.map e) (e a) = p a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro x hx; have : e a ≠ e x := fun h ↦ hx (e.injective h).symm; simp [this]
  have hq : (q.map e) (e a) = q a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro x hx; have : e a ≠ e x := fun h ↦ hx (e.injective h).symm; simp [this]
  rw [hp, hq]

/-- **Unconditional sublinear tolerant `ℓ₁` identity testing on any finite domain**: for any
`ε₁ < ε₂`, `valiantL1Tester q ε₁ ε₂` accepts `p` with `2 * dist p q < ε₁` with probability
`≥ 4 / 5 = 0.8`, and accepts `p` with `ε₂ ≤ 2 * dist p q` with probability `≤ 1 / 5 = 0.2`. -/
theorem valiantL1Tester_tolerant {α : Type*} [Fintype α] [DecidableEq α]
    (q : PMF α) {ε₁ ε₂ : ℝ} (hgap : ε₁ < ε₂) :
    (∀ p : PMF α, 2 * dist p q < ε₁ →
      4 / 5 ≤ acceptProb (valiantL1Tester q ε₁ ε₂) p) ∧
    (∀ p : PMF α, ε₂ ≤ 2 * dist p q →
      acceptProb (valiantL1Tester q ε₁ ε₂) p ≤ 1 / 5) := by
  by_cases h0 : ε₁ ≤ 0 ∨ ε₂ ≤ ε₁
  · have hε₁ : ε₁ ≤ 0 := h0.elim id fun h ↦ absurd h (not_le.mpr hgap)
    constructor
    · intro p hp
      have hnn : 0 ≤ 2 * dist p q := mul_nonneg (by norm_num) dist_nonneg
      linarith
    · intro p _
      unfold valiantL1Tester
      simp only [h0, ↓reduceIte, acceptProb_eq, PMF.bind_const, PMF.pure_apply]
      norm_num
  · have hε₁ : 0 < ε₁ := not_le.mp (fun h ↦ h0 (Or.inl h))
    by_cases h2 : 2 < ε₂
    · constructor
      · intro p _
        unfold valiantL1Tester
        simp only [h0, h2, ↓reduceIte, acceptProb_eq, PMF.bind_const, PMF.pure_apply]
        norm_num
      · intro p hp
        have hle2 : 2 * dist p q ≤ 2 := two_mul_dist_le_two p q
        linarith
    · have hε₂ : ε₂ ≤ 2 := not_lt.mp h2
      have hnot_triv : ¬ (ε₁ ≤ 0 ∨ 2 < ε₂ ∨ ε₂ ≤ ε₁) := by
        push Not; exact ⟨hε₁, hε₂, hgap⟩
      by_cases hk_lt : Fintype.card α < 2 ^ 150
      · have htester : valiantL1Tester q ε₁ ε₂ =
            empL1Tester q (valiantSamples α ε₁ ε₂) ((ε₁ + ε₂) / 2) := by
          unfold valiantL1Tester
          simp only [h0, h2, hk_lt, ↓reduceIte]
        have hN_eq : valiantSamples α ε₁ ε₂ =
            2 * (Nat.ceil ((20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2) + 1) := by
          dsimp only [valiantSamples, valiantBlockSamples]
          simp only [hnot_triv, hk_lt, ↓reduceIte]
        have hN_pos : 0 < valiantSamples α ε₁ ε₂ := by rw [hN_eq]; omega
        have hN_ge : (20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 ≤
            (valiantSamples α ε₁ ε₂ : ℝ) := by
          rw [hN_eq]
          have hc : (20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 ≤
              (Nat.ceil ((20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2) : ℝ) :=
            Nat.le_ceil _
          have hnn : 0 ≤ (20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 := by positivity
          push_cast; linarith
        rw [htester]
        exact empL1Tester_tolerant q hgap hN_ge hN_pos
      · have hk : 2 ^ 150 ≤ Fintype.card α := not_lt.mp hk_lt
        have htester : valiantL1Tester q ε₁ ε₂ = fun x ↦
            valiantCoreFinTester (Fintype.card α) (q.map (Fintype.equivFin α)) ε₁ ε₂
              fun i ↦ Fintype.equivFin α (x i) := by
          unfold valiantL1Tester
          simp only [h0, h2, hk_lt, ↓reduceIte]
        have hcore := valiantCoreFinTester_tolerant hk (q.map (Fintype.equivFin α)) hε₁ hgap hε₂
        have hacc_eq : ∀ p : PMF α,
            acceptProb (valiantL1Tester q ε₁ ε₂) p =
              acceptProb (valiantCoreFinTester (Fintype.card α) (q.map (Fintype.equivFin α)) ε₁ ε₂)
                (p.map (Fintype.equivFin α)) := fun p ↦ by
          rw [acceptProb_eq, acceptProb_eq]
          dsimp only [valiantSamples] at htester ⊢
          rw [htester, iid_map, PMF.bind_map]
          rfl
        constructor
        · intro p hp
          rw [hacc_eq p]
          apply hcore.1
          rwa [dist_map_equiv]
        · intro p hp
          rw [hacc_eq p]
          apply hcore.2
          rwa [dist_map_equiv]

/-- Sublinear sample-complexity bound `O(k / ((ε₂ - ε₁)² log k))` for `valiantSamples`. -/
theorem valiantSamples_le (α : Type*) [Fintype α] {ε₁ ε₂ : ℝ} (hgap : ε₁ < ε₂) :
    (valiantSamples α ε₁ ε₂ : ℝ) ≤
      (4 * 10 ^ 16 : ℝ) * (Fintype.card α : ℝ) /
        ((ε₂ - ε₁) ^ 2 * max (Real.log (Fintype.card α : ℝ)) 1) + 4 := by
  by_cases htriv : ε₁ ≤ 0 ∨ 2 < ε₂ ∨ ε₂ ≤ ε₁
  · have hzero : valiantSamples α ε₁ ε₂ = 0 := by
      dsimp only [valiantSamples, valiantBlockSamples]
      simp only [htriv, ↓reduceIte, mul_zero]
    rw [hzero, Nat.cast_zero]
    positivity
  · push Not at htriv
    have hη : 0 < ε₂ - ε₁ := sub_pos.mpr htriv.2.2
    have hnot_triv : ¬ (ε₁ ≤ 0 ∨ 2 < ε₂ ∨ ε₂ ≤ ε₁) := by push Not; exact htriv
    by_cases hk_lt : Fintype.card α < 2 ^ 150
    · have hN_eq : valiantSamples α ε₁ ε₂ =
          2 * (Nat.ceil ((20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2) + 1) := by
        dsimp only [valiantSamples, valiantBlockSamples]
        simp only [hnot_triv, hk_lt, ↓reduceIte]
      have hceil : (Nat.ceil ((20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2) : ℝ) <
          (20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hle1 : (valiantSamples α ε₁ ε₂ : ℝ) ≤
          (40 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 + 4 := by
        rw [hN_eq]; push_cast; ring_nf at hceil ⊢; linarith
      have hmax_le : max (Real.log (Fintype.card α : ℝ)) 1 ≤ 150 := by
        refine max_le ?_ (by norm_num)
        by_cases hk0 : Fintype.card α = 0
        · simp [hk0]
        · have hk1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hk0
          have hk2 : (Fintype.card α : ℝ) ≤ (2 : ℝ) ^ 150 := by exact_mod_cast hk_lt.le
          have hlog_le : Real.log (Fintype.card α : ℝ) ≤ Real.log ((2 : ℝ) ^ 150) :=
            Real.log_le_log (by linarith) hk2
          have hlog_2 : Real.log ((2 : ℝ) ^ 150) = 150 * Real.log 2 := by
            rw [Real.log_pow]; norm_num
          have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
          linarith
      have hmax_pos : 0 < max (Real.log (Fintype.card α : ℝ)) 1 := lt_max_of_lt_right one_pos
      have h40 : (40 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 ≤
          (4 * 10 ^ 16 : ℝ) * (Fintype.card α : ℝ) /
            ((ε₂ - ε₁) ^ 2 * max (Real.log (Fintype.card α : ℝ)) 1) := by
        calc (40 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2
            ≤ (4 * 10 ^ 16 / 150 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 := by
              gcongr; norm_num
          _ = (4 * 10 ^ 16 : ℝ) * (Fintype.card α : ℝ) / ((ε₂ - ε₁) ^ 2 * 150) := by
              field_simp
          _ ≤ (4 * 10 ^ 16 : ℝ) * (Fintype.card α : ℝ) /
                ((ε₂ - ε₁) ^ 2 * max (Real.log (Fintype.card α : ℝ)) 1) := by gcongr
      linarith
    · have hk : 2 ^ 150 ≤ Fintype.card α := not_lt.mp hk_lt
      have h103 := log_ge_103_of_ge_pow150 hk
      have hmax : max (Real.log (Fintype.card α : ℝ)) 1 = Real.log (Fintype.card α : ℝ) :=
        max_eq_left (by linarith)
      have hN_eq : valiantSamples α ε₁ ε₂ =
          2 * (Nat.ceil ((2 : ℝ) * ((10 ^ 16 : ℝ) * (Fintype.card α : ℝ) /
            ((ε₂ - ε₁) ^ 2 * Real.log (Fintype.card α : ℝ)))) + 1) := by
        dsimp only [valiantSamples, valiantBlockSamples]
        simp only [hnot_triv, hk_lt, ↓reduceIte]
      have hceil : (Nat.ceil ((2 : ℝ) * ((10 ^ 16 : ℝ) * (Fintype.card α : ℝ) /
            ((ε₂ - ε₁) ^ 2 * Real.log (Fintype.card α : ℝ)))) : ℝ) <
          (2 : ℝ) * ((10 ^ 16 : ℝ) * (Fintype.card α : ℝ) /
            ((ε₂ - ε₁) ^ 2 * Real.log (Fintype.card α : ℝ))) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [hN_eq, hmax]
      push_cast
      ring_nf at hceil ⊢
      linarith

end PublicCorrectnessAndSampleBound

end

end Papers.arxiv_2508_03826
