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
public import Papers.arxiv_2508_03826.Defs
public import Papers.arxiv_2508_03826.SRE
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Tail Bounds, SRE Truncation, and Sink-Collapsed Reduction to Finite Support

Formalization of the finite-support truncation reduction in Section 6.1 (`subsec:algorithm`,
`main.tex:652-661, 722-724`) of Smayan Agarwal, Shobhit Singh, and Aalok Thakkar,
*Identity Testing for Stochastic Languages* (`arXiv:2508.03826`).

## Main definitions

- `Papers.arxiv_2508_03826.paperSRETruncLen`: literal recursive SRE truncation rule from
  `main.tex:653-658`.
- `Papers.arxiv_2508_03826.sreTruncLen`: repaired recursive SRE truncation length guaranteeing
  `tailMass r.eval (sreTruncLen r η) < η`.
- `Papers.arxiv_2508_03826.BoundedWord`, `Papers.arxiv_2508_03826.TruncDomain`,
  `Papers.arxiv_2508_03826.truncMap`, and `Papers.arxiv_2508_03826.truncPMF`:
  sink-collapsed truncation onto `Σ^{≤ θ} ∪ {⊥}`.

## Main results

- `Papers.arxiv_2508_03826.paperSRETruncLen_counterexample`: counterexample showing the
  paper's literal concatenation rule `θ(r₁ · r₂) = θ(r₁) + θ(r₂)` can violate `Q_{> θ} < ε / 3`.
- `Papers.arxiv_2508_03826.tailMass_sreTruncLen_lt`: `tailMass r.eval (sreTruncLen r η) < η`.
- `Papers.arxiv_2508_03826.SRE.isSubexponential`: every SRE denotes a sub-exponential language.
- `Papers.arxiv_2508_03826.subexponential_tailMass_lt`: sub-exponential truncation bound.
- `Papers.arxiv_2508_03826.card_truncDomain_le_pow`: `|TruncDomain A θ| ≤ |A|^(θ + 1)`
  for `|A| ≥ 2`.
- `Papers.arxiv_2508_03826.two_mul_dist_truncPMF_le_l1Dist` and
  `Papers.arxiv_2508_03826.l1Dist_le_two_mul_dist_truncPMF_add_two_tail`: sharp two-sided
  `ℓ₁` truncation inequalities.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal
open Cslib.Probability.PMF Filter Topology

public section

section TailMassBounds

variable {A : Type*}

/-- Complementary head mass `P(|w| ≤ θ) = 1 - P(|w| > θ)`. -/
theorem headMass_eq_one_sub_tailMass (p : StochasticLanguage A) (θ : ℕ) :
    (∑' w : NonemptyWord A, if w.length ≤ θ then p w else 0) = 1 - tailMass p θ := by
  have hhead : Summable (fun w : NonemptyWord A ↦ if w.length ≤ θ then p w else 0) :=
    Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact p.apply_nonneg w; exact le_rfl])
      (fun w ↦ by split_ifs <;> [exact le_rfl; exact p.apply_nonneg w]) p.summable
  have hsum : (∑' w, if w.length ≤ θ then p w else 0) + tailMass p θ = 1 := by
    rw [tailMass_eq, ← hhead.tsum_add (summable_tailMass p θ)]
    have hpt : (fun w : NonemptyWord A ↦
        (if w.length ≤ θ then p w else 0) + (if θ < w.length then p w else 0)) = fun w ↦ p w := by
      ext w
      by_cases h : w.length ≤ θ
      · have hnot : ¬ θ < w.length := by omega
        simp [h, hnot]
      · have hgt : θ < w.length := by omega
        simp [h, hgt]
    rw [hpt]
    exact p.hasSum_one.tsum_eq
  linarith

/-- Tail mass is at most `1`. -/
theorem tailMass_le_one (p : StochasticLanguage A) (θ : ℕ) : tailMass p θ ≤ 1 := by
  have hhead_nn : 0 ≤ ∑' w : NonemptyWord A, if w.length ≤ θ then p w else 0 :=
    tsum_nonneg fun w ↦ by split_ifs <;> [exact p.apply_nonneg w; exact le_rfl]
  linarith [headMass_eq_one_sub_tailMass p θ]

/-- Tail mass of a Dirac distribution vanishes once `|w| ≤ θ`. -/
theorem tailMass_diracDist_of_le (w : NonemptyWord A) {θ : ℕ} (h : w.length ≤ θ) :
    tailMass (diracDist w) θ = 0 := by
  rw [tailMass_eq]
  have hzero : ∀ u : NonemptyWord A, (if θ < u.length then diracDist w u else 0) = 0 := by
    intro u
    by_cases hu : u = w
    · subst hu
      have hnot : ¬ θ < u.length := by omega
      simp [hnot]
    · simp [diracDist_of_ne hu]
  simp [hzero]

/-- Tail mass is affine under convex combinations. -/
theorem tailMass_convexComb (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (p q : StochasticLanguage A) (θ : ℕ) :
    tailMass (convexComb α h0 h1 p q) θ = α * tailMass p θ + (1 - α) * tailMass q θ := by
  simp only [tailMass_eq, convexComb_apply]
  have hp := (summable_tailMass p θ).mul_left α
  have hq := (summable_tailMass q θ).mul_left (1 - α)
  rw [← tsum_mul_left, ← tsum_mul_left, ← hp.tsum_add hq]
  congr 1
  ext w
  split_ifs <;> ring

private theorem cauchyProd_mono {f₁ g₁ f₂ g₂ : FormalSeries A ℝ}
    (hf₁ : ∀ w, 0 ≤ f₁ w) (hg₂ : ∀ w, 0 ≤ g₂ w)
    (h₁ : ∀ w, f₁ w ≤ f₂ w) (h₂ : ∀ w, g₁ w ≤ g₂ w) (w : NonemptyWord A) :
    cauchyProd f₁ g₁ w ≤ cauchyProd f₂ g₂ w := by
  simp only [cauchyProd_eq_takeSplit_dropSplit]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hg1 : 0 ≤ g₁ (dropSplit w t)
  · exact mul_le_mul (h₁ _) (h₂ _) hg1 ((hf₁ _).trans (h₁ _))
  · have hneg : f₁ (takeSplit w t) * g₁ (dropSplit w t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hf₁ _) (le_of_not_ge hg1)
    have hpos : 0 ≤ f₂ (takeSplit w t) * g₂ (dropSplit w t) :=
      mul_nonneg ((hf₁ _).trans (h₁ _)) (hg₂ _)
    exact hneg.trans hpos

private theorem cauchyPowSucc_mono {f g : FormalSeries A ℝ}
    (hf : ∀ w, 0 ≤ f w) (hfg : ∀ w, f w ≤ g w) :
    ∀ k w, cauchyPowSucc f k w ≤ cauchyPowSucc g k w
  | 0, w => by simp only [cauchyPowSucc_zero]; exact hfg w
  | k + 1, w => by
    simp only [cauchyPowSucc_succ]
    exact cauchyProd_mono hf (cauchyPowSucc_nonneg (fun u ↦ (hf u).trans (hfg u)) k) hfg
      (cauchyPowSucc_mono hf hfg k) w

private theorem cauchyProd_eq_zero_of_support_len {f g : FormalSeries A ℝ} {θ₁ θ₂ : ℕ}
    (hf : ∀ u, θ₁ < u.length → f u = 0) (hg : ∀ v, θ₂ < v.length → g v = 0)
    {w : NonemptyWord A} (hw : θ₁ + θ₂ < w.length) :
    cauchyProd f g w = 0 := by
  rw [cauchyProd_eq_takeSplit_dropSplit]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have h1 := takeSplit_length w t
  have h2 := dropSplit_length w t
  have ht := t.2
  by_cases hu : θ₁ < (takeSplit w t).length
  · rw [hf _ hu, zero_mul]
  · have hv : θ₂ < (dropSplit w t).length := by omega
    rw [hg _ hv, mul_zero]

private theorem cauchyPowSucc_eq_zero_of_support_len {f : FormalSeries A ℝ} {θ : ℕ}
    (hf : ∀ u, θ < u.length → f u = 0) :
    ∀ k (w : NonemptyWord A), (k + 1) * θ < w.length → cauchyPowSucc f k w = 0
  | 0, w, hw => by
    simp only [cauchyPowSucc_zero]
    exact hf w (by simpa using hw)
  | k + 1, w, hw => by
    rw [cauchyPowSucc_succ]
    refine cauchyProd_eq_zero_of_support_len (θ₁ := θ) (θ₂ := (k + 1) * θ)
      hf (cauchyPowSucc_eq_zero_of_support_len hf k) ?_
    have : θ + (k + 1) * θ = (k + 1 + 1) * θ := by ring
    omega

/-- Sub-additivity of tail mass under Cauchy product:
`tailMass (p · q) (θ₁ + θ₂) ≤ tailMass p θ₁ + tailMass q θ₂`. -/
theorem tailMass_cauchyProdDist_le (p q : StochasticLanguage A) (θ₁ θ₂ : ℕ) :
    tailMass (cauchyProdDist p q) (θ₁ + θ₂) ≤ tailMass p θ₁ + tailMass q θ₂ := by
  let pL : FormalSeries A ℝ := fun w ↦ if w.length ≤ θ₁ then p w else 0
  let qL : FormalSeries A ℝ := fun w ↦ if w.length ≤ θ₂ then q w else 0
  have hpL_nn : ∀ w, 0 ≤ pL w := fun w ↦ by
    dsimp only [pL]; split_ifs <;> [exact p.apply_nonneg w; exact le_rfl]
  have hqL_nn : ∀ w, 0 ≤ qL w := fun w ↦ by
    dsimp only [qL]; split_ifs <;> [exact q.apply_nonneg w; exact le_rfl]
  have hpL_le : ∀ w, pL w ≤ p w := fun w ↦ by
    dsimp only [pL]; split_ifs <;> [exact le_rfl; exact p.apply_nonneg w]
  have hqL_le : ∀ w, qL w ≤ q w := fun w ↦ by
    dsimp only [qL]; split_ifs <;> [exact le_rfl; exact q.apply_nonneg w]
  have hpL_has : HasSum pL (1 - tailMass p θ₁) := by
    have hs : Summable pL := Summable.of_nonneg_of_le hpL_nn hpL_le p.summable
    rw [← headMass_eq_one_sub_tailMass p θ₁]
    exact hs.hasSum
  have hqL_has : HasSum qL (1 - tailMass q θ₂) := by
    have hs : Summable qL := Summable.of_nonneg_of_le hqL_nn hqL_le q.summable
    rw [← headMass_eq_one_sub_tailMass q θ₂]
    exact hs.hasSum
  have hprod_has : HasSum (cauchyProd pL qL) ((1 - tailMass p θ₁) * (1 - tailMass q θ₂)) :=
    hasSum_cauchyProd hpL_nn hqL_nn hpL_has hqL_has
  have hpw : ∀ w : NonemptyWord A,
      cauchyProd pL qL w ≤ if w.length ≤ θ₁ + θ₂ then cauchyProdDist p q w else 0 := by
    intro w
    by_cases hw : w.length ≤ θ₁ + θ₂
    · simp only [hw, ↓reduceIte, cauchyProdDist_apply]
      exact cauchyProd_mono hpL_nn q.apply_nonneg hpL_le hqL_le w
    · simp only [hw, ↓reduceIte]
      have h0 := cauchyProd_eq_zero_of_support_len (f := pL) (g := qL) (θ₁ := θ₁) (θ₂ := θ₂)
        (w := w)
        (fun u hu ↦ by dsimp only [pL]; simp [show ¬ u.length ≤ θ₁ by omega])
        (fun v hv ↦ by dsimp only [qL]; simp [show ¬ v.length ≤ θ₂ by omega])
        (by omega)
      rw [h0]
  have hhead_summ : Summable (fun w ↦ if w.length ≤ θ₁ + θ₂ then cauchyProdDist p q w else 0) :=
    Summable.of_nonneg_of_le
      (fun w ↦ by split_ifs <;> [exact (cauchyProdDist p q).apply_nonneg w; exact le_rfl])
      (fun w ↦ by split_ifs <;> [exact le_rfl; exact (cauchyProdDist p q).apply_nonneg w])
      (cauchyProdDist p q).summable
  have hle : (1 - tailMass p θ₁) * (1 - tailMass q θ₂) ≤
      1 - tailMass (cauchyProdDist p q) (θ₁ + θ₂) := by
    rw [← headMass_eq_one_sub_tailMass (cauchyProdDist p q) (θ₁ + θ₂), ← hprod_has.tsum_eq]
    exact hprod_has.summable.tsum_le_tsum hpw hhead_summ
  have hmul_nn : 0 ≤ tailMass p θ₁ * tailMass q θ₂ :=
    mul_nonneg (tailMass_nonneg p θ₁) (tailMass_nonneg q θ₂)
  nlinarith

/-- Tail bound for the discounted Kleene star `p^*_α`: for any `K` and `θ`,
`tailMass (p^*_α) (K * θ) ≤ K * tailMass p θ + (1 - α) ^ K`. -/
theorem tailMass_discountedKleeneStar_le (p : StochasticLanguage A) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (K θ : ℕ) :
    tailMass (discountedKleeneStar p α h0 h1) (K * θ) ≤
      (K : ℝ) * tailMass p θ + (1 - α) ^ K := by
  let pL : FormalSeries A ℝ := fun w ↦ if w.length ≤ θ then p w else 0
  have hpL_nn : ∀ w, 0 ≤ pL w := fun w ↦ by
    dsimp only [pL]; split_ifs <;> [exact p.apply_nonneg w; exact le_rfl]
  have hpL_le : ∀ w, pL w ≤ p w := fun w ↦ by
    dsimp only [pL]; split_ifs <;> [exact le_rfl; exact p.apply_nonneg w]
  have hpL_has : HasSum pL (1 - tailMass p θ) := by
    have hs : Summable pL := Summable.of_nonneg_of_le hpL_nn hpL_le p.summable
    rw [← headMass_eq_one_sub_tailMass p θ]
    exact hs.hasSum
  let F : FormalSeries A ℝ := fun w ↦
    ∑ k ∈ Finset.range K, α * (1 - α) ^ k * cauchyPowSucc pL k w
  have hF_has : HasSum F (∑ k ∈ Finset.range K, α * (1 - α) ^ k * (1 - tailMass p θ) ^ (k + 1)) :=
    hasSum_sum fun k _ ↦ (hasSum_cauchyPowSucc hpL_nn hpL_has k).mul_left (α * (1 - α) ^ k)
  have hpw : ∀ w : NonemptyWord A,
      F w ≤ if w.length ≤ K * θ then discountedKleeneStar p α h0 h1 w else 0 := by
    intro w
    by_cases hw : w.length ≤ K * θ
    · simp only [hw, ↓reduceIte, discountedKleeneStar_apply]
      calc ∑ k ∈ Finset.range K, α * (1 - α) ^ k * cauchyPowSucc pL k w
          ≤ ∑ k ∈ Finset.range K, α * (1 - α) ^ k * cauchyPowSucc p k w :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (cauchyPowSucc_mono hpL_nn hpL_le k w)
              (mul_nonneg h0.le (pow_nonneg (by linarith) _))
        _ ≤ ∑ k ∈ Finset.range (max K w.length), α * (1 - α) ^ k * cauchyPowSucc p k w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
              fun k _ _ ↦ mul_nonneg (mul_nonneg h0.le (pow_nonneg (by linarith) _))
                (cauchyPowSucc_nonneg p.apply_nonneg k w)
        _ = ∑ k ∈ Finset.range w.length, α * (1 - α) ^ k * cauchyPowSucc p k w := by
            symm
            refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hnot ↦ ?_
            simp only [Finset.mem_range, not_lt] at hnot
            rw [cauchyPowSucc_eq_zero_of_length_lt p k w (by omega), mul_zero]
    · simp only [hw, ↓reduceIte]
      have h0F : F w = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_range] at hk
        have hlt : (k + 1) * θ < w.length := by
          have : (k + 1) * θ ≤ K * θ := Nat.mul_le_mul_right θ (by omega)
          omega
        rw [cauchyPowSucc_eq_zero_of_support_len (f := pL) (θ := θ)
          (fun u hu ↦ by dsimp only [pL]; simp [show ¬ u.length ≤ θ by omega])
          k w hlt, mul_zero]
      rw [h0F]
  have hhead_summ :
      Summable (fun w ↦ if w.length ≤ K * θ then discountedKleeneStar p α h0 h1 w else 0) :=
    Summable.of_nonneg_of_le
      (fun w ↦ by
        split_ifs <;> [exact (discountedKleeneStar p α h0 h1).apply_nonneg w; exact le_rfl])
      (fun w ↦ by
        split_ifs <;> [exact le_rfl; exact (discountedKleeneStar p α h0 h1).apply_nonneg w])
      (discountedKleeneStar p α h0 h1).summable
  have hle1 : (∑ k ∈ Finset.range K, α * (1 - α) ^ k * (1 - tailMass p θ) ^ (k + 1)) ≤
      1 - tailMass (discountedKleeneStar p α h0 h1) (K * θ) := by
    rw [← headMass_eq_one_sub_tailMass (discountedKleeneStar p α h0 h1) (K * θ), ← hF_has.tsum_eq]
    exact hF_has.summable.tsum_le_tsum hpw hhead_summ
  have hgeom : ∑ k ∈ Finset.range K, α * (1 - α) ^ k = 1 - (1 - α) ^ K := by
    rw [← Finset.mul_sum, geom_sum_eq (by linarith : 1 - α ≠ 1)]
    have hne : α ≠ 0 := h0.ne'
    have hsub : 1 - α - 1 = -α := by ring
    rw [hsub]
    field_simp
    ring
  have hbern : ∀ k ∈ Finset.range K,
      1 - (K : ℝ) * tailMass p θ ≤ (1 - tailMass p θ) ^ (k + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have ht_le : tailMass p θ ≤ 1 := tailMass_le_one p θ
    have ht_nn : 0 ≤ tailMass p θ := tailMass_nonneg p θ
    have hb := one_add_mul_le_pow (a := -tailMass p θ) (by linarith : (-2 : ℝ) ≤ -tailMass p θ)
      (k + 1)
    have hstep : 1 - ((k + 1 : ℕ) : ℝ) * tailMass p θ ≤ (1 - tailMass p θ) ^ (k + 1) := by
      simpa [sub_eq_add_neg, mul_neg] using hb
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    nlinarith
  have hle2 : (1 - (K : ℝ) * tailMass p θ) * (1 - (1 - α) ^ K) ≤
      ∑ k ∈ Finset.range K, α * (1 - α) ^ k * (1 - tailMass p θ) ^ (k + 1) := by
    rw [← hgeom, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hc_nn : 0 ≤ α * (1 - α) ^ k := mul_nonneg h0.le (pow_nonneg (by linarith) _)
    calc (1 - (K : ℝ) * tailMass p θ) * (α * (1 - α) ^ k)
        = (α * (1 - α) ^ k) * (1 - (K : ℝ) * tailMass p θ) := mul_comm _ _
      _ ≤ (α * (1 - α) ^ k) * (1 - tailMass p θ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (hbern k hk) hc_nn
  have hprod_nn : 0 ≤ (K : ℝ) * tailMass p θ * (1 - α) ^ K :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (tailMass_nonneg p θ))
      (pow_nonneg (by linarith) _)
  nlinarith

/-- Sub-exponential truncation threshold (`main.tex:659-660, 723`): if `P(|w| ≥ n) ≤ C β^n` for
all `n`, then choosing `θ = ⌊log(ε / (3C)) / log β⌋₊ + 1` guarantees `P(|w| > θ) < ε / 3`. -/
theorem subexponential_tailMass_lt (p : StochasticLanguage A) {C β ε : ℝ}
    (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (htail : ∀ n : ℕ, tailMassGe p n ≤ C * β ^ n) :
    let θ := Nat.floor (Real.log (ε / (3 * C)) / Real.log β) + 1
    tailMass p θ < ε / 3 := by
  intro θ
  rw [← tailMassGe_nat_succ]
  refine (htail (θ + 1)).trans_lt ?_
  have hlogβ : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hq_lt : Real.log (ε / (3 * C)) / Real.log β < (θ : ℝ) + 1 := by
    have hfl : Real.log (ε / (3 * C)) / Real.log β <
        (Nat.floor (Real.log (ε / (3 * C)) / Real.log β) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hθ : (θ : ℝ) = (Nat.floor (Real.log (ε / (3 * C)) / Real.log β) : ℝ) + 1 := by
      simp [θ]
    linarith
  have hmul : ((θ + 1 : ℕ) : ℝ) * Real.log β < Real.log (ε / (3 * C)) := by
    have h := mul_lt_mul_of_neg_right (by exact_mod_cast hq_lt :
      Real.log (ε / (3 * C)) / Real.log β < ((θ + 1 : ℕ) : ℝ)) hlogβ
    rwa [div_mul_cancel₀ _ hlogβ.ne] at h
  have hexp : β ^ (θ + 1) < ε / (3 * C) := by
    have hpow : β ^ (θ + 1) = Real.exp (((θ + 1 : ℕ) : ℝ) * Real.log β) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβ0, mul_comm]
    rw [hpow, ← Real.exp_log (by positivity : 0 < ε / (3 * C))]
    exact Real.exp_lt_exp.mpr hmul
  calc C * β ^ (θ + 1) < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hexp hC
    _ = ε / 3 := by field_simp

end TailMassBounds

section SRETruncation

variable {A : Type*}

/-- Literal recursive truncation rule from `main.tex:653-658`. -/
noncomputable def paperSRETruncLen : SRE A → ℝ → ℕ
  | SRE.char _, _ => 1
  | SRE.choice _ _ _ r₁ r₂, ε => max (paperSRETruncLen r₁ ε) (paperSRETruncLen r₂ ε)
  | SRE.concat r₁ r₂, ε => paperSRETruncLen r₁ ε + paperSRETruncLen r₂ ε
  | SRE.star α _ _ r, ε =>
      paperSRETruncLen r ε * Nat.ceil (Real.log (ε / 3) / Real.log (1 - α))

/-- **Counterexample to SRE truncation rule (c) (`main.tex:656`)**:
for `r = (δ_())^*_{1/2} · (δ_())^*_{1/2}` and `ε = 39 / 50`, the paper's literal rule gives
`θ = 2 + 2 = 4`, yet `tailMass r.eval 4 = 5 / 16 > 13 / 50 = ε / 3`. -/
theorem paperSRETruncLen_counterexample :
    ∃ (r : SRE Unit) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      ε / 3 < tailMass r.eval (paperSRETruncLen r ε) := by
  let r₀ : SRE Unit := SRE.star (1 / 2) (by norm_num) (by norm_num) (SRE.char ())
  let r : SRE Unit := SRE.concat r₀ r₀
  let ε : ℝ := 39 / 50
  refine ⟨r, ε, by norm_num [ε], by norm_num [ε], ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_eq : Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ)) = Real.log (50 / 13) / Real.log 2 := by
    have h1 : ε / 3 = (50 / 13 : ℝ)⁻¹ := by norm_num [ε]
    have h2 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  have hq_gt1 : 1 < Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ)) := by
    rw [hq_eq, one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hq_le2 : Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ)) ≤ 2 := by
    rw [hq_eq, div_le_iff₀ hlog2_pos]
    have h4 : (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [h4]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hceil : Nat.ceil (Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ))) = 2 := by
    have hle : Nat.ceil (Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ))) ≤ 2 :=
      Nat.ceil_le.mpr (by exact_mod_cast hq_le2)
    have hgt : 1 < Nat.ceil (Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ))) := by
      rw [Nat.lt_ceil]; exact_mod_cast hq_gt1
    omega
  have hθ : paperSRETruncLen r ε = 4 := by
    change (1 * Nat.ceil (Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ)))) +
      (1 * Nat.ceil (Real.log (ε / 3) / Real.log (1 - (1 / 2 : ℝ)))) = 4
    rw [hceil]
  rw [hθ]
  let u1 : NonemptyWord Unit := NonemptyWord.singleton ()
  have huniq : ∀ w : NonemptyWord Unit, w = u1.powSucc (w.length - 1) := by
    intro w
    apply NonemptyWord.ext
    have hlen : (u1.powSucc (w.length - 1)).toList.length = w.toList.length := by
      change (u1.powSucc (w.length - 1)).length = w.length
      rw [NonemptyWord.length_powSucc]
      have := w.length_pos
      change (w.length - 1 + 1) * 1 = w.length
      omega
    exact List.ext_getElem hlen.symm fun i _ _ ↦ rfl
  have hr0_eq : ∀ w : NonemptyWord Unit, r₀.eval w = (1 / 2 : ℝ) ^ w.length := by
    intro w
    have hgeom : r₀.eval = geometricDist u1 (1 / 2) (by norm_num) (by norm_num) := by
      rw [geometricDist_eq_discountedKleeneStar_dirac]
      simp [r₀, SRE.eval_star, SRE.eval_char, u1]
    have hw_len : (u1.powSucc (w.length - 1)).length = w.length := by
      rw [NonemptyWord.length_powSucc]
      have := w.length_pos
      simp only [u1, NonemptyWord.length_singleton]
      omega
    rw [hgeom, huniq w, geometricDist_powSucc, hw_len]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, ← pow_succ']
    have hw := w.length_pos
    congr 1
    omega
  have hr_eq : ∀ w : NonemptyWord Unit,
      r.eval w = ((w.length - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ w.length := by
    intro w
    dsimp only [r]
    rw [SRE.eval_concat, cauchyProdDist_apply, cauchyProd_eq_takeSplit_dropSplit]
    have hterm : ∀ t : Fin (w.length - 1),
        r₀.eval (takeSplit w t) * r₀.eval (dropSplit w t) = (1 / 2 : ℝ) ^ w.length := by
      intro t
      rw [hr0_eq, hr0_eq, takeSplit_length, dropSplit_length, ← pow_add]
      have := t.2
      congr 1
      omega
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let S : Finset (NonemptyWord Unit) :=
    {u1.powSucc 0, u1.powSucc 1, u1.powSucc 2, u1.powSucc 3}
  have hhead_supp :
      ∀ w : NonemptyWord Unit, w ∉ S → (if w.length ≤ 4 then r.eval w else 0) = 0 := by
    intro w hwS
    by_cases hle : w.length ≤ 4
    · exfalso
      apply hwS
      have hpos := w.length_pos
      have hmem : w.length - 1 = 0 ∨ w.length - 1 = 1 ∨ w.length - 1 = 2 ∨ w.length - 1 = 3 := by
        omega
      rw [huniq w]
      rcases hmem with h | h | h | h <;> simp [S, h]
    · simp [hle]
  have hhead_val : (∑' w : NonemptyWord Unit, if w.length ≤ 4 then r.eval w else 0) = 11 / 16 := by
    rw [tsum_eq_sum (s := S) hhead_supp]
    have h01 : u1.powSucc 0 ≠ u1.powSucc 1 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have h02 : u1.powSucc 0 ≠ u1.powSucc 2 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have h03 : u1.powSucc 0 ≠ u1.powSucc 3 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have h12 : u1.powSucc 1 ≠ u1.powSucc 2 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have h13 : u1.powSucc 1 ≠ u1.powSucc 3 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have h23 : u1.powSucc 2 ≠ u1.powSucc 3 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have hS : ∑ w ∈ S, (if w.length ≤ 4 then r.eval w else 0) =
        (if (u1.powSucc 0).length ≤ 4 then r.eval (u1.powSucc 0) else 0) +
        (if (u1.powSucc 1).length ≤ 4 then r.eval (u1.powSucc 1) else 0) +
        (if (u1.powSucc 2).length ≤ 4 then r.eval (u1.powSucc 2) else 0) +
        (if (u1.powSucc 3).length ≤ 4 then r.eval (u1.powSucc 3) else 0) := by
      simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03,
        h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
      ring
    rw [hS]
    simp only [hr_eq, NonemptyWord.length_powSucc, u1, NonemptyWord.length_singleton]
    norm_num
  have htail_val : tailMass r.eval 4 = 5 / 16 := by
    linarith [headMass_eq_one_sub_tailMass r.eval 4, hhead_val]
  rw [htail_val]
  norm_num [ε]

/-- Repetition count `K ≥ 1` ensuring `(1 - α) ^ K < η / 2` for `α ∈ (0, 1)` and `η > 0`. -/
noncomputable def starRepeatBound (α η : ℝ) : ℕ :=
  max 1 (Nat.floor (Real.log (η / 2) / Real.log (1 - α)) + 1)

private theorem one_le_starRepeatBound (α η : ℝ) : 1 ≤ starRepeatBound α η :=
  le_max_left _ _

private theorem pow_starRepeatBound_lt {α η : ℝ} (h0 : 0 < α) (h1 : α < 1) (hη : 0 < η) :
    (1 - α) ^ starRepeatBound α η < η / 2 := by
  by_cases hbig : 1 ≤ η / 2
  · have hpos : 0 < starRepeatBound α η := one_le_starRepeatBound α η
    have hlt1 : (1 - α) ^ starRepeatBound α η < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) hpos.ne'
    linarith
  · push Not at hbig
    have hlog_neg : Real.log (1 - α) < 0 := Real.log_neg (by linarith) (by linarith)
    have hq_lt : Real.log (η / 2) / Real.log (1 - α) < (starRepeatBound α η : ℝ) := by
      have hfl : Real.log (η / 2) / Real.log (1 - α) <
          (Nat.floor (Real.log (η / 2) / Real.log (1 - α)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (Nat.floor (Real.log (η / 2) / Real.log (1 - α)) + 1 : ℕ) ≤
          starRepeatBound α η := le_max_right _ _
      have hle' : (Nat.floor (Real.log (η / 2) / Real.log (1 - α)) : ℝ) + 1 ≤
          (starRepeatBound α η : ℝ) := by exact_mod_cast hle
      linarith
    have hmul : (starRepeatBound α η : ℝ) * Real.log (1 - α) < Real.log (η / 2) := by
      have h := mul_lt_mul_of_neg_right hq_lt hlog_neg
      rwa [div_mul_cancel₀ _ hlog_neg.ne] at h
    have hpow : (1 - α) ^ starRepeatBound α η =
        Real.exp ((starRepeatBound α η : ℝ) * Real.log (1 - α)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < 1 - α), mul_comm]
    rw [hpow, ← Real.exp_log (by linarith : 0 < η / 2)]
    exact Real.exp_lt_exp.mpr hmul

/-- **Repaired recursive SRE truncation length** (`main.tex:653-658`):
computes a truncation threshold `θ = sreTruncLen r η` from the syntax of `r` alone such that
`tailMass r.eval θ < η`. -/
noncomputable def sreTruncLen : SRE A → ℝ → ℕ
  | SRE.char _, _ => 1
  | SRE.choice _ _ _ r₁ r₂, η => max (sreTruncLen r₁ η) (sreTruncLen r₂ η)
  | SRE.concat r₁ r₂, η => sreTruncLen r₁ (η / 2) + sreTruncLen r₂ (η / 2)
  | SRE.star α _ _ r, η =>
      let K := starRepeatBound α η
      K * sreTruncLen r (η / (2 * (K : ℝ)))

/-- **Soundness of `sreTruncLen`**: for every SRE `r` and target tail mass `η > 0`,
`P_{⟦r⟧}(|w| > sreTruncLen r η) < η`. -/
theorem tailMass_sreTruncLen_lt :
    ∀ (r : SRE A) {η : ℝ}, 0 < η → tailMass r.eval (sreTruncLen r η) < η
  | SRE.char a, η, hη => by
    rw [sreTruncLen, SRE.eval_char,
      tailMass_diracDist_of_le (NonemptyWord.singleton a) (by simp)]
    exact hη
  | SRE.choice α h0 h1 r₁ r₂, η, hη => by
    rw [sreTruncLen, SRE.eval_choice, tailMass_convexComb]
    have ht1 : tailMass r₁.eval (max (sreTruncLen r₁ η) (sreTruncLen r₂ η)) < η :=
      (tailMass_anti r₁.eval (le_max_left _ _)).trans_lt (tailMass_sreTruncLen_lt r₁ hη)
    have ht2 : tailMass r₂.eval (max (sreTruncLen r₁ η) (sreTruncLen r₂ η)) < η :=
      (tailMass_anti r₂.eval (le_max_right _ _)).trans_lt (tailMass_sreTruncLen_lt r₂ hη)
    have hmul1 : α * tailMass r₁.eval (max (sreTruncLen r₁ η) (sreTruncLen r₂ η)) < α * η :=
      mul_lt_mul_of_pos_left ht1 h0
    have hmul2 : (1 - α) * tailMass r₂.eval (max (sreTruncLen r₁ η) (sreTruncLen r₂ η)) <
        (1 - α) * η := mul_lt_mul_of_pos_left ht2 (by linarith)
    linarith
  | SRE.concat r₁ r₂, η, hη => by
    rw [sreTruncLen, SRE.eval_concat]
    have h1 := tailMass_sreTruncLen_lt r₁ (by linarith : 0 < η / 2)
    have h2 := tailMass_sreTruncLen_lt r₂ (by linarith : 0 < η / 2)
    exact (tailMass_cauchyProdDist_le r₁.eval r₂.eval _ _).trans_lt (by linarith)
  | SRE.star α h0 h1 r, η, hη => by
    rw [sreTruncLen, SRE.eval_star]
    set K := starRepeatBound α η
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast one_le_starRepeatBound α η
    have hηK : 0 < η / (2 * (K : ℝ)) := by positivity
    have hsub := tailMass_sreTruncLen_lt r hηK
    have hpow := pow_starRepeatBound_lt h0 h1 hη
    have hmul : (K : ℝ) * tailMass r.eval (sreTruncLen r (η / (2 * (K : ℝ)))) < η / 2 := by
      have h := mul_lt_mul_of_pos_left hsub hK_pos
      have hval : (K : ℝ) * (η / (2 * (K : ℝ))) = η / 2 := by field_simp
      rwa [hval] at h
    exact (tailMass_discountedKleeneStar_le r.eval h0 h1 K _).trans_lt (by linarith)

private def HasExpMoment (p : StochasticLanguage A) : Prop :=
  ∃ lam > 0, Summable (fun w : NonemptyWord A ↦ Real.exp (lam * (w.length : ℝ)) * p w)

private theorem isSubexponentialDist_of_hasExpMoment {p : StochasticLanguage A}
    (hp : HasExpMoment p) : IsSubexponentialDist p := by
  rcases hp with ⟨lam, hlam, hsumm⟩
  rw [isSubexponentialDist_iff]
  set M := ∑' w : NonemptyWord A, Real.exp (lam * (w.length : ℝ)) * p w
  have hM_pos : 0 < M := by
    have hp_has : HasSum (fun w : NonemptyWord A ↦ p w) 1 := by
      simpa [StochasticLanguage.apply_eq_prob] using p.hasSum_one
    have hle : (1 : ℝ) ≤ M := by
      rw [← hp_has.tsum_eq]
      refine hp_has.summable.tsum_le_tsum (fun w ↦ ?_) hsumm
      have hge1 : 1 ≤ Real.exp (lam * (w.length : ℝ)) :=
        Real.one_le_exp (mul_nonneg hlam.le (Nat.cast_nonneg _))
      nlinarith [p.apply_nonneg w]
    linarith
  refine ⟨M, hM_pos, lam⁻¹, inv_pos.mpr hlam, fun t _ ↦ ?_⟩
  rw [tailMassGe_eq]
  have hpw : ∀ w : NonemptyWord A,
      (if t ≤ (w.length : ℝ) then p w else 0) ≤
        Real.exp (-t / lam⁻¹) * (Real.exp (lam * (w.length : ℝ)) * p w) := by
    intro w
    split_ifs with hle
    · have hexp_ge : 1 ≤ Real.exp (-t / lam⁻¹) * Real.exp (lam * (w.length : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : -t / lam⁻¹ + lam * (w.length : ℝ) = lam * ((w.length : ℝ) - t) := by
          field_simp; ring
        rw [this]
        exact mul_nonneg hlam.le (by linarith)
      nlinarith [p.apply_nonneg w]
    · exact mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) (p.apply_nonneg w))
  have hle := (summable_tailMassGe p t).tsum_le_tsum hpw (hsumm.mul_left _)
  rw [tsum_mul_left] at hle
  linarith

private theorem hasExpMoment_sre : ∀ r : SRE A, HasExpMoment r.eval
  | SRE.char a => by
    refine ⟨1, zero_lt_one, ?_⟩
    refine summable_of_ne_finset_zero (s := {NonemptyWord.singleton a}) fun w hw ↦ ?_
    simp only [Finset.mem_singleton] at hw
    rw [SRE.eval_char, diracDist_of_ne hw, mul_zero]
  | SRE.choice α h0 h1 r₁ r₂ => by
    rcases hasExpMoment_sre r₁ with ⟨lam₁, hlam₁, hs₁⟩
    rcases hasExpMoment_sre r₂ with ⟨lam₂, hlam₂, hs₂⟩
    refine ⟨min lam₁ lam₂, lt_min hlam₁ hlam₂, ?_⟩
    have h1 : Summable (fun w ↦ Real.exp (min lam₁ lam₂ * (w.length : ℝ)) * r₁.eval w) :=
      Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (Real.exp_nonneg _) (r₁.eval.apply_nonneg w))
        (fun w ↦ mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
          (r₁.eval.apply_nonneg w)) hs₁
    have h2 : Summable (fun w ↦ Real.exp (min lam₁ lam₂ * (w.length : ℝ)) * r₂.eval w) :=
      Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (Real.exp_nonneg _) (r₂.eval.apply_nonneg w))
        (fun w ↦ mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
          (r₂.eval.apply_nonneg w)) hs₂
    have hadd := (h1.mul_left α).add (h2.mul_left (1 - α))
    exact hadd.congr fun w ↦ by rw [SRE.eval_choice, convexComb_apply]; ring
  | SRE.concat r₁ r₂ => by
    rcases hasExpMoment_sre r₁ with ⟨lam₁, hlam₁, hs₁⟩
    rcases hasExpMoment_sre r₂ with ⟨lam₂, hlam₂, hs₂⟩
    let lam := min lam₁ lam₂
    have hlam : 0 < lam := lt_min hlam₁ hlam₂
    have h1 : Summable (fun w ↦ Real.exp (lam * (w.length : ℝ)) * r₁.eval w) :=
      Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (Real.exp_nonneg _) (r₁.eval.apply_nonneg w))
        (fun w ↦ mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
          (r₁.eval.apply_nonneg w)) hs₁
    have h2 : Summable (fun w ↦ Real.exp (lam * (w.length : ℝ)) * r₂.eval w) :=
      Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (Real.exp_nonneg _) (r₂.eval.apply_nonneg w))
        (fun w ↦ mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
          (r₂.eval.apply_nonneg w)) hs₂
    have hprod := hasSum_cauchyProd
      (fun w ↦ mul_nonneg (Real.exp_nonneg _) (r₁.eval.apply_nonneg w))
      (fun w ↦ mul_nonneg (Real.exp_nonneg _) (r₂.eval.apply_nonneg w))
      h1.hasSum h2.hasSum
    refine ⟨lam, hlam, hprod.summable.congr fun w ↦ ?_⟩
    rw [SRE.eval_concat, cauchyProdDist_apply, cauchyProd_eq_takeSplit_dropSplit,
      cauchyProd_eq_takeSplit_dropSplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hlen : ((takeSplit w t).length : ℝ) + ((dropSplit w t).length : ℝ) = (w.length : ℝ) := by
      rw [takeSplit_length, dropSplit_length]
      have := t.2
      exact_mod_cast (by omega : (t.1 + 1) + (w.length - (t.1 + 1)) = w.length)
    have hexp : Real.exp (lam * ((takeSplit w t).length : ℝ)) *
        Real.exp (lam * ((dropSplit w t).length : ℝ)) = Real.exp (lam * (w.length : ℝ)) := by
      rw [← Real.exp_add, ← mul_add, hlen]
    calc Real.exp (lam * ((takeSplit w t).length : ℝ)) * r₁.eval (takeSplit w t) *
          (Real.exp (lam * ((dropSplit w t).length : ℝ)) * r₂.eval (dropSplit w t))
        = (Real.exp (lam * ((takeSplit w t).length : ℝ)) *
            Real.exp (lam * ((dropSplit w t).length : ℝ))) *
          (r₁.eval (takeSplit w t) * r₂.eval (dropSplit w t)) := by ring
      _ = Real.exp (lam * (w.length : ℝ)) *
          (r₁.eval (takeSplit w t) * r₂.eval (dropSplit w t)) := by rw [hexp]
  | SRE.star α h0 h1 r => by
    classical
    rcases hasExpMoment_sre r with ⟨lam₀, hlam₀, hs₀⟩
    have hbase : Summable (fun w : NonemptyWord A ↦ Real.exp (lam₀ * (w.length : ℝ)) * r.eval w) :=
      hs₀
    let δ : ℝ := α / (2 * (1 - α))
    have hδ_pos : 0 < δ := by positivity
    have hev : ∀ᶠ S : Finset (NonemptyWord A) in atTop,
        (∑' w, Real.exp (lam₀ * (w.length : ℝ)) * r.eval w) - δ / 2 <
          ∑ w ∈ S, Real.exp (lam₀ * (w.length : ℝ)) * r.eval w :=
      hbase.hasSum.eventually (Ioi_mem_nhds (by linarith))
    rcases hev.exists with ⟨S, hS⟩
    let L : ℕ := S.sup NonemptyWord.length + 1
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    let lam : ℝ := min lam₀ (Real.log (1 + δ / 2) / (L : ℝ))
    have hlam_pos : 0 < lam := lt_min hlam₀ (div_pos (Real.log_pos (by linarith)) hL_pos)
    have hlam_le : lam ≤ lam₀ := min_le_left _ _
    let f : FormalSeries A ℝ := fun w ↦ Real.exp (lam * (w.length : ℝ)) * r.eval w
    have hf_nn : ∀ w, 0 ≤ f w := fun w ↦ mul_nonneg (Real.exp_nonneg _) (r.eval.apply_nonneg w)
    have hf_le0 : ∀ w, f w ≤ Real.exp (lam₀ * (w.length : ℝ)) * r.eval w := fun w ↦
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam_le (Nat.cast_nonneg _)))
        (r.eval.apply_nonneg w)
    have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nn hf_le0 hbase
    have hM_lt : (1 - α) * (∑' w, f w) < 1 := by
      have hsplit : ∑' w, f w =
          (∑ w ∈ S, f w) + (∑' w, if w ∉ S then f w else 0) := by
        have hcomp : Summable (fun w ↦ if w ∉ S then f w else 0) :=
          Summable.of_nonneg_of_le (fun w ↦ by by_cases hw : w ∈ S <;> simp [hw, hf_nn w])
            (fun w ↦ by by_cases hw : w ∈ S <;> simp [hw, hf_nn w]) hf_summ
        have hS_sum : HasSum (fun w ↦ if w ∈ S then f w else 0) (∑ w ∈ S, f w) := by
          have h : HasSum (fun w ↦ if w ∈ S then f w else 0)
              (∑ w ∈ S, if w ∈ S then f w else 0) :=
            hasSum_sum_of_ne_finset_zero fun w hw ↦ by simp [hw]
          simpa [Finset.sum_ite_mem] using h
        have htot := hS_sum.add hcomp.hasSum
        have heq : (fun w ↦ (if w ∈ S then f w else 0) + (if w ∉ S then f w else 0)) = f := by
          ext w; by_cases hw : w ∈ S <;> simp [hw]
        rw [heq] at htot
        exact htot.tsum_eq
      have hhead : ∑ w ∈ S, f w ≤ 1 + δ / 2 := by
        have hlog_nn : 0 ≤ Real.log (1 + δ / 2) / (L : ℝ) :=
          div_nonneg (Real.log_nonneg (by linarith)) hL_pos.le
        calc ∑ w ∈ S, f w
            ≤ ∑ w ∈ S, (1 + δ / 2) * r.eval w := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              have hwL : (w.length : ℝ) ≤ (L : ℝ) := by
                have hsup : w.length ≤ S.sup NonemptyWord.length := Finset.le_sup hw
                exact_mod_cast (by omega : w.length ≤ L)
              have hexp : Real.exp (lam * (w.length : ℝ)) ≤ 1 + δ / 2 := by
                calc Real.exp (lam * (w.length : ℝ))
                    ≤ Real.exp ((Real.log (1 + δ / 2) / (L : ℝ)) * (L : ℝ)) :=
                      Real.exp_le_exp.mpr (mul_le_mul (min_le_right _ _) hwL
                        (Nat.cast_nonneg _) hlog_nn)
                  _ = 1 + δ / 2 := by
                      rw [div_mul_cancel₀ _ hL_pos.ne', Real.exp_log (by linarith)]
              exact mul_le_mul_of_nonneg_right hexp (r.eval.apply_nonneg w)
          _ = (1 + δ / 2) * ∑ w ∈ S, r.eval w := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 + δ / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              have hr_has : HasSum (fun w : NonemptyWord A ↦ r.eval w) 1 := by
                simpa [StochasticLanguage.apply_eq_prob] using r.eval.hasSum_one
              rw [← hr_has.tsum_eq]
              exact hr_has.summable.sum_le_tsum S (fun w _ ↦ r.eval.apply_nonneg w)
          _ = 1 + δ / 2 := mul_one _
      have htail : (∑' w, if w ∉ S then f w else 0) ≤ δ / 2 := by
        have hbase_nn : ∀ w, 0 ≤ Real.exp (lam₀ * (w.length : ℝ)) * r.eval w := fun w ↦
          mul_nonneg (Real.exp_nonneg _) (r.eval.apply_nonneg w)
        have hcomp0 : Summable (fun w ↦
            if w ∉ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0) :=
          Summable.of_nonneg_of_le (fun w ↦ by by_cases hw : w ∈ S <;> simp [hw, hbase_nn w])
            (fun w ↦ by by_cases hw : w ∈ S <;> simp [hw, hbase_nn w]) hbase
        have hcomp : Summable (fun w ↦ if w ∉ S then f w else 0) :=
          Summable.of_nonneg_of_le (fun w ↦ by by_cases hw : w ∈ S <;> simp [hw, hf_nn w])
            (fun w ↦ by by_cases hw : w ∈ S <;> simp [hw, hf_nn w]) hf_summ
        have hle_comp : (∑' w, if w ∉ S then f w else 0) ≤
            ∑' w, if w ∉ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0 :=
          hcomp.tsum_le_tsum (fun w ↦ by by_cases hw : w ∈ S <;> simp [hw, hf_le0 w]) hcomp0
        have hsplit0 : (∑ w ∈ S, Real.exp (lam₀ * (w.length : ℝ)) * r.eval w) +
            (∑' w, if w ∉ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0) =
            ∑' w, Real.exp (lam₀ * (w.length : ℝ)) * r.eval w := by
          have hS0 : HasSum (fun w ↦
              if w ∈ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0)
              (∑ w ∈ S, Real.exp (lam₀ * (w.length : ℝ)) * r.eval w) := by
            have h : HasSum (fun w ↦
                if w ∈ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0)
                (∑ w ∈ S, if w ∈ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0) :=
              hasSum_sum_of_ne_finset_zero fun w hw ↦ by simp [hw]
            simpa [Finset.sum_ite_mem] using h
          have htot := hS0.add hcomp0.hasSum
          have heq : (fun w ↦ (if w ∈ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0) +
              (if w ∉ S then Real.exp (lam₀ * (w.length : ℝ)) * r.eval w else 0)) =
              fun w ↦ Real.exp (lam₀ * (w.length : ℝ)) * r.eval w := by
            ext w; by_cases hw : w ∈ S <;> simp [hw]
          rw [heq] at htot
          exact htot.tsum_eq.symm
        linarith
      have hM_le : ∑' w, f w ≤ 1 + δ := by linarith
      have hcalc : (1 - α) * (1 + δ) = 1 - α / 2 := by
        have hne : 1 - α ≠ 0 := by linarith
        dsimp only [δ]
        field_simp
        ring
      nlinarith
    have hpow_exp : ∀ (k : ℕ) (w : NonemptyWord A),
        cauchyPowSucc f k w = Real.exp (lam * (w.length : ℝ)) * cauchyPowSucc r.eval k w := by
      intro k
      induction k with
      | zero => intro w; simp [f]
      | succ k ih =>
        intro w
        rw [cauchyPowSucc_succ, cauchyPowSucc_succ, cauchyProd_eq_takeSplit_dropSplit,
          cauchyProd_eq_takeSplit_dropSplit, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [ih]
        have hlen :
            ((takeSplit w t).length : ℝ) + ((dropSplit w t).length : ℝ) = (w.length : ℝ) := by
          rw [takeSplit_length, dropSplit_length]
          have := t.2
          exact_mod_cast (by omega : (t.1 + 1) + (w.length - (t.1 + 1)) = w.length)
        have hexp : Real.exp (lam * ((takeSplit w t).length : ℝ)) *
            Real.exp (lam * ((dropSplit w t).length : ℝ)) = Real.exp (lam * (w.length : ℝ)) := by
          rw [← Real.exp_add, ← mul_add, hlen]
        dsimp only [f]
        calc Real.exp (lam * ((takeSplit w t).length : ℝ)) * r.eval (takeSplit w t) *
              (Real.exp (lam * ((dropSplit w t).length : ℝ)) *
                cauchyPowSucc r.eval k (dropSplit w t))
            = (Real.exp (lam * ((takeSplit w t).length : ℝ)) *
                Real.exp (lam * ((dropSplit w t).length : ℝ))) *
              (r.eval (takeSplit w t) * cauchyPowSucc r.eval k (dropSplit w t)) := by ring
          _ = Real.exp (lam * (w.length : ℝ)) *
              (r.eval (takeSplit w t) * cauchyPowSucc r.eval k (dropSplit w t)) := by rw [hexp]
    refine ⟨lam, hlam_pos, ?_⟩
    set M := ∑' w, f w
    have hM_nn : 0 ≤ M := tsum_nonneg hf_nn
    have hterm_nn : ∀ (k : ℕ) (w : NonemptyWord A),
        0 ≤ α * (1 - α) ^ k * cauchyPowSucc f k w := fun k w ↦
      mul_nonneg (mul_nonneg h0.le (pow_nonneg (by linarith) _)) (cauchyPowSucc_nonneg hf_nn k w)
    have hgeom : Summable (fun k : ℕ ↦ α * M * ((1 - α) * M) ^ k) :=
      (summable_geometric_of_lt_one (mul_nonneg (by linarith) hM_nn) hM_lt).mul_left (α * M)
    have henn_ne_top :
        (∑' w : NonemptyWord A, ENNReal.ofReal
          (Real.exp (lam * (w.length : ℝ)) * (SRE.star α h0 h1 r).eval w)) ≠ ⊤ := by
      have hinner : ∀ w : NonemptyWord A,
          ENNReal.ofReal (Real.exp (lam * (w.length : ℝ)) * (SRE.star α h0 h1 r).eval w) =
            ∑' k : ℕ, ENNReal.ofReal (α * (1 - α) ^ k * cauchyPowSucc f k w) := by
        intro w
        have hhas : HasSum (fun k : ℕ ↦ α * (1 - α) ^ k * cauchyPowSucc f k w)
            (Real.exp (lam * (w.length : ℝ)) * (SRE.star α h0 h1 r).eval w) := by
          have hprob : HasSum (fun k : ℕ ↦ α * (1 - α) ^ k * cauchyPowSucc r.eval k w)
              ((SRE.star α h0 h1 r).eval w) := by
            rw [SRE.eval_star, discountedKleeneStar_apply]
            refine hasSum_sum_of_ne_finset_zero (s := Finset.range w.length) fun k hk ↦ ?_
            simp only [Finset.mem_range, not_lt] at hk
            rw [cauchyPowSucc_eq_zero_of_length_lt r.eval k w (by omega), mul_zero]
          have h := hprob.mul_left (Real.exp (lam * (w.length : ℝ)))
          refine h.congr_fun fun k ↦ ?_
          rw [hpow_exp k w]
          ring
        rw [← hhas.tsum_eq]
        exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hterm_nn k w) hhas.summable
      simp_rw [hinner]
      rw [tsum_comm]
      have hslice : ∀ k : ℕ,
          (∑' w : NonemptyWord A, ENNReal.ofReal (α * (1 - α) ^ k * cauchyPowSucc f k w)) =
            ENNReal.ofReal (α * M * ((1 - α) * M) ^ k) := by
        intro k
        have hk := (hasSum_cauchyPowSucc hf_nn hf_summ.hasSum k).mul_left (α * (1 - α) ^ k)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun w ↦ hterm_nn k w) hk.summable, hk.tsum_eq]
        congr 1
        rw [pow_succ', mul_pow]
        ring
      simp_rw [hslice]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal henn_ne_top).congr fun w ↦
      ENNReal.toReal_ofReal
        (mul_nonneg (Real.exp_nonneg _) ((SRE.star α h0 h1 r).eval.apply_nonneg w))

/-- Every stochastic regular expression denotes a sub-exponential distribution
(`main.tex:523, 659`). -/
theorem SRE.isSubexponential (r : SRE A) : IsSubexponentialDist r.eval :=
  isSubexponentialDist_of_hasExpMoment (hasExpMoment_sre r)

end SRETruncation

section SinkCollapsedTruncation

variable {A : Type*}

/-- Non-empty words of length at most `θ`. -/
abbrev BoundedWord (A : Type*) (θ : ℕ) := { w : NonemptyWord A // w.length ≤ θ }

/-- Finite sink-collapsed domain `Σ^{≤ θ} ∪ {⊥}` for length truncation at threshold `θ`. -/
abbrev TruncDomain (A : Type*) (θ : ℕ) := Option (BoundedWord A θ)

private theorem fin_val_eq_of_heq {a b : ℕ} (hab : a = b) {x : Fin a} {y : Fin b}
    (h : HEq x y) : x.1 = y.1 := by
  subst hab
  cases h
  rfl

/-- Equivalence between `BoundedWord A θ` and `Σ k : Fin θ, (Fin (k + 1) → A)`. -/
def boundedWordEquivSigma (A : Type*) (θ : ℕ) :
    BoundedWord A θ ≃ Σ k : Fin θ, Fin (k.1 + 1) → A where
  toFun w :=
    ⟨⟨w.1.length - 1, by have := w.1.length_pos; have := w.2; omega⟩,
      fun i ↦ w.1.toList[i.1]'(by
        have hi : i.1 < w.1.length - 1 + 1 := i.2
        have hpos := w.1.length_pos
        have hwl : w.1.length = w.1.toList.length := rfl
        omega)⟩
  invFun p :=
    ⟨⟨List.ofFn p.2, by
      intro h; have := congrArg List.length h
      simp at this⟩, by
      change (List.ofFn p.2).length ≤ θ
      rw [List.length_ofFn]
      have := p.1.2; omega⟩
  left_inv w := by
    apply Subtype.ext
    apply NonemptyWord.ext
    change List.ofFn (fun i : Fin (w.1.length - 1 + 1) ↦ w.1.toList[i.1]'_) = w.1.toList
    have hpos := w.1.length_pos
    have hwl : w.1.length = w.1.toList.length := rfl
    have hlen : w.1.length - 1 + 1 = w.1.toList.length := by omega
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi _ ↦ ?_
    rw [List.getElem_ofFn]
  right_inv p := by
    rcases p with ⟨k, f⟩
    have hlen : (List.ofFn f).length - 1 = k.1 := by simp [List.length_ofFn]
    have hfst : (⟨(List.ofFn f).length - 1, by
        rw [List.length_ofFn]; have := k.2; omega⟩ : Fin θ) = k := Fin.ext hlen
    refine Sigma.ext hfst ?_
    have hlen' : (⟨List.ofFn f, by intro h; have := congrArg List.length h; simp at this⟩ :
        NonemptyWord A).length - 1 + 1 = k.1 + 1 := by
      change (List.ofFn f).length - 1 + 1 = k.1 + 1
      rw [hlen]
    refine Function.hfunext (congrArg Fin hlen') fun i j hij ↦ ?_
    have hval : i.1 = j.1 := fin_val_eq_of_heq hlen' hij
    dsimp only
    rw [List.getElem_ofFn]
    exact heq_of_eq (congrArg f (Fin.ext hval))

/-- `BoundedWord A θ` is finite whenever `A` is finite. -/
noncomputable instance instFintypeBoundedWord [Fintype A] (θ : ℕ) :
    Fintype (BoundedWord A θ) :=
  Fintype.ofEquiv _ (boundedWordEquivSigma A θ).symm

/-- Exact cardinality of `TruncDomain A θ`: `1 + ∑_{k < θ} |A|^(k + 1)`. -/
theorem card_truncDomain [Fintype A] (θ : ℕ) :
    Fintype.card (TruncDomain A θ) = 1 + ∑ k ∈ Finset.range θ, (Fintype.card A) ^ (k + 1) := by
  rw [Fintype.card_option, Fintype.card_congr (boundedWordEquivSigma A θ), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Fintype.card A) ^ (k + 1)) θ, add_comm]

/-- Support-size upper bound `|TruncDomain A θ| ≤ |A|^(θ + 1)` whenever `|A| ≥ 2`
(`main.tex:685, 707`). -/
theorem card_truncDomain_le_pow [Fintype A] (hA : 2 ≤ Fintype.card A) (θ : ℕ) :
    Fintype.card (TruncDomain A θ) ≤ (Fintype.card A) ^ (θ + 1) := by
  rw [card_truncDomain]
  induction θ with
  | zero => simp; omega
  | succ θ ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    conv_rhs => rw [pow_succ']
    have h2 : 2 * (Fintype.card A) ^ (θ + 1) ≤ Fintype.card A * (Fintype.card A) ^ (θ + 1) :=
      Nat.mul_le_mul_right _ hA
    omega

/-- Map collapsing all words of length `> θ` to the sink `none`. -/
def truncMap (θ : ℕ) (w : NonemptyWord A) : TruncDomain A θ :=
  if h : w.length ≤ θ then some ⟨w, h⟩ else none

/-- Sink-collapsed truncated distribution `P.toPMF.map (truncMap θ)` on `TruncDomain A θ`. -/
noncomputable def truncPMF (θ : ℕ) (p : StochasticLanguage A) : PMF (TruncDomain A θ) :=
  p.toPMF.map (truncMap θ)

/-- Unfolding identity for `truncPMF`. -/
theorem truncPMF_eq (θ : ℕ) (p : StochasticLanguage A) :
    truncPMF θ p = p.toPMF.map (truncMap θ) := by rfl

/-- Mass of `truncPMF θ p` at an in-bounds word `some w` equals `p w`. -/
theorem truncPMF_some_toReal (θ : ℕ) (p : StochasticLanguage A) (w : BoundedWord A θ) :
    (truncPMF θ p (some w)).toReal = p w.1 := by
  rw [truncPMF, PMF.map_apply, tsum_eq_single w.1]
  · simp [truncMap, w.2, p.apply_nonneg]
  · intro u hu
    have hne : some w ≠ truncMap θ u := by
      dsimp only [truncMap]
      split_ifs with h
      · intro heq; exact hu (congrArg Subtype.val (Option.some.inj heq)).symm
      · exact Option.some_ne_none w
    simp [hne]

/-- Mass of `truncPMF θ p` at the sink `none` equals `tailMass p θ`. -/
theorem truncPMF_none_toReal (θ : ℕ) (p : StochasticLanguage A) :
    (truncPMF θ p none).toReal = tailMass p θ := by
  rw [truncPMF, PMF.map_apply, tailMass_eq]
  rw [ENNReal.tsum_toReal_eq (fun w ↦ by
    split_ifs <;> [exact p.toPMF.apply_ne_top w; exact ENNReal.zero_ne_top])]
  congr 1; ext w
  by_cases h : w.length ≤ θ
  · have hnot : ¬ θ < w.length := by omega
    have hne : (none : TruncDomain A θ) ≠ truncMap θ w := by
      simp [truncMap, h]
    simp [hne, hnot]
  · have hgt : θ < w.length := by omega
    have heq : (none : TruncDomain A θ) = truncMap θ w := by
      simp [truncMap, h]
    simp [heq, hgt, p.apply_nonneg]

/-- Exact formula for `2 * dist (truncPMF θ p) (truncPMF θ q)` on `TruncDomain A θ`. -/
theorem two_mul_dist_truncPMF [Fintype A] (θ : ℕ) (p q : StochasticLanguage A) :
    2 * dist (truncPMF θ p) (truncPMF θ q) =
      |tailMass p θ - tailMass q θ| + ∑ w : BoundedWord A θ, |p w.1 - q w.1| := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hcancel : 2 * ((∑ x : TruncDomain A θ,
      |(truncPMF θ p x).toReal - (truncPMF θ q x).toReal|) / 2) =
      ∑ x : TruncDomain A θ, |(truncPMF θ p x).toReal - (truncPMF θ q x).toReal| := by ring
  rw [hcancel, Fintype.sum_option, truncPMF_none_toReal, truncPMF_none_toReal]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [truncPMF_some_toReal, truncPMF_some_toReal]

private theorem l1Dist_split_bounded [Fintype A] (θ : ℕ) (p q : StochasticLanguage A) :
    l1Dist p q = (∑ w : BoundedWord A θ, |p w.1 - q w.1|) +
      ∑' w : NonemptyWord A, if θ < w.length then |p w - q w| else 0 := by
  classical
  rw [l1Dist_eq]
  have hhead_summ : Summable (fun w : NonemptyWord A ↦ if w.length ≤ θ then |p w - q w| else 0) :=
    Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
      (fun w ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub p q)
  have htail_summ : Summable (fun w : NonemptyWord A ↦ if θ < w.length then |p w - q w| else 0) :=
    Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
      (fun w ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub p q)
  have hsum : (∑' w, if w.length ≤ θ then |p w - q w| else 0) +
      (∑' w, if θ < w.length then |p w - q w| else 0) = ∑' w, |p w - q w| := by
    rw [← hhead_summ.tsum_add htail_summ]
    congr 1; ext w
    by_cases h : w.length ≤ θ
    · have hnot : ¬ θ < w.length := by omega
      simp [h, hnot]
    · have hgt : θ < w.length := by omega
      simp [h, hgt]
  rw [← hsum]
  congr 1
  let S : Finset (NonemptyWord A) := Finset.univ.image (fun w : BoundedWord A θ ↦ w.1)
  rw [tsum_eq_sum (s := S) (fun w hw ↦ ?_)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [w.2]
  · by_cases h : w.length ≤ θ
    · exfalso; exact hw (Finset.mem_image.mpr ⟨(⟨w, h⟩ : BoundedWord A θ), Finset.mem_univ _, rfl⟩)
    · simp [h]

/-- **Contraction bound (data processing)**:
sink-collapsed truncation never increases `ℓ₁` distance:
`2 * dist (truncPMF θ p) (truncPMF θ q) ≤ ‖p - q‖₁`. -/
theorem two_mul_dist_truncPMF_le_l1Dist [Fintype A] (θ : ℕ) (p q : StochasticLanguage A) :
    2 * dist (truncPMF θ p) (truncPMF θ q) ≤ l1Dist p q := by
  rw [two_mul_dist_truncPMF, l1Dist_split_bounded θ p q]
  have htail_summ : Summable (fun w : NonemptyWord A ↦ if θ < w.length then |p w - q w| else 0) :=
    Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
      (fun w ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub p q)
  have htail_le : |tailMass p θ - tailMass q θ| ≤
      ∑' w : NonemptyWord A, if θ < w.length then |p w - q w| else 0 := by
    rw [tailMass_eq, tailMass_eq, ← (summable_tailMass p θ).tsum_sub (summable_tailMass q θ)]
    have heq : (fun w : NonemptyWord A ↦
        (if θ < w.length then p w else 0) - (if θ < w.length then q w else 0)) =
        fun w ↦ if θ < w.length then p w - q w else 0 := by
      ext w; split_ifs <;> ring
    rw [heq]
    have habs_eq : (fun w : NonemptyWord A ↦ |if θ < w.length then p w - q w else 0|) =
        fun w ↦ if θ < w.length then |p w - q w| else 0 := by
      ext w; split_ifs <;> simp
    have hs : Summable (fun w : NonemptyWord A ↦ |if θ < w.length then p w - q w else 0|) := by
      rwa [habs_eq]
    have hnorm := norm_tsum_le_tsum_norm (f := fun w : NonemptyWord A ↦
      if θ < w.length then p w - q w else 0) (by simpa [Real.norm_eq_abs] using hs)
    simpa [Real.norm_eq_abs, habs_eq] using hnorm
  linarith

/-- **Sharp reverse truncation inequality**:
`‖p - q‖₁ ≤ 2 * dist (truncPMF θ p) (truncPMF θ q) + 2 * tailMass q θ`. -/
theorem l1Dist_le_two_mul_dist_truncPMF_add_two_tail [Fintype A] (θ : ℕ)
    (p q : StochasticLanguage A) :
    l1Dist p q ≤ 2 * dist (truncPMF θ p) (truncPMF θ q) + 2 * tailMass q θ := by
  rw [two_mul_dist_truncPMF, l1Dist_split_bounded θ p q]
  have htail_summ : Summable (fun w : NonemptyWord A ↦ if θ < w.length then |p w - q w| else 0) :=
    Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
      (fun w ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub p q)
  have htail_le : (∑' w : NonemptyWord A, if θ < w.length then |p w - q w| else 0) ≤
      tailMass p θ + tailMass q θ := by
    rw [tailMass_eq, tailMass_eq, ← (summable_tailMass p θ).tsum_add (summable_tailMass q θ)]
    refine htail_summ.tsum_le_tsum (fun w ↦ ?_)
      ((summable_tailMass p θ).add (summable_tailMass q θ))
    split_ifs
    · calc |p w - q w| ≤ |p w| + |q w| := abs_sub _ _
        _ = p w + q w := by
            rw [abs_of_nonneg (p.apply_nonneg w), abs_of_nonneg (q.apply_nonneg w)]
    · simp
  have habs : tailMass p θ - tailMass q θ ≤ |tailMass p θ - tailMass q θ| := le_abs_self _
  linarith

end SinkCollapsedTruncation

end

end Papers.arxiv_2508_03826
