module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya, "Random
   Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.Anticoncentration
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2025_17.Defs

/-!
# Anticoncentration, Hypercontractive Truncation, and the DFKO Noise Lemma

Formalizes the anticoncentration, hypercontractive truncation, and DFKO biased noise lemmas from
Section 5 of `lipics-itcs-2025-17`:

* `lemma14_rademacher_anticoncentration`: anticoncentration for linear forms of Rademacher variables
  with small coefficients (`(1 / 64) * exp (-96 t²)`).
* `lemma18_truncation`: hypercontractive second-moment truncation (`W = 36`).
* `lemma19_dfko_noise`: DFKO biased noise anticoncentration (`B = 100`).
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset
open scoped BigOperators

public section

/-! ### Lemma 14: Rademacher linear form anticoncentration -/

section Rademacher

private theorem cosh_denom_bounds {u : ℝ} (hu : |u| ≤ 3 / 10) :
    2 ≤ Real.exp u + Real.exp (-u) ∧
      Real.exp u + Real.exp (-u) ≤ 5 / 2 ∧
      (4 / 5 : ℝ) * u ^ 2 ≤
        u * ((Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u))) ∧
      |(Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u))| ≤ 2 * |u| := by
  have hge2 : 2 ≤ Real.exp u + Real.exp (-u) := by
    linarith [Real.add_one_le_exp u, Real.add_one_le_exp (-u)]
  have nonneg_case {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 3 / 10) :
      Real.exp v + Real.exp (-v) ≤ 5 / 2 ∧
        (4 / 5 : ℝ) * v ^ 2 ≤
          v * ((Real.exp v - Real.exp (-v)) / (Real.exp v + Real.exp (-v))) ∧
        |(Real.exp v - Real.exp (-v)) / (Real.exp v + Real.exp (-v))| ≤ 2 * v := by
    have hsum_pos : 0 < Real.exp v + Real.exp (-v) := by positivity
    have hexp_neg_lo : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
    have hmul_exp : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_pos_hi : Real.exp v ≤ 1 / (1 - v) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 := mul_le_mul_of_nonneg_left hexp_neg_lo (Real.exp_pos v).le
      linarith [hmul_exp]
    have h10_7 : (1 : ℝ) / (1 - v) ≤ 10 / 7 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hexp_pos_hi_num : Real.exp v ≤ 10 / 7 := hexp_pos_hi.trans h10_7
    have hexp_neg_hi : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hsum_hi : Real.exp v + Real.exp (-v) ≤ 5 / 2 := by linarith
    have hexp_pos_sq : 1 + v + v ^ 2 / 2 ≤ Real.exp v := Real.quadratic_le_exp_of_nonneg hv0
    have hexp_neg_sq : Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 :=
      Real.exp_neg_le_one_sub_add_sq_div_two hv0
    have hdiff_lo : 2 * v ≤ Real.exp v - Real.exp (-v) := by linarith
    have hfrac_lo :
        (4 / 5 : ℝ) * v ≤ (Real.exp v - Real.exp (-v)) / (Real.exp v + Real.exp (-v)) := by
      rw [le_div_iff₀ hsum_pos]
      nlinarith
    have hlin_diff : Real.exp v - Real.exp (-v) ≤ 3 * v := by
      have h1div : 1 / (1 - v) ≤ 1 + 10 / 7 * v := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg hv0 (show 0 ≤ 3 / 10 - v by linarith)]
      linarith
    have hdiff_nn : 0 ≤ Real.exp v - Real.exp (-v) := by linarith
    have hsum_ge2 : 2 ≤ Real.exp v + Real.exp (-v) := by
      linarith [Real.add_one_le_exp v, Real.add_one_le_exp (-v)]
    have hfrac_nn : 0 ≤ (Real.exp v - Real.exp (-v)) / (Real.exp v + Real.exp (-v)) :=
      div_nonneg hdiff_nn hsum_pos.le
    refine ⟨hsum_hi, (mul_le_mul_of_nonneg_left hfrac_lo hv0).trans' (by ring_nf; rfl), ?_⟩
    rw [abs_of_nonneg hfrac_nn, div_le_iff₀ hsum_pos]
    nlinarith
  rcases le_total 0 u with hu0 | hu0
  · obtain ⟨h1, h2, h3⟩ := nonneg_case hu0 (by rwa [abs_of_nonneg hu0] at hu)
    exact ⟨hge2, h1, h2, by rwa [abs_of_nonneg hu0]⟩
  · have hnu0 : 0 ≤ -u := neg_nonneg.2 hu0
    have hnu : -u ≤ 3 / 10 := by rwa [abs_of_nonpos hu0] at hu
    obtain ⟨h1, h2, h3⟩ := nonneg_case hnu0 hnu
    have h1' : Real.exp u + Real.exp (-u) ≤ 5 / 2 := by
      simpa [add_comm] using h1
    have h2' :
        (4 / 5 : ℝ) * u ^ 2 ≤
          u * ((Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u))) := by
      have hdiff_neg : Real.exp (-u) - Real.exp (- -u) = -(Real.exp u - Real.exp (-u)) := by
        rw [neg_neg]; ring
      have hsum_comm : Real.exp (-u) + Real.exp (- -u) = Real.exp u + Real.exp (-u) := by
        rw [neg_neg, add_comm]
      rw [hdiff_neg, hsum_comm, neg_div] at h2
      nlinarith
    have h3' : |(Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u))| ≤ 2 * |u| := by
      have hdiff_neg : Real.exp (-u) - Real.exp (- -u) = -(Real.exp u - Real.exp (-u)) := by
        rw [neg_neg]; ring
      have hsum_comm : Real.exp (-u) + Real.exp (- -u) = Real.exp u + Real.exp (-u) := by
        rw [neg_neg, add_comm]
      rw [hdiff_neg, hsum_comm, neg_div, abs_neg] at h3
      rwa [abs_of_nonpos hu0]
    exact ⟨hge2, h1', h2', h3'⟩

private theorem bernoulliAverage_one_half_prod_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool → ℝ) :
    (𝔼 x : ι → Bool, ∏ k, f k (x k)) = ∏ k, ((f k false + f k true) / 2) ∧
      (∀ i, (𝔼 x : ι → Bool, (∏ k, f k (x k)) * signVal (x i)) =
        ((f i false - f i true) / 2) *
          ∏ k ∈ Finset.univ.erase i, ((f k false + f k true) / 2)) ∧
      (∀ i j, i ≠ j →
        (𝔼 x : ι → Bool, (∏ k, f k (x k)) * signVal (x i) * signVal (x j)) =
          ((f i false - f i true) / 2) * ((f j false - f j true) / 2) *
            ∏ k ∈ (Finset.univ.erase i).erase j, ((f k false + f k true) / 2)) := by
  have h0 : (𝔼 x : ι → Bool, ∏ k, f k (x k)) = ∏ k, ((f k false + f k true) / 2) := by
    rw [← bernoulliAverage_one_half, bernoulliAverage_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    ring
  refine ⟨h0, fun i => ?_, fun i j hij => ?_⟩
  · let g (k : ι) (b : Bool) : ℝ := if k = i then f k b * signVal b else f k b
    have hpt (x : ι → Bool) : (∏ k, f k (x k)) * signVal (x i) = ∏ k, g k (x k) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k => g k (x k)) (Finset.mem_univ i)]
      have hg_eq : ∏ k ∈ Finset.univ.erase i, g k (x k) = ∏ k ∈ Finset.univ.erase i, f k (x k) :=
        Finset.prod_congr rfl fun k hk => by simp [g, (Finset.mem_erase.1 hk).1]
      rw [hg_eq]
      simp [g]
      ring
    simp_rw [hpt, ← bernoulliAverage_one_half]
    rw [bernoulliAverage_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [g, signVal_false, signVal_true]
      ring
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [g, (Finset.mem_erase.1 hk).1]
      ring
  · let g (k : ι) (b : Bool) : ℝ :=
      if k = i ∨ k = j then f k b * signVal b else f k b
    have hpt (x : ι → Bool) :
        (∏ k, f k (x k)) * signVal (x i) * signVal (x j) = ∏ k, g k (x k) := by
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (x k)) hj_er,
        ← Finset.mul_prod_erase Finset.univ (fun k => g k (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (x k)) hj_er]
      have hg_eq :
          ∏ k ∈ (Finset.univ.erase i).erase j, g k (x k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) :=
        Finset.prod_congr rfl fun k hk => by
          have hk1 := Finset.mem_erase.1 hk
          have hk2 := Finset.mem_erase.1 hk1.2
          simp [g, hk1.1, hk2.1]
      rw [hg_eq]
      simp [g, hij, hij.symm]
      ring
    simp_rw [hpt, ← bernoulliAverage_one_half]
    rw [bernoulliAverage_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩)]
    have hi_term :
        (1 - 1 / 2) * g i false + (1 / 2 : ℝ) * g i true = (f i false - f i true) / 2 := by
      simp [g, signVal_false, signVal_true]
      ring
    have hj_term :
        (1 - 1 / 2) * g j false + (1 / 2 : ℝ) * g j true = (f j false - f j true) / 2 := by
      simp [g, signVal_false, signVal_true]
      ring
    rw [hi_term, hj_term, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 := Finset.mem_erase.1 hk
    have hk2 := Finset.mem_erase.1 hk1.2
    simp [g, hk1.1, hk2.1]
    ring

/-- **Lemma 14 (Rademacher anticoncentration)**: for a linear form `L(x) = ∑ i, a_i x_i` over
independent uniform signs `x_i ∈ {±1}` with `σ = √(∑ a_i²)` and `|a_i| ≤ σ / (20 t)` (`t > 0`),
`Pr[L(x) ≥ t σ] ≥ (1 / 64) exp(-96 t²)`. -/
public theorem lemma14_rademacher_anticoncentration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (ha : ∀ i, |a i| ≤ √(∑ j, a j ^ 2) / (20 * t)) :
    (1 / 64 : ℝ) * Real.exp (-96 * t ^ 2) ≤
      (dens {x : ι → Bool | t * √(∑ j, a j ^ 2) ≤ ∑ i, a i * signVal (x i)} : ℝ) := by
  classical
  let L : (ι → Bool) → ℝ := fun x => ∑ i, a i * signVal (x i)
  set S2 : ℝ := ∑ j, a j ^ 2
  set σ : ℝ := √S2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS2_nn.eq_or_lt with hS2_eq | hS2_pos
  · have ha0 : ∀ i, a i = 0 := fun i => by
      have hsq : a i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (a j)).1 hS2_eq.symm i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 hsq
    have hσ0 : σ = 0 := by simp [σ, ← hS2_eq]
    have hfilt : ({x : ι → Bool | t * σ ≤ L x} : Finset (ι → Bool)) = Finset.univ := by
      ext x
      simp [L, hσ0, ha0]
    rw [hfilt, dens_univ]
    have hexp_le : Real.exp (-96 * t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    calc (1 / 64 : ℝ) * Real.exp (-96 * t ^ 2)
        ≤ (1 / 64 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ ≤ ((1 : NNRat) : ℝ) := by norm_num
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hS2_pos
  have hσ_sq : σ ^ 2 = S2 := Real.sq_sqrt hS2_nn
  have hsign_sq (b : Bool) : signVal b * signVal b = (1 : ℝ) := by cases b <;> simp
  rcases le_or_gt t (1 / 2) with ht_lo | ht_hi
  · have hL_deg : L ∈ lowDegree ℝ ι 1 := by
      have hL_eq : L = ∑ i : ι, a i • chi ℝ {i} := by
        funext x
        simp [L, chi_singleton, smul_eq_mul]
      rw [hL_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (by simpa using chi_mem_lowDegree (F := ℝ) (ι := ι) {i})
    have hL_mean : 𝔼 x, L x = 0 := by
      have hchi0 (i : ι) : 𝔼 x : ι → Bool, signVal (x i) = 0 := by
        have h1 : (fun x : ι → Bool => signVal (x i)) = chi ℝ {i} := by
          ext x; simp [chi_singleton]
        rw [h1]
        simp [expect_chi]
      simp only [L, Finset.expect_sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_expect, hchi0 i, mul_zero]
    have hL_var : 𝔼 x, (L x - 𝔼 y, L y) ^ 2 = S2 := by
      simp_rw [hL_mean, sub_zero]
      have hsign_prod (i j : ι) :
          (𝔼 x : ι → Bool, signVal (x i) * signVal (x j)) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij
          simp [hsign_sq]
        · have h3 := (bernoulliAverage_one_half_prod_sign (fun _ _ => (1 : ℝ))).2.2 i j hij
          simp only [sub_self, zero_div, zero_mul] at h3
          simpa [hij] using h3
      have hpt (x : ι → Bool) :
          L x ^ 2 = ∑ i, ∑ j, (a i * a j) * (signVal (x i) * signVal (x j)) := by
        simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      calc 𝔼 x, L x ^ 2
          = 𝔼 x, ∑ i, ∑ j, (a i * a j) * (signVal (x i) * signVal (x j)) :=
            Finset.expect_congr rfl fun x _ => hpt x
        _ = ∑ i, ∑ j, (a i * a j) * (𝔼 x : ι → Bool, signVal (x i) * signVal (x j)) := by
            simp only [Finset.expect_sum_comm, ← Finset.mul_expect]
        _ = ∑ i, a i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [hsign_prod i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true, sq]
    have hanti := sq_one_sub_sq_div_nine_pow_le_dens_lt_abs_sub hL_deg
      (by rwa [hL_var]) (t := 1 / 2) (by norm_num) (by norm_num)
    rw [hL_var] at hanti
    simp_rw [hL_mean, sub_zero] at hanti
    have hnum : (1 / 16 : ℝ) ≤ (dens {x : ι → Bool | σ / 2 < |L x|} : ℝ) := by
      have hconst_eq : (1 - (1 / 2 : ℝ) ^ 2) ^ 2 / (9 : ℝ) ^ 1 = 1 / 16 := by norm_num
      have hhalf : (1 / 2 : ℝ) * σ = σ / 2 := by ring
      rw [hconst_eq, hhalf] at hanti
      exact hanti
    let Apos : Finset (ι → Bool) := Finset.univ.filter fun x => σ / 2 < L x
    let Aneg : Finset (ι → Bool) := Finset.univ.filter fun x => L x < -σ / 2
    have hL_not (x : ι → Bool) : L (fun i => !x i) = -L x := by
      simp only [L, signVal_not, mul_neg, Finset.sum_neg_distrib]
    have hcard_eq : #Aneg = #Apos := by
      refine Finset.card_bij (fun x _ i => !x i) (fun x hx => ?_)
        (fun x₁ _ x₂ _ h => funext fun i => by
          have h' := congrFun h i
          revert h'; cases x₁ i <;> cases x₂ i <;> decide)
        (fun y hy => ⟨fun i => !y i, ?_, funext fun i => Bool.not_not _⟩)
      · have hlt : L x < -σ / 2 := (Finset.mem_filter.1 hx).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hL_not]; linarith
      · have hgt : σ / 2 < L y := (Finset.mem_filter.1 hy).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hL_not]; linarith
    have hsub : ({x : ι → Bool | σ / 2 < |L x|} : Finset (ι → Bool)) ⊆ Apos ∪ Aneg := by
      intro x hx
      have hgt : σ / 2 < |L x| := (Finset.mem_filter.1 hx).2
      rcases lt_abs.1 hgt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩)
    have hdens_sub :
        (dens ({x : ι → Bool | σ / 2 < |L x|} : Finset (ι → Bool)) : ℝ) ≤
          (dens Apos : ℝ) + (dens Aneg : ℝ) := by
      calc (dens ({x : ι → Bool | σ / 2 < |L x|} : Finset (ι → Bool)) : ℝ)
          ≤ (dens (Apos ∪ Aneg) : ℝ) := NNRat.cast_le.2 (dens_le_dens hsub)
        _ ≤ (dens Apos : ℝ) + (dens Aneg : ℝ) := by
            simp only [dens, NNRat.cast_div, NNRat.cast_natCast]
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le Apos Aneg)
              (by positivity)
    have hdens_eq : (dens Aneg : ℝ) = (dens Apos : ℝ) := by
      simp [dens, hcard_eq]
    have hdens_pos : (1 / 32 : ℝ) ≤ (dens Apos : ℝ) := by linarith
    have hsub_fin : Apos ⊆ ({x : ι → Bool | t * σ ≤ L x} : Finset (ι → Bool)) := by
      intro x hx
      have hgt : σ / 2 < L x := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      nlinarith
    have hexp_le : Real.exp (-96 * t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    calc (1 / 64 : ℝ) * Real.exp (-96 * t ^ 2)
        ≤ 1 / 64 := by linarith
      _ ≤ 1 / 32 := by norm_num
      _ ≤ (dens Apos : ℝ) := hdens_pos
      _ ≤ (dens {x : ι → Bool | t * σ ≤ L x} : ℝ) := NNRat.cast_le.2 (dens_le_dens hsub_fin)
  · set s : ℝ := 6 * t / σ
    have hs_pos : 0 < s := by positivity
    have hsa (i : ι) : |s * a i| ≤ 3 / 10 := by
      rw [abs_mul, abs_of_pos hs_pos]
      calc s * |a i|
          ≤ (6 * t / σ) * (σ / (20 * t)) :=
            mul_le_mul_of_nonneg_left (ha i) hs_pos.le
        _ = 3 / 10 := by field_simp; ring
    let f (k : ι) (b : Bool) : ℝ := Real.exp (s * a k * signVal b)
    let w (x : ι → Bool) : ℝ := ∏ k, f k (x k)
    have hw_eq (x : ι → Bool) : w x = Real.exp (s * L x) := by
      simp only [w, f, ← Real.exp_sum, L, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    have hw_pos (x : ι → Bool) : 0 < w x := by rw [hw_eq]; exact Real.exp_pos _
    let c (k : ι) : ℝ := (Real.exp (s * a k) + Real.exp (-(s * a k))) / 2
    let d (k : ι) : ℝ := (Real.exp (s * a k) - Real.exp (-(s * a k))) / 2
    have hcf (k : ι) : (f k false + f k true) / 2 = c k := by
      simp [f, c, signVal_false, signVal_true]
    have hdf (k : ι) : (f k false - f k true) / 2 = d k := by
      simp [f, d, signVal_false, signVal_true]
    have hcb (k : ι) : 1 ≤ c k ∧ c k ≤ 5 / 4 ∧
        (4 / 5 : ℝ) * (s * a k) ^ 2 ≤ (s * a k) * (d k / c k) ∧ |d k / c k| ≤ 2 * |s * a k| := by
      obtain ⟨h1, h2, h3, h4⟩ := cosh_denom_bounds (hsa k)
      have hdc : d k / c k =
          (Real.exp (s * a k) - Real.exp (-(s * a k))) /
            (Real.exp (s * a k) + Real.exp (-(s * a k))) := by
        simp only [c, d]; field_simp
      rw [hdc]
      exact ⟨by simp only [c]; linarith, by simp only [c]; linarith, h3, h4⟩
    have hc_pos (k : ι) : 0 < c k := by linarith [(hcb k).1]
    obtain ⟨hZ0, hZ1, hZ2⟩ := bernoulliAverage_one_half_prod_sign f
    set Z : ℝ := 𝔼 x : ι → Bool, w x
    have hZ_prod : Z = ∏ k, c k := by
      rw [hZ0]
      exact Finset.prod_congr rfl fun k _ => hcf k
    have hZ_ge1 : 1 ≤ Z := by
      rw [hZ_prod]
      have hprod : ∀ s : Finset ι, (∀ k ∈ s, (1 : ℝ) ≤ c k) → 1 ≤ ∏ k ∈ s, c k := by
        intro s hs
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_insert_self _ _))
              (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
      exact hprod Finset.univ fun k _ => (hcb k).1
    have hZ_pos : 0 < Z := by linarith only [hZ_ge1]
    have hZ_ne : Z ≠ 0 := hZ_pos.ne'
    have hmom1 (i : ι) : (𝔼 x : ι → Bool, w x * signVal (x i)) = Z * (d i / c i) := by
      have hi := hZ1 i
      change (𝔼 x : ι → Bool, w x * signVal (x i)) =
        ((f i false - f i true) / 2) *
          ∏ k ∈ Finset.univ.erase i, ((f k false + f k true) / 2) at hi
      rw [hi, hdf i,
        Finset.prod_congr (g := c) rfl fun k _ => hcf k,
        hZ_prod, ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)]
      field_simp [(hc_pos i).ne']
    have hmom2 (i j : ι) (hij : i ≠ j) :
        (𝔼 x : ι → Bool, w x * signVal (x i) * signVal (x j)) =
          Z * ((d i / c i) * (d j / c j)) := by
      have hij2 := hZ2 i j hij
      change (𝔼 x : ι → Bool, w x * signVal (x i) * signVal (x j)) =
        ((f i false - f i true) / 2) * ((f j false - f j true) / 2) *
          ∏ k ∈ (Finset.univ.erase i).erase j, ((f k false + f k true) / 2) at hij2
      rw [hij2, hdf i, hdf j,
        Finset.prod_congr (g := c) rfl fun k _ => hcf k,
        hZ_prod, ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) c
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩)]
      field_simp [(hc_pos i).ne', (hc_pos j).ne']
    set m : ℝ := (𝔼 x : ι → Bool, w x * L x) / Z
    have hm_eq : m = ∑ i, a i * (d i / c i) := by
      have hexp (i : ι) :
          (𝔼 x : ι → Bool, w x * (a i * signVal (x i))) = Z * (a i * (d i / c i)) := by
        calc (𝔼 x : ι → Bool, w x * (a i * signVal (x i)))
            = a i * (𝔼 x : ι → Bool, w x * signVal (x i)) := by
              rw [Finset.mul_expect]
              refine Finset.expect_congr rfl fun x _ => by ring
          _ = Z * (a i * (d i / c i)) := by rw [hmom1 i]; ring
      have hnum : (𝔼 x : ι → Bool, w x * L x) = ∑ i, Z * (a i * (d i / c i)) := by
        simp_rw [L, Finset.mul_sum, Finset.expect_sum_comm]
        exact Finset.sum_congr rfl fun i _ => hexp i
      rw [show m = (𝔼 x : ι → Bool, w x * L x) / Z from rfl, hnum, ← Finset.mul_sum,
        mul_div_cancel_left₀ _ hZ_ne]
    have hm_lo : (24 / 5 : ℝ) * t * σ ≤ m := by
      have hm1 : (4 / 5 : ℝ) * s * S2 ≤ m := by
        rw [hm_eq, show (4 / 5 : ℝ) * s * S2 = ∑ i, (4 / 5 : ℝ) * s * a i ^ 2 by
          simp only [S2, Finset.mul_sum]]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (4 / 5 : ℝ) * (s * a i) ^ 2 ≤ (s * a i) * (d i / c i) := (hcb i).2.2.1
        nlinarith only [h1, hs_pos,
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs_pos.le), mul_inv_cancel₀ hs_pos.ne']
      have hss : s * S2 = 6 * t * σ := by
        rw [← hσ_sq]
        simp only [s]
        field_simp [hσ_pos.ne']
      nlinarith only [hm1, hss]
    have hm_hi : m ≤ 12 * t * σ := by
      have hm2 : m ≤ 2 * s * S2 := by
        rw [hm_eq, show 2 * s * S2 = ∑ i, 2 * s * a i ^ 2 by simp only [S2, Finset.mul_sum]]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |d i / c i| ≤ 2 * |s * a i| := (hcb i).2.2.2
        rw [abs_mul, abs_of_pos hs_pos] at h1
        calc a i * (d i / c i) ≤ |a i| * |d i / c i| :=
              le_abs_self _ |>.trans (by rw [abs_mul])
          _ ≤ |a i| * (2 * (s * |a i|)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = 2 * s * |a i| ^ 2 := by ring
          _ = 2 * s * a i ^ 2 := by rw [sq_abs]
      have hss : s * S2 = 6 * t * σ := by
        rw [← hσ_sq]
        simp only [s]
        field_simp [hσ_pos.ne']
      nlinarith only [hm2, hss]
    have hvar_w : 𝔼 x : ι → Bool, w x * (L x - m) ^ 2 ≤ Z * S2 := by
      have hexp1 : 𝔼 x : ι → Bool, w x * L x = Z * m :=
        (div_mul_cancel₀ (𝔼 x : ι → Bool, w x * L x) hZ_ne).symm.trans (mul_comm _ _)
      have hexp2 :
          𝔼 x : ι → Bool, w x * L x ^ 2 =
            Z * (m ^ 2 + ∑ i, a i ^ 2 * (1 - (d i / c i) ^ 2)) := by
        have hLL (x : ι → Bool) :
            w x * L x ^ 2 = ∑ i, ∑ j, (a i * a j) * (w x * signVal (x i) * signVal (x j)) := by
          simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hLL, Finset.expect_sum_comm, ← Finset.mul_expect]
        have hdiag (i j : ι) :
            (𝔼 x : ι → Bool, w x * signVal (x i) * signVal (x j)) =
              Z * (if i = j then 1 else (d i / c i) * (d j / c j)) := by
          by_cases hij : i = j
          · subst hij
            simp_rw [mul_assoc, hsign_sq, mul_one]
            simp [Z]
          · simpa [hij] using hmom2 i j hij
        simp_rw [hdiag, show ∀ (i j : ι),
            (a i * a j) * (Z * (if i = j then 1 else (d i / c i) * (d j / c j))) =
              Z * ((a i * a j) * (if i = j then 1 else (d i / c i) * (d j / c j)))
            from fun _ _ => by ring,
          ← Finset.mul_sum]
        congr 1
        have hm_sq : m ^ 2 = ∑ i, ∑ j, (a i * a j) * ((d i / c i) * (d j / c j)) := by
          rw [hm_eq, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hm_sq, add_comm, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp; ring
        · intro j _ hij
          simp [hij.symm]
      have hquad : 𝔼 x : ι → Bool, w x * (L x - m) ^ 2 =
          (𝔼 x : ι → Bool, w x * L x ^ 2) - 2 * m * (𝔼 x : ι → Bool, w x * L x) + m ^ 2 * Z := by
        have hpt (x : ι → Bool) :
            w x * (L x - m) ^ 2 = w x * L x ^ 2 + (-(2 * m * (w x * L x)) + m ^ 2 * w x) := by ring
        simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_neg_distrib, ← Finset.mul_expect]
        change (𝔼 x, w x * L x ^ 2) + (-(2 * m * 𝔼 x, w x * L x) + m ^ 2 * Z) = _
        ring
      rw [hquad, hexp1, hexp2]
      have hsum_le : ∑ i, a i ^ 2 * (1 - (d i / c i) ^ 2) ≤ S2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (sq_nonneg _) (by nlinarith only [sq_nonneg (d i / c i)])
      nlinarith only [hsum_le, hZ_pos]
    let E : Finset (ι → Bool) := Finset.univ.filter fun x => t * σ ≤ L x ∧ L x ≤ m + 2 * σ
    let E1 : Finset (ι → Bool) := Finset.univ.filter fun x => L x < t * σ
    let E2 : Finset (ι → Bool) := Finset.univ.filter fun x => m + 2 * σ < L x
    have hE1 : (𝔼 x : ι → Bool, if x ∈ E1 then w x else 0) ≤ (100 / 361 : ℝ) * Z := by
      have hgap : (19 / 10 : ℝ) * σ ≤ m - t * σ := by nlinarith only [ht_hi, hm_lo, hσ_pos]
      have hpt (x : ι → Bool) :
          (if x ∈ E1 then w x else 0) * ((19 / 10 : ℝ) * σ) ^ 2 ≤ w x * (L x - m) ^ 2 := by
        split_ifs with hx
        · have hlt : L x < t * σ := (Finset.mem_filter.1 hx).2
          have hsq : ((19 / 10 : ℝ) * σ) ^ 2 ≤ (L x - m) ^ 2 := by
            nlinarith only [hlt, hgap, hσ_pos]
          exact mul_le_mul_of_nonneg_left hsq (hw_pos x).le
        · rw [zero_mul]
          exact mul_nonneg (hw_pos x).le (sq_nonneg _)
      have hexp := Finset.expect_le_expect (s := Finset.univ) fun x _ => hpt x
      rw [← Finset.expect_mul] at hexp
      have h1 : (𝔼 x, if x ∈ E1 then w x else 0) * ((361 / 100 : ℝ) * S2) ≤ Z * S2 := by
        refine (le_of_eq ?_).trans (hexp.trans hvar_w)
        rw [← hσ_sq]; ring_nf
      have h2 : (𝔼 x, if x ∈ E1 then w x else 0) * (361 / 100 : ℝ) ≤ Z := by
        refine le_of_mul_le_mul_right ?_ hS2_pos
        calc (𝔼 x, if x ∈ E1 then w x else 0) * (361 / 100 : ℝ) * S2
            = (𝔼 x, if x ∈ E1 then w x else 0) * ((361 / 100 : ℝ) * S2) := by ring
          _ ≤ Z * S2 := h1
      linarith only [h2]
    have hE2 : (𝔼 x : ι → Bool, if x ∈ E2 then w x else 0) ≤ (1 / 4 : ℝ) * Z := by
      have hpt (x : ι → Bool) :
          (if x ∈ E2 then w x else 0) * (2 * σ) ^ 2 ≤ w x * (L x - m) ^ 2 := by
        split_ifs with hx
        · have hgt : m + 2 * σ < L x := (Finset.mem_filter.1 hx).2
          have hsq : (2 * σ) ^ 2 ≤ (L x - m) ^ 2 := by nlinarith only [hgt, hσ_pos]
          exact mul_le_mul_of_nonneg_left hsq (hw_pos x).le
        · rw [zero_mul]
          exact mul_nonneg (hw_pos x).le (sq_nonneg _)
      have hexp := Finset.expect_le_expect (s := Finset.univ) fun x _ => hpt x
      rw [← Finset.expect_mul] at hexp
      have h1 : (𝔼 x, if x ∈ E2 then w x else 0) * (4 * S2) ≤ Z * S2 := by
        refine (le_of_eq ?_).trans (hexp.trans hvar_w)
        rw [← hσ_sq]; ring_nf
      have h2 : (𝔼 x, if x ∈ E2 then w x else 0) * 4 ≤ Z := by
        refine le_of_mul_le_mul_right ?_ hS2_pos
        calc (𝔼 x, if x ∈ E2 then w x else 0) * 4 * S2
            = (𝔼 x, if x ∈ E2 then w x else 0) * (4 * S2) := by ring
          _ ≤ Z * S2 := h1
      linarith only [h2]
    have hE_split (x : ι → Bool) :
        w x ≤ (if x ∈ E then w x else 0) + (if x ∈ E1 then w x else 0) +
          (if x ∈ E2 then w x else 0) := by
      simp only [E, E1, E2, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : L x < t * σ
      · have hnot : ¬ (t * σ ≤ L x ∧ L x ≤ m + 2 * σ) := fun h => by linarith only [h1, h.1]
        split_ifs <;> linarith only [(hw_pos x).le]
      · have h1ge : t * σ ≤ L x := le_of_not_gt h1
        by_cases h2 : m + 2 * σ < L x
        · have hnot : ¬ (t * σ ≤ L x ∧ L x ≤ m + 2 * σ) := fun h => by linarith only [h2, h.2]
          split_ifs; linarith only [(hw_pos x).le]
        · have h2le : L x ≤ m + 2 * σ := le_of_not_gt h2
          simp only [h1ge, h2le, and_self, ite_true, h1, h2, ite_false]
          linarith only [(hw_pos x).le]
    have hE_ge : (1 / 4 : ℝ) ≤ 𝔼 x : ι → Bool, if x ∈ E then w x else 0 := by
      have hexp := Finset.expect_le_expect (s := Finset.univ) fun x _ => hE_split x
      simp only [Finset.expect_add_distrib] at hexp
      change Z ≤ (𝔼 x, if x ∈ E then w x else 0) + (𝔼 x, if x ∈ E1 then w x else 0) +
        (𝔼 x, if x ∈ E2 then w x else 0) at hexp
      linarith only [hexp, hE1, hE2, hZ_ge1]
    have hE_upper (x : ι → Bool) :
        (if x ∈ E then w x else 0) ≤ (if x ∈ E then 1 else 0) * Real.exp (96 * t ^ 2) := by
      split_ifs with hx
      · have hle : L x ≤ m + 2 * σ := (Finset.mem_filter.1 hx).2.2
        have h2σ : 2 * σ ≤ 4 * t * σ := by nlinarith only [ht_hi, hσ_pos]
        have hL_hi : L x ≤ 16 * t * σ := by linarith only [hle, hm_hi, h2σ]
        have hsL : s * L x ≤ 96 * t ^ 2 := by
          calc s * L x ≤ (6 * t / σ) * (16 * t * σ) :=
                mul_le_mul_of_nonneg_left hL_hi hs_pos.le
            _ = 96 * t ^ 2 := by field_simp [hσ_pos.ne']; ring
        rw [one_mul, hw_eq]
        exact Real.exp_le_exp.2 hsL
      · simp
    have hE_dens : (1 / 4 : ℝ) ≤ (dens E : ℝ) * Real.exp (96 * t ^ 2) := by
      calc (1 / 4 : ℝ)
          ≤ 𝔼 x, if x ∈ E then w x else 0 := hE_ge
        _ ≤ 𝔼 x, (if x ∈ E then (1 : ℝ) else 0) * Real.exp (96 * t ^ 2) :=
            Finset.expect_le_expect fun x _ => hE_upper x
        _ = (dens E : ℝ) * Real.exp (96 * t ^ 2) := by
            rw [← Finset.expect_mul, Fintype.expect_boole_mem E]
    have hE_sub : E ⊆ ({x : ι → Bool | t * σ ≤ L x} : Finset (ι → Bool)) := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩
    calc (1 / 64 : ℝ) * Real.exp (-96 * t ^ 2)
        ≤ (1 / 4 : ℝ) * Real.exp (-96 * t ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      _ ≤ (dens E : ℝ) := by
          rw [show (-96 * t ^ 2 : ℝ) = -(96 * t ^ 2) by ring,
            Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          exact hE_dens
      _ ≤ (dens {x : ι → Bool | t * σ ≤ L x} : ℝ) := NNRat.cast_le.2 (dens_le_dens hE_sub)

end Rademacher

/-! ### Lemma 18: Hypercontractive truncation -/

/-- **Lemma 18 (Truncation)**: for `f` of degree at most `k` with `σ² = 𝔼[f²]`,
`𝔼[f(z)² 1_{f(z)² ≤ 36^k σ²}] ≥ (1 / 2) 𝔼[f(z)²]`. -/
public theorem lemma18_truncation {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) :
    (1 / 2 : ℝ) * 𝔼 x, f x ^ 2 ≤
      𝔼 x, if f x ^ 2 ≤ 36 ^ k * 𝔼 y, f y ^ 2 then f x ^ 2 else 0 := by
  classical
  set E2 : ℝ := 𝔼 y, f y ^ 2
  have hE2_nn : 0 ≤ E2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  rcases hE2_nn.eq_or_lt with hE2_zero | hE2_pos
  · have hrhs : 0 ≤ 𝔼 x, if f x ^ 2 ≤ 36 ^ k * E2 then f x ^ 2 else 0 :=
      Finset.expect_nonneg fun _ _ => by split_ifs <;> positivity
    simpa [← hE2_zero] using hrhs
  by_cases hk0 : k = 0
  · subst hk0
    have hconst : ∀ x y : ι → Bool, f x = f y := fun x y => by
      have hsub : f ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : ι → Bool => c) := by
        refine Submodule.span_le.2 ?_ hf
        rintro _ ⟨S, hS, rfl⟩
        have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
        subst hSe
        exact Submodule.subset_span ⟨1, funext fun _ => by simp [Cslib.BitString.monomial]⟩
      have hs : ∀ h ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : ι → Bool => c),
          ∀ a b, h a = h b := by
        intro h hh a b
        induction hh using Submodule.span_induction with
        | mem g hg => rcases hg with ⟨c, rfl⟩; rfl
        | zero => rfl
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
        | smul _ _ _ ih => simp [ih]
      exact hs f hsub x y
    have hpt (x : ι → Bool) : f x ^ 2 ≤ 36 ^ 0 * E2 := by
      rw [pow_zero, one_mul]
      exact le_of_eq ((Fintype.expect_const (f x ^ 2)).symm.trans
        (Finset.expect_congr rfl fun y _ => by rw [hconst x y]))
    have hsum : (𝔼 x, if f x ^ 2 ≤ 36 ^ 0 * E2 then f x ^ 2 else 0) = E2 :=
      Finset.expect_congr rfl fun x _ => ite_eq_left_iff.2 fun h => absurd (hpt x) h
    rw [hsum]
    linarith only [hE2_pos]
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let B : Finset (ι → Bool) := Finset.univ.filter fun x => 36 ^ k * E2 < f x ^ 2
  have hmarkov : (dens B : ℝ) * (36 ^ k * E2) ≤ E2 := by
    have hpt (x : ι → Bool) : (if x ∈ B then (1 : ℝ) else 0) * (36 ^ k * E2) ≤ f x ^ 2 := by
      by_cases hx : x ∈ B
      · simp [hx, ((Finset.mem_filter.1 hx).2).le]
      · simp [hx, sq_nonneg]
    calc (dens B : ℝ) * (36 ^ k * E2)
        = (𝔼 x : ι → Bool, if x ∈ B then (1 : ℝ) else 0) * (36 ^ k * E2) := by
          rw [Fintype.expect_boole_mem B]
      _ = 𝔼 x : ι → Bool, (if x ∈ B then (1 : ℝ) else 0) * (36 ^ k * E2) :=
          Finset.expect_mul Finset.univ _ _
      _ ≤ 𝔼 x : ι → Bool, f x ^ 2 := Finset.expect_le_expect fun x _ => hpt x
  have hdens_B : (dens B : ℝ) ≤ (36 ^ k : ℝ)⁻¹ := by
    have h1 : (dens B : ℝ) * (36 ^ k : ℝ) * E2 ≤ 1 * E2 := by
      rw [mul_assoc, one_mul]; exact hmarkov
    have h2 : (dens B : ℝ) * (36 ^ k : ℝ) ≤ 1 := le_of_mul_le_mul_right h1 hE2_pos
    rw [← one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 36 ^ k)]
    exact h2
  have h4 := expect_pow_four_le hf
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x => if x ∈ B then (1 : ℝ) else 0) (fun x => f x ^ 2)
  have h1sq : (𝔼 x : ι → Bool, (if x ∈ B then (1 : ℝ) else 0) ^ 2) = (dens B : ℝ) := by
    simp_rw [sq, apply_ite (fun z => z * z), one_mul, mul_zero]
    exact Fintype.expect_boole_mem B
  have h2sq : (𝔼 x : ι → Bool, (f x ^ 2) ^ 2) = 𝔼 x : ι → Bool, f x ^ 4 :=
    Finset.expect_congr rfl fun _ _ => by ring
  rw [h1sq, h2sq] at hcs
  have htail_le : (𝔼 x : ι → Bool, if x ∈ B then f x ^ 2 else 0) ≤ (1 / 2 : ℝ) * E2 := by
    have hmul_eq : (𝔼 x : ι → Bool, (if x ∈ B then (1 : ℝ) else 0) * f x ^ 2) =
        𝔼 x : ι → Bool, if x ∈ B then f x ^ 2 else 0 :=
      Finset.expect_congr rfl fun x _ => by split_ifs <;> simp
    rw [← hmul_eq]
    calc 𝔼 x : ι → Bool, (if x ∈ B then (1 : ℝ) else 0) * f x ^ 2
        ≤ √(dens B : ℝ) * √(𝔼 x, f x ^ 4) := hcs
      _ ≤ √((36 ^ k : ℝ)⁻¹) * √(9 ^ k * E2 ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hdens_B) (Real.sqrt_le_sqrt h4)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (1 / 2 : ℝ) ^ k * E2 := by
          have h936 : ((36 ^ k : ℝ)⁻¹) * (9 ^ k * E2 ^ 2) = ((1 / 2 : ℝ) ^ k * E2) ^ 2 := by
            calc ((36 ^ k : ℝ)⁻¹) * (9 ^ k * E2 ^ 2)
                = ((9 : ℝ) / 36) ^ k * E2 ^ 2 := by rw [div_pow]; ring
              _ = ((1 / 2 : ℝ) ^ 2) ^ k * E2 ^ 2 := by norm_num
              _ = ((1 / 2 : ℝ) ^ k * E2) ^ 2 := by
                  rw [← pow_mul, mul_comm 2 k, pow_mul, mul_pow]
          rw [← Real.sqrt_mul (by positivity), h936, Real.sqrt_sq (by positivity)]
      _ ≤ (1 / 2 : ℝ) * E2 := by
          refine mul_le_mul_of_nonneg_right ?_ hE2_nn
          exact pow_le_of_le_one (by norm_num) (by norm_num) hk0
  have hsplit (x : ι → Bool) :
      f x ^ 2 = (if f x ^ 2 ≤ 36 ^ k * E2 then f x ^ 2 else 0) +
        (if x ∈ B then f x ^ 2 else 0) := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : f x ^ 2 ≤ 36 ^ k * E2
    · simp [h, not_lt.2 h]
    · simp [h, lt_of_not_ge h]
  set I : ℝ := 𝔼 x, if f x ^ 2 ≤ 36 ^ k * E2 then f x ^ 2 else 0
  set T : ℝ := 𝔼 x, if x ∈ B then f x ^ 2 else 0
  have hE2_split : E2 = I + T := by
    change 𝔼 x, f x ^ 2 = _
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_congr rfl fun x _ => hsplit x
  linarith only [hE2_split, htail_le]

/-! ### Lemma 19: Biased DFKO noise anticoncentration -/

section DFKO

private theorem diff_mem_lowDegree_fin {n k : ℕ} {Y : (Fin (n + 1) → Bool) → ℝ}
    (hY : Y ∈ lowDegree ℝ (Fin (n + 1)) (k + 1)) :
    (fun x' : Fin n → Bool => Y (Fin.cons true x') - Y (Fin.cons false x')) ∈
      lowDegree ℝ (Fin n) k := by
  have hsub : ∀ f ∈ lowDegree ℝ (Fin (n + 1)) (k + 1),
      (fun x' : Fin n → Bool => f (Fin.cons true x') - f (Fin.cons false x')) ∈
        lowDegree ℝ (Fin n) k := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
        rcases hg with ⟨S, hS, rfl⟩
        have hS_le : #S ≤ k + 1 := hS
        by_cases h0 : (0 : Fin (n + 1)) ∈ S
        · let S' : Finset (Fin n) := Finset.univ.filter fun j => j.succ ∈ S
          have hS'_card : #S' ≤ k := by
            have hinj : Function.Injective (Fin.succ : Fin n → Fin (n + 1)) := Fin.succ_injective n
            have himg : S'.image Fin.succ ⊆ S.erase 0 := by
              intro i hi
              rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
              exact Finset.mem_erase.2 ⟨Fin.succ_ne_zero j, (Finset.mem_filter.1 hj).2⟩
            have hlt := (Finset.card_image_of_injective S' hinj).symm.trans_le
              (Finset.card_le_card himg) |>.trans_lt (Finset.card_erase_lt_of_mem h0)
            omega
          have hEq :
              (fun x' : Fin n → Bool =>
                Cslib.BitString.monomial ℝ S (Fin.cons true x') -
                  Cslib.BitString.monomial ℝ S (Fin.cons false x')) =
                Cslib.BitString.monomial ℝ S' := by
            funext x'
            have hfalse : Cslib.BitString.monomial ℝ S (Fin.cons false x') = 0 := by
              rw [Cslib.BitString.monomial_apply]
              split_ifs with h
              · exact absurd (h 0 h0) (by simp)
              · rfl
            have htrue : Cslib.BitString.monomial ℝ S (Fin.cons true x') =
                Cslib.BitString.monomial ℝ S' x' := by
              rw [Cslib.BitString.monomial_apply, Cslib.BitString.monomial_apply]
              congr 1
              exact propext
                ⟨fun ha (j : Fin n) hj => ha j.succ (Finset.mem_filter.1 hj).2,
                 fun hb i hi => by
                   rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                   · simp
                   · exact hb j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩
            rw [htrue, hfalse, sub_zero]
          rw [hEq]
          exact Submodule.subset_span ⟨S', hS'_card, rfl⟩
        · have hEq :
              (fun x' : Fin n → Bool =>
                Cslib.BitString.monomial ℝ S (Fin.cons true x') -
                  Cslib.BitString.monomial ℝ S (Fin.cons false x')) = 0 := by
            funext x'
            have heq_mono :
                Cslib.BitString.monomial ℝ S (Fin.cons true x') =
                  Cslib.BitString.monomial ℝ S (Fin.cons false x') := by
              rw [Cslib.BitString.monomial_apply, Cslib.BitString.monomial_apply]
              congr 1
              exact propext
                ⟨fun ha i hi => by
                   rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                   · exact absurd hi h0
                   · exact ha j.succ hi,
                 fun hb i hi => by
                   rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                   · exact absurd hi h0
                   · exact hb j.succ hi⟩
            rw [heq_mono, sub_self]
            rfl
          rw [hEq]
          exact Submodule.zero_mem _
    | zero =>
        simp only [Pi.zero_apply, sub_self]
        exact Submodule.zero_mem _
    | add f₁ f₂ _ _ ih₁ ih₂ =>
        have :
            (fun x' : Fin n → Bool =>
              (f₁ + f₂) (Fin.cons true x') - (f₁ + f₂) (Fin.cons false x')) =
              (fun x' => f₁ (Fin.cons true x') - f₁ (Fin.cons false x')) +
                (fun x' => f₂ (Fin.cons true x') - f₂ (Fin.cons false x')) := by
          funext x'; simp; ring
        rw [this]
        exact Submodule.add_mem _ ih₁ ih₂
    | smul c f₁ _ ih =>
        have :
            (fun x' : Fin n → Bool =>
              (c • f₁) (Fin.cons true x') - (c • f₁) (Fin.cons false x')) =
              c • fun x' => f₁ (Fin.cons true x') - f₁ (Fin.cons false x') := by
          funext x'; simp [smul_eq_mul]; ring
        rw [this]
        exact Submodule.smul_mem _ c ih
  exact hsub Y hY

private theorem bernoulliAverage_pow_four_le_fin :
    ∀ (n k : ℕ) {p : ℝ}, (1 / 4 : ℝ) ≤ p → p ≤ 3 / 4 →
      ∀ Y : (Fin n → Bool) → ℝ, Y ∈ lowDegree ℝ (Fin n) k →
        bernoulliAverage p (fun x => Y x ^ 4) ≤
          (25 : ℝ) ^ k * (bernoulliAverage p (fun x => Y x ^ 2)) ^ 2
  | 0, k, p, hp0, hp1, Y, _ => by
      have h0_avg (g : (Fin 0 → Bool) → ℝ) : bernoulliAverage p g = g Fin.elim0 := by
        simp only [bernoulliAverage]
        rw [Finset.univ_unique, Finset.sum_singleton, bernoulliWeight, Fintype.prod_empty,
          one_mul]
        exact congrArg g (Subsingleton.elim _ _)
      rw [h0_avg (fun x => Y x ^ 4), h0_avg (fun x => Y x ^ 2)]
      have h25 : (1 : ℝ) ≤ 25 ^ k := one_le_pow₀ (by norm_num)
      calc Y Fin.elim0 ^ 4 = 1 * (Y Fin.elim0 ^ 2) ^ 2 := by ring
        _ ≤ 25 ^ k * (Y Fin.elim0 ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right h25 (sq_nonneg _)
  | n + 1, 0, p, _, _, Y, hY => by
      have hconst : ∀ x : Fin (n + 1) → Bool, Y x = Y default := by
        have hsub :
            Y ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : Fin (n + 1) → Bool => c) := by
          refine Submodule.span_le.2 ?_ hY
          rintro _ ⟨S, hS, rfl⟩
          have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
          subst hSe
          exact Submodule.subset_span ⟨1, funext fun _ => by simp [Cslib.BitString.monomial]⟩
        have hs : ∀ h ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : Fin (n + 1) → Bool => c),
            ∀ x, h x = h default := by
          intro h hh x
          induction hh using Submodule.span_induction with
          | mem g hg => rcases hg with ⟨c, rfl⟩; rfl
          | zero => rfl
          | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
          | smul _ _ _ ih => simp [ih]
        exact hs Y hsub
      have h1 : bernoulliAverage p (fun x => Y x ^ 4) = Y default ^ 4 := by
        simp_rw [hconst, bernoulliAverage_const]
      have h2 : bernoulliAverage p (fun x => Y x ^ 2) = Y default ^ 2 := by
        simp_rw [hconst, bernoulliAverage_const]
      rw [h1, h2, pow_zero, one_mul]
      ring_nf; exact le_rfl
  | n + 1, k + 1, p, hp0, hp1, Y, hY => by
      have hpq_lo : (3 / 16 : ℝ) ≤ p * (1 - p) := by nlinarith
      have hpq_pos : 0 < p * (1 - p) := by linarith
      set s : ℝ := √(p * (1 - p))
      have hs_pos : 0 < s := Real.sqrt_pos.2 hpq_pos
      have hs_sq : s ^ 2 = p * (1 - p) := Real.sq_sqrt hpq_pos.le
      let φ (b : Bool) : ℝ := if b then (1 - p) / s else -p / s
      have hφ_false : φ false = -p / s := rfl
      have hφ_true : φ true = (1 - p) / s := rfl
      let A (x' : Fin n → Bool) : ℝ :=
        (1 - p) * Y (Fin.cons false x') + p * Y (Fin.cons true x')
      let B (x' : Fin n → Bool) : ℝ :=
        s * (Y (Fin.cons true x') - Y (Fin.cons false x'))
      have hY_eq (b : Bool) (x' : Fin n → Bool) :
          Y (Fin.cons b x') = A x' + B x' * φ b := by
        cases b
        · rw [hφ_false]
          dsimp only [A, B]
          field_simp [hs_pos.ne']
          ring
        · rw [hφ_true]
          dsimp only [A, B]
          field_simp [hs_pos.ne']
          ring
      have hφ1 : (1 - p) * φ false + p * φ true = 0 := by
        rw [hφ_false, hφ_true]; field_simp [hs_pos.ne']; ring
      have hφ2 : (1 - p) * φ false ^ 2 + p * φ true ^ 2 = 1 := by
        rw [hφ_false, hφ_true]
        rw [show ((1 - p) * (-p / s) ^ 2 + p * ((1 - p) / s) ^ 2) =
          (p * (1 - p)) / s ^ 2 by ring, hs_sq, div_self hpq_pos.ne']
      have hφ3_sq : ((1 - p) * φ false ^ 3 + p * φ true ^ 3) ^ 2 ≤ 4 / 3 := by
        have h3 : (1 - p) * φ false ^ 3 + p * φ true ^ 3 = (1 - 2 * p) / s := by
          rw [hφ_false, hφ_true]
          calc (1 - p) * (-p / s) ^ 3 + p * ((1 - p) / s) ^ 3
              = (1 - 2 * p) * (p * (1 - p)) / (s ^ 2 * s) := by ring
            _ = (1 - 2 * p) * (p * (1 - p)) / ((p * (1 - p)) * s) := by rw [hs_sq]
            _ = (1 - 2 * p) * (p * (1 - p)) / (s * (p * (1 - p))) := by ring
            _ = (1 - 2 * p) / s := mul_div_mul_right _ _ hpq_pos.ne'
        rw [h3, div_pow, hs_sq, div_le_iff₀ hpq_pos]
        nlinarith
      have hφ4 : (1 - p) * φ false ^ 4 + p * φ true ^ 4 ≤ 7 / 3 := by
        have h4 : (1 - p) * φ false ^ 4 + p * φ true ^ 4 =
            (p ^ 3 + (1 - p) ^ 3) / (p * (1 - p)) := by
          rw [hφ_false, hφ_true]
          calc (1 - p) * (-p / s) ^ 4 + p * ((1 - p) / s) ^ 4
              = p * (1 - p) * (p ^ 3 + (1 - p) ^ 3) / (s ^ 2) ^ 2 := by ring
            _ = (p ^ 3 + (1 - p) ^ 3) / (p * (1 - p)) := by
              rw [hs_sq]; field_simp [hpq_pos.ne']
        rw [h4, div_le_iff₀ hpq_pos]
        nlinarith
      have hA_deg : A ∈ lowDegree ℝ (Fin n) (k + 1) := by
        have hc0 : (fun x' : Fin n → Bool => Y (Fin.cons false x')) ∈ lowDegree ℝ (Fin n) (k + 1) :=
          comp_mem_lowDegree (φ := fun x' => Fin.cons false x') (fun i => by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simpa using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 (bitVal ℝ false)
            · simpa using bitVal_mem_lowDegree (R := ℝ) j) hY
        have hc1 : (fun x' : Fin n → Bool => Y (Fin.cons true x')) ∈ lowDegree ℝ (Fin n) (k + 1) :=
          comp_mem_lowDegree (φ := fun x' => Fin.cons true x') (fun i => by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simpa using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 (bitVal ℝ true)
            · simpa using bitVal_mem_lowDegree (R := ℝ) j) hY
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hc0) (Submodule.smul_mem _ _ hc1)
      have hB_deg : B ∈ lowDegree ℝ (Fin n) k :=
        Submodule.smul_mem _ s (diff_mem_lowDegree_fin hY)
      have ihA := bernoulliAverage_pow_four_le_fin n (k + 1) hp0 hp1 A hA_deg
      have ihB := bernoulliAverage_pow_four_le_fin n k hp0 hp1 B hB_deg
      have hsplit2 :
          bernoulliAverage p (fun x => Y x ^ 2) =
            bernoulliAverage p (fun x' => A x' ^ 2) + bernoulliAverage p (fun x' => B x' ^ 2) := by
        rw [bernoulliAverage_cons]
        simp_rw [hY_eq]
        have hpt (x' : Fin n → Bool) :
            (1 - p) * (A x' + B x' * φ false) ^ 2 + p * (A x' + B x' * φ true) ^ 2 =
              A x' ^ 2 + B x' ^ 2 := by
          calc (1 - p) * (A x' + B x' * φ false) ^ 2 + p * (A x' + B x' * φ true) ^ 2
              = ((1 - p) + p) * A x' ^ 2 + 2 * A x' * B x' * ((1 - p) * φ false + p * φ true) +
                  B x' ^ 2 * ((1 - p) * φ false ^ 2 + p * φ true ^ 2) := by ring
            _ = A x' ^ 2 + B x' ^ 2 := by rw [hφ1, hφ2]; ring
        have hlin :
            (1 - p) * bernoulliAverage p (fun x' => (A x' + B x' * φ false) ^ 2) +
              p * bernoulliAverage p (fun x' => (A x' + B x' * φ true) ^ 2) =
              bernoulliAverage p (fun x' =>
                (1 - p) * (A x' + B x' * φ false) ^ 2 + p * (A x' + B x' * φ true) ^ 2) := by
          rw [bernoulliAverage_add, bernoulliAverage_const_mul, bernoulliAverage_const_mul]
        rw [hlin, show (fun x' => (1 - p) * (A x' + B x' * φ false) ^ 2 +
          p * (A x' + B x' * φ true) ^ 2) = fun x' => A x' ^ 2 + B x' ^ 2 from funext hpt,
          bernoulliAverage_add]
      have hsplit4 :
          bernoulliAverage p (fun x => Y x ^ 4) ≤
            bernoulliAverage p (fun x' => A x' ^ 4) +
              10 * bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2) +
              4 * bernoulliAverage p (fun x' => B x' ^ 4) := by
        rw [bernoulliAverage_cons]
        simp_rw [hY_eq]
        have hlin :
            (1 - p) * bernoulliAverage p (fun x' => (A x' + B x' * φ false) ^ 4) +
              p * bernoulliAverage p (fun x' => (A x' + B x' * φ true) ^ 4) =
              bernoulliAverage p (fun x' =>
                (1 - p) * (A x' + B x' * φ false) ^ 4 + p * (A x' + B x' * φ true) ^ 4) := by
          rw [bernoulliAverage_add, bernoulliAverage_const_mul, bernoulliAverage_const_mul]
        have hpt4 (x' : Fin n → Bool) :
            (1 - p) * (A x' + B x' * φ false) ^ 4 + p * (A x' + B x' * φ true) ^ 4 ≤
              A x' ^ 4 + 10 * (A x' ^ 2 * B x' ^ 2) + 4 * B x' ^ 4 := by
          set a := A x'
          set b := B x'
          set m3 := (1 - p) * φ false ^ 3 + p * φ true ^ 3
          set m4 := (1 - p) * φ false ^ 4 + p * φ true ^ 4
          have hexp :
              (1 - p) * (a + b * φ false) ^ 4 + p * (a + b * φ true) ^ 4 =
                a ^ 4 + 6 * (a ^ 2 * b ^ 2) + 4 * a * b ^ 3 * m3 + b ^ 4 * m4 := by
            calc (1 - p) * (a + b * φ false) ^ 4 + p * (a + b * φ true) ^ 4
                = ((1 - p) + p) * a ^ 4 + 4 * a ^ 3 * b * ((1 - p) * φ false + p * φ true) +
                    6 * a ^ 2 * b ^ 2 * ((1 - p) * φ false ^ 2 + p * φ true ^ 2) +
                    4 * a * b ^ 3 * m3 + b ^ 4 * m4 := by ring
              _ = a ^ 4 + 6 * (a ^ 2 * b ^ 2) + 4 * a * b ^ 3 * m3 + b ^ 4 * m4 := by
                  rw [hφ1, hφ2]; ring
          have ham : 4 * a * b ^ 3 * m3 ≤ 4 * (a ^ 2 * b ^ 2) + b ^ 4 * m3 ^ 2 := by
            have : 0 ≤ (2 * a * b - b ^ 2 * m3) ^ 2 := sq_nonneg _
            linarith only [this]
          have hm34 : m3 ^ 2 + m4 ≤ 4 := by
            have h3' : m3 ^ 2 ≤ 4 / 3 := hφ3_sq
            have h4' : m4 ≤ 7 / 3 := hφ4
            linarith only [h3', h4']
          have hm4' : b ^ 4 * (m3 ^ 2 + m4) ≤ 4 * b ^ 4 := by
            calc b ^ 4 * (m3 ^ 2 + m4) ≤ b ^ 4 * 4 :=
                  mul_le_mul_of_nonneg_left hm34 (by positivity)
              _ = 4 * b ^ 4 := mul_comm _ _
          calc (1 - p) * (a + b * φ false) ^ 4 + p * (a + b * φ true) ^ 4
              = a ^ 4 + 6 * (a ^ 2 * b ^ 2) + 4 * a * b ^ 3 * m3 + b ^ 4 * m4 := hexp
            _ ≤ a ^ 4 + 6 * (a ^ 2 * b ^ 2) +
                  (4 * (a ^ 2 * b ^ 2) + b ^ 4 * m3 ^ 2) + b ^ 4 * m4 := by
                linarith only [ham]
            _ = a ^ 4 + 10 * (a ^ 2 * b ^ 2) + b ^ 4 * (m3 ^ 2 + m4) := by ring
            _ ≤ a ^ 4 + 10 * (a ^ 2 * b ^ 2) + 4 * b ^ 4 := by linarith only [hm4']
        rw [hlin]
        calc bernoulliAverage p (fun x' =>
                (1 - p) * (A x' + B x' * φ false) ^ 4 + p * (A x' + B x' * φ true) ^ 4)
            ≤ bernoulliAverage p (fun x' => A x' ^ 4 + 10 * (A x' ^ 2 * B x' ^ 2) + 4 * B x' ^ 4) :=
              bernoulliAverage_mono (by linarith) (by linarith) hpt4
          _ = bernoulliAverage p (fun x' => A x' ^ 4) +
                10 * bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2) +
                4 * bernoulliAverage p (fun x' => B x' ^ 4) := by
              rw [bernoulliAverage_add, bernoulliAverage_add, bernoulliAverage_const_mul,
                bernoulliAverage_const_mul]
      have hcs :
          bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2) ^ 2 ≤
            bernoulliAverage p (fun x' => A x' ^ 4) * bernoulliAverage p (fun x' => B x' ^ 4) := by
        have hw_nn (x' : Fin n → Bool) : 0 ≤ bernoulliWeight p x' :=
          Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
        have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun x' => √(bernoulliWeight p x') * A x' ^ 2)
          (fun x' => √(bernoulliWeight p x') * B x' ^ 2)
        have hl :
            ∑ x' : Fin n → Bool,
                (√(bernoulliWeight p x') * A x' ^ 2) * (√(bernoulliWeight p x') * B x' ^ 2) =
              bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          calc (√(bernoulliWeight p x') * A x' ^ 2) * (√(bernoulliWeight p x') * B x' ^ 2)
              = √(bernoulliWeight p x') ^ 2 * (A x' ^ 2 * B x' ^ 2) := by ring
            _ = bernoulliWeight p x' * (A x' ^ 2 * B x' ^ 2) := by rw [Real.sq_sqrt (hw_nn x')]
        have hr1 :
            ∑ x' : Fin n → Bool, (√(bernoulliWeight p x') * A x' ^ 2) ^ 2 =
              bernoulliAverage p (fun x' => A x' ^ 4) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          calc (√(bernoulliWeight p x') * A x' ^ 2) ^ 2
              = √(bernoulliWeight p x') ^ 2 * A x' ^ 4 := by ring
            _ = bernoulliWeight p x' * A x' ^ 4 := by rw [Real.sq_sqrt (hw_nn x')]
        have hr2 :
            ∑ x' : Fin n → Bool, (√(bernoulliWeight p x') * B x' ^ 2) ^ 2 =
              bernoulliAverage p (fun x' => B x' ^ 4) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          calc (√(bernoulliWeight p x') * B x' ^ 2) ^ 2
              = √(bernoulliWeight p x') ^ 2 * B x' ^ 4 := by ring
            _ = bernoulliWeight p x' * B x' ^ 4 := by rw [Real.sq_sqrt (hw_nn x')]
        rwa [hl, hr1, hr2] at hsum
      set a2 := bernoulliAverage p (fun x' => A x' ^ 2)
      set b2 := bernoulliAverage p (fun x' => B x' ^ 2)
      have ha2 : 0 ≤ a2 := by
        simpa [bernoulliAverage_const] using
          bernoulliAverage_mono (by linarith) (by linarith) (f := fun _ => (0 : ℝ))
            (g := fun x' => A x' ^ 2) (fun _ => sq_nonneg _)
      have hb2 : 0 ≤ b2 := by
        simpa [bernoulliAverage_const] using
          bernoulliAverage_mono (by linarith) (by linarith) (f := fun _ => (0 : ℝ))
            (g := fun x' => B x' ^ 2) (fun _ => sq_nonneg _)
      have hAB_le :
          10 * bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2) ≤
            2 * (25 : ℝ) ^ (k + 1) * a2 * b2 := by
        have hprod_le :
            (bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2)) ^ 2 ≤
              ((25 : ℝ) ^ k * 5 * a2 * b2) ^ 2 := by
          calc (bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2)) ^ 2
              ≤ bernoulliAverage p (fun x' => A x' ^ 4) *
                  bernoulliAverage p (fun x' => B x' ^ 4) := hcs
            _ ≤ ((25 : ℝ) ^ (k + 1) * a2 ^ 2) * ((25 : ℝ) ^ k * b2 ^ 2) :=
                mul_le_mul ihA ihB (by
                  simpa [bernoulliAverage_const] using
                    bernoulliAverage_mono (by linarith) (by linarith) (f := fun _ => (0 : ℝ))
                      (g := fun x' => B x' ^ 4) (fun _ => by positivity)) (by positivity)
            _ = ((25 : ℝ) ^ k * 5 * a2 * b2) ^ 2 := by rw [pow_succ]; ring
        have hsqrt := (abs_le_of_sq_le_sq' hprod_le (by positivity)).2
        calc 10 * bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2)
            ≤ 10 * ((25 : ℝ) ^ k * 5 * a2 * b2) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
          _ = 2 * (25 : ℝ) ^ (k + 1) * a2 * b2 := by rw [pow_succ]; ring
      calc bernoulliAverage p (fun x => Y x ^ 4)
          ≤ bernoulliAverage p (fun x' => A x' ^ 4) +
              10 * bernoulliAverage p (fun x' => A x' ^ 2 * B x' ^ 2) +
              4 * bernoulliAverage p (fun x' => B x' ^ 4) := hsplit4
        _ ≤ (25 : ℝ) ^ (k + 1) * a2 ^ 2 + 2 * (25 : ℝ) ^ (k + 1) * a2 * b2 +
              4 * ((25 : ℝ) ^ k * b2 ^ 2) := by gcongr
        _ ≤ (25 : ℝ) ^ (k + 1) * (a2 + b2) ^ 2 := by
            rw [pow_succ]
            nlinarith [sq_nonneg b2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 25) k]
        _ = (25 : ℝ) ^ (k + 1) * (bernoulliAverage p (fun x => Y x ^ 2)) ^ 2 := by
            rw [hsplit2]

private theorem bernoulliAverage_pow_four_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {p : ℝ} (hp0 : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4)
    {Y : (ι → Bool) → ℝ} (hY : Y ∈ lowDegree ℝ ι k) :
    bernoulliAverage p (fun x => Y x ^ 4) ≤
      (25 : ℝ) ^ k * (bernoulliAverage p (fun x => Y x ^ 2)) ^ 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eqv : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  let Y' : (Fin (Fintype.card ι) → Bool) → ℝ := fun z => Y (eqv z)
  have hY' : Y' ∈ lowDegree ℝ (Fin (Fintype.card ι)) k :=
    comp_mem_lowDegree (φ := eqv) (fun i => by simpa [eqv] using bitVal_mem_lowDegree (e i)) hY
  have heq (f : (ι → Bool) → ℝ) :
      bernoulliAverage p f = bernoulliAverage p (fun z => f (eqv z)) := by
    simp only [bernoulliAverage]
    symm
    refine Fintype.sum_equiv eqv _ (fun x => bernoulliWeight p x * f x) fun z => ?_
    congr 1
    simp only [bernoulliWeight]
    symm
    exact Fintype.prod_equiv e (fun i => if eqv z i then p else 1 - p)
      (fun j => if z j then p else 1 - p) fun i => by simp [eqv]
  rw [heq (fun x => Y x ^ 4), heq (fun x => Y x ^ 2)]
  exact bernoulliAverage_pow_four_le_fin (Fintype.card ι) k hp0 hp1 Y' hY'

/-- **Lemma 19 (DFKO biased noise anticoncentration)**: if `f` has degree at most `k`,
`ρ ∈ [-1 / 2, 1 / 2]`, and `𝔼_{z ~ N_ρ(x₀)}[f(z) - f(x₀)] = μ ≥ 0`, then
`Pr_{z ~ N_ρ(x₀)}[f(z) - f(x₀) ≥ μ] ≥ 1 / 100 ^ k`. -/
public theorem lemma19_dfko_noise {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) {ρ : ℝ} (hρ0 : -1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (x₀ : ι → Bool) {μ : ℝ} (_ : 0 ≤ μ) (hμ : noiseOp ρ f x₀ - f x₀ = μ) :
    (1 : ℝ) / 100 ^ k ≤
      bernoulliAverage ((1 - ρ) / 2) fun P => if μ ≤ f (x₀ + P) - f x₀ then 1 else 0 := by
  let p : ℝ := (1 - ρ) / 2
  have hp0 : (1 / 4 : ℝ) ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 3 / 4 := by dsimp only [p]; linarith
  have hp_pos : 0 ≤ p := by linarith
  have hp_le : p ≤ 1 := by linarith
  have hw_nn (P : ι → Bool) : 0 ≤ bernoulliWeight p P :=
    Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
  let Y : (ι → Bool) → ℝ := fun P => f (x₀ + P) - f x₀ - μ
  have hY_deg : Y ∈ lowDegree ℝ ι k := by
    have hshift : (fun P : ι → Bool => f (x₀ + P)) ∈ lowDegree ℝ ι k :=
      comp_mem_lowDegree (φ := fun P => x₀ + P) (fun i => by
        by_cases hxi : x₀ i = true
        · have hEq : (fun P : ι → Bool => bitVal ℝ ((x₀ + P) i)) = fun P => 1 - bitVal ℝ (P i) := by
            funext P
            cases hPi : P i <;> simp [hxi, hPi, bitVal, Bool.add_eq_xor]
          rw [hEq]
          exact Submodule.sub_mem _ (const_mem_lowDegree (R := ℝ) (ι := ι) 1 1)
            (bitVal_mem_lowDegree i)
        · have hEq : (fun P : ι → Bool => bitVal ℝ ((x₀ + P) i)) = fun P => bitVal ℝ (P i) := by
            funext P
            have hxf : x₀ i = false := Bool.eq_false_iff.2 hxi
            cases hPi : P i <;> simp [hxf, hPi, bitVal, Bool.add_eq_xor]
          rw [hEq]
          exact bitVal_mem_lowDegree i) hf
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ hshift (const_mem_lowDegree (R := ℝ) (ι := ι) k _))
      (const_mem_lowDegree (R := ℝ) (ι := ι) k _)
  have hY_mean : bernoulliAverage p Y = 0 := by
    have h1 : Y = fun P => f (x₀ + P) - (f x₀ + μ) := funext fun P => by dsimp only [Y]; ring
    rw [h1, bernoulliAverage_sub, bernoulliAverage_const]
    change noiseOp ρ f x₀ - (f x₀ + μ) = 0
    linarith
  set E2 : ℝ := bernoulliAverage p (fun P => Y P ^ 2)
  have hE2_nn : 0 ≤ E2 := by
    simpa [bernoulliAverage_const] using
      bernoulliAverage_mono hp_pos hp_le (f := fun _ => (0 : ℝ)) (g := fun P => Y P ^ 2)
        (fun _ => sq_nonneg _)
  rcases hE2_nn.eq_or_lt with hE2_eq | hE2_pos
  · have hzero : ∀ P, Y P = 0 := fun P => by
      have hw : 0 < bernoulliWeight p P := bernoulliWeight_pos (by linarith) (by linarith) P
      have hterm : bernoulliWeight p P * Y P ^ 2 ≤ E2 :=
        Finset.single_le_sum (fun Q _ => mul_nonneg (hw_nn Q) (sq_nonneg _)) (Finset.mem_univ P)
      have hsq : Y P ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      exact sq_eq_zero_iff.1 hsq
    have hprob :
        bernoulliAverage p (fun P => if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0) = 1 := by
      have hpt (P : ι → Bool) : (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0) = 1 := by
        have : f (x₀ + P) - f x₀ = μ := by linarith [hzero P]
        simp [this]
      simp_rw [hpt, bernoulliAverage_const]
    rw [show (1 - ρ) / 2 = p from rfl, hprob]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have hconst : ∀ P : ι → Bool, Y P = Y (fun _ => false) := by
      have hsub : Y ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : ι → Bool => c) := by
        refine Submodule.span_le.2 ?_ hY_deg
        rintro _ ⟨S, hS, rfl⟩
        have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
        subst hSe
        exact Submodule.subset_span ⟨1, funext fun _ => by simp [Cslib.BitString.monomial]⟩
      have hs : ∀ h ∈ Submodule.span ℝ (Set.range fun c : ℝ => fun _ : ι → Bool => c),
          ∀ P, h P = h (fun _ => false) := by
        intro h hh P
        induction hh using Submodule.span_induction with
        | mem g hg => rcases hg with ⟨c, rfl⟩; rfl
        | zero => rfl
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
        | smul _ _ _ ih => simp [ih]
      exact hs Y hsub
    have hy0 : Y (fun _ => false) = 0 := by
      have hc : bernoulliAverage p Y = Y (fun _ => false) := by
        calc bernoulliAverage p Y = bernoulliAverage p (fun _ => Y (fun _ => false)) := by
              congr 1; funext P; exact hconst P
          _ = Y (fun _ => false) := bernoulliAverage_const _ _
      linarith
    have : E2 = 0 := by
      dsimp only [E2]
      calc bernoulliAverage p (fun P => Y P ^ 2)
          = bernoulliAverage p (fun _ => Y (fun _ => false) ^ 2) := by
            congr 1; funext P; rw [hconst P]
        _ = 0 := by rw [bernoulliAverage_const, hy0]; norm_num
    linarith
  have h4 := bernoulliAverage_pow_four_le hp0 hp1 hY_deg
  set R : ℝ := (25 : ℝ) ^ k
  have hR_pos : 0 < R := by positivity
  set t : ℝ := √(R * E2)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (mul_pos hR_pos hE2_pos)
  have ht_sq : t ^ 2 = R * E2 := Real.sq_sqrt (mul_pos hR_pos hE2_pos).le
  have hpoly (y : ℝ) : y ^ 2 / t ^ 2 ≤ (2 / 3 : ℝ) * (|y| / t) + (1 / 3 : ℝ) * (y ^ 4 / t ^ 4) := by
    set u := |y| / t
    have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) ht_pos.le
    have hfact : 0 ≤ u * (u - 1) ^ 2 * (u + 2) := by positivity
    have h4eq' : y ^ 2 / t ^ 2 = u ^ 2 := by simp [u, div_pow, sq_abs]
    have h8eq : y ^ 4 / t ^ 4 = u ^ 4 := by
      have : u ^ 4 = (|y| / t) ^ 4 := rfl
      rw [this, div_pow, show |y| ^ 4 = y ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    rw [h4eq', h8eq]
    nlinarith
  have hstep :
      E2 / t ^ 2 ≤
        (2 / 3 : ℝ) * (bernoulliAverage p fun P => |Y P|) / t +
          (1 / 3 : ℝ) * bernoulliAverage p (fun P => Y P ^ 4) / t ^ 4 := by
    have h1 := bernoulliAverage_mono hp_pos hp_le (f := fun P => Y P ^ 2 / t ^ 2)
      (g := fun P => (2 / 3 : ℝ) * (|Y P| / t) + (1 / 3 : ℝ) * (Y P ^ 4 / t ^ 4))
      fun P => hpoly (Y P)
    have hmc (c : ℝ) (g : (ι → Bool) → ℝ) :
        bernoulliAverage p (fun P => g P * c) = bernoulliAverage p g * c := by
      calc bernoulliAverage p (fun P => g P * c)
          = bernoulliAverage p (fun P => c * g P) := by congr 1; funext P; ring
        _ = c * bernoulliAverage p g := bernoulliAverage_const_mul _ _ _
        _ = bernoulliAverage p g * c := mul_comm _ _
    simp only [div_eq_mul_inv, bernoulliAverage_add, bernoulliAverage_const_mul, hmc] at h1 ⊢
    linarith
  have hE_abs : (2 / 3 : ℝ) * E2 ≤ (2 / 3 : ℝ) * t * bernoulliAverage p fun P => |Y P| := by
    have h4b : (1 / 3 : ℝ) * bernoulliAverage p (fun P => Y P ^ 4) / t ^ 4 ≤
        (1 / 3 : ℝ) * E2 / t ^ 2 := by
      have ht4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [ht4, ht_sq]
      calc (1 / 3 : ℝ) * bernoulliAverage p (fun P => Y P ^ 4) / (R * E2) ^ 2
          ≤ (1 / 3 : ℝ) * (R * E2 ^ 2) / (R * E2) ^ 2 := by gcongr
        _ = (1 / 3 : ℝ) * E2 / (R * E2) := by field_simp [hR_pos.ne', hE2_pos.ne']
    have hdiv :
        (2 / 3 : ℝ) * E2 / t ^ 2 ≤ (2 / 3 : ℝ) * (bernoulliAverage p fun P => |Y P|) / t := by
      have h1 : (2 / 3 : ℝ) * E2 / t ^ 2 = E2 / t ^ 2 - (1 / 3 : ℝ) * E2 / t ^ 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg t)
    calc (2 / 3 : ℝ) * E2 = (2 / 3 : ℝ) * E2 / t ^ 2 * t ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 ht_pos.ne')).symm
      _ ≤ (2 / 3 : ℝ) * (bernoulliAverage p fun P => |Y P|) / t * t ^ 2 := hmul
      _ = (2 / 3 : ℝ) * t * bernoulliAverage p fun P => |Y P| := by
          rw [div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ ht_pos.ne']
          ring
  have hE_posPart :
      bernoulliAverage p (fun P => |Y P|) = 2 * bernoulliAverage p (fun P => max (Y P) 0) := by
    have hpt (P : ι → Bool) : |Y P| = 2 * max (Y P) 0 - Y P := by
      cases le_total 0 (Y P) with
      | inl h => rw [abs_of_nonneg h, max_eq_left h]; ring
      | inr h => rw [abs_of_nonpos h, max_eq_right h]; ring
    simp_rw [hpt, bernoulliAverage_sub, bernoulliAverage_const_mul, hY_mean, sub_zero]
  set prob : ℝ := bernoulliAverage p fun P => if μ ≤ f (x₀ + P) - f x₀ then 1 else 0
  have hprob_nn : 0 ≤ prob := by
    simpa [bernoulliAverage_const] using
      bernoulliAverage_mono hp_pos hp_le (f := fun _ => (0 : ℝ))
        (g := fun P => if μ ≤ f (x₀ + P) - f x₀ then 1 else 0)
        fun _ => by split_ifs <;> norm_num
  have hcs_pos :
      bernoulliAverage p (fun P => max (Y P) 0) ^ 2 ≤ prob * E2 := by
    have hpt (P : ι → Bool) :
        max (Y P) 0 = (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0) * max (Y P) 0 := by
      by_cases h : μ ≤ f (x₀ + P) - f x₀
      · simp [h]
      · have hy : Y P < 0 := by dsimp only [Y]; linarith
        simp [h, max_eq_right hy.le]
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun P => √(bernoulliWeight p P) * (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0))
      (fun P => √(bernoulliWeight p P) * max (Y P) 0)
    have hl :
        ∑ P : ι → Bool,
            (√(bernoulliWeight p P) * (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0)) *
              (√(bernoulliWeight p P) * max (Y P) 0) =
          bernoulliAverage p (fun P => max (Y P) 0) := by
      refine Finset.sum_congr rfl fun P _ => ?_
      calc (√(bernoulliWeight p P) * (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0)) *
              (√(bernoulliWeight p P) * max (Y P) 0)
          = √(bernoulliWeight p P) ^ 2 *
              ((if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0) * max (Y P) 0) := by ring
        _ = bernoulliWeight p P * max (Y P) 0 := by rw [Real.sq_sqrt (hw_nn P), ← hpt P]
    have hr1 :
        ∑ P : ι → Bool,
            (√(bernoulliWeight p P) * (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0)) ^ 2 =
          prob := by
      refine Finset.sum_congr rfl fun P _ => ?_
      have hind : (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0) ^ 2 =
          if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      calc (√(bernoulliWeight p P) * (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0)) ^ 2
          = √(bernoulliWeight p P) ^ 2 * (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0) ^ 2 := by
            ring
        _ = bernoulliWeight p P * (if μ ≤ f (x₀ + P) - f x₀ then (1 : ℝ) else 0) := by
            rw [Real.sq_sqrt (hw_nn P), hind]
    have hr2 :
        ∑ P : ι → Bool, (√(bernoulliWeight p P) * max (Y P) 0) ^ 2 ≤ E2 := by
      have hsq_eq :
          ∑ P : ι → Bool, (√(bernoulliWeight p P) * max (Y P) 0) ^ 2 =
            bernoulliAverage p (fun P => max (Y P) 0 ^ 2) := by
        refine Finset.sum_congr rfl fun P _ => ?_
        calc (√(bernoulliWeight p P) * max (Y P) 0) ^ 2
            = √(bernoulliWeight p P) ^ 2 * max (Y P) 0 ^ 2 := by ring
          _ = bernoulliWeight p P * max (Y P) 0 ^ 2 := by rw [Real.sq_sqrt (hw_nn P)]
      rw [hsq_eq]
      exact bernoulliAverage_mono hp_pos hp_le fun P => by
        cases le_total 0 (Y P) with
        | inl h => simp [max_eq_left h]
        | inr h => simp [max_eq_right h, sq_nonneg]
    rw [hl, hr1] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left hr2 hprob_nn)
  have hE2_le : E2 ≤ 2 * t * bernoulliAverage p (fun P => max (Y P) 0) := by
    rw [hE_posPart] at hE_abs
    linarith
  have hsq : E2 ^ 2 ≤ 4 * (R * E2) * (prob * E2) := by
    calc E2 ^ 2 ≤ (2 * t * bernoulliAverage p (fun P => max (Y P) 0)) ^ 2 :=
          pow_le_pow_left₀ hE2_nn hE2_le 2
      _ = 4 * t ^ 2 * bernoulliAverage p (fun P => max (Y P) 0) ^ 2 := by ring
      _ ≤ 4 * (R * E2) * (prob * E2) := by
          rw [ht_sq]
          exact mul_le_mul_of_nonneg_left hcs_pos (by positivity)
  have h1_le : 1 ≤ 4 * R * prob := by
    have : E2 ^ 2 ≤ (4 * R * prob) * E2 ^ 2 := by linarith
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hE2_pos 2)
  have h4R : 4 * R ≤ (100 : ℝ) ^ k := by
    have hk_pow : (4 : ℝ) ≤ 4 ^ k := le_self_pow₀ (by norm_num) (by omega)
    calc 4 * R = 4 * 25 ^ k := rfl
      _ ≤ 4 ^ k * 25 ^ k := mul_le_mul_of_nonneg_right hk_pow (by positivity)
      _ = 100 ^ k := by norm_num [← mul_pow]
  rw [div_le_iff₀ (by positivity), mul_comm prob]
  calc (1 : ℝ) ≤ 4 * R * prob := h1_le
    _ ≤ 100 ^ k * prob := mul_le_mul_of_nonneg_right h4R hprob_nn

end DFKO

end

end Papers.lipics_itcs_2025_17
