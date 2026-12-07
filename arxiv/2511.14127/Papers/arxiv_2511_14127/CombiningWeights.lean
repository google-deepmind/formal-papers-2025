module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_14127.Defs
public import Papers.arxiv_2511_14127.Hypergraph

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.GammaRestricted
import Papers.arxiv_2511_14127.IndependenceAfterCond
import Papers.arxiv_2511_14127.KolmogorovHelper
import Papers.arxiv_2511_14127.MixtureWeights
import Papers.arxiv_2511_14127.MixtureWeightsHalf
import Papers.arxiv_2511_14127.MixtureWeightsHelper
import Papers.arxiv_2511_14127.ParityRandomization
import Papers.arxiv_2511_14127.ParityRandomizationHelper
import Papers.arxiv_2511_14127.Prelim
import Papers.arxiv_2511_14127.RemovingInfluences

/-!
# Combining Weights and Weight-Band Comparisons (Section 3.4, Part 1)

This module formalizes the canonical dyadic component distributions, Lemma 3.13
(`lem:combining_weights_primitive`), Claim 3.16 (`clm:ca_close_to_deltaa`), and Claim 3.17
(`clm:deltaa_close_to_bias_count`) unconditionally under standard Lean axioms.

## Main definitions

- `dyadicComponentDist`: canonical target components `U_{a / 2^d}^n`, `D_even`, and `D_odd`
  indexed by `Fin (2 ^ d + 1) ⊕ Bool`.

## Main results

- `lem_combining_weights_primitive`: Lemma 3.13 (`lem:combining_weights_primitive`,
  `char.tex:951-1005`), approximating `|f(U^m)|` within `O_d((1 / log₂(1 / ε)) ^ (1 / 5))` by a
  convex combination of `Bin(n, a / 2^d)` (`a ≠ 2^(d - 1)`), `|D_even|`, and `|D_odd|`.
- `clm_ca_close_to_deltaa`: Claim 3.16 (`clm:ca_close_to_deltaa`, `char.tex:1069-1119`).
- `clm_deltaa_close_to_bias_count`: Claim 3.17 (`clm:deltaa_close_to_bias_count`,
  `char.tex:1122-1164`).
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section

/-! ### Canonical dyadic mixture components and bind contraction -/

/-- Canonical component distribution on `BitString n` indexed by `Fin (2 ^ d + 1) ⊕ Bool`:
`Sum.inl a` is `U_{a / 2^d}^n`, `Sum.inr true` is `D_even`, and `Sum.inr false` is `D_odd`. -/
@[expose] noncomputable def dyadicComponentDist (d n : ℕ) (hn : 1 ≤ n) :
    Fin (2 ^ d + 1) ⊕ Bool → PMF (BitString n)
  | Sum.inl a => biasedProduct n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt))
  | Sum.inr true => evenUniform n
  | Sum.inr false => oddUniform n hn

theorem dyadicComponentDist_inl (d n : ℕ) (hn : 1 ≤ n) (a : Fin (2 ^ d + 1)) :
    dyadicComponentDist d n hn (Sum.inl a) =
      biasedProduct n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)) :=
  rfl

theorem dyadicComponentDist_inr_true (d n : ℕ) (hn : 1 ≤ n) :
    dyadicComponentDist d n hn (Sum.inr true) = evenUniform n :=
  rfl

theorem dyadicComponentDist_inr_false (d n : ℕ) (hn : 1 ≤ n) :
    dyadicComponentDist d n hn (Sum.inr false) = oddUniform n hn :=
  rfl

private lemma half_dyadic_eq {d : ℕ} (hd : 1 ≤ d) :
    ((2 ^ (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ d = 1 / 2 := by
  have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  simp only [Nat.cast_pow, Nat.cast_ofNat, hd_eq]
  field_simp [show (2 : ℝ) ^ (d - 1) ≠ 0 by positivity]

theorem isSymmetric_dyadicComponentDist (d n : ℕ) (hn : 1 ≤ n) (c : Fin (2 ^ d + 1) ⊕ Bool) :
    IsSymmetric (dyadicComponentDist d n hn c) := by
  cases c with
  | inl a => exact isSymmetric_biasedProduct n _ _
  | inr b =>
    cases b
    · exact isSymmetric_oddUniform hn
    · exact isSymmetric_evenUniform n

theorem isSymmetric_bind_dyadicComponentDist (d n : ℕ) (hn : 1 ≤ n)
    (w : PMF (Fin (2 ^ d + 1) ⊕ Bool)) :
    IsSymmetric (w.bind (dyadicComponentDist d n hn)) := by
  intro σ
  simp only [_root_.PMF.map_bind]
  congr 1; funext c
  exact isSymmetric_dyadicComponentDist d n hn c σ

/-- Data-processing contraction in the first argument of `PMF.bind`:
`dist (w₁.bind K) (w₂.bind K) ≤ dist w₁ w₂`. -/
theorem dist_bind_left_le {ι α : Type*} [Fintype ι] [Fintype α]
    (w₁ w₂ : PMF ι) (K : ι → PMF α) :
    dist (w₁.bind K) (w₂.bind K) ≤ dist w₁ w₂ := by
  rw [dist_eq, dist_eq]
  have hpt : ∀ x : α, |((w₁.bind K) x).toReal - ((w₂.bind K) x).toReal| ≤
      ∑ i : ι, |(w₁ i).toReal - (w₂ i).toReal| * (K i x).toReal := fun x => by
    have h1 : ((w₁.bind K) x).toReal - ((w₂.bind K) x).toReal =
        ∑ i : ι, ((w₁ i).toReal - (w₂ i).toReal) * (K i x).toReal := by
      simp only [_root_.PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _)
          (_root_.PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    (∑ x : α, |((w₁.bind K) x).toReal - ((w₂.bind K) x).toReal|) / 2
        ≤ (∑ x : α, ∑ i : ι, |(w₁ i).toReal - (w₂ i).toReal| * (K i x).toReal) / 2 := by
          gcongr; exact hpt _
    _ = (∑ i : ι, |(w₁ i).toReal - (w₂ i).toReal|) / 2 := by
          rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]

/-! ### Lemma 3.13 (`lem:combining_weights_primitive`) -/

private lemma primitive_assemble_mixture {d m n : ℕ} (hd : 1 ≤ d) (hn1 : 1 ≤ n)
    (f : BitString m → BitString n) (S : Finset (Fin m))
    (a_ρ : (S → Bool) → Fin (2 ^ d + 1)) {E_sl : ℝ}
    (η_a : Fin (2 ^ d + 1) → ℝ) (hη_a0 : ∀ a, 0 ≤ η_a a) (hη_a1 : ∀ a, η_a a ≤ 1)
    (hslice_bd : ∀ a : Fin (2 ^ d + 1),
      let slice := Finset.univ.filter fun ρ : S → Bool => a_ρ ρ = a
      let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
        have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega⟩
      ∀ hne : slice.Nonempty,
        let F_a := (uniformOfFinset slice hne).bind fun ρ => outputDist (restrictFuncSub f S ρ)
        let Q_a : PMF (Fin (n + 1)) :=
          if a = a_half then
            (biasedBit (η_a a) (hη_a0 a) (hη_a1 a)).bind fun b =>
              if b then weightDist (evenUniform n) else weightDist (oddUniform n hn1)
          else
            weightDist (dyadicComponentDist d n hn1 (Sum.inl a))
        dist (weightDist F_a) Q_a ≤ E_sl) :
    ∃ w : PMF (Fin (2 ^ d + 1) ⊕ Bool),
      w (Sum.inl ⟨2 ^ (d - 1), by
        have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega⟩) = 0 ∧
      dist (weightDist (outputDist f))
        (w.bind fun c => weightDist (dyadicComponentDist d n hn1 c)) ≤ E_sl := by
  classical
  let slice : Fin (2 ^ d + 1) → Finset (S → Bool) := fun a =>
    Finset.univ.filter fun ρ : S → Bool => a_ρ ρ = a
  let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
    have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega⟩
  let p_a : Fin (2 ^ d + 1) → ℝ := fun a => ((slice a).card : ℝ) / (2 : ℝ) ^ S.card
  have hpa_nn : ∀ a, 0 ≤ p_a a := fun a => by positivity
  have hpa_sum : ∑ a : Fin (2 ^ d + 1), p_a a = 1 := by
    simp only [p_a, ← Finset.sum_div]
    have hcard_sum : ∑ a : Fin (2 ^ d + 1), (slice a).card = 2 ^ S.card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (S → Bool)))
        (t := (Finset.univ : Finset (Fin (2 ^ d + 1)))) (f := a_ρ) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
      exact h1.symm
    rw [← Nat.cast_sum, hcard_sum, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  let wfun : Fin (2 ^ d + 1) ⊕ Bool → ℝ
    | Sum.inl a => if a = a_half then 0 else p_a a
    | Sum.inr true => p_a a_half * η_a a_half
    | Sum.inr false => p_a a_half * (1 - η_a a_half)
  have hwfun_nn : ∀ c, 0 ≤ wfun c := by
    intro c; cases c with
    | inl a => simp only [wfun]; split_ifs <;> [exact le_rfl; exact hpa_nn a]
    | inr b => cases b <;> [exact mul_nonneg (hpa_nn _) (sub_nonneg.mpr (hη_a1 _));
        exact mul_nonneg (hpa_nn _) (hη_a0 _)]
  have hwfun_sum : ∑ c : Fin (2 ^ d + 1) ⊕ Bool, wfun c = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [wfun]
    have h1 : ∑ a : Fin (2 ^ d + 1), (if a = a_half then (0 : ℝ) else p_a a) =
        (∑ a : Fin (2 ^ d + 1), p_a a) - p_a a_half := by
      rw [← Finset.add_sum_erase _ p_a (Finset.mem_univ a_half),
        ← Finset.add_sum_erase _ (fun a => if a = a_half then (0 : ℝ) else p_a a)
          (Finset.mem_univ a_half)]
      simp only [↓reduceIte, zero_add]
      have hcongr : ∑ a ∈ Finset.univ.erase a_half, (if a = a_half then (0 : ℝ) else p_a a) =
          ∑ a ∈ Finset.univ.erase a_half, p_a a :=
        Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      rw [hcongr]; ring
    rw [h1, hpa_sum]; ring
  let w : PMF (Fin (2 ^ d + 1) ⊕ Bool) := _root_.PMF.ofFintype
    (fun c => ENNReal.ofReal (wfun c)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hwfun_nn c), hwfun_sum, ENNReal.ofReal_one])
  refine ⟨w, ?_, ?_⟩
  · change w (Sum.inl a_half) = 0
    simp [w, wfun]
  · let P_a : PMF (Fin (2 ^ d + 1)) := _root_.PMF.ofFintype
      (fun a => ENNReal.ofReal (p_a a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hpa_nn a), hpa_sum, ENNReal.ofReal_one])
    let K_f : Fin (2 ^ d + 1) → PMF (Fin (n + 1)) := fun a =>
      if hne : (slice a).Nonempty then
        weightDist ((uniformOfFinset (slice a) hne).bind
          fun ρ => outputDist (restrictFuncSub f S ρ))
      else binPMF n 0 (by norm_num) (by norm_num)
    let K_q : Fin (2 ^ d + 1) → PMF (Fin (n + 1)) := fun a =>
      if a = a_half then
        (biasedBit (η_a a_half) (hη_a0 a_half) (hη_a1 a_half)).bind fun b =>
          if b then weightDist (evenUniform n) else weightDist (oddUniform n hn1)
      else weightDist (dyadicComponentDist d n hn1 (Sum.inl a))
    have hLHS : weightDist (outputDist f) = P_a.bind K_f := by
      ext k₀
      rw [outputDist_eq_bind_restrictFuncSub f S, weightDist_bind, _root_.PMF.bind_apply,
        tsum_fintype, _root_.PMF.bind_apply, tsum_fintype]
      rw [← Finset.sum_fiberwise_of_maps_to (g := a_ρ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hne : (slice a).Nonempty
      · have hpa_eq : P_a a = ((slice a).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ S.card := by
          simp only [P_a, _root_.PMF.ofFintype_apply, p_a,
            ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card)]
          simp
        have hKf : K_f a k₀ = (((slice a).card : ℝ≥0∞))⁻¹ *
            ∑ ρ ∈ slice a, weightDist (outputDist (restrictFuncSub f S ρ)) k₀ := by
          simp only [K_f, hne, ↓reduceDIte, weightDist_bind, _root_.PMF.bind_apply, tsum_fintype]
          rw [← Finset.sum_subset (Finset.subset_univ (slice a))
            (fun ρ _ hnot => by simp [uniformOfFinset_apply, hnot]), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ hρ => by simp [uniformOfFinset_apply, hρ]
        rw [hpa_eq, hKf, div_eq_mul_inv, mul_comm ((slice a).card : ℝ≥0∞), mul_assoc,
          ← mul_assoc ((slice a).card : ℝ≥0∞) _ _,
          ENNReal.mul_inv_cancel (by exact_mod_cast hne.card_pos.ne') (ENNReal.natCast_ne_top _),
          one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp [uniformOfFintype_apply, Fintype.card_bool]
      · have hcard0 : (slice a).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        have h0 : P_a a = 0 := by simp [P_a, p_a, hcard0]
        have hempty : Finset.univ.filter (fun ρ : S → Bool => a_ρ ρ = a) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty, Finset.sum_empty, h0, zero_mul]
    have hRHS : w.bind (fun c => weightDist (dyadicComponentDist d n hn1 c)) = P_a.bind K_q := by
      ext k₀
      rw [_root_.PMF.bind_apply, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_bool,
        _root_.PMF.bind_apply, tsum_fintype]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_half),
        ← Finset.add_sum_erase (s := Finset.univ) (f := fun a => P_a a * K_q a k₀)
          (Finset.mem_univ a_half)]
      have hw_half : w (Sum.inl a_half) = 0 := by simp [w, wfun]
      rw [hw_half, zero_mul, zero_add]
      have hrest : ∑ a ∈ Finset.univ.erase a_half,
            w (Sum.inl a) * weightDist (dyadicComponentDist d n hn1 (Sum.inl a)) k₀ =
          ∑ a ∈ Finset.univ.erase a_half, P_a a * K_q a k₀ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne : a ≠ a_half := (Finset.mem_erase.mp ha).1
        simp [w, wfun, P_a, K_q, hne]
      rw [hrest, add_comm]
      congr 1
      simp only [K_q, ↓reduceIte, _root_.PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        dyadicComponentDist, P_a, w, _root_.PMF.ofFintype_apply, wfun, mul_add]
      congr 1 <;>
        (simp only [biasedBit_apply, ↓reduceIte, Bool.false_eq_true]
         rw [← mul_assoc, ← ENNReal.ofReal_mul (hpa_nn a_half)])
    rw [hLHS, hRHS]
    have hbind_bd := dist_bind_le P_a K_f K_q
    have hterm : ∀ a : Fin (2 ^ d + 1), (P_a a).toReal * dist (K_f a) (K_q a) ≤
        (P_a a).toReal * E_sl := fun a => by
      by_cases hne : (slice a).Nonempty
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hbd := hslice_bd a hne
        by_cases ha : a = a_half
        · subst ha
          simpa only [K_f, K_q, slice, a_half, hne, ↓reduceDIte, ↓reduceIte] using hbd
        · simpa only [K_f, K_q, slice, a_half, hne, ha, ↓reduceDIte, ↓reduceIte] using hbd
      · have hcard0 : (slice a).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        have h0 : (P_a a).toReal = 0 := by simp [P_a, p_a, hcard0]
        rw [h0, zero_mul, zero_mul]
    calc
      dist (P_a.bind K_f) (P_a.bind K_q) ≤
        ∑ a : Fin (2 ^ d + 1), (P_a a).toReal * dist (K_f a) (K_q a) := hbind_bd
      _ ≤ ∑ a : Fin (2 ^ d + 1), (P_a a).toReal * E_sl := Finset.sum_le_sum fun a _ => hterm a
      _ = E_sl := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

private lemma primitive_error_le {C_step : ℕ} (hCstep_pos : 1 ≤ C_step)
    {C_comp C_tvd C_prim ε : ℝ} (hCcomp_pos : 0 < C_comp) (hCtvd_pos : 0 < C_tvd)
    (hε0 : 0 < ε) (hε_lt4 : ε < 1 / 4)
    (hCprim_eq : C_prim = C_comp * (C_tvd + (4 * (C_step : ℝ)) ^ (1 / 5 : ℝ)) + 1)
    {k : ℕ} (hk_ge_lb : Real.logb 2 (1 / ε) / (4 * (C_step : ℝ)) ≤ (k : ℝ)) :
    C_comp * (C_tvd * ε + (k : ℝ) ^ (-(1 / 5 : ℝ))) ≤
      C_prim * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
  have hlog_pos : 0 < Real.logb 2 (1 / ε) :=
    Real.logb_pos (by norm_num) ((one_lt_div hε0).mpr (by linarith only [hε_lt4]))
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge_lb
  have hε_le_rpow : ε ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
    have hlog_le_inv : Real.logb 2 (1 / ε) ≤ 1 / ε := by
      rw [Real.logb]
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog_half : Real.log (1 / ε) ≤ (1 / ε) / 2 := by
        have hdiv : Real.log ((1 / ε) / 2) ≤ (1 / ε) / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at hdiv
        linarith [Real.log_two_lt_d9]
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith only [hlog_half, h2, show (0 : ℝ) ≤ 1 / ε by positivity]
    have hr1 : (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≤ (1 / ε) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow hlog_pos.le hlog_le_inv (by norm_num)
    have hinv_le : (1 / ε) ^ (1 / 5 : ℝ) ≤ 1 / ε := by
      have h1le : 1 ≤ 1 / ε := (one_le_div hε0).mpr (by linarith only [hε_lt4])
      simpa using Real.rpow_le_rpow_of_exponent_le h1le (by norm_num : (1 / 5 : ℝ) ≤ 1)
    have hmul : ε * (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≤ 1 := by
      calc
        ε * (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≤ ε * (1 / ε) :=
          mul_le_mul_of_nonneg_left (hr1.trans hinv_le) hε0.le
        _ = 1 := mul_one_div_cancel hε0.ne'
    rw [one_div, Real.inv_rpow hlog_pos.le, ← one_div, le_div_iff₀ (by positivity)]
    exact hmul
  have hk_rpow : (k : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (4 * (C_step : ℝ)) ^ (1 / 5 : ℝ) * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
    rw [Real.rpow_neg hk_pos.le, inv_eq_one_div, ← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : 1 / (k : ℝ) ≤ 4 * (C_step : ℝ) * (1 / Real.logb 2 (1 / ε)) := by
      have := one_div_le_one_div_of_le (by positivity) hk_ge_lb
      refine this.trans (le_of_eq ?_)
      field_simp [hlog_pos.ne', (show (C_step : ℝ) ≠ 0 by positivity)]
    have hlhs : 1 / (k : ℝ) ^ (1 / 5 : ℝ) = (1 / (k : ℝ)) ^ (1 / 5 : ℝ) := by
      rw [Real.div_rpow zero_le_one hk_pos.le, Real.one_rpow]
    rw [hlhs]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hsum_le : C_tvd * ε + (k : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (C_tvd + (4 * (C_step : ℝ)) ^ (1 / 5 : ℝ)) * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hε_le_rpow hCtvd_pos.le, hk_rpow]
  have h1 := mul_le_mul_of_nonneg_left hsum_le hCcomp_pos.le
  rw [hCprim_eq]
  nlinarith only [h1, show 0 ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) by positivity]

/-- Lemma 3.13 (`lem:combining_weights_primitive`, `char.tex:951-1005`):
if `f` is `d`-local (`d ≥ 1`) and `dist (outputDist f) D ≤ ε` for symmetric `D`, with `ε`
sufficiently small in terms of `d` and `n` sufficiently large in terms of `d` and `ε`, then
`weightDist (outputDist f)` is `O_d((1 / log₂(1 / ε)) ^ (1 / 5))`-close to a convex combination of
`Bin(n, a / 2^d)` (`a ≠ 2^(d - 1)`), `|D_even|`, and `|D_odd|`. -/
theorem lem_combining_weights_primitive (d : ℕ) (hd : 1 ≤ d) :
    ∃ (C_prim ε_prim : ℝ), 0 < C_prim ∧ 0 < ε_prim ∧ ε_prim < 1 / 2 ∧
    ∀ {ε : ℝ}, 0 < ε → ε < ε_prim →
    ∃ (N₁ : ℕ) (_hN₁ : 2 ≤ N₁),
    ∀ {m n : ℕ} (hnN₁ : N₁ ≤ n) {f : BitString m → BitString n} (_ : IsLocal d f)
      {D : PMF (BitString n)} (_ : IsSymmetric D) (_ : dist (outputDist f) D ≤ ε),
      ∃ w : PMF (Fin (2 ^ d + 1) ⊕ Bool),
        w (Sum.inl ⟨2 ^ (d - 1), by
          have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega⟩) = 0 ∧
        dist (weightDist (outputDist f))
          (w.bind fun c => weightDist (dyadicComponentDist d n (by omega) c)) ≤
          C_prim * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
  obtain ⟨c_abs, hc_abs1, hind⟩ := prop_independence_after_cond
  obtain ⟨C_ind, N_ind, hCind1, hind_d⟩ := hind d hd
  obtain ⟨C_tvd, ε_tvd, hCtvd_pos, hεtvd_pos, hgamma_tvd⟩ := clm_gamma_restricted_TVD d hd
  obtain ⟨C_nh, hCnh_pos, hnonhalf⟩ := lem_close_to_bin_weights_nonhalf d hd
  obtain ⟨C_kw, hCkw_pos, hhalf_kw⟩ := lem_close_to_bin_weights_half_kwise d hd
  let C_step : ℕ := max (max C_ind (4 * d)) (2 * c_abs * d + 4 * d)
  have hCstep_pos : 1 ≤ C_step := le_trans hCind1 (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Choose `ε_prim` so `k = 2 * ⌊log₂(1 / ε) / (2 * C_step)⌋` satisfies all requirements.
  let K_min : ℕ := max 16 (2 ^ (100 * d))
  let L_min : ℝ := max (4 * (C_step : ℝ) * (K_min : ℝ))
    (max (4 * (Real.logb 2 (1 / ε_tvd) + 4)) (max 16 (C_tvd ^ 2)))
  let ε_prim : ℝ := min (1 / 4) ((2 : ℝ) ^ (-L_min))
  have hεprim_pos : 0 < ε_prim := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hεprim_half : ε_prim < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let C_comp : ℝ := max 3 (max C_nh C_kw)
  let C_prim : ℝ := C_comp * (C_tvd + (4 * (C_step : ℝ)) ^ (1 / 5 : ℝ)) + 1
  refine ⟨C_prim, ε_prim, by positivity, hεprim_pos, hεprim_half, ?_⟩
  intro ε hε0 hε_lt
  have hε_lt4 : ε < 1 / 4 := hε_lt.trans_le (min_le_left _ _)
  have hlog_ge : L_min ≤ Real.logb 2 (1 / ε) := by
    have h1 : ε < (2 : ℝ) ^ (-L_min) := hε_lt.trans_le (min_le_right _ _)
    have h2 : (2 : ℝ) ^ L_min < 1 / ε := by
      rw [Real.rpow_neg (by norm_num), inv_eq_one_div] at h1
      have := one_div_lt_one_div_of_lt hε0 h1
      simpa using this
    exact ((Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr h2).le
  have hlog_pos : 0 < Real.logb 2 (1 / ε) :=
    lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hlog_ge
  let k : ℕ := 2 * Nat.floor (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ)))
  have hkeven : Even k := ⟨Nat.floor (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ))), by simp [k]; omega⟩
  have hk_le_step : (k : ℝ) ≤ Real.logb 2 (1 / ε) / (C_step : ℝ) := by
    have h1 := Nat.floor_le (show 0 ≤ Real.logb 2 (1 / ε) / (2 * (C_step : ℝ)) by positivity)
    have h2 : (k : ℝ) = 2 * (Nat.floor (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ))) : ℝ) := by
      simp [k]
    rw [h2]
    have h3 : 2 * (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ))) =
        Real.logb 2 (1 / ε) / (C_step : ℝ) := by ring
    linarith
  have hk_ge_Kmin : K_min ≤ k := by
    have h1 : 4 * (C_step : ℝ) * (K_min : ℝ) ≤ Real.logb 2 (1 / ε) :=
      (le_max_left _ _).trans hlog_ge
    have h2 : 2 * (K_min : ℝ) ≤ Real.logb 2 (1 / ε) / (2 * (C_step : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hfl : 2 * K_min ≤ Nat.floor (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ))) :=
      Nat.le_floor (by exact_mod_cast h2)
    simp only [k]; omega
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk_ge_Kmin
  have hk4 : 4 ≤ k := by omega
  have hk_ge_A : (2 : ℝ) ^ (100 * d) ≤ (k : ℝ) := by
    have : 2 ^ (100 * d) ≤ k := le_trans (le_max_right _ _) hk_ge_Kmin
    exact_mod_cast this
  have hk_ge_lb : Real.logb 2 (1 / ε) / (4 * (C_step : ℝ)) ≤ (k : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ)))
    have h2 : (k : ℝ) = 2 * (Nat.floor (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ))) : ℝ) := by
      simp [k]
    have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
    have hstep1 : Real.logb 2 (1 / ε) / (C_step : ℝ) - 2 < (k : ℝ) := by
      have : 2 * (Real.logb 2 (1 / ε) / (2 * (C_step : ℝ))) =
          Real.logb 2 (1 / ε) / (C_step : ℝ) := by ring
      linarith
    have hlog4 : 8 ≤ Real.logb 2 (1 / ε) / (C_step : ℝ) := by
      have h1 : 4 * (C_step : ℝ) * (K_min : ℝ) ≤ Real.logb 2 (1 / ε) :=
        (le_max_left _ _).trans hlog_ge
      have hK16 : (16 : ℝ) ≤ (K_min : ℝ) := by exact_mod_cast (le_max_left 16 (2 ^ (100 * d)))
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show (1 : ℝ) ≤ (C_step : ℝ) by exact_mod_cast hCstep_pos]
    have hdiv4 : Real.logb 2 (1 / ε) / (4 * (C_step : ℝ)) =
        (Real.logb 2 (1 / ε) / (C_step : ℝ)) / 4 := by ring
    linarith only [hstep1, hlog4, hdiv4]
  -- Get `B_T` from `prop_independence_after_cond` at `k` and `A = k`.
  obtain ⟨B_T, hind_B⟩ := hind_d k (k : ℝ) hk_ge_A
  let M_S : ℕ := d * k
  -- Verify `2 ^ M_S * ε < ε_tvd` and `ε < 2 ^ (-(c_abs * d) * k)`.
  have h2MS_ε : (2 : ℝ) ^ M_S * ε < ε_tvd := by
    have hMS_le : (M_S : ℝ) ≤ Real.logb 2 (1 / ε) / 4 := by
      have h4d : (4 * d : ℝ) ≤ (C_step : ℝ) := by
        exact_mod_cast le_trans (le_max_right C_ind (4 * d)) (le_max_left _ _)
      have h1 : (M_S : ℝ) = (d : ℝ) * (k : ℝ) := by simp [M_S]
      rw [h1, le_div_iff₀ (by norm_num)]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (C_step : ℝ))).mp hk_le_step
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hlog_tvd : Real.logb 2 (1 / ε_tvd) + 4 ≤ Real.logb 2 (1 / ε) / 4 := by
      have h1 : 4 * (Real.logb 2 (1 / ε_tvd) + 4) ≤ Real.logb 2 (1 / ε) :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlog_ge
      linarith
    have hpow_le : (2 : ℝ) ^ M_S ≤ (1 / ε) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast]
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hMS_le
      have h2 : (2 : ℝ) ^ (Real.logb 2 (1 / ε) / 4) = (1 / ε) ^ (1 / 4 : ℝ) := by
        rw [div_eq_mul_inv, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        norm_num
      rwa [h2] at h1
    have h34 : (1 / ε_tvd) < (1 / ε) ^ (3 / 4 : ℝ) := by
      have hlt : Real.logb 2 (1 / ε_tvd) < (3 / 4 : ℝ) * Real.logb 2 (1 / ε) := by
        linarith [hlog_pos]
      have h1 := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mp
        (show Real.logb 2 (1 / ε_tvd) < Real.logb 2 ((1 / ε) ^ (3 / 4 : ℝ)) by
          rwa [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)])
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    have hprod : (2 : ℝ) ^ M_S * ε ≤ (1 / ε) ^ (-(3 / 4 : ℝ)) := by
      calc
        (2 : ℝ) ^ M_S * ε ≤ (1 / ε) ^ (1 / 4 : ℝ) * (1 / ε) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg_one, show (1 / ε)⁻¹ = ε by rw [one_div, inv_inv]]
              exact mul_le_mul_of_nonneg_right hpow_le hε0.le
        _ = (1 / ε) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hinv : (1 / ε) ^ (-(3 / 4 : ℝ)) < ε_tvd := by
      rw [Real.rpow_neg (by positivity), inv_lt_comm₀ (by positivity) hεtvd_pos, ← one_div]
      exact h34
    exact hprod.trans_lt hinv
  have hε_ind : ε < (2 : ℝ) ^ (-((c_abs * d : ℕ) : ℝ) * (k : ℝ)) := by
    have h2cd : (2 * c_abs * d : ℝ) ≤ (C_step : ℝ) := by
      have : 2 * c_abs * d ≤ C_step := le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      exact_mod_cast this
    have hexp : ((c_abs * d : ℕ) : ℝ) * (k : ℝ) ≤ Real.logb 2 (1 / ε) / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (C_step : ℝ))).mp hk_le_step
      push_cast
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hlt : ((c_abs * d : ℕ) : ℝ) * (k : ℝ) < Real.logb 2 (1 / ε) := by linarith
    have hpow := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mp hlt
    rw [neg_mul, Real.rpow_neg (by norm_num), inv_eq_one_div]
    have := one_div_lt_one_div_of_lt (by positivity) hpow
    simpa [one_div_one_div] using this
  -- Gather all `n` thresholds (for `clm_gamma_restricted_TVD`, `zero/one`, `nonhalf`,
  -- `half_kwise`).
  obtain ⟨N_tvd, htvd_n⟩ := hgamma_tvd k B_T M_S hk4 hkeven hε0 h2MS_ε
  let ε_sl : ℝ := C_tvd * ε
  have hεsl_pos : 0 < ε_sl := mul_pos hCtvd_pos hε0
  obtain ⟨N_nh, hnh_n⟩ := hnonhalf (2 ^ M_S) k B_T (by omega) hεsl_pos
  obtain ⟨N_kw, hNkw2, hkw_n⟩ := hhalf_kw (2 ^ M_S) k B_T hk16 (le_refl (k : ℝ)) hεsl_pos
  let N_zo : ℕ := Nat.ceil ((((2 ^ M_S) * B_T : ℕ) : ℝ) ^ 2 / ε_sl) + 2
  let N₁ : ℕ := max (max N_ind N_tvd) (max (max N_nh N_kw) N_zo)
  have hN₁2 : 2 ≤ N₁ :=
    le_trans (Nat.le_add_left 2 _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨N₁, hN₁2, ?_⟩
  intro m n hnN₁ f hf D hDsym hdist_FD
  classical
  have hn_ind : N_ind ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN₁
  have hn_tvd : N_tvd ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN₁
  have hn_nh : N_nh ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hnN₁)
  have hn_kw : N_kw ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hnN₁)
  have hn_zo : N_zo ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN₁)
  have hn1 : 1 ≤ n := by omega
  have hk_ind : (k : ℝ) ≤ Real.logb 2 (1 / ε) / (C_ind : ℝ) :=
    hk_le_step.trans (div_le_div_of_nonneg_left hlog_pos.le (by positivity)
      (by exact_mod_cast le_trans (le_max_left C_ind (4 * d)) (le_max_left _ _)))
  let S := highDegInputs f (k : ℝ)
  have hScard : S.card ≤ M_S := by
    have h1 := card_highDegInputs_le hn1 hf (show (0 : ℝ) < (k : ℝ) by positivity)
    exact_mod_cast (by simpa [M_S] using h1 : (S.card : ℝ) ≤ (M_S : ℝ))
  have hall_ρ : ∀ ρ : S → Bool, ∃ (a : Fin (2 ^ d + 1)) (T : Finset (Fin n)),
      T.card ≤ B_T ∧
      IsKWiseBiased (outputDist (restrictFuncSub f S ρ)) T k ((a : ℝ) / (2 : ℝ) ^ d)
        (by positivity) ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)) :=
    fun ρ => hind_B hn_ind hε0 hε_ind hk_ind hf hDsym hdist_FD ρ
  choose a_ρ T_ρ hT_ρ hD_ρ using hall_ρ
  -- Slice weights `p_a` and component approximations `Q_a` for every `a : Fin (2^d + 1)`.
  let slice : Fin (2 ^ d + 1) → Finset (S → Bool) := fun a =>
    Finset.univ.filter fun ρ : S → Bool => a_ρ ρ = a
  let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
    have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega⟩
  have ha_half_val : (a_half : ℝ) / (2 : ℝ) ^ d = 1 / 2 := half_dyadic_eq hd
  -- Error bound per non-empty slice: `C_comp * (ε_sl + k^(-1/5))`.
  let E_sl : ℝ := C_comp * (ε_sl + (k : ℝ) ^ (-(1 / 5 : ℝ)))
  have hslice_approx : ∀ a : Fin (2 ^ d + 1),
      ∃ (η_a : ℝ) (hη0 : 0 ≤ η_a) (hη1 : η_a ≤ 1),
      ∀ hne : (slice a).Nonempty,
        let F_a := (uniformOfFinset (slice a) hne).bind fun ρ => outputDist (restrictFuncSub f S ρ)
        let Q_a : PMF (Fin (n + 1)) :=
          if a = a_half then
            (biasedBit η_a hη0 hη1).bind fun b =>
              if b then weightDist (evenUniform n) else weightDist (oddUniform n hn1)
          else
            weightDist (dyadicComponentDist d n hn1 (Sum.inl a))
        dist (weightDist F_a) Q_a ≤ E_sl := by
    -- Provide `η_a` cleanly by case split on `(slice a).Nonempty` and `a`.
    intro a
    by_cases hne : (slice a).Nonempty
    · obtain ⟨hDpos, hFD_sl⟩ :=
      htvd_n hn_tvd hk_ge_A hf hScard hDsym hdist_FD a_ρ T_ρ hT_ρ hD_ρ a hne
      let D_a := condPMF D (weightBandEvent n d a) hDpos
      have hDa_sym : IsSymmetric D_a :=
        isSymmetric_condPMF hDsym (weightBandEvent_perm_iff n d a) hDpos
      have hDa_supp : ∀ x ∈ D_a.support,
          |(weight x : ℝ) - ((a : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        support_condPMF_subset D (weightBandEvent n d a) hDpos
      have hcard_S : Fintype.card (S → Bool) ≤ 2 ^ M_S := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        exact Nat.pow_le_pow_right (by norm_num) hScard
      have hf_loc : ∀ ρ : S → Bool, IsLocal d (restrictFuncSub f S ρ) :=
        fun ρ => isLocal_restrictFuncSub hf S ρ
      have hf_deg : ∀ (ρ : S → Bool) (j : Fin m),
          ((depOutputs (restrictFuncSub f S ρ) j).card : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        intro ρ j
        by_cases hj : j ∈ S
        · rw [show restrictFuncSub f S ρ =
          restrictFunc f S _ from restrictFuncSub_eq_restrictFunc f S ρ,
            depOutputs_restrictFunc_eq_empty f S _ hj, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hlt : ((depOutputs f j).card : ℝ) < (n : ℝ) / (k : ℝ) := by
            simp only [S, mem_highDegInputs_iff, not_le] at hj; exact hj
          have hsub : depOutputs (restrictFuncSub f S ρ) j ⊆ depOutputs f j := by
            rw [show restrictFuncSub f S ρ =
              restrictFunc f S _ from restrictFuncSub_eq_restrictFunc f S ρ]
            exact depOutputs_restrictFunc_subset f S _ j
          exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hlt.le
      -- Restrict the index type to `↥(slice a)` so every component has bias `a / 2^d`!
      have : Nonempty ↥(slice a) := hne.coe_sort
      let w_sl : PMF ↥(slice a) := uniformOfFintype ↥(slice a)
      let f_sl : ↥(slice a) → BitString m → BitString n := fun ρ => restrictFuncSub f S ρ.1
      let T_sl : ↥(slice a) → Finset (Fin n) := fun ρ => T_ρ ρ.1
      have hF_eq : (uniformOfFinset (slice a) hne).bind
            (fun ρ => outputDist (restrictFuncSub f S ρ)) =
          w_sl.bind fun ρ => outputDist (f_sl ρ) := by
        ext y
        rw [_root_.PMF.bind_apply, tsum_fintype, _root_.PMF.bind_apply, tsum_fintype]
        have h1 : (∑ ρ : S → Bool, uniformOfFinset (slice a) hne ρ *
            outputDist (restrictFuncSub f S ρ) y) =
            ∑ ρ ∈ slice a, ((slice a).card : ℝ≥0∞)⁻¹ * outputDist (restrictFuncSub f S ρ) y := by
          rw [← Finset.sum_subset (Finset.subset_univ (slice a))
            (fun ρ _ hnot => by simp [uniformOfFinset_apply, hnot])]
          refine Finset.sum_congr rfl fun ρ hρ => by simp [uniformOfFinset_apply, hρ]
        rw [h1, ← Finset.sum_coe_sort (slice a)]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp [w_sl, f_sl, uniformOfFintype_apply, Fintype.card_coe]
      have hcard_sl : Fintype.card ↥(slice a) ≤ 2 ^ M_S := by
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ (slice a)).trans (by
          simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hcard_S)
      have hD_sl : ∀ ρ : ↥(slice a),
          IsKWiseBiased (outputDist (f_sl ρ)) (T_sl ρ) k ((a : ℝ) / (2 : ℝ) ^ d)
            (by positivity) ((div_le_one (by positivity)).mpr
              (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)) := fun ρ => by
        have h1 := hD_ρ ρ.1
        have heq : a_ρ ρ.1 = a := (Finset.mem_filter.mp ρ.2).2
        simpa [f_sl, T_sl, heq] using h1
      have hdist_sl : dist (w_sl.bind fun ρ => outputDist (f_sl ρ)) D_a ≤ ε_sl := by
        rw [← hF_eq]; exact hFD_sl
      have hCcomp3 : 3 ≤ C_comp := le_max_left _ _
      have hCcomp_nh : C_nh ≤ C_comp := le_trans (le_max_left _ _) (le_max_right _ _)
      have hCcomp_kw : C_kw ≤ C_comp := le_trans (le_max_right _ _) (le_max_right _ _)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
      by_cases ha_half : a = a_half
      · subst ha_half
        have hD_half : ∀ ρ : ↥(slice a_half),
            IsKWiseBiased (outputDist (f_sl ρ)) (T_sl ρ) k (1 / 2) (by norm_num) (by norm_num) :=
          fun ρ => by simpa only [ha_half_val] using hD_sl ρ
        have hDa_half : ∀ x ∈ D_a.support,
            |(weight x : ℝ) - (1 / 2 : ℝ) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          simpa only [ha_half_val] using hDa_supp
        obtain ⟨η, hη0, hη1, hbd⟩ := hkw_n hcard_sl hn_kw w_sl f_sl T_sl
          (fun ρ => hf_loc ρ.1) (fun ρ => hf_deg ρ.1) (fun ρ => hT_ρ ρ.1) hD_half
          hDa_sym hDa_half hdist_sl
        refine ⟨η, hη0, hη1, fun _ => ?_⟩
        simp only [↓reduceIte, hF_eq]
        exact hbd.trans (mul_le_mul_of_nonneg_right hCcomp_kw (by linarith))
      · refine ⟨0, le_rfl, zero_le_one, fun _ => ?_⟩
        simp only [ha_half, ↓reduceIte, hF_eq, dyadicComponentDist, weightDist_biasedProduct]
        by_cases ha0 : (a : ℕ) = 0
        · have hγ0 : (a : ℝ) / (2 : ℝ) ^ d = 0 := by simp [ha0]
          have hD0 : ∀ ρ : ↥(slice a),
              IsKWiseBiased (outputDist (f_sl ρ)) (T_sl ρ) k 0 (by norm_num) (by norm_num) :=
            fun ρ => by simpa only [hγ0] using hD_sl ρ
          have hbd := lem_close_to_bin_weights_zero hn1 (by omega) w_sl
            (fun ρ => outputDist (f_sl ρ)) T_sl (fun ρ => hT_ρ ρ.1) hD0 hDa_sym hdist_sl
          have hbin_eq : binPMF n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
              ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)) =
              binPMF n 0 (by norm_num) (by norm_num) := by
            simp only [hγ0]
          rw [hbin_eq]
          refine hbd.trans ?_
          have hzo : ((Fintype.card ↥(slice a) * B_T : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ ε_sl := by
            have hceil_le : Nat.ceil ((((2 ^ M_S) * B_T : ℕ) : ℝ) ^ 2 / ε_sl) ≤ n :=
              le_trans (Nat.le_add_right _ 2) hn_zo
            have h1 : (((2 ^ M_S * B_T : ℕ) : ℝ) ^ 2) / ε_sl ≤ (n : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
            have h2 : (((2 ^ M_S * B_T : ℕ) : ℝ) ^ 2) / (n : ℝ) ≤ ε_sl := by
              rw [div_le_iff₀ (by positivity)]
              have := (div_le_iff₀ hεsl_pos).mp h1
              linarith
            refine le_trans ?_ h2
            gcongr
          simp only [E_sl]
          nlinarith [hzo, hCcomp3, hεsl_pos, hk_nn]
        · by_cases ha1 : (a : ℕ) = 2 ^ d
          · have hγ1 : (a : ℝ) / (2 : ℝ) ^ d = 1 := by
              rw [ha1]; push_cast; exact div_self (by positivity)
            have hD1 : ∀ ρ : ↥(slice a),
                IsKWiseBiased (outputDist (f_sl ρ)) (T_sl ρ) k 1 (by norm_num) (by norm_num) :=
              fun ρ => by simpa only [hγ1] using hD_sl ρ
            have hbd := lem_close_to_bin_weights_one hn1 (by omega) w_sl
              (fun ρ => outputDist (f_sl ρ)) T_sl (fun ρ => hT_ρ ρ.1) hD1 hDa_sym hdist_sl
            have hbin_eq : binPMF n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
                ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)) =
                binPMF n 1 (by norm_num) (by norm_num) := by
              simp only [hγ1]
            rw [hbin_eq]
            refine hbd.trans ?_
            have hzo : ((Fintype.card ↥(slice a) * B_T : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ ε_sl := by
              have hceil_le : Nat.ceil ((((2 ^ M_S) * B_T : ℕ) : ℝ) ^ 2 / ε_sl) ≤ n :=
                le_trans (Nat.le_add_right _ 2) hn_zo
              have h1 : (((2 ^ M_S * B_T : ℕ) : ℝ) ^ 2) / ε_sl ≤ (n : ℝ) :=
                (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
              have h2 : (((2 ^ M_S * B_T : ℕ) : ℝ) ^ 2) / (n : ℝ) ≤ ε_sl := by
                rw [div_le_iff₀ (by positivity)]
                have := (div_le_iff₀ hεsl_pos).mp h1
                linarith
              refine le_trans ?_ h2
              gcongr
            simp only [E_sl]
            nlinarith [hzo, hCcomp3, hεsl_pos, hk_nn]
          · have ha_ge1 : 1 ≤ (a : ℕ) := by omega
            have ha_lt : (a : ℕ) < 2 ^ d := by have := Nat.lt_succ_iff.mp a.isLt; omega
            have hne_half : (a : ℝ) / (2 : ℝ) ^ d ≠ 1 / 2 := by
              intro hEq
              apply ha_half
              ext
              have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
                conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
              rw [h2d] at hEq
              have ha_r : (a : ℝ) = (2 : ℝ) ^ (d - 1) := by
                have hpos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
                field_simp [hpos.ne'] at hEq; linarith
              exact_mod_cast (by simpa [a_half] using ha_r : ((a : ℕ) : ℝ) =
                ((2 ^ (d - 1) : ℕ) : ℝ))
            have hbd := hnh_n hcard_sl hn_nh a ha_ge1 ha_lt hne_half w_sl f_sl T_sl
              (fun ρ => hf_loc ρ.1) (fun ρ => hT_ρ ρ.1) hD_sl hDa_sym hDa_supp hdist_sl
            exact hbd.trans (mul_le_mul_of_nonneg_right hCcomp_nh (by linarith))
    · exact ⟨0, le_rfl, zero_le_one, fun h => absurd h hne⟩
  choose η_a hη_a0 hη_a1 hslice_bd using hslice_approx
  obtain ⟨w, hw_half, hdist_E⟩ :=
    primitive_assemble_mixture hd hn1 f S a_ρ η_a hη_a0 hη_a1 hslice_bd
  have hCcomp_pos : 0 < C_comp := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact ⟨w, hw_half, hdist_E.trans (primitive_error_le hCstep_pos hCcomp_pos hCtvd_pos
    hε0 hε_lt4 rfl hk_ge_lb)⟩

/-! ### Claims 3.16 & 3.17 and Lemma 3.15 (`lem:combining_weights`) -/

/-- Claim 3.16 (`clm:ca_close_to_deltaa`, `char.tex:1069-1119`):
for any dyadic component mixture `P = w.bind (weightDist ∘ dyadicComponentDist d n hn)` with
`w (Sum.inl a_half) = 0` and `dist (weightDist F) P ≤ η`, every component weight `w c` is within
`η + 2 * e^(-2 n^(1 - 1/(400 d)))` of the corresponding weight-band probability of `F`. -/
theorem clm_ca_close_to_deltaa {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ^ (40000 * d ^ 2) ≤ n)
    (F : PMF (BitString n)) (w : PMF (Fin (2 ^ d + 1) ⊕ Bool))
    (hw_half : w (Sum.inl ⟨2 ^ (d - 1), by
      have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega⟩) = 0)
    {η : ℝ} (hdist : dist (weightDist F)
      (w.bind fun c => weightDist (dyadicComponentDist d n
        (le_trans (Nat.one_le_pow _ _ (by norm_num)) hn) c)) ≤ η) :
    let r_band : ℝ := ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹
    let tail : ℝ := 4 * Real.exp (-(2 * (n : ℝ) * r_band ^ 2))
    (∀ a : Fin (2 ^ d + 1), (a : ℕ) ≠ 2 ^ (d - 1) →
      |(w (Sum.inl a)).toReal -
        (F.toOuterMeasure {x | |(weight x : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤
          r_band}).toReal| ≤ η + tail) ∧
    |(w (Sum.inr true)).toReal -
      (F.toOuterMeasure ({x | |(weight x : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩
        {x | Even (weight x)})).toReal| ≤ η + tail ∧
    |(w (Sum.inr false)).toReal -
      (F.toOuterMeasure ({x | |(weight x : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩
        {x | Odd (weight x)})).toReal| ≤ η + tail := by
  classical
  intro r_band tail
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
    have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega⟩
  have ha_half_val : (a_half : ℝ) / (2 : ℝ) ^ d = 1 / 2 := half_dyadic_eq hd
  have hr_small : r_band ≤ 1 / (2 : ℝ) ^ (d + 1) := by
    have h1 : (2 : ℝ) ^ (40000 * d ^ 2) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Real.rpow_le_rpow (by positivity) h1
      (show (0 : ℝ) ≤ 1 / (800 * (d : ℝ)) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    have hexp : ((40000 * d ^ 2 : ℕ) : ℝ) * (1 / (800 * (d : ℝ))) = (50 * d : ℕ) := by
      push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
    rw [hexp, Real.rpow_natCast] at h2
    have hpow : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (50 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [r_band, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (hpow.trans h2)
  have hcomp_in : ∀ (a : Fin (2 ^ d + 1)),
      1 - tail / 2 ≤ ((binPMF n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
        ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt))).toOuterMeasure
        {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}).toReal := by
    intro a
    let B_a := binPMF n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt))
    have hh := binPMF_hoeffding_two_sided hn1 (γ := (a : ℝ) / (2 : ℝ) ^ d) (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt))
      (δ := r_band) (by positivity)
    have hsub : ({k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤
      r_band} : Set _)ᶜ ⊆
        {k : Fin (n + 1) | r_band ≤ |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|} := by
      intro k hk; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hk ⊢; exact hk.le
    have hcompl := toOuterMeasure_toReal_add_compl B_a
      {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}
    have hmono : (B_a.toOuterMeasure
        ({k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤
          r_band} : Set _)ᶜ).toReal ≤
        (B_a.toOuterMeasure
          {k : Fin (n + 1) | r_band ≤ |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top B_a _) (B_a.toOuterMeasure.mono hsub)
    change (B_a.toOuterMeasure _).toReal ≤ _ at hh
    change _ ≤ (B_a.toOuterMeasure _).toReal
    simp only [tail]
    linarith only [hh, hcompl, hmono]
  have hcomp_out : ∀ (a b : Fin (2 ^ d + 1)), a ≠ b →
      ((binPMF n ((b : ℝ) / (2 : ℝ) ^ d) (by positivity)
        ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.lt_succ_iff.mp b.isLt))).toOuterMeasure
        {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}).toReal ≤
        tail / 2 := by
    intro a b hab
    have hgap : (1 : ℝ) / (2 : ℝ) ^ d ≤
        |(a : ℝ) / (2 : ℝ) ^ d - (b : ℝ) / (2 : ℝ) ^ d| := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hne_nat : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        exact (neg_le_abs _).trans' (by linarith)
      · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
        exact (le_abs_self _).trans' (by linarith)
    have hsub : {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band} ⊆
        {k : Fin (n + 1) | r_band ≤ |(k : ℝ) / (n : ℝ) - (b : ℝ) / (2 : ℝ) ^ d|} := by
      intro k hk
      simp only [Set.mem_ofPred_eq] at hk ⊢
      have htri := abs_sub_le ((a : ℝ) / (2 : ℝ) ^ d) ((k : ℝ) / (n : ℝ)) ((b : ℝ) / (2 : ℝ) ^ d)
      rw [abs_sub_comm ((a : ℝ) / (2 : ℝ) ^ d) ((k : ℝ) / (n : ℝ))] at htri
      have h2 : (1 : ℝ) / (2 : ℝ) ^ d = 2 * (1 / (2 : ℝ) ^ (d + 1)) := by rw [pow_succ]; ring
      linarith
    let B_b := binPMF n ((b : ℝ) / (2 : ℝ) ^ d) (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp b.isLt))
    have hh := binPMF_hoeffding_two_sided hn1 (γ := (b : ℝ) / (2 : ℝ) ^ d) (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp b.isLt))
      (δ := r_band) (by positivity)
    have hmono : (B_b.toOuterMeasure
        {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}).toReal ≤
        (B_b.toOuterMeasure
          {k : Fin (n + 1) | r_band ≤ |(k : ℝ) / (n : ℝ) - (b : ℝ) / (2 : ℝ) ^ d|}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top B_b _) (B_b.toOuterMeasure.mono hsub)
    change (B_b.toOuterMeasure _).toReal ≤ _ at hh
    change (B_b.toOuterMeasure _).toReal ≤ _
    simp only [tail]
    linarith only [hh, hmono]
  have heven_le_2bin : ∀ E : Set (Fin (n + 1)),
      ((weightDist (evenUniform n)).toOuterMeasure E).toReal ≤
        2 * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure E).toReal := fun E => by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [weightDist_evenUniform_apply_toReal hn1]
    by_cases h1 : k ∈ E <;> by_cases h2 : Even k.1 <;> simp [h1, h2, ENNReal.toReal_nonneg]
  have hodd_le_2bin : ∀ E : Set (Fin (n + 1)),
      ((weightDist (oddUniform n hn1)).toOuterMeasure E).toReal ≤
        2 * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure E).toReal := fun E => by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [weightDist_oddUniform_apply_toReal hn1]
    by_cases h1 : k ∈ E <;> by_cases h2 : Odd k.1 <;> simp [h1, h2, ENNReal.toReal_nonneg]
  let P := w.bind fun c => weightDist (dyadicComponentDist d n hn1 c)
  have hgen : ∀ (c₀ : Fin (2 ^ d + 1) ⊕ Bool) (E : Set (Fin (n + 1))),
      1 - tail ≤ ((weightDist (dyadicComponentDist d n hn1 c₀)).toOuterMeasure E).toReal →
      (∀ c : Fin (2 ^ d + 1) ⊕ Bool, c ≠ c₀ → w c ≠ 0 →
        ((weightDist (dyadicComponentDist d n hn1 c)).toOuterMeasure E).toReal ≤ tail) →
      |(w c₀).toReal - ((weightDist F).toOuterMeasure E).toReal| ≤ η + tail := by
    intro c₀ E hin hout
    have hP_E : (P.toOuterMeasure E).toReal =
        ∑ c : Fin (2 ^ d + 1) ⊕ Bool, (w c).toReal *
          ((weightDist (dyadicComponentDist d n hn1 c)).toOuterMeasure E).toReal :=
      toOuterMeasure_bind_toReal w _ E
    have hP_ub : (P.toOuterMeasure E).toReal ≤ (w c₀).toReal + tail := by
      rw [hP_E, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      have h1 : (w c₀).toReal *
          ((weightDist (dyadicComponentDist d n hn1 c₀)).toOuterMeasure E).toReal ≤
          (w c₀).toReal := by
        have hle1 : ((weightDist (dyadicComponentDist d n hn1 c₀)).toOuterMeasure E).toReal ≤
          1 := by
          rw [toOuterMeasure_apply_toReal]
          exact (Finset.sum_le_sum fun _ _ => by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
            (le_of_eq (pmf_sum_toReal_eq_one _))
        exact (mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg).trans (by rw [mul_one])
      have h2 : ∑ c ∈ Finset.univ.erase c₀, (w c).toReal *
            ((weightDist (dyadicComponentDist d n hn1 c)).toOuterMeasure E).toReal ≤ tail := by
        calc
          _ ≤ ∑ c ∈ Finset.univ.erase c₀, (w c).toReal * tail := by
                refine Finset.sum_le_sum fun c hc => ?_
                by_cases hw0 : w c = 0
                · simp [hw0]
                · exact mul_le_mul_of_nonneg_left (hout c (Finset.mem_erase.mp hc).1 hw0)
                    ENNReal.toReal_nonneg
          _ = (∑ c ∈ Finset.univ.erase c₀, (w c).toReal) * tail := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * tail := by
                have hsum : ∑ c ∈ Finset.univ.erase c₀, (w c).toReal ≤ 1 := by
                  have := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase c₀)
                    (f := fun c => (w c).toReal) (fun _ => ENNReal.toReal_nonneg)
                  rwa [pmf_sum_toReal_eq_one] at this
                exact mul_le_mul_of_nonneg_right hsum (by positivity)
          _ = tail := one_mul _
      linarith
    have hP_lb : (w c₀).toReal - tail ≤ (P.toOuterMeasure E).toReal := by
      rw [hP_E, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      have hrem : 0 ≤ ∑ c ∈ Finset.univ.erase c₀, (w c).toReal *
          ((weightDist (dyadicComponentDist d n hn1 c)).toOuterMeasure E).toReal :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hw1 : (w c₀).toReal ≤ 1 := by
        have := Finset.single_le_sum (f := fun c => (w c).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ c₀)
        rwa [pmf_sum_toReal_eq_one] at this
      have h1 : (w c₀).toReal * (1 - tail) ≤ (w c₀).toReal *
          ((weightDist (dyadicComponentDist d n hn1 c₀)).toOuterMeasure E).toReal :=
        mul_le_mul_of_nonneg_left hin ENNReal.toReal_nonneg
      have h2 : (w c₀).toReal * tail ≤ tail := by nlinarith [show 0 ≤ tail by positivity]
      linarith
    have hFP := abs_toOuterMeasure_sub_le_dist (weightDist F) P E |>.trans hdist
    have htri := abs_sub_le (w c₀).toReal (P.toOuterMeasure E).toReal
      ((weightDist F).toOuterMeasure E).toReal
    rw [abs_sub_comm (P.toOuterMeasure E).toReal] at htri
    have hwc : |(w c₀).toReal - (P.toOuterMeasure E).toReal| ≤ tail :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have htail_nn : 0 ≤ tail := by simp only [tail]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro a hne_half
    have hne_ah : a ≠ a_half := fun h => hne_half (congrArg Fin.val h)
    let E : Set (Fin (n + 1)) :=
      {k | |(k : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}
    have hF_eq : ((weightDist F).toOuterMeasure E).toReal =
        (F.toOuterMeasure {x | |(weight x : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤
          r_band}).toReal := by
      rw [weightDist_toOuterMeasure]; rfl
    rw [← hF_eq]
    refine hgen (Sum.inl a) E ?_ ?_
    · simp only [dyadicComponentDist, weightDist_biasedProduct]
      linarith [hcomp_in a]
    · intro c hc _
      cases c with
      | inl b =>
        have hba : a ≠ b := fun h => hc (by rw [h])
        simp only [dyadicComponentDist, weightDist_biasedProduct]
        linarith [hcomp_out a b hba]
      | inr par =>
        have hba : a ≠ a_half := hne_ah
        have hout := hcomp_out a a_half hba
        have hbin_eq : binPMF n ((a_half : ℝ) / (2 : ℝ) ^ d) (by positivity)
            ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a_half.isLt)) =
            binPMF n (1 / 2) (by norm_num) (by norm_num) := by congr 1
        rw [hbin_eq] at hout
        cases par
        · simp only [dyadicComponentDist]; linarith [hodd_le_2bin E, hout]
        · simp only [dyadicComponentDist]; linarith [heven_le_2bin E, hout]
  · -- `Sum.inr true` (even around 1/2)
    let E : Set (Fin (n + 1)) :=
      {k | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {k | Even (k : ℕ)}
    have hF_eq : ((weightDist F).toOuterMeasure E).toReal =
        (F.toOuterMeasure ({x | |(weight x : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩
          {x | Even (weight x)})).toReal := by
      rw [weightDist_toOuterMeasure]; rfl
    rw [← hF_eq]
    refine hgen (Sum.inr true) E ?_ ?_
    · simp only [dyadicComponentDist]
      have h1 : ((weightDist (evenUniform n)).toOuterMeasure E).toReal =
          1 - ((weightDist (evenUniform n)).toOuterMeasure
            ({k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} : Set _)ᶜ).toReal := by
        have hc := toOuterMeasure_toReal_add_compl (weightDist (evenUniform n))
          {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band}
        have hEeq : ((weightDist (evenUniform n)).toOuterMeasure E).toReal =
            ((weightDist (evenUniform n)).toOuterMeasure
              {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band}).toReal := by
          rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [weightDist_evenUniform_apply_toReal hn1]
          by_cases h1' : |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band <;> by_cases h2' : Even (k : ℕ) <;>
            simp [E, h2']
        rw [hEeq]; linarith only [hc]
      rw [h1]
      have h2 := heven_le_2bin ({k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} : Set _)ᶜ
      have hin_h := hcomp_in a_half
      have hbin_eq : binPMF n ((a_half : ℝ) / (2 : ℝ) ^ d) (by positivity)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a_half.isLt)) =
          binPMF n (1 / 2) (by norm_num) (by norm_num) := by congr 1
      rw [hbin_eq, ha_half_val] at hin_h
      have hc := toOuterMeasure_toReal_add_compl (binPMF n (1 / 2) (by norm_num) (by norm_num))
        {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band}
      linarith only [h2, hin_h, hc]
    · intro c hc hwc
      cases c with
      | inl b =>
        have hba : a_half ≠ b := by intro h; subst h; exact hwc hw_half
        simp only [dyadicComponentDist, weightDist_biasedProduct]
        have hsub : E ⊆ {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a_half : ℝ) / (2 : ℝ) ^ d| ≤
          r_band} := by
          intro k hk; simpa only [ha_half_val] using hk.1
        exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((binPMF n ((b : ℝ) / (2 : ℝ) ^ d) _ _).toOuterMeasure.mono hsub)).trans
          (by linarith only [hcomp_out a_half b hba, htail_nn])
      | inr par =>
        cases par
        · simp only [dyadicComponentDist]
          have h0 : ((weightDist (oddUniform n hn1)).toOuterMeasure E).toReal = 0 := by
            rw [toOuterMeasure_apply_toReal]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [weightDist_oddUniform_apply_toReal hn1]
            by_cases h1 : k ∈ E
            · have hev : Even (k : ℕ) := h1.2
              have hnot : ¬Odd (k : ℕ) := Nat.not_odd_iff_even.mpr hev
              simp [h1, hnot]
            · simp [h1]
          linarith
        · exact absurd rfl hc
  · -- `Sum.inr false` (odd around 1/2)
    let E : Set (Fin (n + 1)) :=
      {k | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {k | Odd (k : ℕ)}
    have hF_eq : ((weightDist F).toOuterMeasure E).toReal =
        (F.toOuterMeasure ({x | |(weight x : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩
          {x | Odd (weight x)})).toReal := by
      rw [weightDist_toOuterMeasure]; rfl
    rw [← hF_eq]
    refine hgen (Sum.inr false) E ?_ ?_
    · simp only [dyadicComponentDist]
      have h1 : ((weightDist (oddUniform n hn1)).toOuterMeasure E).toReal =
          1 - ((weightDist (oddUniform n hn1)).toOuterMeasure
            ({k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} : Set _)ᶜ).toReal := by
        have hc := toOuterMeasure_toReal_add_compl (weightDist (oddUniform n hn1))
          {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band}
        have hEeq : ((weightDist (oddUniform n hn1)).toOuterMeasure E).toReal =
            ((weightDist (oddUniform n hn1)).toOuterMeasure
              {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band}).toReal := by
          rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [weightDist_oddUniform_apply_toReal hn1]
          by_cases h1' : |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band <;> by_cases h2' : Odd (k : ℕ) <;>
            simp [E, h2']
        rw [hEeq]; linarith only [hc]
      rw [h1]
      have h2 := hodd_le_2bin ({k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} : Set _)ᶜ
      have hin_h := hcomp_in a_half
      have hbin_eq : binPMF n ((a_half : ℝ) / (2 : ℝ) ^ d) (by positivity)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a_half.isLt)) =
          binPMF n (1 / 2) (by norm_num) (by norm_num) := by congr 1
      rw [hbin_eq, ha_half_val] at hin_h
      have hc := toOuterMeasure_toReal_add_compl (binPMF n (1 / 2) (by norm_num) (by norm_num))
        {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band}
      linarith only [h2, hin_h, hc]
    · intro c hc hwc
      cases c with
      | inl b =>
        have hba : a_half ≠ b := by intro h; subst h; exact hwc hw_half
        simp only [dyadicComponentDist, weightDist_biasedProduct]
        have hsub : E ⊆ {k : Fin (n + 1) | |(k : ℝ) / (n : ℝ) - (a_half : ℝ) / (2 : ℝ) ^ d| ≤
          r_band} := by
          intro k hk; simpa only [ha_half_val] using hk.1
        exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((binPMF n ((b : ℝ) / (2 : ℝ) ^ d) _ _).toOuterMeasure.mono hsub)).trans
          (by linarith only [hcomp_out a_half b hba, htail_nn])
      | inr par =>
        cases par
        · exact absurd rfl hc
        · simp only [dyadicComponentDist]
          have h0 : ((weightDist (evenUniform n)).toOuterMeasure E).toReal = 0 := by
            rw [toOuterMeasure_apply_toReal]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [weightDist_evenUniform_apply_toReal hn1]
            by_cases h1 : k ∈ E
            · have hodd : Odd (k : ℕ) := h1.2
              have hnot : ¬Even (k : ℕ) := Nat.not_even_iff_odd.mpr hodd
              simp [h1, hnot]
            · simp [h1]
          linarith

/-- Claim 3.17 (`clm:deltaa_close_to_bias_count`, `char.tex:1122-1164`):
relates the weight-band probabilities of `outputDist f` to the dyadic counts and parity-polynomial
acceptance sums over `σ : S₀ → Bool`. -/
theorem clm_deltaa_close_to_bias_count {m n d : ℕ} (hd : 1 ≤ d) (hn : 2 ^ (40000 * d ^ 2) ≤ n)
    (f : BitString m → BitString n) (S₀ : Finset (Fin m))
    (a_σ : (S₀ → Bool) → Fin (2 ^ d + 1)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hconc : ∀ σ : S₀ → Bool,
      ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d|}).toReal ≤ ξ) :
    let r_band : ℝ := ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹
    let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
      have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega⟩
    let p_σ : (S₀ → Bool) → BitString m → ZMod 2 := fun σ x =>
      (weight (restrictFuncSub f S₀ σ x) : ZMod 2)
    (∀ a : Fin (2 ^ d + 1),
      |((outputDist f).toOuterMeasure
          {y | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}).toReal -
        ((Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a).card : ℝ) / (2 : ℝ) ^ S₀.card| ≤ ξ) ∧
    |((outputDist f).toOuterMeasure
        ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Even (weight y)})).toReal -
      (∑ σ ∈ Finset.univ.filter (fun σ : S₀ → Bool => a_σ σ = a_half),
        ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 0}).toReal) /
        (2 : ℝ) ^ S₀.card| ≤ ξ ∧
    |((outputDist f).toOuterMeasure
        ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Odd (weight y)})).toReal -
      (∑ σ ∈ Finset.univ.filter (fun σ : S₀ → Bool => a_σ σ = a_half),
        ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 1}).toReal) /
        (2 : ℝ) ^ S₀.card| ≤ ξ := by
  classical
  intro r_band a_half p_σ
  have ha_half_val : (a_half : ℝ) / (2 : ℝ) ^ d = 1 / 2 := half_dyadic_eq hd
  have hr_small : r_band ≤ 1 / (2 : ℝ) ^ (d + 1) := by
    have h1 : (2 : ℝ) ^ (40000 * d ^ 2) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Real.rpow_le_rpow (by positivity) h1
      (show (0 : ℝ) ≤ 1 / (800 * (d : ℝ)) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    have hexp : ((40000 * d ^ 2 : ℕ) : ℝ) * (1 / (800 * (d : ℝ))) = (50 * d : ℕ) := by
      push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
    rw [hexp, Real.rpow_natCast] at h2
    have hpow : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (50 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [r_band, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (hpow.trans h2)
  have hanti : ∀ (σ : S₀ → Bool) (a : Fin (2 ^ d + 1)), a_σ σ ≠ a →
      ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
        {y | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}).toReal ≤ ξ := by
    intro σ a hne
    have hgap : (1 : ℝ) / (2 : ℝ) ^ d ≤
        |(a : ℝ) / (2 : ℝ) ^ d - (a_σ σ : ℝ) / (2 : ℝ) ^ d| := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hne_nat : (a_σ σ : ℕ) ≠ (a : ℕ) := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have : ((a_σ σ : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
        exact (le_abs_self _).trans' (by linarith)
      · have : (a : ℝ) + 1 ≤ ((a_σ σ : ℕ) : ℝ) := by exact_mod_cast hgt
        exact (neg_le_abs _).trans' (by linarith)
    have hsub : {y : BitString n | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band} ⊆
        {y : BitString n | r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d|} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have htri := abs_sub_le ((a : ℝ) / (2 : ℝ) ^ d) ((weight y : ℝ) / (n : ℝ))
        ((a_σ σ : ℝ) / (2 : ℝ) ^ d)
      rw [abs_sub_comm ((a : ℝ) / (2 : ℝ) ^ d) ((weight y : ℝ) / (n : ℝ))] at htri
      have h2 : (1 : ℝ) / (2 : ℝ) ^ d = 2 * (1 / (2 : ℝ) ^ (d + 1)) := by rw [pow_succ]; ring
      linarith
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((outputDist _).toOuterMeasure.mono hsub)).trans (hconc σ)
  have hu : ∀ σ : S₀ → Bool, (uniformOfFintype (S₀ → Bool) σ).toReal = ((2 : ℝ) ^ S₀.card)⁻¹ :=
    fun _ => by simp [uniformOfFintype_apply, Fintype.card_bool]
  have havg : ∀ (E : Set (BitString n)) (target : (S₀ → Bool) → ℝ),
      (∀ σ : S₀ → Bool,
        |((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure E).toReal - target σ| ≤ ξ) →
      |((outputDist f).toOuterMeasure E).toReal - (∑ σ : S₀ → Bool, target σ) / (2 : ℝ) ^ S₀.card| ≤
        ξ := by
    intro E target hpt
    rw [outputDist_eq_bind_restrictFuncSub f S₀, toOuterMeasure_bind_toReal]
    simp_rw [hu, ← Finset.mul_sum, inv_mul_eq_div, ← sub_div, ← Finset.sum_sub_distrib,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ S₀.card),
      div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ S₀.card)]
    calc
      |∑ σ : S₀ → Bool, _| ≤ ∑ σ : S₀ → Bool,
          |((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure E).toReal - target σ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : S₀ → Bool, ξ := Finset.sum_le_sum fun σ _ => hpt σ
      _ = ξ * (2 : ℝ) ^ S₀.card := by
            simp [Fintype.card_bool, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hcard : ((Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a).card : ℝ) =
        ∑ σ : S₀ → Bool, if a_σ σ = a then (1 : ℝ) else 0 := by
      simp
    rw [hcard]
    refine havg _ (fun σ => if a_σ σ = a then (1 : ℝ) else 0) fun σ => ?_
    by_cases hEq : a_σ σ = a
    · simp only [hEq, ↓reduceIte]
      have h1 : ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
          {y | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}).toReal ≤ 1 := by
        rw [toOuterMeasure_apply_toReal]
        exact (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
          (le_of_eq (pmf_sum_toReal_eq_one _))
      have hsub : ({y : BitString n | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band} :
            Set _)ᶜ ⊆
          {y : BitString n | r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d|} := by
        intro y hy; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
          hEq] at hy ⊢; exact hy.le
      have hc := toOuterMeasure_toReal_add_compl (outputDist (restrictFuncSub f S₀ σ))
        {y | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}
      have hmono : ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
          ({y | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band} : Set _)ᶜ).toReal ≤
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
            {y | r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d|}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top (outputDist (restrictFuncSub f S₀ σ)) _)
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure.mono hsub)
      have hconcσ : ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
          {y | r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d|}).toReal ≤ ξ :=
        hconc σ
      exact abs_le.mpr ⟨by linarith only [hconcσ, hc, hmono], by linarith only [h1, hξ]⟩
    · simp only [hEq, ↓reduceIte, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      exact hanti σ a hEq
  · -- Even parity at 1/2
    have hsum_eq : ∑ σ ∈ Finset.univ.filter (fun σ : S₀ → Bool => a_σ σ = a_half),
          ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 0}).toReal =
        ∑ σ : S₀ → Bool, if a_σ σ = a_half then
          ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 0}).toReal else 0 := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    refine havg _ (fun σ => if a_σ σ = a_half then
      ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 0}).toReal else 0) fun σ => ?_
    by_cases hEq : a_σ σ = a_half
    · simp only [hEq, ↓reduceIte]
      have hpeq : ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 0}).toReal =
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Even (weight y)}).toReal := by
        rw [outputDist_toOuterMeasure]
        congr 2; ext x; simp [p_σ, ZMod.natCast_eq_zero_iff_even]
      rw [hpeq]
      have hub : ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
            ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Even (weight y)})).toReal ≤
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Even (weight y)}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((outputDist _).toOuterMeasure.mono Set.inter_subset_right)
      have hlb :
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Even (weight y)}).toReal -
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
            ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Even (weight y)})).toReal ≤
              ξ := by
        have h1 :
            ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Even (weight y)}).toReal -
            ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
              ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Even (weight y)})).toReal ≤
            ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
              {y | r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d|}).toReal := by
          rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases h1' : |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band <;>
            by_cases h2' : Even (weight y)
          · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h1', h2', and_self, ↓reduceIte,
              sub_self]
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h2', and_false, ↓reduceIte, sub_self]
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          · have hge : r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d| := by
              rw [hEq, ha_half_val]; exact le_of_not_ge h1'
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h1', h2', false_and, ↓reduceIte,
              sub_zero, hge, le_refl]
          · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h2', and_false, ↓reduceIte, sub_self]
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        exact h1.trans (hconc σ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hEq, ↓reduceIte, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hsub : {y : BitString n | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩
            {y : BitString n | Even (weight y)} ⊆
          {y : BitString n | |(weight y : ℝ) / (n : ℝ) - (a_half : ℝ) / (2 : ℝ) ^ d| ≤ r_band} := by
        intro y hy; simpa only [ha_half_val] using hy.1
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((outputDist _).toOuterMeasure.mono hsub)).trans (hanti σ a_half hEq)
  · -- Odd parity at 1/2
    have hsum_eq : ∑ σ ∈ Finset.univ.filter (fun σ : S₀ → Bool => a_σ σ = a_half),
          ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 1}).toReal =
        ∑ σ : S₀ → Bool, if a_σ σ = a_half then
          ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 1}).toReal else 0 := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    refine havg _ (fun σ => if a_σ σ = a_half then
      ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 1}).toReal else 0) fun σ => ?_
    by_cases hEq : a_σ σ = a_half
    · simp only [hEq, ↓reduceIte]
      have hpeq : ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 1}).toReal =
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Odd (weight y)}).toReal := by
        rw [outputDist_toOuterMeasure]
        congr 2; ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, p_σ]
        constructor
        · intro h1
          have hne0 : (weight (restrictFuncSub f S₀ σ x) : ZMod 2) ≠ 0 := by
            rw [h1]; decide
          exact Nat.not_even_iff_odd.mp (fun hev => hne0 (ZMod.natCast_eq_zero_iff_even.mpr hev))
        · intro hodd
          rcases zmod2_eq_zero_or_one (weight (restrictFuncSub f S₀ σ x) : ZMod 2) with h0 | h1
          · exact absurd (ZMod.natCast_eq_zero_iff_even.mp h0) (Nat.not_even_iff_odd.mpr hodd)
          · exact h1
      rw [hpeq]
      have hub : ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
            ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Odd (weight y)})).toReal ≤
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Odd (weight y)}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((outputDist _).toOuterMeasure.mono Set.inter_subset_right)
      have hlb :
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Odd (weight y)}).toReal -
          ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
            ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Odd (weight y)})).toReal ≤
              ξ := by
        have h1 :
            ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure {y | Odd (weight y)}).toReal -
            ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
              ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Odd (weight y)})).toReal ≤
            ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
              {y | r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d|}).toReal := by
          rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases h1' : |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band <;>
            by_cases h2' : Odd (weight y)
          · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h1', h2', and_self, ↓reduceIte,
              sub_self]
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h2', and_false, ↓reduceIte, sub_self]
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          · have hge : r_band ≤ |(weight y : ℝ) / (n : ℝ) - (a_σ σ : ℝ) / (2 : ℝ) ^ d| := by
              rw [hEq, ha_half_val]; exact le_of_not_ge h1'
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h1', h2', false_and, ↓reduceIte,
              sub_zero, hge, le_refl]
          · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h2', and_false, ↓reduceIte, sub_self]
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        exact h1.trans (hconc σ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hEq, ↓reduceIte, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hsub : {y : BitString n | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩
            {y : BitString n | Odd (weight y)} ⊆
          {y : BitString n | |(weight y : ℝ) / (n : ℝ) - (a_half : ℝ) / (2 : ℝ) ^ d| ≤ r_band} := by
        intro y hy; simpa only [ha_half_val] using hy.1
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((outputDist _).toOuterMeasure.mono hsub)).trans (hanti σ a_half hEq)


end

end Papers.arxiv_2511_14127
