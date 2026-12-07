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
public import Papers.arxiv_2511_14127.CombiningWeights
public import Papers.arxiv_2511_14127.Defs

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
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.DyadicWeightAfterCond
import Papers.arxiv_2511_14127.GammaRestricted
import Papers.arxiv_2511_14127.KolmogorovHelper
import Papers.arxiv_2511_14127.MixtureWeightsHelper
import Papers.arxiv_2511_14127.ParityRandomization
import Papers.arxiv_2511_14127.ParityRandomizationHelper
import Papers.arxiv_2511_14127.Prelim
import Papers.arxiv_2511_14127.RemovingInfluences

/-!
# Classification of Locally Sampleable Symmetric Distributions (Section 3.4 & Main Theorems)

This module formalizes the culminating results of the paper unconditionally under standard Lean
axioms:

## Main definitions

- `cycleXOR`: the 2-local cycle-XOR sampler `x ↦ (x_i ⊕ x_{i + 1 mod n})`.

## Main results

- `lem_combining_weights`: Lemma 4.26 (`lem:combining_weights`, `char.tex:1010-1176`), refining
  the mixing weights to dyadic multiples of `2 ^ (-C)` (`C = O_d(1)`) and acceptance probabilities
  of at most `2 ^ C` sparse degree-`d` `𝔽₂`-polynomials with `≤ 2 ^ d * n` monomials.
- `thm_main`: Theorem 4.1 (`thm:main`, `char.tex:6-19, 1181-1209`), the full quantitative
  classification for all `d ≥ 0` and `ε ∈ (0, 1)`.
- `thm_special_main`: Theorem 1.2 (`thm:special_main`, `intro.tex:40-54`), qualitative corollary for
  all `d ≥ 0` and `ε ∈ (0, 1]`.
- `thm_main_nonvacuous_witness`: unconditional non-degenerate joint-hypothesis witness via the
  2-local cycle-XOR sampler producing `evenUniform n` for `n ≥ 3`.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section

/-- Lemma 3.15 (`lem:combining_weights`, `char.tex:1010-1176`):
refines Lemma 3.13 so that each mixing weight `c_a` (`a ≠ 2^(d - 1)`) is `c_a' / 2^C` for an
integer `0 ≤ c_a' ≤ 2^C` with `C ≤ d * 2^(100 d)`, and `c_e, c_o` are the average acceptance
probabilities of at most `2^C` sparse degree-`d` `𝔽₂`-polynomials with at most `2^d * n`
monomials. -/
theorem lem_combining_weights (d : ℕ) (hd : 1 ≤ d) :
    ∃ (C_comb ε_comb : ℝ) (C_max : ℕ), 0 < C_comb ∧ 0 < ε_comb ∧ ε_comb < 1 / 2 ∧
    ∀ {ε : ℝ}, 0 < ε → ε < ε_comb →
    ∃ (N₁ : ℕ) (_hN₁ : 2 ≤ N₁),
    ∀ {m n : ℕ} (hnN₁ : N₁ ≤ n) {f : BitString m → BitString n} (_ : IsLocal d f)
      {D : PMF (BitString n)} (_ : IsSymmetric D) (_ : dist (outputDist f) D ≤ ε),
      ∃ (C r : ℕ) (w : PMF (Fin (2 ^ d + 1) ⊕ Bool))
        (c_num : Fin (2 ^ d + 1) → ℕ) (p : Fin r → BitString m → ZMod 2),
        C ≤ C_max ∧ r ≤ 2 ^ C ∧
        (∀ a : Fin (2 ^ d + 1),
          ((a : ℕ) = 2 ^ (d - 1) → (w (Sum.inl a)).toReal = 0) ∧
          c_num a ≤ 2 ^ C ∧
          (w (Sum.inl a)).toReal = (c_num a : ℝ) / (2 : ℝ) ^ C) ∧
        (∀ i : Fin r, HasSparseF2Rep (p i) d (2 ^ d * n)) ∧
        (w (Sum.inr true)).toReal =
          (∑ i : Fin r, ((uniformOfFintype (BitString m)).toOuterMeasure {x | p i x = 0}).toReal) /
            (2 : ℝ) ^ C ∧
        (w (Sum.inr false)).toReal =
          (∑ i : Fin r, ((uniformOfFintype (BitString m)).toOuterMeasure {x | p i x = 1}).toReal) /
            (2 : ℝ) ^ C ∧
        dist (weightDist (outputDist f))
          (w.bind fun c => weightDist (dyadicComponentDist d n (by omega) c)) ≤
          C_comb * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
  obtain ⟨C_prim, ε_prim, hCprim_pos, hεprim_pos, hεprim_half, hprim⟩ :=
    lem_combining_weights_primitive d hd
  let C_max : ℕ := d * 2 ^ (100 * d)
  let C_dyad : ℝ := (1 + (2 : ℝ) ^ (20 * d)) * (2 : ℝ) ^ C_max * dyadicWeightEpsConst
  have hdyad_pos : (0 : ℝ) < dyadicWeightEpsConst :=
    lt_of_lt_of_le (by norm_num) dyadicWeightEpsConst_ge
  have hCdyad_pos : 0 < C_dyad := by
    simp only [C_dyad]; positivity
  let ε_comb : ℝ := min ε_prim (1 / (16 * (C_dyad + 1)))
  have hεcomb_pos : 0 < ε_comb := lt_min hεprim_pos (by positivity)
  have hεcomb_half : ε_comb < 1 / 2 := (min_le_left _ _).trans_lt hεprim_half
  let C_comb : ℝ := (2 ^ d + 4 : ℝ) * (C_prim + 2 * C_dyad + 2)
  refine ⟨C_comb, ε_comb, C_max, by positivity, hεcomb_pos, hεcomb_half, ?_⟩
  intro ε hε0 hε_lt
  have hε_prim : ε < ε_prim := hε_lt.trans_le (min_le_left _ _)
  obtain ⟨N_prim, hNprim2, hprim_n⟩ := hprim hε0 hε_prim
  let N_dyad : ℕ := 2 ^ (40000 * d ^ 2)
  let N_exp : ℕ := Nat.ceil ((Real.log (1 / ε)) ^ 2) + 2 ^ 10
  let N_hoeff : ℕ := Nat.ceil ((Real.log (4 / ε) + 4) ^ 2) + 2 ^ 10
  let N₁ : ℕ := max (max N_prim N_dyad) (max N_exp N_hoeff)
  have hN₁2 : 2 ≤ N₁ := le_trans hNprim2 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨N₁, hN₁2, ?_⟩
  intro m n hnN₁ f hf D hDsym hdist_FD
  classical
  have hn_prim : N_prim ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN₁
  have hn_dyad : N_dyad ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN₁
  have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN₁
  have hn_hoeff : N_hoeff ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN₁
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨w_prim, hw_prim_half, hdist_prim⟩ := hprim_n hn_prim hf hDsym hdist_FD
  -- Condition on `S₀ = highDegInputs f (2 ^ (100 * d))`.
  let S₀ := highDegInputs f ((2 : ℝ) ^ (100 * d))
  have hS₀_card : S₀.card ≤ C_max := by
    have h1 := card_highDegInputs_le hn1 hf (show (0 : ℝ) < (2 : ℝ) ^ (100 * d) by positivity)
    exact_mod_cast (by simpa [C_max] using h1 : (S₀.card : ℝ) ≤ (C_max : ℝ))
  have hexp_le_ε : Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ ε := by
    have hn_ge2 : (2 : ℝ) ^ 10 ≤ (n : ℝ) := by
      have : 2 ^ 10 ≤ N_exp := le_add_left le_rfl
      exact_mod_cast (show 2 ^ 10 ≤ n by omega)
    have hlog_sq : (Real.log (1 / ε)) ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil ((Real.log (1 / ε)) ^ 2) ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hpow_ge_sqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog_le : Real.log (1 / ε) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : Real.log (1 / ε) ≤ Real.sqrt (n : ℝ) := by
        rcases le_or_gt (Real.log (1 / ε)) 0 with hl | hl
        · exact hl.trans (Real.sqrt_nonneg _)
        · rw [Real.le_sqrt hl.le hn_pos.le]; exact hlog_sq
      exact h1.trans hpow_ge_sqrt
    have hexp_ge : 1 / ε ≤ Real.exp ((n : ℝ) ^ (9 / 10 : ℝ)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 1 / ε by positivity)]
      exact Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_neg, inv_eq_one_div]
    exact (one_div_le_one_div_of_le (by positivity) hexp_ge).trans (by simp)
  have hε_dyad : 4 * dyadicWeightEpsConst * (2 : ℝ) ^ (d * Nat.ceil ((2 : ℝ) ^ (100 * d))) *
      (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) < 1 := by
    have hceil_eq : Nat.ceil ((2 : ℝ) ^ (100 * d)) = 2 ^ (100 * d) := by
      exact_mod_cast Nat.ceil_natCast (2 ^ (100 * d))
    rw [hceil_eq]
    have hC1 : (2 : ℝ) ^ C_max * dyadicWeightEpsConst ≤ C_dyad := by
      simp only [C_dyad, C_max]
      have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (20 * d) := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * d) by positivity]
      have := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (d * 2 ^ (100 * d)) * dyadicWeightEpsConst by positivity)
      simpa [mul_assoc] using this
    have hε_bd : ε < 1 / (16 * (C_dyad + 1)) := hε_lt.trans_le (min_le_right _ _)
    have hrew : 4 * dyadicWeightEpsConst * (2 : ℝ) ^ (d * 2 ^ (100 * d)) =
        4 * ((2 : ℝ) ^ C_max * dyadicWeightEpsConst) := by simp only [C_max]; ring
    rw [hrew]
    have h8 : 8 * C_dyad * ε < 1 := by
      have h1 := mul_lt_mul_of_pos_left hε_bd (show 0 < 8 * C_dyad by positivity)
      refine h1.trans_le ?_
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hprod : 4 * ((2 : ℝ) ^ C_max * dyadicWeightEpsConst) *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) ≤ 4 * C_dyad * (2 * ε) :=
      mul_le_mul (by linarith only [hC1]) (by linarith only [hexp_le_ε])
        (by positivity) (by positivity)
    linarith only [hprod, h8]
  have hdyad_all : ∀ σ : S₀ → Bool, ∃ a : Fin (2 ^ d + 1),
      ((outputDist (restrictFuncSub f S₀ σ)).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal ≤
      2 * C_dyad * ε := fun σ => by
    obtain ⟨a, ha⟩ := dyadic_weight_after_cond hd le_rfl hf hDsym hdist_FD hn_dyad hε_dyad σ
    refine ⟨a, ha.trans ?_⟩
    have h2S₀ : (2 : ℝ) ^ (highDegInputs f ((2 : ℝ) ^ (100 * d))).card ≤ (2 : ℝ) ^ C_max :=
      pow_le_pow_right₀ (by norm_num) hS₀_card
    have h1 : (1 + (2 : ℝ) ^ (20 * d)) *
        (2 : ℝ) ^ (highDegInputs f ((2 : ℝ) ^ (100 * d))).card * dyadicWeightEpsConst ≤ C_dyad := by
      simp only [C_dyad]; gcongr
    have h2 : ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ 2 * ε := by linarith only [hexp_le_ε]
    calc
      _ ≤ C_dyad * (2 * ε) := mul_le_mul h1 h2 (by positivity) hCdyad_pos.le
      _ = 2 * C_dyad * ε := by ring
  choose a_σ ha_σ using hdyad_all
  -- Define structured weights `w` from `a_σ` and `p_σ`.
  let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
    have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega⟩
  let halfSlice : Finset (S₀ → Bool) := Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a_half
  let c_num : Fin (2 ^ d + 1) → ℕ := fun a =>
    if a = a_half then 0 else (Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a).card
  let p_σ : (S₀ → Bool) → BitString m → ZMod 2 := fun σ x =>
    (weight (restrictFuncSub f S₀ σ x) : ZMod 2)
  let eHalf : Fin halfSlice.card ≃ ↥halfSlice :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe halfSlice)).symm
  let p_fam : Fin halfSlice.card → BitString m → ZMod 2 := fun i => p_σ (eHalf i).1
  let wfun : Fin (2 ^ d + 1) ⊕ Bool → ℝ
    | Sum.inl a => (c_num a : ℝ) / (2 : ℝ) ^ S₀.card
    | Sum.inr true =>
        (∑ i : Fin halfSlice.card,
          ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 0}).toReal) /
          (2 : ℝ) ^ S₀.card
    | Sum.inr false =>
        (∑ i : Fin halfSlice.card,
          ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 1}).toReal) /
          (2 : ℝ) ^ S₀.card
  have hwfun_nn : ∀ c, 0 ≤ wfun c := by
    intro c; cases c with
    | inl a => simp only [wfun]; positivity
    | inr b =>
      cases b <;>
        (simp only [wfun]; exact div_nonneg
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity))
  have hhalf_sum :
      (∑ i : Fin halfSlice.card,
        ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 0}).toReal) +
      (∑ i : Fin halfSlice.card,
        ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 1}).toReal) =
      (halfSlice.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin halfSlice.card,
        ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 0}).toReal +
        ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 1}).toReal = 1 :=
          fun i => by
      have hcompl : ({x : BitString m | p_fam i x = 1} : Set _) =
          ({x : BitString m | p_fam i x = 0} : Set _)ᶜ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        rcases zmod2_eq_zero_or_one (p_fam i x) with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      rw [hcompl]
      exact toOuterMeasure_toReal_add_compl (uniformOfFintype (BitString m)) _
    simp_rw [h1]; simp
  have hwfun_sum : ∑ c : Fin (2 ^ d + 1) ⊕ Bool, wfun c = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [wfun, ← Finset.sum_div, ← add_div, hhalf_sum]
    have hcard_tot : (∑ a : Fin (2 ^ d + 1), (c_num a : ℝ)) + (halfSlice.card : ℝ) =
        (2 : ℝ) ^ S₀.card := by
      have h1 : (∑ a : Fin (2 ^ d + 1), c_num a) + halfSlice.card =
          ∑ a : Fin (2 ^ d + 1), (Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a).card := by
        rw [← Finset.add_sum_erase _ c_num (Finset.mem_univ a_half),
          ← Finset.add_sum_erase _ (fun a => (Finset.univ.filter fun σ : S₀ →
            Bool => a_σ σ = a).card)
            (Finset.mem_univ a_half)]
        have hc0 : c_num a_half = 0 := by simp [c_num]
        have hcongr : ∑ a ∈ Finset.univ.erase a_half, c_num a =
            ∑ a ∈ Finset.univ.erase a_half,
              (Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a).card :=
          Finset.sum_congr rfl fun a ha => by simp [c_num, (Finset.mem_erase.mp ha).1]
        rw [hc0, zero_add, hcongr, add_comm]
      have h2 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (S₀ → Bool)))
        (t := (Finset.univ : Finset (Fin (2 ^ d + 1)))) (f := a_σ) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h2
      have hnat : (∑ a : Fin (2 ^ d + 1), c_num a) + halfSlice.card = 2 ^ S₀.card :=
        h1.trans h2.symm
      exact_mod_cast hnat
    rw [hcard_tot, div_self (by positivity)]
  let w : PMF (Fin (2 ^ d + 1) ⊕ Bool) := _root_.PMF.ofFintype
    (fun c => ENNReal.ofReal (wfun c)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hwfun_nn c), hwfun_sum, ENNReal.ofReal_one])
  have hw_apply : ∀ c, (w c).toReal = wfun c := fun c => ENNReal.toReal_ofReal (hwfun_nn c)
  have hhalf_le : halfSlice.card ≤ 2 ^ S₀.card := by
    have := Finset.card_le_univ halfSlice
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using this
  refine ⟨S₀.card, halfSlice.card, w, c_num, p_fam, hS₀_card, hhalf_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · intro ha_eq
      have : a = a_half := Fin.ext ha_eq
      simp [hw_apply, wfun, c_num, this]
    · by_cases ha_eq : a = a_half
      · simp [c_num, ha_eq]
      · simp only [c_num, ha_eq, ↓reduceIte]
        have := Finset.card_le_univ (Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a)
        simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using this
    · simp [hw_apply, wfun]
  · intro i
    exact hasSparseF2Rep_weight_mod_two (isLocal_restrictFuncSub hf S₀ (eHalf i).1)
  · simp [hw_apply, wfun]
  · simp [hw_apply, wfun]
  · -- Combine `clm_ca_close_to_deltaa` + `clm_deltaa_close_to_bias_count` to bound `dist w_prim w`.
    have hca := clm_ca_close_to_deltaa hd hn_dyad (outputDist f) w_prim hw_prim_half hdist_prim
    have hda := clm_deltaa_close_to_bias_count hd hn_dyad f S₀ a_σ (by positivity) ha_σ
    -- Bound the Hoeffding tail `4 * exp(-2 n r_band^2) ≤ ε`.
    let r_band : ℝ := ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹
    have htail_le_ε : 4 * Real.exp (-(2 * (n : ℝ) * r_band ^ 2)) ≤ ε := by
      have hn_ge2 : (2 : ℝ) ^ 10 ≤ (n : ℝ) := by
        have : 2 ^ 10 ≤ N_hoeff := le_add_left le_rfl
        exact_mod_cast (show 2 ^ 10 ≤ n by omega)
      have hnr : Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) * r_band ^ 2 := by
        have h1 : (n : ℝ) * r_band ^ 2 = (n : ℝ) ^ (1 - 1 / (400 * (d : ℝ))) := by
          simp only [r_band]
          rw [inv_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (800 * (d : ℝ)))) 2,
            ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
          calc
            (n : ℝ) * (n : ℝ) ^ (-(1 / (800 * (d : ℝ)) * (2 : ℕ)))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / (800 * (d : ℝ)) * (2 : ℕ))) := by
                    rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 + -(1 / (800 * (d : ℝ)) * (2 : ℕ))) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (1 - 1 / (400 * (d : ℝ))) := by
                  congr 1; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
        rw [mul_assoc, h1, Real.sqrt_eq_rpow]
        have hexp : (1 / 2 : ℝ) ≤ 1 - 1 / (400 * (d : ℝ)) := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have : 1 / (400 * (d : ℝ)) ≤ 1 / 400 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ)) hexp
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (400 * (d : ℝ))) by positivity]
      have hlog_le : Real.log (4 / ε) ≤ Real.sqrt (n : ℝ) := by
        have hsq : (Real.log (4 / ε) + 4) ^ 2 ≤ (n : ℝ) := by
          have : Nat.ceil ((Real.log (4 / ε) + 4) ^ 2) ≤ n := by omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        have hpos : 0 < Real.log (4 / ε) + 4 := by
          have : 0 < Real.log (4 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
          linarith
        have h1 : Real.log (4 / ε) + 4 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt hpos.le hn_pos.le]; exact hsq
        linarith
      have h2 := hlog_le.trans hnr
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by positivity)] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at h4
    -- Compare `(w_prim c).toReal` and `(w c).toReal` for every `c : Fin (2 ^ d + 1) ⊕ Bool`.
    let η_p : ℝ := C_prim * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ)
    have hlog_pos : 0 < Real.logb 2 (1 / ε) :=
      Real.logb_pos (by norm_num) ((one_lt_div hε0).mpr (by linarith))
    have hε_le_rpow : ε ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
      have hlog_le_inv : Real.logb 2 (1 / ε) ≤ 1 / ε := by
        have h1 : Real.log ((1 / ε) / 2) ≤ (1 / ε) / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at h1
        have hlog_half : Real.log (1 / ε) ≤ (1 / ε) / 2 := by linarith [Real.log_two_lt_d9]
        rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith only [hlog_half, Real.log_two_gt_d9, show (0 : ℝ) ≤ 1 / ε by positivity]
      have hr1 : (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≤ 1 / ε := by
        refine (Real.rpow_le_rpow hlog_pos.le hlog_le_inv (by norm_num)).trans ?_
        have h1le : 1 ≤ 1 / ε := (one_le_div hε0).mpr (by linarith)
        simpa using Real.rpow_le_rpow_of_exponent_le h1le (by norm_num : (1 / 5 : ℝ) ≤ 1)
      rw [one_div, Real.inv_rpow hlog_pos.le, ← one_div, le_div_iff₀ (by positivity)]
      calc
        ε * (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≤ ε * (1 / ε) :=
          mul_le_mul_of_nonneg_left hr1 hε0.le
        _ = 1 := mul_one_div_cancel hε0.ne'
    have hpt : ∀ c : Fin (2 ^ d + 1) ⊕ Bool,
        |(w_prim c).toReal - (w c).toReal| ≤ η_p + (2 * C_dyad + 1) * ε := by
      intro c
      cases c with
      | inl a =>
        by_cases ha : a = a_half
        · subst ha
          rw [hw_prim_half, hw_apply]
          simp only [wfun, c_num, ↓reduceIte, Nat.cast_zero, zero_div, ENNReal.toReal_zero,
            sub_self, abs_zero]
          positivity
        · have hne : (a : ℕ) ≠ 2 ^ (d - 1) := fun h => ha (Fin.ext h)
          have h1 := hca.1 a hne
          have h2 := hda.1 a
          rw [hw_apply]; simp only [wfun, c_num, ha, ↓reduceIte]
          have htri := abs_sub_le (w_prim (Sum.inl a)).toReal
            ((outputDist f).toOuterMeasure
              {y | |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ r_band}).toReal
            (((Finset.univ.filter fun σ : S₀ → Bool => a_σ σ = a).card : ℝ) / (2 : ℝ) ^ S₀.card)
          linarith
      | inr b =>
        cases b
        · -- `false` (odd)
          have h1 := hca.2.2
          have h2 := hda.2.2
          have hsum_bij : (∑ i : Fin halfSlice.card,
              ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 1}).toReal) =
              ∑ σ ∈ halfSlice,
                ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 1}).toReal := by
            rw [← Finset.sum_coe_sort halfSlice]
            exact Equiv.sum_comp eHalf
              (fun σ : ↥halfSlice => ((uniformOfFintype (BitString m)).toOuterMeasure
                {x | p_σ σ.1 x = 1}).toReal)
          rw [hw_apply]; simp only [wfun, hsum_bij]
          have htri := abs_sub_le (w_prim (Sum.inr false)).toReal
            ((outputDist f).toOuterMeasure
              ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Odd (weight y)})).toReal
            ((∑ σ ∈ halfSlice,
              ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 1}).toReal) /
              (2 : ℝ) ^ S₀.card)
          linarith
        · -- `true` (even)
          have h1 := hca.2.1
          have h2 := hda.2.1
          have hsum_bij : (∑ i : Fin halfSlice.card,
              ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_fam i x = 0}).toReal) =
              ∑ σ ∈ halfSlice,
                ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 0}).toReal := by
            rw [← Finset.sum_coe_sort halfSlice]
            exact Equiv.sum_comp eHalf
              (fun σ : ↥halfSlice => ((uniformOfFintype (BitString m)).toOuterMeasure
                {x | p_σ σ.1 x = 0}).toReal)
          rw [hw_apply]; simp only [wfun, hsum_bij]
          have htri := abs_sub_le (w_prim (Sum.inr true)).toReal
            ((outputDist f).toOuterMeasure
              ({y | |(weight y : ℝ) / (n : ℝ) - 1 / 2| ≤ r_band} ∩ {y | Even (weight y)})).toReal
            ((∑ σ ∈ halfSlice,
              ((uniformOfFintype (BitString m)).toOuterMeasure {x | p_σ σ x = 0}).toReal) /
              (2 : ℝ) ^ S₀.card)
          linarith
    have hdist_w : dist w_prim w ≤ ((2 ^ d + 3 : ℕ) : ℝ) * (η_p + (2 * C_dyad + 1) * ε) := by
      rw [dist_eq]
      have hcard : Fintype.card (Fin (2 ^ d + 1) ⊕ Bool) = 2 ^ d + 3 := by simp
      calc
        (∑ c : Fin (2 ^ d + 1) ⊕ Bool, |(w_prim c).toReal - (w c).toReal|) / 2
            ≤ (∑ _c : Fin (2 ^ d + 1) ⊕ Bool, (η_p + (2 * C_dyad + 1) * ε)) / 2 := by
              gcongr; exact hpt _
        _ = ((2 ^ d + 3 : ℕ) : ℝ) * (η_p + (2 * C_dyad + 1) * ε) / 2 := by
              rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ ≤ ((2 ^ d + 3 : ℕ) : ℝ) * (η_p + (2 * C_dyad + 1) * ε) := by
              have hnn : 0 ≤ ((2 ^ d + 3 : ℕ) : ℝ) * (η_p + (2 * C_dyad + 1) * ε) := by positivity
              linarith
    have htri := dist_triangle (weightDist (outputDist f))
      (w_prim.bind fun c => weightDist (dyadicComponentDist d n hn1 c))
      (w.bind fun c => weightDist (dyadicComponentDist d n hn1 c))
    have hcon := dist_bind_left_le w_prim w (fun c => weightDist (dyadicComponentDist d n hn1 c))
    have hrpow_nn : 0 ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by positivity
    have hstep1 : η_p + (2 * C_dyad + 1) * ε ≤
        (C_prim + 2 * C_dyad + 1) * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
      simp only [η_p]
      nlinarith [mul_le_mul_of_nonneg_left hε_le_rpow (show 0 ≤ 2 * C_dyad + 1 by positivity)]
    have hfinal : dist (weightDist (outputDist f))
        (w.bind fun c => weightDist (dyadicComponentDist d n hn1 c)) ≤
        (C_prim + ((2 ^ d + 3 : ℕ) : ℝ) * (C_prim + 2 * C_dyad + 1)) *
          (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg (α := ℝ) (2 ^ d + 3))
      linarith [htri, hdist_prim, hcon, hdist_w, h1]
    refine hfinal.trans (mul_le_mul_of_nonneg_right ?_ hrpow_nn)
    simp only [C_comb]; push_cast
    nlinarith [show (1 : ℝ) ≤
      (2 : ℝ) ^ d by exact one_le_pow₀ (by norm_num), hCprim_pos, hCdyad_pos]

/-! ### Main Theorems: `thm_main` (Theorem 4.1) and `thm_special_main` (Theorem 1.2) -/

/-- Theorem 4.1 (`thm:main`, `char.tex:6-19, 1181-1209`):
for every locality `d ≥ 0`, there exist `C_err > 0` and `C_max : ℕ` (depending only on `d`) such
that for every `ε ∈ (0, 1)` and every `n` sufficiently large in terms of `d` and `ε`, if
`f : BitString m → BitString n` is `d`-local and `dist (outputDist f) D ≤ ε` for a symmetric
distribution `D`, then `outputDist f` is `C_err * (1 / log₂(1 / ε)) ^ (1 / 5)`-close in total
variation distance to a mixture of `U_{a / 2^d}^n` (`a ≠ 2^(d - 1)` when `d ≥ 1`), `D_even`, and
`D_odd`, where each `c_a = c_a' / 2^C` (`C ≤ C_max`) and `c_e, c_o` are the average acceptance
probabilities of `r ≤ 2^C` degree-`d` `𝔽₂`-polynomials with at most `2^d * n` monomials. -/
theorem thm_main (d : ℕ) :
    ∃ (C_err : ℝ) (C_max : ℕ), 0 < C_err ∧
    ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    ∃ (N₁ : ℕ) (_hN₁ : 1 ≤ N₁),
    ∀ {m n : ℕ} (hnN₁ : N₁ ≤ n) {f : BitString m → BitString n} (_ : IsLocal d f)
      {D : PMF (BitString n)} (_ : IsSymmetric D) (_ : dist (outputDist f) D ≤ ε),
      ∃ (C r : ℕ) (w : PMF (Fin (2 ^ d + 1) ⊕ Bool))
        (c_num : Fin (2 ^ d + 1) → ℕ) (p : Fin r → BitString m → ZMod 2),
        C ≤ C_max ∧ r ≤ 2 ^ C ∧
        (∀ a : Fin (2 ^ d + 1),
          (1 ≤ d → (a : ℕ) = 2 ^ (d - 1) → (w (Sum.inl a)).toReal = 0) ∧
          c_num a ≤ 2 ^ C ∧
          (w (Sum.inl a)).toReal = (c_num a : ℝ) / (2 : ℝ) ^ C) ∧
        (∀ i : Fin r, HasSparseF2Rep (p i) d (2 ^ d * n)) ∧
        (w (Sum.inr true)).toReal =
          (∑ i : Fin r, ((uniformOfFintype (BitString m)).toOuterMeasure {x | p i x = 0}).toReal) /
            (2 : ℝ) ^ C ∧
        (w (Sum.inr false)).toReal =
          (∑ i : Fin r, ((uniformOfFintype (BitString m)).toOuterMeasure {x | p i x = 1}).toReal) /
            (2 : ℝ) ^ C ∧
        dist (outputDist f) (w.bind (dyadicComponentDist d n (by omega))) ≤
          C_err * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    -- `d = 0`: `f` is constant (`f x = y₀`); for `ε < 1/2` and `n ≥ 4`, symmetry forces `y₀ = 0^n`
    -- or `1^n`, while for `ε ≥ 1/2`, `(1 / log₂(1/ε))^(1/5) ≥ 1 ≥ dist` trivially!
    refine ⟨1, 0, zero_lt_one, fun {ε} hε0 hε1 => ⟨4, by norm_num,
      fun {m n} hn4 f hf D hDsym hdist => ?_⟩⟩
    classical
    have hn1 : 1 ≤ n := by omega
    have hlog_pos : 0 < Real.logb 2 (1 / ε) :=
      Real.logb_pos (by norm_num) ((one_lt_div hε0).mpr (by linarith))
    have hconst : ∀ x y : BitString m, f x = f y := fun x y => by
      ext i
      refine eq_of_eq_on_depInputs f fun j hj => ?_
      have h0 : (depInputs f i).card = 0 := Nat.le_zero.mp (hf i)
      exact absurd hj (by rw [Finset.card_eq_zero.mp h0]; simp)
    let z₀ : BitString n := f (fun _ => false)
    have hf_pure : outputDist f = _root_.PMF.pure z₀ := by
      ext y
      rw [outputDist_apply, _root_.PMF.pure_apply]
      have h1 : ∀ x : BitString m, f x = z₀ := fun x => hconst x (fun _ => false)
      simp_rw [h1]
      by_cases hy : y = z₀
      · rw [hy]; simp only [↓reduceIte]
        simpa [tsum_fintype] using _root_.PMF.tsum_coe (uniformOfFintype (BitString m))
      · simp [hy]
    by_cases hε_half : ε < 1 / 2
    · -- `weight z₀ = 0` or `weight z₀ = n` (otherwise `n.choose (weight z₀) ≥ n`, so `D z₀ ≤ 1/n`,
      -- forcing `dist (pure z₀) D ≥ 1 - 1/n ≥ 3/4 > 1/2 > ε`).
      have hwt_extr : weight z₀ = 0 ∨ weight z₀ = n := by
        by_contra hmid
        push Not at hmid
        have h1 : 1 ≤ weight z₀ := Nat.pos_of_ne_zero hmid.1
        have h2 : weight z₀ ≤ n - 1 := by have := weight_le_length z₀; omega
        have hchoose : n ≤ n.choose (weight z₀) := by
          have hge : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → n ≤ n.choose k := fun k hk1 hk2 => by
            have hsym : n.choose k = n.choose (n - k) := (Nat.choose_symm (by omega)).symm
            have hhalf : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ n → n ≤ n.choose r := by
              intro r hr1 hr2
              induction r with
              | zero => omega
              | succ r ih =>
                by_cases hr0 : r = 0
                · subst hr0; simp
                · have hih := ih (by omega) (by omega)
                  have hstep := Nat.choose_succ_right_eq n r
                  have hle : n.choose r * (r + 1) ≤ n.choose r * (n - r) :=
                    Nat.mul_le_mul_left _ (by omega)
                  have hmul : n.choose r * (r + 1) ≤ n.choose (r + 1) * (r + 1) := by
                    linarith [hstep]
                  exact hih.trans (Nat.le_of_mul_le_mul_right hmul (by omega))
            by_cases hle : 2 * k ≤ n
            · exact hhalf k hk1 hle
            · rw [hsym]; exact hhalf (n - k) (by omega) (by omega)
          exact hge (weight z₀) h1 h2
        have hDz₀ : (D z₀).toReal ≤ 1 / (n : ℝ) := by
          let S := Finset.univ.filter fun x : BitString n => weight x = weight z₀
          have hcard : S.card = n.choose (weight z₀) := by
            simpa [S, Fintype.card_fin] using card_filter_weight_eq (ι := Fin n) (weight z₀)
          have hconstD : ∀ x ∈ S, (D x).toReal = (D z₀).toReal := fun x hx => by
            rw [(isSymmetric_iff_apply_eq_of_weight_eq D).mp hDsym x z₀ (Finset.mem_filter.mp hx).2]
          have hsum_le : (S.card : ℝ) * (D z₀).toReal ≤ 1 := by
            calc
              (S.card : ℝ) * (D z₀).toReal = ∑ x ∈ S, (D x).toReal := by
                rw [Finset.sum_congr rfl hconstD, Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ x : BitString n, (D x).toReal :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
              _ = 1 := pmf_sum_toReal_eq_one D
          have hcard_ge : (n : ℝ) ≤ (S.card : ℝ) := by rw [hcard]; exact_mod_cast hchoose
          have hnD : (n : ℝ) * (D z₀).toReal ≤ 1 :=
            (mul_le_mul_of_nonneg_right hcard_ge ENNReal.toReal_nonneg).trans hsum_le
          exact (le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ))).mpr hnD
        have hdist_ge : 1 - (D z₀).toReal ≤ dist (outputDist f) D := by
          have h1 := (abs_le.mp (abs_toOuterMeasure_sub_le_dist (outputDist f) D {z₀})).2
          have hP : ((outputDist f).toOuterMeasure {z₀}).toReal = 1 := by
            rw [hf_pure, toOuterMeasure_apply_toReal]
            simp [_root_.PMF.pure_apply]
          have hD : (D.toOuterMeasure {z₀}).toReal = (D z₀).toReal := by
            rw [toOuterMeasure_apply_toReal]; simp
          linarith
        have h1n : 1 / (n : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
        linarith
      let a₀ : Fin 2 := if weight z₀ = 0 then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩
      let w : PMF (Fin 2 ⊕ Bool) := _root_.PMF.pure (Sum.inl a₀)
      let c_num : Fin 2 → ℕ := fun a => if a = a₀ then 1 else 0
      refine ⟨0, 0, w, c_num, Fin.elim0, le_rfl, by norm_num, ?_, fun i => i.elim0, ?_, ?_, ?_⟩
      · intro a
        refine ⟨fun hd1 => by omega, ?_, ?_⟩
        · simp only [c_num]; split_ifs <;> norm_num
        · simp only [w, _root_.PMF.pure_apply, c_num, pow_zero, div_one]
          by_cases ha : a = a₀ <;> simp [ha]
      · simp [w, _root_.PMF.pure_apply]
      · simp [w, _root_.PMF.pure_apply]
      · have heq : outputDist f = w.bind (dyadicComponentDist 0 n hn1) := by
          rw [hf_pure, show w = _root_.PMF.pure (Sum.inl a₀) from rfl, _root_.PMF.pure_bind]
          rcases hwt_extr with hw0 | hwn
          · have hz0 : z₀ = fun _ => false := by
              ext i; by_contra hne
              have ht : z₀ i = true := by cases h : z₀ i <;> simp_all
              have hpos : 1 ≤ weight z₀ := by
                rw [weight_eq_sum_toNat]
                have := Finset.single_le_sum (f := fun j : Fin n => (z₀ j).toNat)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                simpa [ht] using this
              omega
            have ha₀ : a₀ = 0 := by simp [a₀, hw0]
            ext x
            simp only [ha₀, dyadicComponentDist_inl, biasedProduct_apply, _root_.PMF.pure_apply,
              hz0]
            by_cases hx : x = fun _ => false
            · subst hx; simp [weight_eq_sum_toNat]
            · have hpos : weight x ≠ 0 := by
                intro h0; apply hx; ext i
                have hsum0 : ∑ j : Fin n, (x j).toNat = 0 := by rwa [← weight_eq_sum_toNat]
                have := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
                cases h : x i <;> simp_all
              simp [hx, hpos]
          · have hne0 : weight z₀ ≠ 0 := by omega
            have hz1 : z₀ = fun _ => true := by
              ext i; by_contra hne
              have hf' : z₀ i = false := by cases h : z₀ i <;> simp_all
              have hlt : weight z₀ < n := by
                rw [weight_eq_sum_toNat]
                have hsum : ∑ j : Fin n, (z₀ j).toNat < ∑ _j : Fin n, 1 :=
                  Finset.sum_lt_sum (fun j _ => by cases z₀ j <;> simp)
                    ⟨i, Finset.mem_univ i, by simp [hf']⟩
                simpa using hsum
              omega
            have ha₀ : a₀ = ⟨1, by norm_num⟩ := by simp [a₀, hne0]
            ext x
            simp only [ha₀, dyadicComponentDist_inl, biasedProduct_apply, _root_.PMF.pure_apply,
              hz1]
            by_cases hx : x = fun _ => true
            · subst hx; simp [weight_eq_sum_toNat]
            · have hpos : n - weight x ≠ 0 := by
                intro h0; apply hx; ext i
                have hwn' : weight x = n := by have := weight_le_length x; omega
                by_contra hne'; have hf' : x i = false := by cases h : x i <;> simp_all
                have hlt : weight x < n := by
                  rw [weight_eq_sum_toNat]
                  have := Finset.sum_lt_sum (f := fun j : Fin n => (x j).toNat) (g := fun _ => 1)
                    (fun j _ => by cases x j <;> simp) ⟨i, Finset.mem_univ i, by simp [hf']⟩
                  simpa using this
                omega
              simp [hx, hpos]
        rw [heq, dist_self]; positivity
    · -- `1 / 2 ≤ ε < 1`: `(1 / log₂(1 / ε))^(1/5) ≥ 1 ≥ dist` trivially!
      push Not at hε_half
      let w : PMF (Fin 2 ⊕ Bool) := _root_.PMF.pure (Sum.inl (0 : Fin 2))
      let c_num : Fin 2 → ℕ := fun a => if a = 0 then 1 else 0
      refine ⟨0, 0, w, c_num, Fin.elim0, le_rfl, by norm_num, ?_, fun i => i.elim0, ?_, ?_, ?_⟩
      · intro a
        refine ⟨fun hd1 => by omega, ?_, ?_⟩
        · simp only [c_num]; split_ifs <;> norm_num
        · simp only [w, _root_.PMF.pure_apply, c_num, pow_zero, div_one]
          by_cases ha : a = 0 <;> simp [ha]
      · simp [w, _root_.PMF.pure_apply]
      · simp [w, _root_.PMF.pure_apply]
      · have hlog_le1 : Real.logb 2 (1 / ε) ≤ 1 := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_one,
            div_le_iff₀ hε0]
          linarith
        have hge1 : 1 ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) :=
          Real.one_le_rpow ((one_le_div hlog_pos).mpr hlog_le1) (by norm_num)
        exact (dist_le_one _ _).trans (by linarith)
  · have hd1 : 1 ≤ d := by omega
    obtain ⟨C_comb, ε_comb, C_max, hCcomb_pos, hεcomb_pos, hεcomb_half, hcomb⟩ :=
      lem_combining_weights d hd1
    let C_err : ℝ := max (C_comb + 2) ((Real.logb 2 (1 / ε_comb)) ^ (1 / 5 : ℝ) + 1)
    refine ⟨C_err, C_max, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
    intro ε hε0 hε1
    have hlog_pos : 0 < Real.logb 2 (1 / ε) :=
      Real.logb_pos (by norm_num) ((one_lt_div hε0).mpr (by linarith))
    by_cases hε_small : ε < ε_comb
    · obtain ⟨N₁, hN₁2, hcomb_n⟩ := hcomb hε0 hε_small
      refine ⟨N₁, by omega, ?_⟩
      intro m n hnN₁ f hf D hDsym hdist_FD
      have hn1 : 1 ≤ n := by omega
      obtain ⟨C, r, w, c_num, p, hC, hr, hca, hsparse, hce, hco, hdist_wt⟩ :=
        hcomb_n hnN₁ hf hDsym hdist_FD
      refine ⟨C, r, w, c_num, p, hC, hr, fun a => ⟨fun _ => (hca a).1, (hca a).2.1, (hca a).2.2⟩,
        hsparse, hce, hco, ?_⟩
      -- Lift from `weightDist` to `BitString n` via `dist_to_sym_le` + `dist_to_sym_ge`!
      let M := w.bind (dyadicComponentDist d n hn1)
      have hM_sym : IsSymmetric M := isSymmetric_bind_dyadicComponentDist d n hn1 w
      have h1 := dist_to_sym_le (outputDist f) M hM_sym
      have h2 := dist_to_sym_ge (outputDist f) D hDsym
      have hsym_f : dist (outputDist f) (symmetrize (outputDist f)) ≤ 2 * ε := by
        have htri := dist_triangle (outputDist f) D (symmetrize (outputDist f))
        have hds := dist_symmetrize_le D (outputDist f)
        rw [symmetrize_eq_self_of_isSymmetric hDsym, dist_comm D (outputDist f)] at hds
        linarith
      have hε_le_rpow : ε ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
        have hε_half : ε < 1 / 2 := hε_small.trans hεcomb_half
        have hlog_le_inv : Real.logb 2 (1 / ε) ≤ 1 / ε := by
          have h1' : Real.log ((1 / ε) / 2) ≤ (1 / ε) / 2 - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div (by positivity) (by norm_num)] at h1'
          have hlog_half : Real.log (1 / ε) ≤ (1 / ε) / 2 := by linarith [Real.log_two_lt_d9]
          rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
          nlinarith only [hlog_half, Real.log_two_gt_d9, show (0 : ℝ) ≤ 1 / ε by positivity]
        have hr1 : (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≤ 1 / ε := by
          refine (Real.rpow_le_rpow hlog_pos.le hlog_le_inv (by norm_num)).trans ?_
          have h1le : 1 ≤ 1 / ε := (one_le_div hε0).mpr (by linarith)
          simpa using Real.rpow_le_rpow_of_exponent_le h1le (by norm_num : (1 / 5 : ℝ) ≤ 1)
        rw [one_div, Real.inv_rpow hlog_pos.le, ← one_div, le_div_iff₀ (by positivity)]
        calc
          ε * (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≤ ε * (1 / ε) :=
            mul_le_mul_of_nonneg_left hr1 hε0.le
          _ = 1 := mul_one_div_cancel hε0.ne'
      have hwt_M : weightDist M = w.bind fun c => weightDist (dyadicComponentDist d n hn1 c) :=
        weightDist_bind w _
      rw [hwt_M] at h1
      have hC_ge : C_comb + 2 ≤ C_err := le_max_left _ _
      nlinarith [h1, hdist_wt, hsym_f, hε_le_rpow, hC_ge,
        show 0 ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) by positivity]
    · -- `ε_comb ≤ ε < 1`: `C_err * (1 / log₂(1/ε))^(1/5) ≥ 1 ≥ dist` trivially!
      push Not at hε_small
      refine ⟨1, le_rfl, ?_⟩
      intro m n hn1 f _ _ _ _
      let w : PMF (Fin (2 ^ d + 1) ⊕ Bool) := _root_.PMF.pure (Sum.inl (0 : Fin (2 ^ d + 1)))
      let c_num : Fin (2 ^ d + 1) → ℕ := fun a => if a = 0 then 1 else 0
      refine ⟨0, 0, w, c_num, Fin.elim0, Nat.zero_le _, by norm_num, ?_, fun i => i.elim0, ?_, ?_,
        ?_⟩
      · intro a
        refine ⟨?_, ?_, ?_⟩
        · intro _ ha_eq
          have hne : a ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this
            have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
            omega
          simp [w, _root_.PMF.pure_apply, hne]
        · simp only [c_num]; split_ifs <;> norm_num
        · simp only [w, _root_.PMF.pure_apply, c_num, pow_zero, div_one]
          by_cases ha : a = 0 <;> simp [ha]
      · simp [w, _root_.PMF.pure_apply]
      · simp [w, _root_.PMF.pure_apply]
      · have hlog_le : Real.logb 2 (1 / ε) ≤ Real.logb 2 (1 / ε_comb) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (one_div_le_one_div_of_le hεcomb_pos hε_small)
        have hlogc_pos : 0 < Real.logb 2 (1 / ε_comb) :=
          Real.logb_pos (by norm_num) ((one_lt_div hεcomb_pos).mpr (by linarith))
        have h1 : (Real.logb 2 (1 / ε_comb)) ^ (1 / 5 : ℝ) *
            (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) ≥ 1 := by
          rw [← Real.mul_rpow hlogc_pos.le (by positivity), mul_one_div]
          exact Real.one_le_rpow ((one_le_div hlog_pos).mpr hlog_le) (by norm_num)
        have hC_ge : (Real.logb 2 (1 / ε_comb)) ^ (1 / 5 : ℝ) ≤ C_err :=
          le_trans (by linarith) (le_max_right _ _)
        exact (dist_le_one _ _).trans (by
          nlinarith [h1, hC_ge, show 0 ≤ (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) by positivity])

/-- Theorem 1.2 (`thm:special_main`, `intro.tex:40-54`):
informal qualitative corollary of `thm_main` for all `ε ∈ (0, 1]`, giving `δ(ε) → 0` as
`ε → 0⁺`. -/
theorem thm_special_main (d : ℕ) :
    ∃ (δ : ℝ → ℝ) (C_max : ℕ),
      (∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → δ ε < η) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (N₁ : ℕ) (_hN₁ : 1 ≤ N₁),
      ∀ {m n : ℕ} (hnN₁ : N₁ ≤ n) {f : BitString m → BitString n} (_ : IsLocal d f)
        {D : PMF (BitString n)} (_ : IsSymmetric D) (_ : dist (outputDist f) D ≤ ε),
        ∃ (C r : ℕ) (w : PMF (Fin (2 ^ d + 1) ⊕ Bool))
          (c_num : Fin (2 ^ d + 1) → ℕ) (p : Fin r → BitString m → ZMod 2),
          C ≤ C_max ∧ r ≤ 2 ^ C ∧
          (∀ a : Fin (2 ^ d + 1),
            (1 ≤ d → (a : ℕ) = 2 ^ (d - 1) → (w (Sum.inl a)).toReal = 0) ∧
            c_num a ≤ 2 ^ C ∧
            (w (Sum.inl a)).toReal = (c_num a : ℝ) / (2 : ℝ) ^ C) ∧
          (∀ i : Fin r, HasSparseF2Rep (p i) d (2 ^ d * n)) ∧
          (w (Sum.inr true)).toReal =
            (∑ i : Fin r, ((uniformOfFintype (BitString m)).toOuterMeasure {x | p i x =
              0}).toReal) /
              (2 : ℝ) ^ C ∧
          (w (Sum.inr false)).toReal =
            (∑ i : Fin r, ((uniformOfFintype (BitString m)).toOuterMeasure {x | p i x =
              1}).toReal) /
              (2 : ℝ) ^ C ∧
          dist (outputDist f) (w.bind (dyadicComponentDist d n (by omega))) ≤ δ ε := by
  obtain ⟨C_err, C_max, hCerr_pos, hmain⟩ := thm_main d
  refine ⟨fun ε => if ε < 1 then C_err * (1 / Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) else 1,
    C_max, ?_, ?_⟩
  · intro η hη
    let L : ℝ := (C_err / η) ^ 5 + 1
    have hL_pos : 0 < L := by positivity
    refine ⟨min 1 ((2 : ℝ) ^ (-L)), lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _),
      fun ε hε0 hε_lt => ?_⟩
    have hε_lt1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_lt_pow : ε < (2 : ℝ) ^ (-L) := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have h2L : (2 : ℝ) ^ L < 1 / ε := by
      rw [Real.rpow_neg (by norm_num), inv_eq_one_div] at hε_lt_pow
      have := one_div_lt_one_div_of_lt hε0 hε_lt_pow
      simpa using this
    have hlog_gt : L < Real.logb 2 (1 / ε) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr h2L
    have hlog_pos : 0 < Real.logb 2 (1 / ε) := hL_pos.trans hlog_gt
    have h1 : (C_err / η) ^ 5 < Real.logb 2 (1 / ε) := by linarith
    have h2 : C_err / η < (Real.logb 2 (1 / ε)) ^ (1 / 5 : ℝ) := by
      have := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at this
      exact this
    dsimp only
    simp only [hε_lt1, ↓reduceIte]
    rw [one_div, Real.inv_rpow hlog_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hη).mp h2
    linarith only [this]
  · intro ε hε0 hε1
    by_cases hε_lt : ε < 1
    · obtain ⟨N₁, hN₁, hN⟩ := hmain hε0 hε_lt
      refine ⟨N₁, hN₁, fun {m n} hnN₁ f hf D hDsym hdist => ?_⟩
      obtain ⟨C, r, w, c_num, p, hC, hr, hca, hsparse, hce, hco, hbd⟩ :=
        hN hnN₁ hf hDsym hdist
      refine ⟨C, r, w, c_num, p, hC, hr, hca, hsparse, hce, hco, ?_⟩
      simpa [hε_lt] using hbd
    · refine ⟨1, le_rfl, fun {m n} hn1 f _ _ _ _ => ?_⟩
      let w : PMF (Fin (2 ^ d + 1) ⊕ Bool) := _root_.PMF.pure (Sum.inl (0 : Fin (2 ^ d + 1)))
      let c_num : Fin (2 ^ d + 1) → ℕ := fun a => if a = 0 then 1 else 0
      refine ⟨0, 0, w, c_num, Fin.elim0, Nat.zero_le _, by norm_num, ?_, fun i => i.elim0, ?_, ?_,
        ?_⟩
      · intro a
        refine ⟨?_, ?_, ?_⟩
        · intro hd1 ha_eq
          have hne : a ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this
            have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
            omega
          simp [w, _root_.PMF.pure_apply, hne]
        · simp only [c_num]; split_ifs <;> norm_num
        · simp only [w, _root_.PMF.pure_apply, c_num, pow_zero, div_one]
          by_cases ha : a = 0 <;> simp [ha]
      · simp [w, _root_.PMF.pure_apply]
      · simp [w, _root_.PMF.pure_apply]
      · simpa [hε_lt] using dist_le_one (outputDist f)
          (w.bind (dyadicComponentDist d n (by omega)))

/-! ### Unconditional non-degenerate joint-hypothesis witness (`intro.tex:5`) -/

/-- The 2-local cycle-XOR sampler `x ↦ (x_i ⊕ x_{i + 1 mod n})` (`intro.tex:5`). -/
@[expose] def cycleXOR (n : ℕ) (hn : 1 ≤ n) (x : BitString n) : BitString n :=
  fun i => xor (x i) (x ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)

theorem isLocal_cycleXOR (n : ℕ) (hn : 1 ≤ n) : IsLocal 2 (cycleXOR n hn) := by
  intro i
  let next : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  have hsub : depInputs (cycleXOR n hn) i ⊆ ({i, next} : Finset (Fin n)) := by
    intro j hj
    rw [mem_depInputs_iff] at hj
    obtain ⟨x, hx⟩ := hj
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hx
    simp [cycleXOR, next, Function.update_of_ne (Ne.symm hnot.1),
      Function.update_of_ne (Ne.symm hnot.2)]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le i {next}).trans (by simp))

private def cyclePrefixXor {n : ℕ} (y : BitString n) (b : Bool) : ℕ → Bool
  | 0 => b
  | k + 1 => xor (cyclePrefixXor y b k) (if hk : k < n then y ⟨k, hk⟩ else false)

/-- The cycle-XOR sampler produces `evenUniform n` exactly for every `n ≥ 1`. -/
theorem outputDist_cycleXOR_eq_evenUniform (n : ℕ) (hn : 1 ≤ n) :
    outputDist (cycleXOR n hn) = evenUniform n := by
  classical
  -- Count preimages of any `y : BitString n` under `cycleXOR n hn`: 2 if `Even (weight y)`, else 0.
  have hparity : ∀ x : BitString n, Even (weight (cycleXOR n hn x)) := by
    intro x
    rw [← ZMod.natCast_eq_zero_iff_even, weight_eq_sum_toNat, Nat.cast_sum]
    have hterm : ∀ i : Fin n, ((cycleXOR n hn x i).toNat : ZMod 2) =
        ((x i).toNat : ZMod 2) + ((x ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩).toNat : ZMod 2) :=
          fun i => by
      simp only [cycleXOR]
      cases x i <;> cases x ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ <;> decide
    simp_rw [hterm, Finset.sum_add_distrib]
    let shift : Fin n ≃ Fin n :=
      { toFun := fun i => ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
        invFun := fun i => ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩
        left_inv := fun i => by
          ext; dsimp
          by_cases h : i.1 + 1 < n
          · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + n - 1 = i.1 + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have hi : i.1 = n - 1 := by omega
            rw [hi, show n - 1 + 1 = n by omega, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (by omega)]
        right_inv := fun i => by
          ext; dsimp
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
              show n - 1 + 1 = n by omega, Nat.mod_self]
          · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.1 - 1 < n),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2] }
    have hshift : ∑ i : Fin n, ((x (shift i)).toNat : ZMod 2) =
        ∑ i : Fin n, ((x i).toNat : ZMod 2) :=
          Equiv.sum_comp shift (fun i => ((x i).toNat : ZMod 2))
    rw [show (∑ i : Fin n, ((x ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩).toNat : ZMod 2)) =
        ∑ i : Fin n, ((x (shift i)).toNat : ZMod 2) from rfl, hshift]
    exact CharTwo.add_self_eq_zero _
  -- Constructive preimage given `y ∈ evenStrings n` and seed `b : Bool` for coordinate `0`.
  have hpref_xor : ∀ (y : BitString n) (b : Bool) (k : ℕ) (hk : k < n),
      xor (cyclePrefixXor y b k) (cyclePrefixXor y b (k + 1)) = y ⟨k, hk⟩ := fun y b k hk => by
    simp only [cyclePrefixXor, hk, ↓reduceDIte]
    cases cyclePrefixXor y b k <;> cases y ⟨k, hk⟩ <;> decide
  have hpref_zmod : ∀ (y : BitString n) (b : Bool) (k : ℕ), k ≤ n →
      ((cyclePrefixXor y b k).toNat : ZMod 2) =
        (b.toNat : ZMod 2) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
          ((y i).toNat : ZMod 2) := by
    intro y b k
    induction k with
    | zero => intro _; simp [cyclePrefixXor]
    | succ k ih =>
      intro hk
      have hlt : k < n := by omega
      have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
          insert ⟨k, hlt⟩ (Finset.univ.filter fun i : Fin n => i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, hlt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < k) := by simp
      rw [hfilt, Finset.sum_insert hnot]
      have hx : ((cyclePrefixXor y b (k + 1)).toNat : ZMod 2) =
          ((cyclePrefixXor y b k).toNat : ZMod 2) + ((y ⟨k, hlt⟩).toNat : ZMod 2) := by
        simp only [cyclePrefixXor, hlt, ↓reduceDIte]
        cases cyclePrefixXor y b k <;> cases y ⟨k, hlt⟩ <;> decide
      rw [hx, ih (by omega)]; ring
  ext y
  rw [outputDist_apply, evenUniform_apply]
  by_cases hy : y ∈ evenStrings n
  · simp only [hy, ↓reduceIte, card_evenStrings hn]
    have hev : Even (weight y) := (Finset.mem_filter.mp hy).2
    let pre : Bool → BitString n := fun b i => cyclePrefixXor y b i.1
    have hpre_eq : ∀ b : Bool, cycleXOR n hn (pre b) = y := fun b => by
      ext i
      simp only [cycleXOR, pre]
      by_cases hlast : i.1 + 1 < n
      · rw [show ((i.1 + 1) % n) = i.1 + 1 from Nat.mod_eq_of_lt hlast]
        exact hpref_xor y b i.1 i.2
      · have hi : i.1 = n - 1 := by omega
        have hmod0 : (i.1 + 1) % n = 0 := by rw [hi, show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [hmod0]
        have hz : ((cyclePrefixXor y b n).toNat : ZMod 2) = (b.toNat : ZMod 2) := by
          have h1 := hpref_zmod y b n le_rfl
          have hall : Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ := by
            ext j; simp
          rw [hall, ← Nat.cast_sum, ← weight_eq_sum_toNat, ZMod.natCast_eq_zero_iff_even.mpr hev,
            add_zero] at h1
          exact h1
        have hbn : cyclePrefixXor y b n = b := by
          cases h1 : cyclePrefixXor y b n <;> cases h2 : b
          · rfl
          · rw [h1, h2] at hz; simp at hz
          · rw [h1, h2] at hz; simp at hz
          · rfl
        have hstep := hpref_xor y b (n - 1) (by omega)
        have hi_eq : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext hi.symm
        rw [show n - 1 + 1 = n by omega, hbn, hi_eq] at hstep
        simpa [cyclePrefixXor, hi] using hstep
    have hpre_uniq : ∀ x : BitString n, y = cycleXOR n hn x → x = pre (x ⟨0, hn⟩) := by
      intro x hx
      ext i
      suffices h : ∀ k : ℕ, (hk : k < n) → x ⟨k, hk⟩ = cyclePrefixXor y (x ⟨0, hn⟩) k from
        h i.1 i.2
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h1 := congrFun hx ⟨k, by omega⟩
        simp only [cycleXOR, Nat.mod_eq_of_lt hk] at h1
        have h2 := ih (by omega)
        simp only [cyclePrefixXor, show k < n by omega, ↓reduceDIte]
        rw [← h2, h1]
        cases x ⟨k, by omega⟩ <;> cases x ⟨k + 1, hk⟩ <;> decide
    have hfilt_eq : Finset.univ.filter (fun x : BitString n => y = cycleXOR n hn x) =
        {pre false, pre true} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx; cases h0 : x ⟨0, hn⟩
        · exact Or.inl (h0 ▸ hpre_uniq x hx)
        · exact Or.inr (h0 ▸ hpre_uniq x hx)
      · rintro (rfl | rfl) <;> exact (hpre_eq _).symm
    have hne_pre : pre false ≠ pre true := by
      intro hEq
      have := congrFun hEq ⟨0, hn⟩
      simp [pre, cyclePrefixXor] at this
    have hsum : (∑ x : BitString n,
        if y = cycleXOR n hn x then uniformOfFintype (BitString n) x else 0) =
        ∑ x ∈ ({pre false, pre true} : Finset (BitString n)), ((2 : ℝ≥0∞) ^ n)⁻¹ := by
      rw [← hfilt_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : y = cycleXOR n hn x <;> simp [h, uniformOfFintype_apply]
    rw [hsum, Finset.sum_pair hne_pre]
    have h2pow : (2 : ℝ≥0∞) ^ n = 2 * (2 : ℝ≥0∞) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h2pow, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    simp
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : y ≠ cycleXOR n hn x := by
      intro hEq; apply hy
      simp only [mem_evenStrings_iff, hEq]
      exact hparity x
    simp [hne]

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_main`:
for every `n ≥ 3` and every `ε ∈ (0, 1)`, the 2-local cycle-XOR sampler `cycleXOR n` has
`IsLocal 2`, `IsSymmetric (evenUniform n)`, `dist (outputDist (cycleXOR n)) (evenUniform n) ≤ ε`,
and is strictly non-degenerate (`evenUniform n` differs from `biasedProduct n 0`,
`biasedProduct n 1`, and `biasedProduct n (1 / 2)`). -/
theorem thm_main_nonvacuous_witness {n : ℕ} (hn3 : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) :
    IsLocal 2 (cycleXOR n (by omega)) ∧
    IsSymmetric (evenUniform n) ∧
    dist (outputDist (cycleXOR n (by omega))) (evenUniform n) ≤ ε ∧
    evenUniform n ≠ biasedProduct n 0 (by norm_num) (by norm_num) ∧
    evenUniform n ≠ biasedProduct n 1 (by norm_num) (by norm_num) ∧
    evenUniform n ≠ biasedProduct n (1 / 2) (by norm_num) (by norm_num) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨isLocal_cycleXOR n hn1, isSymmetric_evenUniform n, ?_, ?_, ?_, ?_⟩
  · rw [outputDist_cycleXOR_eq_evenUniform n hn1, dist_self]; exact hε0.le
  · intro hEq
    -- String `1 1 0 ... 0` has weight 2 (even), positive in `evenUniform n`, zero in `biasedProduct
    -- n 0`.
    let x : BitString n := fun i => decide (i.1 < 2)
    have hwx : weight x = 2 := by
      rw [weight_eq_sum_toNat]
      let pair01 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have h1 : ∑ i : Fin n, (x i).toNat = ∑ _i ∈ pair01, 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ pair01) (fun i _ hi => by
          have hlt : ¬(i.1 < 2) := by
            simp only [pair01, Finset.mem_insert, Finset.mem_singleton, not_or,
              Fin.ext_iff] at hi
            omega
          simp only [x, hlt, decide_false, Bool.toNat_false])]
        refine Finset.sum_congr rfl fun i hi => by
          simp only [pair01, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [x]
      rw [h1, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    have h1 := congrArg (fun P : PMF (BitString n) => P x) hEq
    have hmem : x ∈ evenStrings n := by simp [mem_evenStrings_iff, hwx]
    simp only [evenUniform_apply, hmem, ↓reduceIte, card_evenStrings hn1,
      biasedProduct_apply, hwx] at h1
    have hlhs : ((2 ^ (n - 1) : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    have hrhs : (ENNReal.ofReal 0) ^ 2 * (ENNReal.ofReal (1 - 0)) ^ (n - 2) = 0 := by simp
    exact hlhs (h1.trans hrhs)
  · intro hEq
    -- String `0^n` has weight 0 (even), positive in `evenUniform n`, zero in `biasedProduct n 1`.
    let x : BitString n := fun _ => false
    have hwx : weight x = 0 := by simp [x, weight_eq_sum_toNat]
    have h1 := congrArg (fun P : PMF (BitString n) => P x) hEq
    have hmem : x ∈ evenStrings n := by simp [mem_evenStrings_iff, hwx]
    simp only [evenUniform_apply, hmem, ↓reduceIte, card_evenStrings hn1,
      biasedProduct_apply, hwx, Nat.sub_zero] at h1
    have hlhs : ((2 ^ (n - 1) : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    have hrhs : (ENNReal.ofReal 1) ^ 0 * (ENNReal.ofReal (1 - 1)) ^ n = 0 := by
      simp [zero_pow (by omega : n ≠ 0)]
    exact hlhs (h1.trans hrhs)
  · intro hEq
    -- String `1 0 ... 0` has weight 1 (odd), zero in `evenUniform n`, positive in `biasedProduct n
    -- (1/2)`.
    let x : BitString n := Function.update (fun _ => false) ⟨0, hn1⟩ true
    have hwx : weight x = 1 := by
      have := weight_update_true (x := fun _ : Fin n => false) (i := ⟨0, hn1⟩) rfl
      simpa [x, weight_eq_sum_toNat] using this
    have h1 := congrArg (fun P : PMF (BitString n) => P x) hEq
    have hnot : x ∉ evenStrings n := by simp [mem_evenStrings_iff, hwx]
    simp only [evenUniform_apply, hnot, ↓reduceIte, biasedProduct_half,
      uniformOfFintype_apply, Cslib.BitString.card] at h1
    have hrhs : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    exact hrhs h1.symm

end

end Papers.arxiv_2511_14127
