module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.DistDefs
public import Papers.arxiv_2504_19470.LLPYOracleDefs
public import Papers.arxiv_2504_19470.LLPYOracleItem2

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# `[LLPY24]` Distributional Oracle Query-Weight Concentration and Lemma 5.2 (Item 2)

This module combines the Case-A McDiarmid concentration bound and Case-B folded Reed–Solomon
list-recovery bound from `LLPYOracleItem2` into a uniform tail bound over exponentially many
classical witnesses (`llpy_query_weight_tail`), and deduces **Lemma 5.2 (Item 2)** of Agarwal and
Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`): for any
polynomial-time quantum verifier with polynomially many classical proof bits, with overwhelming
probability over `H`, the expected acceptance probability over `r` changes negligibly between
`b = true` and `b = false`, uniformly over all classical witnesses.

## Main results

* `Papers.arxiv_2504_19470.LLPY.llpy_query_weight_tail`: finite-`n` union-bound tail estimate on
  the maximum over `z : Z` of the expected query weight on `{v ∈ C | f_C^H(v) = r}`.
* `Papers.arxiv_2504_19470.LLPY.llpy_query_weight_tail_poly`: asymptotic polynomial-parameter
  version showing failure probability `≤ (1/2)^n` for all sufficiently large `n`.
* `Papers.arxiv_2504_19470.LLPY.llpy_distOracle_acceptProb_tail`: uniform closeness of
  `DistributionalOracle.classicalVerifierAcceptProb` between `b_n = true` and `b_n = false`
  across all classical witnesses `w` of length `V.witnessLength n`.
* `Papers.arxiv_2504_19470.LLPY.llpy_lemma52_item2`: **Lemma 5.2 (Item 2)** statement for
  single-level `llpyOracle`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Quantum Cslib.Complexity Finset
open scoped BigOperators

/-! ### 1. Elementary Asymptotic Helpers -/

private theorem cube_le_two_pow {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h10 : 10 ≤ m
    · have ih' := ih h10
      have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        have h10m : 10 * m ^ 2 ≤ m ^ 3 := by
          have : m ^ 3 = m * m ^ 2 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ h10
        nlinarith
      calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (m + 1) := by rw [pow_succ']
    · have hm9 : m = 9 := by omega
      subst hm9; decide

/-- For any constant `C`, `C * (n + 2).size ^ 2 ≤ n` for all sufficiently large `n`. -/
theorem exists_const_mul_size_sq_le (C : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, C * (n + 2).size ^ 2 ≤ n := by
  let M := max 10 (8 * C + 8)
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hlt : 2 ^ M < 2 ^ (n + 2).size := lt_of_le_of_lt (by omega : 2 ^ M ≤ n + 2)
    (Nat.lt_size_self (n + 2))
  have hMlt : M < (n + 2).size := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  set m := (n + 2).size - 1
  have hm_ge : M ≤ m := by omega
  have hm_eq : m + 1 = (n + 2).size := by omega
  have h2m_le : 2 ^ m ≤ n + 2 := by
    by_contra h
    have : n + 2 < 2 ^ m := by omega
    have := Nat.size_le.mpr this
    omega
  have hcube : m ^ 3 ≤ 2 ^ m := cube_le_two_pow (le_trans (le_max_left _ _) hm_ge)
  have h8C : 8 * C + 8 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hsq : C * (m + 1) ^ 2 + 2 ≤ m ^ 3 := by
    have h1 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    have h2 : C * (m + 1) ^ 2 ≤ 4 * C * m ^ 2 := by nlinarith
    have h3 : 4 * C * m ^ 2 + 2 ≤ m ^ 3 := by nlinarith
    omega
  rw [← hm_eq]
  omega

/-- For any polynomial `P`, `P.eval n ≤ (n + 2) ^ (P.natDegree + P.eval 1 + 1)`. -/
theorem poly_le_add_two_pow (P : Polynomial ℕ) (n : ℕ) :
    P.eval n ≤ (n + 2) ^ (P.natDegree + P.eval 1 + 1) := by
  have h1 : P.eval n ≤ P.eval 1 * (n + 2) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [one_pow, mul_one]
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : n ≤ n + 2) j).trans
        (Nat.pow_le_pow_right (by omega : 0 < n + 2) (by omega : j ≤ P.natDegree)))
  have h2 : P.eval 1 ≤ (n + 2) ^ (P.eval 1 + 1) := by
    refine le_of_lt ?_
    calc P.eval 1 < 2 ^ (P.eval 1 + 1) := by
          have := Nat.lt_two_pow_self (n := P.eval 1 + 1); omega
      _ ≤ (n + 2) ^ (P.eval 1 + 1) := Nat.pow_le_pow_left (by omega) _
  calc P.eval n ≤ P.eval 1 * (n + 2) ^ P.natDegree := h1
    _ ≤ (n + 2) ^ (P.eval 1 + 1) * (n + 2) ^ P.natDegree := Nat.mul_le_mul_right _ h2
    _ = (n + 2) ^ (P.natDegree + P.eval 1 + 1) := by rw [← pow_add]; congr 1; omega

/-- Elementary bound `Real.exp (- (k : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ k`. -/
private theorem exp_neg_nat_le_inv_two_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ k := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hinv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) h2e
  calc Real.exp (-(k : ℝ)) = Real.exp ((k : ℕ) * (-1 : ℝ)) := by ring_nf
    _ = (Real.exp (-1)) ^ k := by rw [Real.exp_nat_mul]
    _ ≤ ((2 : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hinv k

/-- Jensen / Cauchy–Schwarz inequality for `Real.sqrt` on uniform finite averages. -/
theorem avg_sqrt_le_sqrt_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : ι, Real.sqrt (f i)) / (Fintype.card ι : ℝ) ≤
      Real.sqrt ((∑ i : ι, f i) / (Fintype.card ι : ℝ)) := by
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcs : (∑ i : ι, Real.sqrt (f i)) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, f i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (f i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    refine h.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hf i)
  have hlhs_nn : 0 ≤ (∑ i : ι, Real.sqrt (f i)) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) hNpos.le
  rw [← Real.sqrt_sq hlhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [div_pow, div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
  nlinarith

/-! ### 2. Combined Case-A + Case-B Uniform Query-Weight Tail Bound -/

/-- Exact rewrite of the `r`-summed relational query weight as a primal-codeword sum. -/
theorem sum_llpyRelation_eq_sum_primal {n : ℕ} [DecidablePred (· ∈ primalBitCode n)]
    (H : llpyHashType n)
    (q : (Fin n → Bool) → (Fin (llpyWordBits n) → Bool) → ℝ) :
    (∑ r : Fin n → Bool, ∑ v : Fin (llpyWordBits n) → Bool,
        @ite _ (llpyRelation n H v r) (Classical.propDecidable _) (q r v) 0) =
      ∑ v : Fin (llpyWordBits n) → Bool,
        if z2VecOfBool n v ∈ primalBitCode n then q (llpyFunc n H v) v else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : z2VecOfBool n v ∈ primalBitCode n
  · rw [ite_eq_left hv]
    rw [Finset.sum_eq_single (llpyFunc n H v)]
    · simp [llpyRelation_iff, hv]
    · intro r _ hne
      simp [llpyRelation_iff, hv, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [llpyRelation_iff, hv]

/-- **Core uniform query-weight tail bound**: for any finite index family `Z` of size `≤ 2^sLen`,
nonnegative weights `q z r v` with `∑_v q z r v ≤ T`, and parameters satisfying the Case-A and
Case-B side conditions, the fraction of `H : llpyHashType n` for which SOME `z : Z` has
`r`-averaged query weight `≥ ε` is at most `((2 : ℝ)⁻¹) ^ (n + 4)`. -/
theorem llpy_query_weight_tail {Z : Type*} [Fintype Z] {n sLen : ℕ} (hn : 100 ≤ n)
    (hZ : Fintype.card Z ≤ 2 ^ sLen)
    (q : Z → (Fin n → Bool) → (Fin (llpyWordBits n) → Bool) → ℝ)
    (hq_nn : ∀ z r v, 0 ≤ q z r v) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hq_sum : ∀ z r, ∑ v, q z r v ≤ T)
    (hmean_le : T * ((2 : ℝ)⁻¹) ^ (n / 10) ≤ ε / 4)
    (hsm20 :
      let δ := ε ^ 2 / (8 * (n : ℝ) * T * ((sLen + n + 4 : ℕ) : ℝ))
      let ℓ := Nat.ceil (T / δ) + 1
      20 * (16 * (Nat.clog 2 ℓ + 4)) ≤ llpyM n)
    (hcaseB_le :
      let δ := ε ^ 2 / (8 * (n : ℝ) * T * ((sLen + n + 4 : ℕ) : ℝ))
      let ℓ := Nat.ceil (T / δ) + 1
      let s := 16 * (Nat.clog 2 ℓ + 4)
      ((2 : ℝ) ^ n)⁻¹ * ((llpyQ n ^ s : ℕ) : ℝ) * T ≤ ε / 2) :
    ((Finset.univ.filter fun H : llpyHashType n =>
        ∃ z : Z, ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
          ∑ v : Fin (llpyWordBits n) → Bool,
            @ite _ (llpyRelation n H v r) (Classical.propDecidable _) (q z r v) 0).card : ℝ) /
      (Fintype.card (llpyHashType n) : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n + 4) := by
  classical
  let δ : ℝ := ε ^ 2 / (8 * (n : ℝ) * T * ((sLen + n + 4 : ℕ) : ℝ))
  let ℓ : ℕ := Nat.ceil (T / δ) + 1
  let s : ℕ := 16 * (Nat.clog 2 ℓ + 4)
  let tAgree : ℕ := (9 * n + 9) / 10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : (0 : ℝ) < ((sLen + n + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < sLen + n + 4)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hℓ : 1 ≤ ℓ := by dsimp only [ℓ]; omega
  -- Per-`z` tail bound via deterministic Case B + McDiarmid Case A.
  have hper_z (z : Z) :
      ((Finset.univ.filter fun H : llpyHashType n =>
          ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
            ∑ v : Fin (llpyWordBits n) → Bool,
              if llpyRelation n H v r then q z r v else 0).card : ℝ) /
        (Fintype.card (llpyHashType n) : ℝ) ≤ Real.exp (-((sLen + n + 4 : ℕ) : ℝ)) := by
    let M (i : Fin n) (x : Fin (llpyBlockBits n) → Bool) : ℝ :=
      ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool,
          if z2VecOfBool n v ∈ primalBitCode n ∧ llpyBlockOfWord n v i = x then q z r v else 0
    let S (i : Fin n) : Finset (Fin (llpyBlockBits n) → Bool) :=
      Finset.univ.filter fun x => δ < M i x
    let CA : Finset (Fin (llpyWordBits n) → Bool) :=
      Finset.univ.filter fun v =>
        z2VecOfBool n v ∈ primalBitCode n ∧
        (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card < tAgree
    let CB : Finset (Fin (llpyWordBits n) → Bool) :=
      Finset.univ.filter fun v =>
        z2VecOfBool n v ∈ primalBitCode n ∧
        tAgree ≤ (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card
    -- Bound `(S i).card ≤ ℓ` by Markov on `∑_x M i x ≤ T`.
    have hM_sum (i : Fin n) : ∑ x : Fin (llpyBlockBits n) → Bool, M i x ≤ T := by
      dsimp only [M]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner (r : Fin n → Bool) :
          (∑ x : Fin (llpyBlockBits n) → Bool, ∑ v : Fin (llpyWordBits n) → Bool,
            if z2VecOfBool n v ∈ primalBitCode n ∧ llpyBlockOfWord n v i = x then
              q z r v
            else 0) ≤ T := by
        rw [Finset.sum_comm]
        calc _ ≤ ∑ v : Fin (llpyWordBits n) → Bool, q z r v := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [Finset.sum_eq_single (llpyBlockOfWord n v i)]
              · split_ifs <;> [exact le_rfl; exact hq_nn z r v]
              · intro x _ hne; rw [ite_eq_right (fun h => hne h.2.symm)]
              · intro hx; exact absurd (Finset.mem_univ _) hx
          _ ≤ T := hq_sum z r
      calc ((2 : ℝ) ^ n)⁻¹ * (∑ r : Fin n → Bool,
              ∑ x : Fin (llpyBlockBits n) → Bool, ∑ v : Fin (llpyWordBits n) → Bool,
                if z2VecOfBool n v ∈ primalBitCode n ∧ llpyBlockOfWord n v i = x then
                  q z r v
                else 0)
          ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _r : Fin n → Bool, T :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hinner r) (by positivity)
        _ = T := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
            field_simp [h2]
    have hS_card (i : Fin n) : (S i).card ≤ ℓ := by
      have hmul : ((S i).card : ℝ) * δ ≤ T := by
        calc ((S i).card : ℝ) * δ = ∑ _x ∈ S i, δ := by simp
          _ ≤ ∑ x ∈ S i, M i x :=
              Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
          _ ≤ ∑ x : Fin (llpyBlockBits n) → Bool, M i x :=
              Finset.sum_le_univ_sum_of_nonneg fun x =>
                mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    by split_ifs <;> [exact hq_nn _ _ _; exact le_rfl])
          _ ≤ T := hM_sum i
      have hreal : ((S i).card : ℝ) ≤ T / δ := (le_div_iff₀ hδ).mpr hmul
      have hceil : (S i).card ≤ Nat.ceil (T / δ) :=
        Nat.cast_le.mp (hreal.trans (Nat.le_ceil (T / δ)))
      omega
    -- Deterministic Case B bound: `XB H ≤ ε / 2` for EVERY `H`.
    have hCB_card : CB.card ≤ llpyQ n ^ s :=
      card_heavy_primal_codewords_le hn hℓ S hS_card hsm20
    have hXB_le (H : llpyHashType n) :
        ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CB, q z (llpyFunc n H v) v ≤ ε / 2 := by
      have hterm (v : Fin (llpyWordBits n) → Bool) : q z (llpyFunc n H v) v ≤ T :=
        (Finset.single_le_sum (fun w _ => hq_nn z (llpyFunc n H v) w) (Finset.mem_univ v)).trans
          (hq_sum z (llpyFunc n H v))
      calc ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CB, q z (llpyFunc n H v) v
          ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _v ∈ CB, T :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hterm v) (by positivity)
        _ = ((2 : ℝ) ^ n)⁻¹ * (CB.card : ℝ) * T := by simp [mul_assoc]
        _ ≤ ((2 : ℝ) ^ n)⁻¹ * ((llpyQ n ^ s : ℕ) : ℝ) * T := by
            refine mul_le_mul_of_nonneg_right ?_ hT.le
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCB_card) (by positivity)
        _ ≤ ε / 2 := hcaseB_le
    -- Split `X H = XA H + XB H` and deduce `ε ≤ X H → T*(1/2)^(n/10) + ε/4 ≤ XA H`.
    have hsplit_sum (H : llpyHashType n) :
        (∑ r : Fin n → Bool, ∑ v : Fin (llpyWordBits n) → Bool,
            if llpyRelation n H v r then q z r v else 0) =
          (∑ v ∈ CA, q z (llpyFunc n H v) v) + ∑ v ∈ CB, q z (llpyFunc n H v) v := by
      rw [sum_llpyRelation_eq_sum_primal, ← Finset.sum_filter]
      have hunion : (Finset.univ.filter fun v : Fin (llpyWordBits n) → Bool =>
            z2VecOfBool n v ∈ primalBitCode n) = CA ∪ CB := by
        ext v
        simp only [CA, CB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv
          by_cases hlt : (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card <
              tAgree
          · exact Or.inl ⟨hv, hlt⟩
          · exact Or.inr ⟨hv, le_of_not_gt hlt⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hdisj : Disjoint CA CB := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        have h1 := (Finset.mem_filter.mp hvA).2.2
        have h2 := (Finset.mem_filter.mp hvB).2.2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hsub : (Finset.univ.filter fun H : llpyHashType n =>
          ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
            ∑ v : Fin (llpyWordBits n) → Bool,
              if llpyRelation n H v r then q z r v else 0) ⊆
        (Finset.univ.filter fun H : llpyHashType n =>
          T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε / 4 ≤
            ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA, q z (llpyFunc n H v) v) := by
      intro H hH
      rw [Finset.mem_filter] at hH ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsp := hsplit_sum H
      have hleB := hXB_le H
      have hge := hH.2
      rw [hsp, mul_add] at hge
      linarith
    have hmc := caseA_mcdiarmid_bound (by omega : 1 ≤ n) (q z) (hq_nn z) hT (hq_sum z) hδ
      (by linarith : (0 : ℝ) ≤ ε / 4)
    have hexp_eq : -2 * (ε / 4) ^ 2 / (δ * (n : ℝ) * T) = -((sLen + n + 4 : ℕ) : ℝ) := by
      dsimp only [δ]
      have hεne : ε ≠ 0 := hε.ne'
      have hTne : T ≠ 0 := hT.ne'
      have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsnne : ((sLen + n + 4 : ℕ) : ℝ) ≠ 0 := hsn_pos.ne'
      field_simp [hεne, hTne, hnne, hsnne]
      ring
    calc ((Finset.univ.filter fun H : llpyHashType n =>
            ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
              ∑ v : Fin (llpyWordBits n) → Bool,
                if llpyRelation n H v r then q z r v else 0).card : ℝ) /
          (Fintype.card (llpyHashType n) : ℝ)
        ≤ ((Finset.univ.filter fun H : llpyHashType n =>
              T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε / 4 ≤
                ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA, q z (llpyFunc n H v) v).card : ℝ) /
            (Fintype.card (llpyHashType n) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (Nat.cast_nonneg _)
      _ ≤ Real.exp (-2 * (ε / 4) ^ 2 / (δ * (n : ℝ) * T)) := hmc
      _ = Real.exp (-((sLen + n + 4 : ℕ) : ℝ)) := by rw [hexp_eq]
  -- Union bound over `z : Z`.
  have hunion_sub : (Finset.univ.filter fun H : llpyHashType n =>
        ∃ z : Z, ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
          ∑ v : Fin (llpyWordBits n) → Bool,
            if llpyRelation n H v r then q z r v else 0) ⊆
      Finset.univ.biUnion fun z : Z =>
        Finset.univ.filter fun H : llpyHashType n =>
          ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
            ∑ v : Fin (llpyWordBits n) → Bool,
              if llpyRelation n H v r then q z r v else 0 := by
    intro H hH
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hH).2
    exact Finset.mem_biUnion.mpr
      ⟨z, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hcard_le : ((Finset.univ.filter fun H : llpyHashType n =>
        ∃ z : Z, ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
          ∑ v : Fin (llpyWordBits n) → Bool,
            if llpyRelation n H v r then q z r v else 0).card : ℝ) ≤
      ∑ z : Z, ((Finset.univ.filter fun H : llpyHashType n =>
        ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
          ∑ v : Fin (llpyWordBits n) → Bool,
            if llpyRelation n H v r then q z r v else 0).card : ℝ) := by
    have hnat := (Finset.card_le_card hunion_sub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc ((Finset.univ.filter fun H : llpyHashType n =>
          ∃ z : Z, ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
            ∑ v : Fin (llpyWordBits n) → Bool,
              if llpyRelation n H v r then q z r v else 0).card : ℝ) /
        (Fintype.card (llpyHashType n) : ℝ)
      ≤ (∑ z : Z, ((Finset.univ.filter fun H : llpyHashType n =>
          ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
            ∑ v : Fin (llpyWordBits n) → Bool,
              if llpyRelation n H v r then q z r v else 0).card : ℝ)) /
          (Fintype.card (llpyHashType n) : ℝ) :=
        div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
    _ = ∑ z : Z, ((Finset.univ.filter fun H : llpyHashType n =>
          ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
            ∑ v : Fin (llpyWordBits n) → Bool,
              if llpyRelation n H v r then q z r v else 0).card : ℝ) /
          (Fintype.card (llpyHashType n) : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ _z : Z, Real.exp (-((sLen + n + 4 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun z _ => hper_z z
    _ = (Fintype.card Z : ℝ) * Real.exp (-((sLen + n + 4 : ℕ) : ℝ)) := by simp
    _ ≤ ((2 : ℝ) ^ sLen) * ((2 : ℝ)⁻¹) ^ (sLen + n + 4) := by
        refine mul_le_mul (by exact_mod_cast hZ) (exp_neg_nat_le_inv_two_pow _)
          (Real.exp_pos _).le (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (n + 4) := by
        rw [show sLen + n + 4 = sLen + (n + 4) by omega, pow_add, ← mul_assoc, ← mul_pow]
        simp

/-- Polynomial-parameter instantiation of `llpy_query_weight_tail`: for any polynomials bounding
query count `T(n)`, witness bit-length `sLen(n)`, and inverse error `E(n)`, for all sufficiently
large `n` the bad-`H` fraction is at most `((2 : ℝ)⁻¹) ^ (n + 4)`. -/
theorem llpy_query_weight_tail_poly (PT Ps PE : Polynomial ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {Z : Type*} [Fintype Z]
      (_hZ : Fintype.card Z ≤ 2 ^ (Ps.eval n))
      (q : Z → (Fin n → Bool) → (Fin (llpyWordBits n) → Bool) → ℝ)
      (_hq_nn : ∀ z r v, 0 ≤ q z r v)
      (_hq_sum : ∀ z r, ∑ v, q z r v ≤ ((PT.eval n + 1 : ℕ) : ℝ)),
      let ε : ℝ := (((PE.eval n + 1 : ℕ) : ℝ))⁻¹
      ((Finset.univ.filter fun H : llpyHashType n =>
          ∃ z : Z, ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
            ∑ v : Fin (llpyWordBits n) → Bool,
              @ite _ (llpyRelation n H v r) (Classical.propDecidable _) (q z r v) 0).card : ℝ) /
        (Fintype.card (llpyHashType n) : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n + 4) := by
  classical
  let dT := PT.natDegree + PT.eval 1 + 2
  let dS := Ps.natDegree + Ps.eval 1 + 2
  let dE := PE.natDegree + PE.eval 1 + 2
  let D := max dT (max dS dE)
  let B := 6 * D + 10
  let C := 20 * 16 * (B + 5) * 4 + 16 * (B + 5) * 4 + 20 * B + 100
  obtain ⟨N₁, hN₁⟩ := exists_const_mul_size_sq_le C
  refine ⟨max 100 N₁, fun n hn Z _ hZ q hq_nn hq_sum => ?_⟩
  intro ε
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hCsq : C * (n + 2).size ^ 2 ≤ n := hN₁ n (le_trans (le_max_right _ _) hn)
  have hsz2 : 2 ≤ (n + 2).size := two_le_size_add_two n
  set Tnat : ℕ := PT.eval n + 1
  set sLen : ℕ := Ps.eval n
  set Enat : ℕ := PE.eval n + 1
  have hTpos : (0 : ℝ) < (Tnat : ℝ) := by positivity
  have hεpos : 0 < ε := by dsimp only [ε]; positivity
  -- Bound `Tnat, sLen + n + 4, Enat` by `(n + 2) ^ D` (up to small constants).
  have hadd1 (m : ℕ) : (n + 2) ^ m + 1 ≤ (n + 2) ^ (m + 1) := by
    rw [pow_succ]
    have hpos : 1 ≤ (n + 2) ^ m := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hT_le : Tnat ≤ (n + 2) ^ D := by
    have h1 := poly_le_add_two_pow PT n
    exact (Nat.add_le_add_right h1 1).trans
      ((hadd1 _).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hE_le : Enat ≤ (n + 2) ^ D := by
    have h1 := poly_le_add_two_pow PE n
    exact (Nat.add_le_add_right h1 1).trans
      ((hadd1 _).trans (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hS_le : sLen + n + 4 ≤ 2 * (n + 2) ^ D := by
    have h1 := poly_le_add_two_pow Ps n
    have h3 : sLen ≤ (n + 2) ^ D :=
      (h1.trans (by omega)).trans
        ((hadd1 _).trans (Nat.pow_le_pow_right (by omega)
          (le_trans (le_max_left _ _) (le_max_right _ _))))
    have h4 : n + 4 ≤ (n + 2) ^ D := by
      have hD2 : 2 ≤ D := by dsimp only [D, dT]; omega
      calc n + 4 ≤ (n + 2) ^ 2 := by nlinarith
        _ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) hD2
    omega
  have hn2_lt : n + 2 ≤ 2 ^ (n + 2).size := (Nat.lt_size_self (n + 2)).le
  -- Bound `ℓ` and `s`.
  let δ : ℝ := ε ^ 2 / (8 * (n : ℝ) * (Tnat : ℝ) * ((sLen + n + 4 : ℕ) : ℝ))
  let ℓ : ℕ := Nat.ceil ((Tnat : ℝ) / δ) + 1
  let s : ℕ := 16 * (Nat.clog 2 ℓ + 4)
  have hratio_eq : (Tnat : ℝ) / δ =
      ((8 * n * Tnat ^ 2 * (sLen + n + 4) * Enat ^ 2 : ℕ) : ℝ) := by
    dsimp only [δ, ε, Enat]
    have hEne : ((PE.eval n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hEne]
  have hℓ_le : ℓ ≤ 2 ^ (B * (n + 2).size) := by
    have hnat_le : 8 * n * Tnat ^ 2 * (sLen + n + 4) * Enat ^ 2 + 1 ≤
        2 ^ (B * (n + 2).size) := by
      have h1 : 8 * n * Tnat ^ 2 * (sLen + n + 4) * Enat ^ 2 ≤
          16 * (n + 2) * ((n + 2) ^ D) ^ 2 * (n + 2) ^ D * ((n + 2) ^ D) ^ 2 := by
        have hT2 : Tnat ^ 2 ≤ ((n + 2) ^ D) ^ 2 := Nat.pow_le_pow_left hT_le 2
        have hE2 : Enat ^ 2 ≤ ((n + 2) ^ D) ^ 2 := Nat.pow_le_pow_left hE_le 2
        calc 8 * n * Tnat ^ 2 * (sLen + n + 4) * Enat ^ 2
            ≤ 8 * (n + 2) * ((n + 2) ^ D) ^ 2 * (2 * (n + 2) ^ D) * ((n + 2) ^ D) ^ 2 := by
              gcongr; omega
          _ = 16 * (n + 2) * ((n + 2) ^ D) ^ 2 * (n + 2) ^ D * ((n + 2) ^ D) ^ 2 := by ring
      have h2 : 16 * (n + 2) * ((n + 2) ^ D) ^ 2 * (n + 2) ^ D * ((n + 2) ^ D) ^ 2 + 1 ≤
          (n + 2) ^ (5 * D + 3) := by
        have h16 : 16 * (n + 2) + 1 ≤ (n + 2) ^ 2 := by nlinarith
        have hpos : 1 ≤ (n + 2) ^ (5 * D + 1) := Nat.one_le_pow _ _ (by omega)
        calc 16 * (n + 2) * ((n + 2) ^ D) ^ 2 * (n + 2) ^ D * ((n + 2) ^ D) ^ 2 + 1
            = 16 * (n + 2) * (n + 2) ^ (5 * D) + 1 := by ring
          _ ≤ 16 * (n + 2) * (n + 2) ^ (5 * D) + (n + 2) ^ (5 * D) := by
              have : 1 ≤ (n + 2) ^ (5 * D) := Nat.one_le_pow _ _ (by omega)
              omega
          _ = (16 * (n + 2) + 1) * (n + 2) ^ (5 * D) := by ring
          _ ≤ (n + 2) ^ 2 * (n + 2) ^ (5 * D) := Nat.mul_le_mul_right _ h16
          _ = (n + 2) ^ (5 * D + 2) := by rw [← pow_add]; congr 1; omega
          _ ≤ (n + 2) ^ (5 * D + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 8 * n * Tnat ^ 2 * (sLen + n + 4) * Enat ^ 2 + 1
          ≤ (n + 2) ^ (5 * D + 3) := by omega
        _ ≤ (2 ^ (n + 2).size) ^ (5 * D + 3) := Nat.pow_le_pow_left hn2_lt _
        _ = 2 ^ ((5 * D + 3) * (n + 2).size) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (B * (n + 2).size) := Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
    have hceil : Nat.ceil ((Tnat : ℝ) / δ) = 8 * n * Tnat ^ 2 * (sLen + n + 4) * Enat ^ 2 := by
      rw [hratio_eq, Nat.ceil_natCast]
    dsimp only [ℓ]
    rw [hceil]
    exact hnat_le
  have hclog_le : Nat.clog 2 ℓ ≤ B * (n + 2).size :=
    (Nat.clog_mono_right 2 hℓ_le).trans (by rw [Nat.clog_pow _ _ (by omega)])
  have hs_le : s ≤ 16 * (B + 5) * (n + 2).size := by
    dsimp only [s]
    have h1 : Nat.clog 2 ℓ + 4 ≤ (B + 5) * (n + 2).size := by
      have : 4 ≤ 5 * (n + 2).size := by omega
      calc Nat.clog 2 ℓ + 4 ≤ B * (n + 2).size + 5 * (n + 2).size := Nat.add_le_add hclog_le this
        _ = (B + 5) * (n + 2).size := by ring
    exact (Nat.mul_le_mul_left 16 h1).trans_eq (by ring)
  have ht_le : llpyT n ≤ 4 * (n + 2).size := by simp only [llpyT_eq]; omega
  have hsz_le_sq : (n + 2).size ≤ (n + 2).size ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have hC_ge1 : 20 * B ≤ C := by
    dsimp only [C]
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hC_ge2 : 20 * 16 * (B + 5) * 4 ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hC_ge3 : 16 * (B + 5) * 4 + B ≤ C := by
    dsimp only [C]
    have h1 : B ≤ 20 * B := Nat.le_mul_of_pos_left B (by omega)
    have h2 : 16 * (B + 5) * 4 + B ≤
        (20 * 16 * (B + 5) * 4 + 16 * (B + 5) * 4) + 20 * B :=
      Nat.add_le_add (Nat.le_add_left _ _) h1
    exact le_trans h2 (Nat.le_add_right _ _)
  -- Condition 1: `Tnat * (1/2)^(n/10) ≤ ε / 4` (i.e. `4 * Tnat * Enat ≤ 2^(n/10)`).
  have hmean_le : (Tnat : ℝ) * ((2 : ℝ)⁻¹) ^ (n / 10) ≤ ε / 4 := by
    have hnat : 4 * Tnat * Enat ≤ 2 ^ (n / 10) := by
      have h1 : 4 * Tnat * Enat ≤ (n + 2) ^ (2 * D + 1) := by
        calc 4 * Tnat * Enat ≤ (n + 2) * (n + 2) ^ D * (n + 2) ^ D := by
              have h4 : 4 ≤ n + 2 := by omega
              gcongr
          _ = (n + 2) ^ (2 * D + 1) := by ring
      have h2 : (2 * D + 1) * (n + 2).size ≤ n / 10 := by
        have hB : 20 * B * (n + 2).size ≤ n :=
          ((Nat.mul_le_mul_right _ hC_ge1).trans (Nat.mul_le_mul_left _ hsz_le_sq)).trans hCsq
        have h2D : 10 * (2 * D + 1) ≤ 20 * B := by dsimp only [B]; omega
        have h10 : 10 * ((2 * D + 1) * (n + 2).size) ≤ n := by
          calc 10 * ((2 * D + 1) * (n + 2).size) = (10 * (2 * D + 1)) * (n + 2).size := by ring
            _ ≤ (20 * B) * (n + 2).size := Nat.mul_le_mul_right _ h2D
            _ ≤ n := hB
        omega
      calc 4 * Tnat * Enat ≤ (n + 2) ^ (2 * D + 1) := h1
        _ ≤ (2 ^ (n + 2).size) ^ (2 * D + 1) := Nat.pow_le_pow_left hn2_lt _
        _ = 2 ^ ((2 * D + 1) * (n + 2).size) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (n / 10) := Nat.pow_le_pow_right (by omega) h2
    have hreal : (4 : ℝ) * (Tnat : ℝ) * (Enat : ℝ) ≤ (2 : ℝ) ^ (n / 10) := by exact_mod_cast hnat
    dsimp only [ε]
    rw [inv_pow, div_eq_mul_inv, mul_comm ((Enat : ℝ)⁻¹)]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (n / 10) := by positivity
    have hpos2 : (0 : ℝ) < (4 : ℝ) * (Enat : ℝ) := by positivity
    rw [show (Tnat : ℝ) * ((2 : ℝ) ^ (n / 10))⁻¹ = (Tnat : ℝ) / (2 : ℝ) ^ (n / 10) by ring,
      show (4 : ℝ)⁻¹ * (Enat : ℝ)⁻¹ = 1 / ((4 : ℝ) * (Enat : ℝ)) by ring,
      div_le_div_iff₀ hpos1 hpos2]
    linarith
  -- Condition 2: `20 * s ≤ llpyM n`.
  have hsm20 : 20 * s ≤ llpyM n := by
    have hmul : 20 * s * llpyT n ≤ n := by
      calc 20 * s * llpyT n ≤ 20 * (16 * (B + 5) * (n + 2).size) * (4 * (n + 2).size) := by
            gcongr
        _ = 20 * 16 * (B + 5) * 4 * (n + 2).size ^ 2 := by ring
        _ ≤ C * (n + 2).size ^ 2 := Nat.mul_le_mul_right _ hC_ge2
        _ ≤ n := hCsq
    have htpos : 0 < llpyT n := by have := eight_le_llpyT n; omega
    have hdiv : 20 * s ≤ n / llpyT n := (Nat.le_div_iff_mul_le htpos).mpr hmul
    simp only [llpyM_eq]
    exact hdiv.trans (Nat.le_add_right _ 12)
  -- Condition 3: `((2 : ℝ) ^ n)⁻¹ * (llpyQ n ^ s) * Tnat ≤ ε / 2`.
  have hcaseB_le : ((2 : ℝ) ^ n)⁻¹ * ((llpyQ n ^ s : ℕ) : ℝ) * (Tnat : ℝ) ≤ ε / 2 := by
    have hnat : 2 * llpyQ n ^ s * Tnat * Enat ≤ 2 ^ n := by
      have hqpow : llpyQ n ^ s = 2 ^ (llpyT n * s) := by
        rw [llpyQ_eq, ← pow_mul]
      have hTE : 2 * Tnat * Enat ≤ 2 ^ ((2 * D + 1) * (n + 2).size) := by
        have h1 : 2 * Tnat * Enat ≤ (n + 2) ^ (2 * D + 1) := by
          calc 2 * Tnat * Enat ≤ (n + 2) * (n + 2) ^ D * (n + 2) ^ D := by
                have h2le : 2 ≤ n + 2 := by omega
                gcongr
            _ = (n + 2) ^ (2 * D + 1) := by ring
        calc 2 * Tnat * Enat ≤ (n + 2) ^ (2 * D + 1) := h1
          _ ≤ (2 ^ (n + 2).size) ^ (2 * D + 1) := Nat.pow_le_pow_left hn2_lt _
          _ = 2 ^ ((2 * D + 1) * (n + 2).size) := by rw [← pow_mul, mul_comm]
      have hexp : llpyT n * s + (2 * D + 1) * (n + 2).size ≤ n := by
        have h1 : llpyT n * s ≤ 16 * (B + 5) * 4 * (n + 2).size ^ 2 := by
          calc llpyT n * s ≤ (4 * (n + 2).size) * (16 * (B + 5) * (n + 2).size) := by gcongr
            _ = 16 * (B + 5) * 4 * (n + 2).size ^ 2 := by ring
        have h2 : (2 * D + 1) * (n + 2).size ≤ B * (n + 2).size ^ 2 := by
          have h2D : 2 * D + 1 ≤ B := by dsimp only [B]; omega
          exact (Nat.mul_le_mul_right _ h2D).trans (Nat.mul_le_mul_left _ hsz_le_sq)
        calc llpyT n * s + (2 * D + 1) * (n + 2).size
            ≤ 16 * (B + 5) * 4 * (n + 2).size ^ 2 + B * (n + 2).size ^ 2 := Nat.add_le_add h1 h2
          _ = (16 * (B + 5) * 4 + B) * (n + 2).size ^ 2 := by ring
          _ ≤ C * (n + 2).size ^ 2 := Nat.mul_le_mul_right _ hC_ge3
          _ ≤ n := hCsq
      calc 2 * llpyQ n ^ s * Tnat * Enat = llpyQ n ^ s * (2 * Tnat * Enat) := by ring
        _ ≤ 2 ^ (llpyT n * s) * 2 ^ ((2 * D + 1) * (n + 2).size) := by
            rw [hqpow]; exact Nat.mul_le_mul_left _ hTE
        _ = 2 ^ (llpyT n * s + (2 * D + 1) * (n + 2).size) := by rw [← pow_add]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hexp
    have hreal : (2 : ℝ) * ((llpyQ n ^ s : ℕ) : ℝ) * (Tnat : ℝ) * (Enat : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    dsimp only [ε]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) * (Enat : ℝ) := by positivity
    rw [show ((2 : ℝ) ^ n)⁻¹ * ((llpyQ n ^ s : ℕ) : ℝ) * (Tnat : ℝ) =
        (((llpyQ n ^ s : ℕ) : ℝ) * (Tnat : ℝ)) / (2 : ℝ) ^ n by ring,
      show (Enat : ℝ)⁻¹ / 2 = 1 / ((2 : ℝ) * (Enat : ℝ)) by ring,
      div_le_div_iff₀ hpos1 hpos2]
    linarith
  exact llpy_query_weight_tail hn100 hZ q hq_nn hTpos hεpos hq_sum hmean_le hsm20 hcaseB_le

/-! ### 3. Multi-Level Distributional Oracle Indistinguishability & Lemma 5.2 (Item 2) -/

/-- Exact oracle difference characterization when flipping `b n` from `false` to `true` in
`llpyGlobalOracle`. -/
theorem llpyGlobalOracle_flip_diff {b : ℕ → Bool} {H : ∀ m, llpyHashType m}
    {r : ∀ m, Fin m → Bool} {n : ℕ} (hn : 1 ≤ n) (q : List Bool)
    (hne : llpyGlobalOracle (Function.update b n true) H r q ≠
      llpyGlobalOracle (Function.update b n false) H r q) :
    ∃ v : Fin (llpyWordBits n) → Bool,
      llpyRelation n (H n) v (r n) ∧ q = type1Query n (List.ofFn v) := by
  cases q with
  | nil => exact absurd rfl hne
  | cons tag rest =>
    cases tag
    · exact absurd rfl hne
    · simp only [llpyGlobalOracle_true] at hne
      cases hp : parseUnaryStrict rest with
      | none => rw [hp] at hne; exact absurd rfl hne
      | some p =>
        rcases p with ⟨m, v⟩
        rw [hp] at hne
        dsimp only at hne
        by_cases hm : 1 ≤ m ∧ v.length = llpyWordBits m
        · rw [dite_eq_left hm, dite_eq_left hm] at hne
          by_cases hmn : m = n
          · subst hmn
            simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, ne_eq,
              decide_eq_false_iff_not, not_not] at hne
            refine ⟨fun k => v.getD k.1 false, hne, ?_⟩
            have hof : List.ofFn (fun k : Fin (llpyWordBits m) => v.getD k.1 false) = v := by
              refine List.ext_getElem (by simp [hm.2]) fun i hi1 hi2 => ?_
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
            rw [hof]
            -- Reconstruct `rest = List.replicate m true ++ false :: v` from `parseUnaryStrict`.
            have hrec : ∀ (s r0 : List Bool) (k : ℕ), parseUnaryStrict s = some (k, r0) →
                s = List.replicate k true ++ false :: r0 := by
              intro s
              induction s with
              | nil => intro _ _ h; have := parseUnaryStrict_length h; simp at this
              | cons c s ih =>
                intro r0 k hk
                cases c
                · simp only [parseUnaryStrict_false, Option.some.injEq, Prod.mk.injEq] at hk
                  obtain ⟨rfl, rfl⟩ := hk; rfl
                · simp only [parseUnaryStrict_true, Option.map_eq_some_iff] at hk
                  obtain ⟨⟨k', r'⟩, hk', heq⟩ := hk
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                  rw [List.replicate_succ, List.cons_append, ih r' k' hk']
            rw [type1Query_eq, ← hrec rest v m hp]
          · simp [Function.update_of_ne hmn] at hne
        · rw [dite_eq_right hm, dite_eq_right hm] at hne
          exact absurd rfl hne

/-- `llpyGlobalOracle (Function.update b n false) H r` is completely independent of `H n`. -/
theorem llpyGlobalOracle_update_false_indep {b : ℕ → Bool} {H₁ H₂ : ∀ m, llpyHashType m}
    {n : ℕ} (hH : ∀ m ≠ n, H₁ m = H₂ m) (r : ∀ m, Fin m → Bool) :
    llpyGlobalOracle (Function.update b n false) H₁ r =
      llpyGlobalOracle (Function.update b n false) H₂ r := by
  funext q
  cases q with
  | nil => rfl
  | cons tag rest =>
    cases tag
    · rfl
    · simp only [llpyGlobalOracle_true]
      cases hp : parseUnaryStrict rest with
      | none => rfl
      | some p =>
        rcases p with ⟨m, v⟩
        dsimp only
        by_cases hm : 1 ≤ m ∧ v.length = llpyWordBits m
        · rw [dite_eq_left hm, dite_eq_left hm]
          by_cases hmn : m = n
          · subst hmn; simp
          · rw [Function.update_of_ne hmn, hH m hmn]
        · rw [dite_eq_right hm, dite_eq_right hm]

/-- **Multi-level uniform indistinguishability for `llpyDistOracle`** (used directly in
Theorem 5.3): for any verifier `V`, polynomial witness length `Ps`, background oracle `(b, H_bg)`,
and inverse-polynomial tolerance `1 / (PE(n) + 1)`, for all sufficiently large `n` and every input
`x` of length `n`, all but at most a `2^{-(n + 4)}` fraction of `H_n` satisfy
`|Pr_{D_1}[V(x, w) = 1] - Pr_{D_0}[V(x, w) = 1]| < 1 / (PE(n) + 1)` simultaneously for EVERY
classical witness `w` of length `V.witnessLength n`. -/
theorem llpy_distOracle_acceptProb_tail (V : UniformUnitaryOracleVerifierFamily)
    (Ps PE : Polynomial ℕ) (hWlen : ∀ n, V.witnessLength n ≤ Ps.eval n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (b : ℕ → Bool) (H_bg : ∀ m, llpyHashType m)
      (x : List Bool) (_hx : x.length = n),
      let b0 := Function.update b n false
      let b1 := Function.update b n true
      let H_at (Hn : llpyHashType n) : ∀ m, llpyHashType m :=
        fun m => if h : m = n then h ▸ Hn else H_bg m
      let D0 := llpyDistOracle b0 H_bg
      ((Finset.univ.filter fun Hn : llpyHashType n =>
          ∃ w : Fin (V.witnessLength n) → Bool,
            (((PE.eval n + 1 : ℕ) : ℝ))⁻¹ ≤
              |(llpyDistOracle b1 (H_at Hn)).classicalVerifierAcceptProb V x (List.ofFn w) -
                D0.classicalVerifierAcceptProb V x (List.ofFn w)|).card : ℝ) /
        (Fintype.card (llpyHashType n) : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n + 4) := by
  classical
  obtain ⟨cG, dG, hPsize⟩ := V.exists_gateCount_polyBound
  let PT : Polynomial ℕ := Polynomial.C cG * (Polynomial.X + 1) ^ dG
  have hPT_ge (m : ℕ) : (V.gates m).length ≤ PT.eval m := by simpa [PT] using hPsize m
  let PE' := 16 * (PT + 1) * (PE + 1) ^ 2
  obtain ⟨N₀, hN₀⟩ := llpy_query_weight_tail_poly PT Ps PE'
  refine ⟨max 1 N₀, fun n hn b H_bg x hx => ?_⟩
  intro b0 b1 H_at D0
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  set M := V.width n
  have hnM : n ≤ M := V.le_width n
  let nFin : Fin (M + 1) := ⟨n, Nat.lt_succ_of_le hnM⟩
  let RestIdx := {m : Fin (M + 1) // m ≠ nFin}
  let RAll := ∀ m : Fin (M + 1), Fin m.1 → Bool
  let RRest := ∀ m : RestIdx, Fin m.1.1 → Bool
  let splitR : RAll ≃ RRest × (Fin n → Bool) :=
    { toFun := fun r => (fun m => r m.1, r nFin)
      invFun := fun p m => if h : m = nFin then h ▸ p.2 else p.1 ⟨m, h⟩
      left_inv := fun r => by
        funext m; dsimp only; by_cases h : m = nFin
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨rR, rn⟩ => by
        apply Prod.ext
        · funext m; simp [m.2]; rfl
        · simp }
  -- Construct averaged query weight `q_avg w rn v` over `rR : RRest` using `D0` (indep. of `Hn`).
  let Φ (w : Fin (V.witnessLength n) → Bool) : Qubits M :=
    ket (inputState M (x ++ List.ofFn w))
  have hΦ_norm (w : Fin (V.witnessLength n) → Bool) : ‖Φ w‖ = 1 := norm_ket _
  let gs : List UnitaryOracleGateCode := V.gates n
  let Treal : ℝ := ((PT.eval n + 1 : ℕ) : ℝ)
  have hqcnt_le : (oracleQueryCount gs : ℝ) ≤ Treal := by
    have h1 : oracleQueryCount gs ≤ gs.length := oracleQueryCount_le_length gs
    have h2 : gs.length ≤ PT.eval n := hPT_ge n
    have h3 : oracleQueryCount gs ≤ PT.eval n + 1 := by omega
    dsimp only [Treal]
    exact_mod_cast h3
  let q_avg (w : Fin (V.witnessLength n) → Bool) (rn : Fin n → Bool)
      (v : Fin (llpyWordBits n) → Bool) : ℝ :=
    (∑ rR : RRest,
      llpyQueryWeight M (D0.oracle (D0.extendPrefix M (splitR.symm (rR, rn)))) gs (Φ w) n v) /
      (Fintype.card RRest : ℝ)
  have hq_nn (w : Fin (V.witnessLength n) → Bool) (rn : Fin n → Bool)
      (v : Fin (llpyWordBits n) → Bool) : 0 ≤ q_avg w rn v :=
    div_nonneg (Finset.sum_nonneg fun _ _ => llpyQueryWeight_nonneg _ _ _ _ _ _)
      (Nat.cast_nonneg _)
  have hq_sum (w : Fin (V.witnessLength n) → Bool) (rn : Fin n → Bool) :
      ∑ v, q_avg w rn v ≤ Treal := by
    dsimp only [q_avg]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hpos : (0 : ℝ) < (Fintype.card RRest : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc ∑ rR : RRest, ∑ v : Fin (llpyWordBits n) → Bool,
            llpyQueryWeight M (D0.oracle (D0.extendPrefix M (splitR.symm (rR, rn)))) gs (Φ w) n v
        ≤ ∑ _rR : RRest, Treal :=
          Finset.sum_le_sum fun rR _ =>
            (sum_llpyQueryWeight_le M _ gs (Φ w) (hΦ_norm w) n).trans hqcnt_le
      _ = Treal * (Fintype.card RRest : ℝ) := by simp [mul_comm]
  have hZ_card : Fintype.card (Fin (V.witnessLength n) → Bool) ≤ 2 ^ (Ps.eval n) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (hWlen n)
  have htail := hN₀ n hn0 hZ_card q_avg hq_nn hq_sum
  -- Show that `|p1 - p0| ≥ 1 / (PE(n) + 1)` implies `X_w(Hn) ≥ 1 / (PE'(n) + 1)`.
  refine le_trans ?_ htail
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro Hn hHn
  rw [Finset.mem_filter] at hHn ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨w, hw⟩ := hHn.2
  refine ⟨w, ?_⟩
  -- Relate `|p1 - p0|` to `4 * sqrt(Treal * X_w(Hn))` via Jensen!
  let D1 := llpyDistOracle b1 (H_at Hn)
  have hdiff_bound : |D1.classicalVerifierAcceptProb V x (List.ofFn w) -
        D0.classicalVerifierAcceptProb V x (List.ofFn w)| ≤
      4 * Real.sqrt (Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ rn : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool,
          if llpyRelation n Hn v rn then q_avg w rn v else 0)) := by
    -- Unfold `classicalVerifierAcceptProb` and `expectUpTo` on both sides.
    have hsub_eq : D1.classicalVerifierAcceptProb V x (List.ofFn w) -
          D0.classicalVerifierAcceptProb V x (List.ofFn w) =
        (∑ r : RAll,
          (measureProb ((ofOracleCodes M (classicalPhaseOracle (D1.oracle (D1.extendPrefix M r)))
              gs).eval (Φ w)) (accepting M) -
            measureProb ((ofOracleCodes M (classicalPhaseOracle (D0.oracle (D0.extendPrefix M r)))
              gs).eval (Φ w)) (accepting M))) / (Fintype.card RAll : ℝ) := by
      cases hx
      rw [DistributionalOracle.classicalVerifierAcceptProb_eq_expectUpTo,
        DistributionalOracle.classicalVerifierAcceptProb_eq_expectUpTo,
        DistributionalOracle.expectUpTo_eq_div, DistributionalOracle.expectUpTo_eq_div]
      change ((∑ r : RAll, measureProb ((ofOracleCodes M (classicalPhaseOracle
          (D1.oracle (D1.extendPrefix M r))) gs).eval (Φ w)) (accepting M)) /
          (Fintype.card RAll : ℝ)) -
        ((∑ r : RAll, measureProb ((ofOracleCodes M (classicalPhaseOracle
          (D0.oracle (D0.extendPrefix M r))) gs).eval (Φ w)) (accepting M)) /
          (Fintype.card RAll : ℝ)) = _
      rw [← sub_div, ← Finset.sum_sub_distrib]
    have hcard_RAll : (Fintype.card RAll : ℝ) =
        (Fintype.card RRest : ℝ) * ((2 : ℝ) ^ n) := by
      have h1 : Fintype.card RAll = Fintype.card RRest * Fintype.card (Fin n → Bool) := by
        rw [Fintype.card_congr splitR, Fintype.card_prod]
      rw [h1, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    have hpoint (r : RAll) :
        |measureProb ((ofOracleCodes M (classicalPhaseOracle (D1.oracle (D1.extendPrefix M r)))
            gs).eval (Φ w)) (accepting M) -
          measureProb ((ofOracleCodes M (classicalPhaseOracle (D0.oracle (D0.extendPrefix M r)))
            gs).eval (Φ w)) (accepting M)| ≤
        4 * Real.sqrt (Treal * ∑ v : Fin (llpyWordBits n) → Bool,
          if llpyRelation n Hn v (r nFin) then
            llpyQueryWeight M (D0.oracle (D0.extendPrefix M r)) gs (Φ w) n v
          else 0) := by
      have hO_eq : D0.oracle (D0.extendPrefix M r) =
          llpyGlobalOracle b0 (H_at Hn) (D1.extendPrefix M r) := by
        exact llpyGlobalOracle_update_false_indep (fun m hm => by simp [H_at, hm]) _
      have hdiff_r : ∀ q, D1.oracle (D1.extendPrefix M r) q ≠ D0.oracle (D0.extendPrefix M r) q →
          ∃ v : Fin (llpyWordBits n) → Bool,
            llpyRelation n Hn v (r nFin) ∧ q = type1Query n (List.ofFn v) := by
        intro q hq
        rw [hO_eq] at hq
        obtain ⟨v, hv, hqv⟩ := llpyGlobalOracle_flip_diff hn1 q hq
        have hHn_eq : H_at Hn n = Hn := by simp [H_at]
        have hr_eq : D1.extendPrefix M r n = r nFin :=
          DistributionalOracle.extendPrefix_of_le D1 M r hnM
        rw [hHn_eq, hr_eq] at hv
        exact ⟨v, hv, hqv⟩
      have h1 := abs_measureProb_sub_le_sqrt_llpyQueryWeight
        (D0.oracle (D0.extendPrefix M r)) (D1.oracle (D1.extendPrefix M r))
        gs (Φ w) (hΦ_norm w) Hn (r nFin) hdiff_r
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
      exact mul_le_mul_of_nonneg_right hqcnt_le (Finset.sum_nonneg fun v _ => by
        split_ifs <;> [exact llpyQueryWeight_nonneg _ _ _ _ _ _; exact le_rfl])
    -- Average `hpoint` over `r : RAll` and apply `avg_sqrt_le_sqrt_avg`.
    let fR (r : RAll) : ℝ :=
      Treal * ∑ v : Fin (llpyWordBits n) → Bool,
        if llpyRelation n Hn v (r nFin) then
          llpyQueryWeight M (D0.oracle (D0.extendPrefix M r)) gs (Φ w) n v
        else 0
    have hfR_nn (r : RAll) : 0 ≤ fR r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by
        split_ifs <;> [exact llpyQueryWeight_nonneg _ _ _ _ _ _; exact le_rfl])
    have havg_eq : (∑ r : RAll, fR r) / (Fintype.card RAll : ℝ) =
        Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ rn : Fin n → Bool,
          ∑ v : Fin (llpyWordBits n) → Bool,
            if llpyRelation n Hn v rn then q_avg w rn v else 0) := by
      have hbij : ∑ r : RAll, fR r =
          ∑ rn : Fin n → Bool, ∑ rR : RRest, fR (splitR.symm (rR, rn)) := by
        rw [← Equiv.sum_comp splitR.symm, Fintype.sum_prod_type, Finset.sum_comm]
      rw [hbij, hcard_RAll]
      have hrn_eq (rR : RRest) (rn : Fin n → Bool) :
          splitR.symm (rR, rn) nFin = rn := by simp [splitR]
      simp_rw [fR, hrn_eq, ← Finset.mul_sum, mul_div_assoc]
      congr 1
      rw [div_eq_inv_mul, mul_inv, mul_comm ((Fintype.card RRest : ℝ)⁻¹), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rn _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hrel : llpyRelation n Hn v rn
      · simp [hrel, q_avg, div_eq_inv_mul]
      · simp [hrel]
    rw [hsub_eq, abs_div,
      abs_of_pos (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < (Fintype.card RAll : ℝ))]
    calc |∑ r : RAll, _| / (Fintype.card RAll : ℝ)
        ≤ (∑ r : RAll, |measureProb ((ofOracleCodes M (classicalPhaseOracle
              (D1.oracle (D1.extendPrefix M r))) gs).eval (Φ w)) (accepting M) -
            measureProb ((ofOracleCodes M (classicalPhaseOracle
              (D0.oracle (D0.extendPrefix M r))) gs).eval (Φ w)) (accepting M)|) /
          (Fintype.card RAll : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      _ ≤ (∑ r : RAll, 4 * Real.sqrt (fR r)) / (Fintype.card RAll : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hpoint r) (Nat.cast_nonneg _)
      _ = 4 * ((∑ r : RAll, Real.sqrt (fR r)) / (Fintype.card RAll : ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ 4 * Real.sqrt ((∑ r : RAll, fR r) / (Fintype.card RAll : ℝ)) :=
          mul_le_mul_of_nonneg_left (avg_sqrt_le_sqrt_avg fR hfR_nn) (by norm_num)
      _ = _ := by rw [havg_eq]
  have h4sq : (((PE.eval n + 1 : ℕ) : ℝ))⁻¹ ≤
      4 * Real.sqrt (Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ rn : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool,
          if llpyRelation n Hn v rn then q_avg w rn v else 0)) := hw.trans hdiff_bound
  have hX_nn : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ rn : Fin n → Bool,
      ∑ v : Fin (llpyWordBits n) → Bool,
        if llpyRelation n Hn v rn then q_avg w rn v else 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact hq_nn _ _ _; exact le_rfl])
  have hsq : ((((PE.eval n + 1 : ℕ) : ℝ))⁻¹) ^ 2 ≤
      16 * Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ rn : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool,
          if llpyRelation n Hn v rn then q_avg w rn v else 0) := by
    have h1 := pow_le_pow_left₀ (by positivity) h4sq 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hX_nn)] at h1
    linarith
  have hden_le : 16 * Treal * (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 ≤
      ((PE'.eval n + 1 : ℕ) : ℝ) := by
    dsimp only [PE', Treal]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    push_cast
    linarith
  have hpos_L : (0 : ℝ) < 16 * Treal * (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  have h1 : (((PE'.eval n + 1 : ℕ) : ℝ))⁻¹ ≤
      (16 * Treal * (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ :=
    inv_anti₀ hpos_L hden_le
  refine h1.trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos_L]
  have hE2pos : (0 : ℝ) < (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  rw [inv_pow] at hsq
  have hsq' : 1 ≤ (16 * Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ rn : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool,
          if llpyRelation n Hn v rn then q_avg w rn v else 0)) *
        (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 := by
    rwa [inv_le_iff_one_le_mul₀ hE2pos] at hsq
  linarith

/-- **Lemma 5.2 (Item 2)** (`arXiv:2504.19470`, `[LLPY24]` Lemma 6.1 Item 2): for any
polynomial-time uniform quantum verifier `V` with polynomial classical witness length `Ps` and any
polynomial `PE`, for all sufficiently large `n` and every input `x` of length `n`, all but at most
a `2^{-(n + 4)}` fraction of `H : llpyHashType n` satisfy that the `r`-averaged acceptance
probabilities under `llpyOracle n true H r` and `llpyOracle n false H r` differ by less than
`1 / (PE(n) + 1)` simultaneously for every classical witness `w` of length `V.witnessLength n`. -/
theorem llpy_lemma52_item2 (V : UniformUnitaryOracleVerifierFamily)
    (Ps PE : Polynomial ℕ) (hWlen : ∀ n, V.witnessLength n ≤ Ps.eval n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (x : List Bool) (_hx : x.length = n),
      ((Finset.univ.filter fun H : llpyHashType n =>
          ∃ w : Fin (V.witnessLength n) → Bool,
            (((PE.eval n + 1 : ℕ) : ℝ))⁻¹ ≤
              |((∑ r : Fin n → Bool,
                  V.classicalAcceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
                    (List.ofFn w)) / ((2 : ℝ) ^ n)) -
                ((∑ r : Fin n → Bool,
                  V.classicalAcceptProb (classicalPhaseOracle (llpyOracle n false H r)) x
                    (List.ofFn w)) / ((2 : ℝ) ^ n))|).card : ℝ) /
        (Fintype.card (llpyHashType n) : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n + 4) := by
  classical
  obtain ⟨cG, dG, hPsize⟩ := V.exists_gateCount_polyBound
  let PT : Polynomial ℕ := Polynomial.C cG * (Polynomial.X + 1) ^ dG
  have hPT_ge (m : ℕ) : (V.gates m).length ≤ PT.eval m := by simpa [PT] using hPsize m
  let PE' := 16 * (PT + 1) * (PE + 1) ^ 2
  obtain ⟨N₀, hN₀⟩ := llpy_query_weight_tail_poly PT Ps PE'
  refine ⟨max 1 N₀, fun n hn x hx => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  set M := V.width n
  let gs : List UnitaryOracleGateCode := V.gates n
  let Treal : ℝ := ((PT.eval n + 1 : ℕ) : ℝ)
  have hqcnt_le : (oracleQueryCount gs : ℝ) ≤ Treal := by
    have h1 : oracleQueryCount gs ≤ gs.length := oracleQueryCount_le_length gs
    have h2 : gs.length ≤ PT.eval n := hPT_ge n
    have h3 : oracleQueryCount gs ≤ PT.eval n + 1 := by omega
    dsimp only [Treal]
    exact_mod_cast h3
  let Φ (w : Fin (V.witnessLength n) → Bool) : Qubits M :=
    ket (inputState M (x ++ List.ofFn w))
  have hΦ_norm (w : Fin (V.witnessLength n) → Bool) : ‖Φ w‖ = 1 := norm_ket _
  let H0 : llpyHashType n := fun _ _ => false
  let O0 (r : Fin n → Bool) : ClassicalOracle := llpyOracle n false H0 r
  let q (w : Fin (V.witnessLength n) → Bool) (r : Fin n → Bool)
      (v : Fin (llpyWordBits n) → Bool) : ℝ :=
    llpyQueryWeight M (O0 r) gs (Φ w) n v
  have hq_nn (w : Fin (V.witnessLength n) → Bool) (r : Fin n → Bool)
      (v : Fin (llpyWordBits n) → Bool) : 0 ≤ q w r v :=
    llpyQueryWeight_nonneg _ _ _ _ _ _
  have hq_sum (w : Fin (V.witnessLength n) → Bool) (r : Fin n → Bool) :
      ∑ v, q w r v ≤ Treal :=
    (sum_llpyQueryWeight_le M (O0 r) gs (Φ w) (hΦ_norm w) n).trans hqcnt_le
  have hZ_card : Fintype.card (Fin (V.witnessLength n) → Bool) ≤ 2 ^ (Ps.eval n) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (hWlen n)
  have htail := hN₀ n hn0 hZ_card q hq_nn hq_sum
  refine le_trans ?_ htail
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro H hH
  rw [Finset.mem_filter] at hH ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨w, hw⟩ := hH.2
  refine ⟨w, ?_⟩
  have hO0_eq (r : Fin n → Bool) : llpyOracle n false H r = O0 r := by
    unfold O0; simp only [llpyOracle_eq]
    have hfun : (fun m => if m = n then false else false) =
        Function.update (fun _ => false) n false := by
      funext m; by_cases h : m = n <;> simp [h]
    rw [hfun]
    exact llpyGlobalOracle_update_false_indep (fun m hm => by simp [hm]) _
  have hdiff_r (r : Fin n → Bool) (qs : List Bool)
      (hne : llpyOracle n true H r qs ≠ O0 r qs) :
      ∃ v : Fin (llpyWordBits n) → Bool,
        llpyRelation n H v r ∧ qs = type1Query n (List.ofFn v) := by
    rw [← hO0_eq r] at hne
    simp only [llpyOracle_eq] at hne
    have ht : (fun m => if m = n then true else false) =
        Function.update (fun _ => false) n true := by
      funext m; by_cases h : m = n <;> simp [h]
    have hf : (fun m => if m = n then false else false) =
        Function.update (fun _ => false) n false := by
      funext m; by_cases h : m = n <;> simp [h]
    rw [ht, hf] at hne
    obtain ⟨v, hv, hqv⟩ := llpyGlobalOracle_flip_diff hn1 qs hne
    simp only [↓reduceDIte] at hv
    exact ⟨v, hv, hqv⟩
  have hcard_r : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hpoint (r : Fin n → Bool) :
      |V.classicalAcceptProb (classicalPhaseOracle (llpyOracle n true H r)) x (List.ofFn w) -
        V.classicalAcceptProb (classicalPhaseOracle (llpyOracle n false H r)) x (List.ofFn w)| ≤
      4 * Real.sqrt (Treal * ∑ v : Fin (llpyWordBits n) → Bool,
        if llpyRelation n H v r then q w r v else 0) := by
    rw [hO0_eq r]
    have h1 : |measureProb ((ofOracleCodes M (classicalPhaseOracle (llpyOracle n true H r))
          gs).eval (Φ w)) (accepting M) -
        measureProb ((ofOracleCodes M (classicalPhaseOracle (O0 r)) gs).eval (Φ w))
          (accepting M)| ≤
        4 * Real.sqrt ((oracleQueryCount gs : ℝ) * ∑ v : Fin (llpyWordBits n) → Bool,
          if llpyRelation n H v r then q w r v else 0) :=
      abs_measureProb_sub_le_sqrt_llpyQueryWeight (O0 r) (llpyOracle n true H r)
        gs (Φ w) (hΦ_norm w) H r (hdiff_r r)
    have h2 : |V.classicalAcceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
            (List.ofFn w) -
          V.classicalAcceptProb (classicalPhaseOracle (O0 r)) x (List.ofFn w)| =
        |measureProb ((ofOracleCodes M (classicalPhaseOracle (llpyOracle n true H r))
            gs).eval (Φ w)) (accepting M) -
          measureProb ((ofOracleCodes M (classicalPhaseOracle (O0 r)) gs).eval (Φ w))
            (accepting M)| := by
      cases hx
      simp [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, oracleAcceptProb_eq,
        Circuit.run,
        gs, Φ, M]
    rw [h2]
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
    exact mul_le_mul_of_nonneg_right hqcnt_le (Finset.sum_nonneg fun v _ => by
      split_ifs <;> [exact hq_nn w r v; exact le_rfl])
  let fR (r : Fin n → Bool) : ℝ :=
    Treal * ∑ v : Fin (llpyWordBits n) → Bool, if llpyRelation n H v r then q w r v else 0
  have hfR_nn (r : Fin n → Bool) : 0 ≤ fR r :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by
      split_ifs <;> [exact hq_nn w r v; exact le_rfl])
  have hdiff_bound :
      |((∑ r : Fin n → Bool,
          V.classicalAcceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
            (List.ofFn w)) / ((2 : ℝ) ^ n)) -
        ((∑ r : Fin n → Bool,
          V.classicalAcceptProb (classicalPhaseOracle (llpyOracle n false H r)) x
            (List.ofFn w)) / ((2 : ℝ) ^ n))| ≤
      4 * Real.sqrt (Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool,
          if llpyRelation n H v r then q w r v else 0)) := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    calc |∑ r : Fin n → Bool, _| / ((2 : ℝ) ^ n)
        ≤ (∑ r : Fin n → Bool, |V.classicalAcceptProb
              (classicalPhaseOracle (llpyOracle n true H r)) x (List.ofFn w) -
            V.classicalAcceptProb
              (classicalPhaseOracle (llpyOracle n false H r)) x (List.ofFn w)|) /
          ((2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (∑ r : Fin n → Bool, 4 * Real.sqrt (fR r)) / ((2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hpoint r) (by positivity)
      _ = 4 * ((∑ r : Fin n → Bool, Real.sqrt (fR r)) / (Fintype.card (Fin n → Bool) : ℝ)) := by
          rw [hcard_r, ← Finset.mul_sum, mul_div_assoc]
      _ ≤ 4 * Real.sqrt ((∑ r : Fin n → Bool, fR r) / (Fintype.card (Fin n → Bool) : ℝ)) :=
          mul_le_mul_of_nonneg_left (avg_sqrt_le_sqrt_avg fR hfR_nn) (by norm_num)
      _ = _ := by
          rw [hcard_r]
          congr 2
          simp only [fR, ← Finset.mul_sum, div_eq_inv_mul]
          ring
  have h4sq := hw.trans hdiff_bound
  have hX_nn : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
      ∑ v : Fin (llpyWordBits n) → Bool, if llpyRelation n H v r then q w r v else 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact hq_nn _ _ _; exact le_rfl])
  have hsq : ((((PE.eval n + 1 : ℕ) : ℝ))⁻¹) ^ 2 ≤
      16 * Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool, if llpyRelation n H v r then q w r v else 0) := by
    have h1 := pow_le_pow_left₀ (by positivity) h4sq 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hX_nn)] at h1
    linarith
  have hden_le : 16 * Treal * (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((PE'.eval n + 1 : ℕ) : ℝ) := by
    dsimp only [PE', Treal]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    push_cast
    linarith
  have hpos_L : (0 : ℝ) < 16 * Treal * (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  have h1 : (((PE'.eval n + 1 : ℕ) : ℝ))⁻¹ ≤
      (16 * Treal * (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ :=
    inv_anti₀ hpos_L hden_le
  refine h1.trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos_L]
  have hE2pos : (0 : ℝ) < (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  rw [inv_pow] at hsq
  have hsq' : 1 ≤ (16 * Treal * (((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool, if llpyRelation n H v r then q w r v else 0)) *
        (((PE.eval n + 1 : ℕ) : ℝ)) ^ 2 := by
    rwa [inv_le_iff_one_le_mul₀ hE2pos] at hsq
  linarith

end LLPY

end Papers.arxiv_2504_19470
