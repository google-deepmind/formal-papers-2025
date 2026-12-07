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

public import Papers.arxiv_2504_19470.LLPYOracleItem1Fourier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# `[LLPY24]` Quantum Verifier Completeness and Lemma 5.2 (Item 1)

This module proves the completeness analysis for `llpyQMAVerifier` using the unnormalized proxy
state `|Φ̃_{H, r}⟩`, `L²(H)` pairwise Fourier orthogonality, Chernoff concentration on the dual-code
decoding radius, and Markov's inequality, establishing **Lemma 5.2 (Item 1)** of Agarwal and
Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`), as well
as the multi-level `llpyDistOracle` completeness corollary used in **Theorem 5.3**.

## Main results

* `Papers.arxiv_2504_19470.LLPY.llpy_expect_reject_le`: explicit finite-`n` bound on
  `𝔼_H[1 - acceptProb(O[H, r], x, |z_H⟩)] ≤ 12 n² · 2^{-L} + 8 (exp(-n / 1250) + 2^{-n})`.
* `Papers.arxiv_2504_19470.LLPY.llpy_lemma52_item1`: **Lemma 5.2 (Item 1)**.
* `Papers.arxiv_2504_19470.LLPY.llpy_distOracle_qma_good_H`: multi-level `llpyDistOracle`
  completeness and soundness bounds used directly in Theorem 5.3.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Quantum Cslib.Complexity Finset
open scoped BigOperators

/-! ### 1. Modular Helpers for the Expected-Rejection Bound -/

private theorem measureProb_le_norm_sq {W : ℕ} (φ : Qubits W) (S : Finset (Fin W → Bool)) :
    measureProb φ S ≤ ‖φ‖ ^ 2 := by
  rw [measureProb, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

private theorem llpyWriteState_injective_e (n : ℕ) (x : List Bool) (r : Fin n → Bool) :
    Function.Injective (fun e : Fin (llpyWordBits n) → Bool =>
      llpyWriteState n x e r (fun _ => false)) := by
  intro e₁ e₂ heq
  funext k
  have h1 := congrArg (fun f => readBit f (llpyEPos n + k.1)) heq
  rw [readBit_llpyWriteState, readBit_llpyWriteState,
    ite_eq_right (by simp only [llpyEPos_eq]; omega : ¬(llpyEPos n + k.1 < n)),
    dite_eq_left (by omega : llpyEPos n ≤ llpyEPos n + k.1 ∧
      llpyEPos n + k.1 < llpyEPos n + llpyWordBits n),
    ite_eq_right (by simp only [llpyEPos_eq]; omega : ¬(llpyEPos n + k.1 < n)),
    dite_eq_left (by omega : llpyEPos n ≤ llpyEPos n + k.1 ∧
      llpyEPos n + k.1 < llpyEPos n + llpyWordBits n)] at h1
  simpa only [Nat.add_sub_cancel_left] using h1

private noncomputable def llpyGAct {n : ℕ} (r : Fin n → Bool) (H : llpyHashType n) (i : Fin n) :
    (Fin (llpyBlockBits n) → Bool) → ℂ :=
  if r i then negGroverAmp (blockWitnessAmp (H i)) else blockWitnessAmp (H i)

private noncomputable def llpyGProx {n : ℕ} (r : Fin n → Bool) (H : llpyHashType n) (i : Fin n) :
    (Fin (llpyBlockBits n) → Bool) → ℂ :=
  fun u => (if r i then (-1 : ℂ) else 1) * blockProxyAmp (H i) (r i) u

private noncomputable def llpySgnR {n : ℕ} (r : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, if r i then (-1 : ℂ) else 1

private theorem norm_llpySgnR {n : ℕ} (r : Fin n → Bool) : ‖llpySgnR r‖ = 1 := by
  unfold llpySgnR; rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => by cases r i <;> simp

private noncomputable def llpyAlpha {n : ℕ} (r : Fin n → Bool) (H : llpyHashType n)
    (e : Fin (llpyWordBits n) → Bool) : ℂ :=
  ∏ i : Fin n, (blockFourierAmp (H i) (r i) (llpyBlockOfWord n e i) : ℂ)

private noncomputable def llpyDset (n : ℕ) : Finset (Fin (llpyWordBits n) → ZMod 2) :=
  @Finset.filter _ (fun c : Fin (llpyWordBits n) → ZMod 2 => c ∈ dualBitCode n)
    (fun _ => Classical.propDecidable _) Finset.univ

private noncomputable def llpyPsiPost2 (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (H : llpyHashType n) : Qubits (llpyVerifierWidth n) :=
  ∑ e : Fin (llpyWordBits n) → Bool,
    (∏ i : Fin n, llpyGAct r H i (llpyBlockOfWord n e i)) •
      ket (llpyWriteState n x e r (fun _ => false))

private noncomputable def llpyPsiProx2 (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (H : llpyHashType n) : Qubits (llpyVerifierWidth n) :=
  ∑ e : Fin (llpyWordBits n) → Bool,
    (∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i)) •
      ket (llpyWriteState n x e r (fun _ => false))

private noncomputable def llpyPsiBad3 (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (H : llpyHashType n) : Qubits (llpyVerifierWidth n) :=
  llpySgnR r • ∑ e ∈ llpyBadSet n, llpyAlpha r H e • ket (llpyWriteState n x e r (fun _ => false))

private noncomputable def llpyPsiEta6 (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (H : llpyHashType n) : Qubits (llpyVerifierWidth n) :=
  (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (llpyDualK n * llpyT n)) •
    ∑ e ∈ llpyBadSet n, llpyAlpha r H e •
      ∑ c ∈ llpyDset n,
        ket (llpyWriteState n x (fun k => e k ^^ boolOfZ2Vec n c k) r (fun _ => false))

private noncomputable def llpyPsiIdeal6 (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (H : llpyHashType n) : Qubits (llpyVerifierWidth n) :=
  (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (llpyDualK n * llpyT n)) •
    ∑ e : Fin (llpyWordBits n) → Bool, llpyAlpha r H e •
      ∑ c ∈ llpyDset n,
        ket (llpyWriteState n x (fun k => e k ^^ boolOfZ2Vec n c k) r (fun _ => false))

/-- Factoring a sum over full words of a block-wise product into a product of block sums. -/
private theorem sum_word_prod_block {α : Type*} [CommSemiring α] (n : ℕ)
    (F : Fin n → (Fin (llpyBlockBits n) → Bool) → α) :
    (∑ e : Fin (llpyWordBits n) → Bool, ∏ i : Fin n, F i (llpyBlockOfWord n e i)) =
      ∏ i : Fin n, ∑ a : Fin (llpyBlockBits n) → Bool, F i a := by
  rw [← Equiv.sum_comp (wordBlockEquiv n).symm]
  have hblk (f : Fin n → Fin (llpyBlockBits n) → Bool) (i : Fin n) :
      llpyBlockOfWord n ((wordBlockEquiv n).symm f) i = f i :=
    congrFun ((wordBlockEquiv n).apply_symm_apply f) i
  simp_rw [hblk]
  exact (Fintype.prod_sum F).symm

/-- Fact B: Stage 3 (`llpyStepHadE n`) maps `llpyPsiProx2` to the Fourier superposition. -/
private theorem llpy_stage3_prox (U : QuantumOracle) (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (H : llpyHashType n) :
    (ofOracleCodes (llpyVerifierWidth n) U (llpyStepHadE n)).eval (llpyPsiProx2 n x r H) =
      llpySgnR r • ∑ e : Fin (llpyWordBits n) → Bool,
        llpyAlpha r H e • ket (llpyWriteState n x e r (fun _ => false)) := by
  let N := llpyWordBits n
  let L := llpyBlockBits n
  unfold llpyPsiProx2
  rw [map_sum]
  simp_rw [map_smul, eval_llpyStepHadE_ket, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  have hdot_split (e : Fin N → Bool) :
      (-1 : ℂ) ^ bitDot e e' =
        ∏ i : Fin n, (-1 : ℂ) ^ bitDot (llpyBlockOfWord n e i) (llpyBlockOfWord n e' i) := by
    simp_rw [neg_one_pow_bitDot_eq_prod]
    rw [← Equiv.prod_comp (blockBitEquiv n), Fintype.prod_prod_type]; rfl
  have hNpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N =
      ∏ _i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]; rfl
  have hprod_g (e : Fin N → Bool) :
      (∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i)) =
        llpySgnR r * ∏ i : Fin n, blockProxyAmp (H i) (r i) (llpyBlockOfWord n e i) := by
    unfold llpyGProx llpySgnR; rw [Finset.prod_mul_distrib]
  simp_rw [hprod_g, hdot_split]
  have hrew : (∑ e : Fin N → Bool,
        llpySgnR r * (∏ i : Fin n, blockProxyAmp (H i) (r i) (llpyBlockOfWord n e i)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N *
          (∏ i : Fin n, (-1 : ℂ) ^ bitDot (llpyBlockOfWord n e i) (llpyBlockOfWord n e' i))) =
      llpySgnR r * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N *
        ∑ e : Fin N → Bool, ∏ i : Fin n,
          blockProxyAmp (H i) (r i) (llpyBlockOfWord n e i) *
            (-1 : ℂ) ^ bitDot (llpyBlockOfWord n e i) (llpyBlockOfWord n e' i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  rw [hrew]
  congr 1
  rw [sum_word_prod_block n (fun (i : Fin n) (a : Fin L → Bool) =>
    blockProxyAmp (H i) (r i) a * (-1 : ℂ) ^ bitDot a (llpyBlockOfWord n e' i)),
    hNpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (blockFourierAmp_eq_hadamard (H i) (r i) _).symm

/-- Fact D: Stages 7–8 map `llpyPsiIdeal6` completely into `accepting (llpyVerifierWidth n)`. -/
private theorem llpy_stage78_ideal_acc {n : ℕ} (hn1 : 1 ≤ n) (x : List Bool) (r : Fin n → Bool)
    (H : llpyHashType n) (O : ClassicalOracle)
    (hO1 : ∀ v : Fin (llpyWordBits n) → Bool,
      O (type1Query n (List.ofFn v)) = @decide (llpyRelation n H v r) (Classical.propDecidable _))
    (y : Fin (llpyVerifierWidth n) → Bool) (hy : y ∉ accepting (llpyVerifierWidth n)) :
    ((ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle O)
      (llpyStepHadE n ++ llpyStep8Check n)).eval (llpyPsiIdeal6 n x r H)).ofLp y = 0 := by
  classical
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  let L := llpyBlockBits n
  let d := llpyDualK n * llpyT n
  have h7 : (ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle O) (llpyStepHadE n)).eval
        (llpyPsiIdeal6 n x r H) =
      ∑ v : Fin N → Bool,
        (if llpyRelation n H v r then
          llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (d + N) * ((2 : ℝ) ^ d : ℂ) *
            ∑ e : Fin N → Bool, llpyAlpha r H e * (-1 : ℂ) ^ bitDot e v
        else 0) • ket (llpyWriteState n x v r (fun _ => false)) := by
    unfold llpyPsiIdeal6
    rw [map_smul, map_sum]
    simp_rw [map_smul, map_sum]
    simp_rw [eval_llpyStepHadE_ket]
    have hpull (e : Fin N → Bool) :
        (∑ c ∈ llpyDset n, ∑ v : Fin N → Bool,
          (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d * llpyAlpha r H e *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N *
            (-1 : ℂ) ^ bitDot (fun k => e k ^^ boolOfZ2Vec n c k) v) •
            ket (llpyWriteState n x v r (fun _ => false))) =
        ∑ v : Fin N → Bool,
          (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (d + N) * llpyAlpha r H e *
            (-1 : ℂ) ^ bitDot e v *
            (∑ c ∈ llpyDset n, (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c))) •
            ket (llpyWriteState n x v r (fun _ => false)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_smul]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hdot : (-1 : ℂ) ^ bitDot (fun k => e k ^^ boolOfZ2Vec n c k) v =
          (-1 : ℂ) ^ bitDot e v * (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c) := by
        simp_rw [neg_one_pow_bitDot_eq_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        cases e k <;> cases boolOfZ2Vec n c k <;> cases v k <;> norm_num
      rw [hdot, pow_add]; ring
    have hrew_in :
        (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d) •
          ∑ e : Fin N → Bool, llpyAlpha r H e •
            ∑ c ∈ llpyDset n,
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N •
                ∑ v : Fin N → Bool,
                  (-1 : ℂ) ^ bitDot (fun k => e k ^^ boolOfZ2Vec n c k) v •
                    ket (llpyWriteState n x v r (fun _ => false)) =
        ∑ e : Fin N → Bool, ∑ v : Fin N → Bool,
          (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (d + N) * llpyAlpha r H e *
            (-1 : ℂ) ^ bitDot e v *
            (∑ c ∈ llpyDset n, (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c))) •
            ket (llpyWriteState n x v r (fun _ => false)) := by
      simp_rw [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun e _ => ?_
      simpa [mul_assoc] using hpull e
    rw [hrew_in, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    dsimp only [llpyDset]
    rw [sum_sign_dualBitCode hn1 v]
    have hinv_had : (∑ e : Fin N → Bool, llpyAlpha r H e * (-1 : ℂ) ^ bitDot e v) =
        ((Real.sqrt 2) : ℂ) ^ N * ∏ i : Fin n,
          blockProxyAmp (H i) (r i) (llpyBlockOfWord n v i) := by
      have hdot_split (e : Fin N → Bool) :
          (-1 : ℂ) ^ bitDot e v =
            ∏ i : Fin n, (-1 : ℂ) ^ bitDot (llpyBlockOfWord n e i) (llpyBlockOfWord n v i) := by
        simp_rw [neg_one_pow_bitDot_eq_prod]
        rw [← Equiv.prod_comp (blockBitEquiv n), Fintype.prod_prod_type]; rfl
      have hper_i (i : Fin n) :
          (∑ a : Fin L → Bool, (blockFourierAmp (H i) (r i) a : ℂ) *
            (-1 : ℂ) ^ bitDot a (llpyBlockOfWord n v i)) =
          ((Real.sqrt 2) : ℂ) ^ L * blockProxyAmp (H i) (r i) (llpyBlockOfWord n v i) := by
        simp_rw [blockFourierAmp_eq_hadamard, mul_assoc, ← Finset.mul_sum]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hchar (u : Fin L → Bool) :
            (∑ a : Fin L → Bool,
              (-1 : ℂ) ^ bitDot u a * (-1 : ℂ) ^ bitDot a (llpyBlockOfWord n v i)) =
              if u = llpyBlockOfWord n v i then ((2 : ℝ) ^ L : ℂ) else 0 := by
          have h1 (a : Fin L → Bool) :
              (-1 : ℂ) ^ bitDot u a * (-1 : ℂ) ^ bitDot a (llpyBlockOfWord n v i) =
                (-1 : ℂ) ^ bitDot (fun k => u k ^^ llpyBlockOfWord n v i k) a := by
            simp_rw [neg_one_pow_bitDot_eq_prod, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => by
              cases u k <;> cases a k <;> cases llpyBlockOfWord n v i k <;> norm_num
          simp_rw [h1, neg_one_pow_bitDot_eq_prod]
          rw [← Fintype.prod_sum fun k bit =>
            if (u k ^^ llpyBlockOfWord n v i k) && bit then (-1 : ℂ) else 1]
          by_cases hu : u = llpyBlockOfWord n v i
          · subst hu; simp
          · rw [ite_eq_right hu]
            have hex : ∃ k : Fin L, (u k ^^ llpyBlockOfWord n v i k) = true := by
              by_contra hall; push Not at hall
              apply hu; funext k; have hk := Bool.eq_false_iff.mpr (hall k)
              simpa using hk
            obtain ⟨k₀, hk₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
        simp_rw [mul_assoc, ← Finset.mul_sum, hchar]
        have hsum_single :
            (∑ x : Fin L → Bool,
              blockProxyAmp (H i) (r i) x *
                if x = llpyBlockOfWord n v i then ((2 : ℝ) ^ L : ℂ) else 0) =
            blockProxyAmp (H i) (r i) (llpyBlockOfWord n v i) * ((2 : ℝ) ^ L : ℂ) := by
          rw [Finset.sum_eq_single (llpyBlockOfWord n v i)]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_single]
        have hpow_cancel : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L * ((2 : ℝ) ^ L : ℂ) =
            ((Real.sqrt 2) : ℂ) ^ L := by
          have h1 : ((Real.sqrt 2)⁻¹ : ℝ) * 2 = Real.sqrt 2 := by
            have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hs2]; exact (Real.sq_sqrt (by norm_num)).symm
          have h2 : (((Real.sqrt 2)⁻¹ : ℝ) * 2) ^ L = (Real.sqrt 2) ^ L := by rw [h1]
          rw [mul_pow] at h2
          exact_mod_cast h2
        calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L *
              (blockProxyAmp (H i) (r i) (llpyBlockOfWord n v i) * ((2 : ℝ) ^ L : ℂ))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L * ((2 : ℝ) ^ L : ℂ)) *
                blockProxyAmp (H i) (r i) (llpyBlockOfWord n v i) := by ring
          _ = ((Real.sqrt 2) : ℂ) ^ L * blockProxyAmp (H i) (r i) (llpyBlockOfWord n v i) := by
                rw [hpow_cancel]
      have hNpow : ((Real.sqrt 2) : ℂ) ^ N = ∏ _i : Fin n, ((Real.sqrt 2) : ℂ) ^ L := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]; rfl
      unfold llpyAlpha
      simp_rw [hdot_split, ← Finset.prod_mul_distrib]
      rw [sum_word_prod_block n (fun (i : Fin n) (a : Fin L → Bool) =>
        (blockFourierAmp (H i) (r i) a : ℂ) * (-1 : ℂ) ^ bitDot a (llpyBlockOfWord n v i))]
      rw [Finset.prod_congr rfl fun i _ => hper_i i]
      rw [Finset.prod_mul_distrib, hNpow]
    by_cases hrel : llpyRelation n H v r
    · rw [ite_eq_left hrel, ite_eq_left hrel.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    · rw [ite_eq_right hrel]
      by_cases hv : z2VecOfBool n v ∈ primalBitCode n
      · rw [ite_eq_left hv]
        have hneq : llpyFunc n H v ≠ r := fun h => hrel ⟨hv, h⟩
        have hex : ∃ i : Fin n, H i (llpyBlockOfWord n v i) ≠ r i := by
          by_contra hall; push Not at hall; exact hneq (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hzero : ∏ i : Fin n, blockProxyAmp (H i) (r i) (llpyBlockOfWord n v i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [blockProxyAmp_apply, hi₀])
        have hsum0 : (∑ e : Fin N → Bool, llpyAlpha r H e * (-1 : ℂ) ^ bitDot e v) = 0 := by
          rw [hinv_had, hzero, mul_zero]
        have hfac : (∑ e : Fin N → Bool,
            llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (d + N) * llpyAlpha r H e *
              (-1 : ℂ) ^ bitDot e v * ((2 : ℝ) ^ d : ℂ)) =
            llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (d + N) * ((2 : ℝ) ^ d : ℂ) *
              ∑ e : Fin N → Bool, llpyAlpha r H e * (-1 : ℂ) ^ bitDot e v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
        rw [hfac, hsum0, mul_zero]
      · rw [ite_eq_right hv]; simp
  rw [ofOracleCodes_append, Circuit.eval_append, h7, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hrel : llpyRelation n H v r
  · rw [ite_eq_left hrel]
    have hOv : O (type1Query n (List.ofFn v)) = true := by rw [hO1 v, decide_eq_true hrel]
    obtain ⟨y', hy'_acc, hy'_eq⟩ := eval_llpyStep8Check_ket_accept x hOv r
    rw [hy'_eq, ket_apply, ite_eq_right (fun (h : y = y') => hy (h.symm ▸ hy'_acc)), mul_zero]
  · simp [hrel]

/-- Fact F1: `𝔼_H[‖llpyPsiPost2 - llpyPsiProx2‖²] ≤ 6 n² · 2^{-L}` via tensor telescoping. -/
private theorem llpy_expect_post2_sub_prox2_le (n : ℕ) (x : List Bool) (r : Fin n → Bool) :
    (∑ H : llpyHashType n, ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ ^ 2) /
      (Fintype.card (llpyHashType n) : ℝ) ≤ 6 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (llpyBlockBits n))⁻¹ := by
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  let L := llpyBlockBits n
  have hinj := llpyWriteState_injective_e n x r
  have hnorm_eq (H : llpyHashType n) :
      ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ ^ 2 =
        ∑ e : Fin N → Bool, ‖(∏ i : Fin n, llpyGAct r H i (llpyBlockOfWord n e i)) -
          (∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i))‖ ^ 2 := by
    unfold llpyPsiPost2 llpyPsiProx2
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (y : Fin (llpyVerifierWidth n) → Bool) :
        ‖(∑ e : Fin (llpyWordBits n) → Bool,
            ((∏ i : Fin n, llpyGAct r H i (llpyBlockOfWord n e i)) -
              (∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i))) •
            ket (llpyWriteState n x e r (fun _ => false))).ofLp y‖ ^ 2 =
          ∑ e : Fin (llpyWordBits n) → Bool, if llpyWriteState n x e r (fun _ => false) = y then
            ‖(∏ i : Fin n, llpyGAct r H i (llpyBlockOfWord n e i)) -
              (∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i))‖ ^ 2
          else 0 := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply]
      by_cases hex : ∃ e₀ : Fin N → Bool, llpyWriteState n x e₀ r (fun _ => false) = y
      · obtain ⟨e₀, rfl⟩ := hex
        rw [Finset.sum_eq_single e₀, Finset.sum_eq_single e₀]
        · simp
        · intro e _ he; rw [ite_eq_right (fun h => he (hinj h))]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro e _ he; rw [ite_eq_right (fun h => he (hinj h.symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have hne1 : ∀ e : Fin N → Bool, llpyWriteState n x e r (fun _ => false) ≠ y := hex
        have hne2 : ∀ e : Fin N → Bool, y ≠ llpyWriteState n x e r (fun _ => false) :=
          fun e h => hex e h.symm
        simp [hne1, hne2]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => by simp
  have htele (H : llpyHashType n) (e : Fin N → Bool) :
      (∏ i : Fin n, llpyGAct r H i (llpyBlockOfWord n e i)) -
        (∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i)) =
      ∑ k : Fin n,
        (∏ i : Fin n,
          if i.1 < k.1 then llpyGProx r H i (llpyBlockOfWord n e i)
          else if i = k then
            llpyGAct r H i (llpyBlockOfWord n e i) - llpyGProx r H i (llpyBlockOfWord n e i)
          else llpyGAct r H i (llpyBlockOfWord n e i)) := by
    let hyb (m : ℕ) : ℂ := ∏ i : Fin n,
      if i.1 < m then llpyGProx r H i (llpyBlockOfWord n e i)
      else llpyGAct r H i (llpyBlockOfWord n e i)
    have h0 : hyb 0 = ∏ i : Fin n, llpyGAct r H i (llpyBlockOfWord n e i) := by
      dsimp only [hyb]; refine Finset.prod_congr rfl fun i _ => by simp
    have hn' : hyb n = ∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i) := by
      dsimp only [hyb]; refine Finset.prod_congr rfl fun i _ => by simp [i.2]
    have hstep (k : Fin n) : hyb k.1 - hyb (k.1 + 1) =
        ∏ i : Fin n,
          if i.1 < k.1 then llpyGProx r H i (llpyBlockOfWord n e i)
          else if i = k then
            llpyGAct r H i (llpyBlockOfWord n e i) - llpyGProx r H i (llpyBlockOfWord n e i)
          else llpyGAct r H i (llpyBlockOfWord n e i) := by
      dsimp only [hyb]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have herase1 : (∏ i ∈ Finset.univ.erase k,
            if i.1 < k.1 then llpyGProx r H i (llpyBlockOfWord n e i)
            else llpyGAct r H i (llpyBlockOfWord n e i)) =
          ∏ i ∈ Finset.univ.erase k,
            if i.1 < k.1 + 1 then llpyGProx r H i (llpyBlockOfWord n e i)
            else llpyGAct r H i (llpyBlockOfWord n e i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hiff : i.1 < k.1 ↔ i.1 < k.1 + 1 := by omega
        simp [hiff]
      have herase2 : (∏ i ∈ Finset.univ.erase k,
            if i.1 < k.1 then llpyGProx r H i (llpyBlockOfWord n e i)
            else if i = k then
              llpyGAct r H i (llpyBlockOfWord n e i) - llpyGProx r H i (llpyBlockOfWord n e i)
            else llpyGAct r H i (llpyBlockOfWord n e i)) =
          ∏ i ∈ Finset.univ.erase k,
            if i.1 < k.1 then llpyGProx r H i (llpyBlockOfWord n e i)
            else llpyGAct r H i (llpyBlockOfWord n e i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [(Finset.mem_erase.mp hi).1]
      rw [← herase1, herase2, ← sub_mul, ite_eq_right (lt_irrefl k.1),
        ite_eq_right (lt_irrefl k.1), ite_eq_left (Nat.lt_succ_self k.1), ite_eq_left rfl]
    rw [← h0, ← hn']
    have hsum_t : ∀ m ≤ n, hyb 0 - hyb m = ∑ k ∈ Finset.range m, (hyb k - hyb (k + 1)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih => intro hm; rw [Finset.sum_range_succ, ← ih (by omega)]; ring
    rw [hsum_t n le_rfl, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => hstep k
  have hcs_e (H : llpyHashType n) (e : Fin N → Bool) :
      ‖(∏ i : Fin n, llpyGAct r H i (llpyBlockOfWord n e i)) -
        (∏ i : Fin n, llpyGProx r H i (llpyBlockOfWord n e i))‖ ^ 2 ≤
      (n : ℝ) * ∑ k : Fin n, ∏ i : Fin n,
        (if i.1 < k.1 then ‖llpyGProx r H i (llpyBlockOfWord n e i)‖ ^ 2
        else if i = k then
          ‖llpyGAct r H i (llpyBlockOfWord n e i) - llpyGProx r H i (llpyBlockOfWord n e i)‖ ^ 2
        else ‖llpyGAct r H i (llpyBlockOfWord n e i)‖ ^ 2) := by
    rw [htele H e]
    let f (k : Fin n) : ℂ := ∏ i : Fin n,
      if i.1 < k.1 then llpyGProx r H i (llpyBlockOfWord n e i)
      else if i = k then
        llpyGAct r H i (llpyBlockOfWord n e i) - llpyGProx r H i (llpyBlockOfWord n e i)
      else llpyGAct r H i (llpyBlockOfWord n e i)
    have h1 : ‖∑ k : Fin n, f k‖ ≤ ∑ k : Fin n, ‖f k‖ := norm_sum_le _ _
    have h2 : (∑ k : Fin n, ‖f k‖) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, ‖f k‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ => (1 : ℝ)) (fun k => ‖f k‖)
      simpa using hcs
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  have hper_H (H : llpyHashType n) :
      ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ ^ 2 ≤ (n : ℝ) * ∑ k : Fin n,
        ∏ i : Fin n,
          (if i.1 < k.1 then ∑ u : Fin L → Bool, ‖llpyGProx r H i u‖ ^ 2
          else if i = k then ∑ u : Fin L → Bool, ‖llpyGAct r H i u - llpyGProx r H i u‖ ^ 2
          else ∑ u : Fin L → Bool, ‖llpyGAct r H i u‖ ^ 2) := by
    rw [hnorm_eq H]
    calc _ ≤ ∑ e : Fin N → Bool, (n : ℝ) * ∑ k : Fin n, ∏ i : Fin n, _ :=
          Finset.sum_le_sum fun e _ => hcs_e H e
      _ = (n : ℝ) * ∑ k : Fin n, ∑ e : Fin N → Bool, ∏ i : Fin n, _ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (n : ℝ) * ∑ k : Fin n, ∏ i : Fin n, _ := by
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          rw [sum_word_prod_block n (fun (i : Fin n) (u : Fin L → Bool) =>
            if i.1 < k.1 then ‖llpyGProx r H i u‖ ^ 2
            else if i = k then ‖llpyGAct r H i u - llpyGProx r H i u‖ ^ 2
            else ‖llpyGAct r H i u‖ ^ 2)]
          refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  have hcard_prod : (Fintype.card (llpyHashType n) : ℝ) =
      ∏ _i : Fin n, (Fintype.card ((Fin L → Bool) → Bool) : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_llpyHashType, Nat.cast_pow]
  let blockTerm (k i : Fin n) (h : (Fin L → Bool) → Bool) : ℝ :=
    if i.1 < k.1 then ∑ u : Fin L → Bool, ‖blockProxyAmp h (r i) u‖ ^ 2
    else if i = k then ∑ u : Fin L → Bool,
      ‖(if r i then negGroverAmp (blockWitnessAmp h) else blockWitnessAmp h) u -
        (if r i then (-1 : ℂ) else 1) * blockProxyAmp h (r i) u‖ ^ 2
    else ∑ u : Fin L → Bool,
      ‖(if r i then negGroverAmp (blockWitnessAmp h) else blockWitnessAmp h) u‖ ^ 2
  calc (∑ H : llpyHashType n, ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ ^ 2) /
        (Fintype.card (llpyHashType n) : ℝ)
      ≤ (∑ H : llpyHashType n, (n : ℝ) * ∑ k : Fin n, ∏ i : Fin n, _) /
          (Fintype.card (llpyHashType n) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => hper_H H) (Nat.cast_nonneg _)
    _ = (n : ℝ) * ∑ k : Fin n,
          (∏ i : Fin n,
            (∑ h : (Fin L → Bool) → Bool, blockTerm k i h) /
              (Fintype.card ((Fin L → Bool) → Bool) : ℝ)) := by
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        have hsum_eq : (∑ H : llpyHashType n, ∏ i : Fin n,
              (if i.1 < k.1 then ∑ u : Fin L → Bool, ‖llpyGProx r H i u‖ ^ 2
              else if i = k then ∑ u : Fin L → Bool, ‖llpyGAct r H i u - llpyGProx r H i u‖ ^ 2
              else ∑ u : Fin L → Bool, ‖llpyGAct r H i u‖ ^ 2)) =
            ∑ H : llpyHashType n, ∏ i : Fin n, blockTerm k i (H i) := by
          refine Finset.sum_congr rfl fun H _ => Finset.prod_congr rfl fun i _ => ?_
          dsimp only [blockTerm, llpyGProx, llpyGAct]
          by_cases h1 : i.1 < k.1
          · rw [ite_eq_left h1, ite_eq_left h1]
            refine Finset.sum_congr rfl fun u _ => by cases r i <;> simp
          · rw [ite_eq_right h1, ite_eq_right h1]
        rw [hsum_eq, ← Fintype.prod_sum (fun i h => blockTerm k i h), hcard_prod,
          ← Finset.prod_div_distrib]
    _ ≤ (n : ℝ) * ∑ _k : Fin n, (6 * ((2 : ℝ) ^ L)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
        have hfac_le (i : Fin n) :
            (∑ h : (Fin L → Bool) → Bool, blockTerm k i h) /
              (Fintype.card ((Fin L → Bool) → Bool) : ℝ) ≤
            if i = k then 6 * ((2 : ℝ) ^ L)⁻¹ else 1 := by
          dsimp only [blockTerm]
          by_cases hik : i = k
          · subst hik
            simp only [lt_irrefl, ↓reduceIte]
            calc _ ≤ (∑ h : (Fin L → Bool) → Bool,
                    6 * (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) ^ 2) /
                    (Fintype.card ((Fin L → Bool) → Bool) : ℝ) :=
                  div_le_div_of_nonneg_right
                    (Finset.sum_le_sum fun h _ => block_grover_err_le h (r i)) (Nat.cast_nonneg _)
              _ = 6 * ((2 : ℝ) ^ L)⁻¹ := by
                  rw [← Finset.mul_sum, mul_div_assoc, avg_balance_sq_eq L]
          · rw [ite_eq_right hik]
            by_cases hlt : i.1 < k.1
            · simp only [hlt, ↓reduceIte]
              rw [avg_norm_sq_blockProxyAmp L (r i)]
            · simp only [hlt, hik, ↓reduceIte]
              have h1 (h : (Fin L → Bool) → Bool) :
                  ∑ u : Fin L → Bool,
                    ‖(if r i then negGroverAmp (blockWitnessAmp h)
                      else blockWitnessAmp h) u‖ ^ 2 = 1 := by
                cases r i
                · simpa using sum_norm_sq_blockWitnessAmp h
                · simp only [↓reduceIte]
                  rw [sum_norm_sq_negGroverAmp, sum_norm_sq_blockWitnessAmp]
              simp_rw [h1]
              have hpos : (Fintype.card ((Fin L → Bool) → Bool) : ℝ) ≠ 0 := by
                exact_mod_cast Fintype.card_ne_zero
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hpos]
        have hfac_nn (i : Fin n) :
            0 ≤ (∑ h : (Fin L → Bool) → Bool, blockTerm k i h) /
              (Fintype.card ((Fin L → Bool) → Bool) : ℝ) := by
          refine div_nonneg (Finset.sum_nonneg fun h _ => ?_) (Nat.cast_nonneg _)
          dsimp only [blockTerm]
          split_ifs <;> exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc ∏ i : Fin n, (∑ h, blockTerm k i h) / (Fintype.card ((Fin L → Bool) → Bool) : ℝ)
            ≤ ∏ i : Fin n, (if i = k then 6 * ((2 : ℝ) ^ L)⁻¹ else 1) :=
              Finset.prod_le_prod₀ (fun i _ => hfac_nn i) (fun i _ => hfac_le i)
          _ = 6 * ((2 : ℝ) ^ L)⁻¹ := by simp
    _ = 6 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ L)⁻¹ := by simp; ring

/-- Fact F2: exact `L²(H)` pairwise orthogonality of `llpyAlpha r H e`. -/
private theorem llpy_alpha_orth (n : ℕ) (r : Fin n → Bool)
    (e₁ e₂ : Fin (llpyWordBits n) → Bool) :
    (∑ H : llpyHashType n, star (llpyAlpha r H e₁) * llpyAlpha r H e₂) /
        (Fintype.card (llpyHashType n) : ℝ) =
      if e₁ = e₂ then
        ((∏ i : Fin n, blockFourierProb (llpyBlockBits n) (llpyBlockOfWord n e₁ i) : ℝ) : ℂ)
      else 0 := by
  let L := llpyBlockBits n
  have hcard_prod : ((Fintype.card (llpyHashType n) : ℝ) : ℂ) =
      ∏ _i : Fin n, ((Fintype.card ((Fin L → Bool) → Bool) : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_llpyHashType, Nat.cast_pow,
      Complex.ofReal_pow]
  unfold llpyAlpha
  have hprod_mul (H : llpyHashType n) :
      star (∏ i : Fin n, (blockFourierAmp (H i) (r i) (llpyBlockOfWord n e₁ i) : ℂ)) *
        (∏ i : Fin n, (blockFourierAmp (H i) (r i) (llpyBlockOfWord n e₂ i) : ℂ)) =
      ∏ i : Fin n, ((blockFourierAmp (H i) (r i) (llpyBlockOfWord n e₁ i) *
        blockFourierAmp (H i) (r i) (llpyBlockOfWord n e₂ i) : ℝ) : ℂ) := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by simp
  simp_rw [hprod_mul]
  rw [← Fintype.prod_sum (fun (i : Fin n) (h : (Fin L → Bool) → Bool) =>
      ((blockFourierAmp h (r i) (llpyBlockOfWord n e₁ i) *
        blockFourierAmp h (r i) (llpyBlockOfWord n e₂ i) : ℝ) : ℂ)),
    hcard_prod, ← Finset.prod_div_distrib]
  have hfac (i : Fin n) :
      (∑ h : (Fin L → Bool) → Bool,
          ((blockFourierAmp h (r i) (llpyBlockOfWord n e₁ i) *
            blockFourierAmp h (r i) (llpyBlockOfWord n e₂ i) : ℝ) : ℂ)) /
        ((Fintype.card ((Fin L → Bool) → Bool) : ℝ) : ℂ) =
      if llpyBlockOfWord n e₁ i = llpyBlockOfWord n e₂ i then
        (blockFourierProb L (llpyBlockOfWord n e₁ i) : ℂ)
      else 0 := by
    have hR := avg_blockFourierAmp_mul L (r i) (llpyBlockOfWord n e₁ i) (llpyBlockOfWord n e₂ i)
    have hC := congrArg (fun t : ℝ => (t : ℂ)) hR
    rw [apply_ite (fun t : ℝ => (t : ℂ))] at hC
    simpa using hC
  simp_rw [hfac]
  by_cases he : e₁ = e₂
  · subst he; simp [L]
  · rw [ite_eq_right he]
    have hex : ∃ i : Fin n, llpyBlockOfWord n e₁ i ≠ llpyBlockOfWord n e₂ i := by
      by_contra hall; push Not at hall
      exact he ((wordBlockEquiv n).injective (funext hall))
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Fact F3: `𝔼_H[‖llpyPsiBad3‖²] = ∑_{e ∈ llpyBadSet n} ∏_i blockFourierProb L (block e i)`. -/
private theorem llpy_expect_bad3_sq (n : ℕ) (x : List Bool) (r : Fin n → Bool) :
    (∑ H : llpyHashType n, ‖llpyPsiBad3 n x r H‖ ^ 2) / (Fintype.card (llpyHashType n) : ℝ) =
      ∑ e ∈ llpyBadSet n,
        ∏ i : Fin n, blockFourierProb (llpyBlockBits n) (llpyBlockOfWord n e i) := by
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  have hinj := llpyWriteState_injective_e n x r
  have hnorm (H : llpyHashType n) :
      ‖llpyPsiBad3 n x r H‖ ^ 2 = ∑ e ∈ llpyBadSet n, ‖llpyAlpha r H e‖ ^ 2 := by
    unfold llpyPsiBad3
    rw [norm_smul, norm_llpySgnR, one_mul, EuclideanSpace.norm_sq_eq]
    have hterm (y : Fin W → Bool) :
        ‖(∑ e ∈ llpyBadSet n,
            llpyAlpha r H e • ket (llpyWriteState n x e r (fun _ => false))).ofLp y‖ ^ 2 =
          ∑ e ∈ llpyBadSet n, if llpyWriteState n x e r (fun _ => false) = y then
            ‖llpyAlpha r H e‖ ^ 2 else 0 := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply]
      by_cases hex : ∃ e₀ ∈ llpyBadSet n, llpyWriteState n x e₀ r (fun _ => false) = y
      · obtain ⟨e₀, he₀, rfl⟩ := hex
        rw [Finset.sum_eq_single e₀, Finset.sum_eq_single e₀]
        · simp
        · intro e _ he; rw [ite_eq_right (fun h => he (hinj h))]
        · intro h; exact absurd he₀ h
        · intro e _ he; rw [ite_eq_right (fun h => he (hinj h.symm)), mul_zero]
        · intro h; exact absurd he₀ h
      · push Not at hex
        have h1 : ∀ e ∈ llpyBadSet n, llpyWriteState n x e r (fun _ => false) ≠ y := hex
        have h2 : ∀ e ∈ llpyBadSet n, y ≠ llpyWriteState n x e r (fun _ => false) :=
          fun e he h => hex e he h.symm
        rw [Finset.sum_eq_zero (fun e he => by simp [h2 e he]),
          Finset.sum_eq_zero (fun e he => by simp [h1 e he]), norm_zero, zero_pow two_ne_zero]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => by simp
  simp_rw [hnorm]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := llpy_alpha_orth n r e e
  rw [ite_eq_left rfl] at h1
  have hnorm_C (H : llpyHashType n) :
      ((‖llpyAlpha r H e‖ : ℂ) ^ 2) = star (llpyAlpha r H e) * llpyAlpha r H e := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj']
  have hEq : (((∑ H : llpyHashType n, ‖llpyAlpha r H e‖ ^ 2) /
        (Fintype.card (llpyHashType n) : ℝ) : ℝ) : ℂ) =
      ((∏ i : Fin n, blockFourierProb (llpyBlockBits n) (llpyBlockOfWord n e i) : ℝ) : ℂ) := by
    push_cast; simp_rw [hnorm_C]; rw [← Complex.ofReal_prod]; exact h1
  exact_mod_cast hEq

/-- Fact F4: `𝔼_H[‖llpyPsiEta6‖²] = ∑_{e ∈ llpyBadSet n} ∏_i blockFourierProb L (block e i)`. -/
private theorem llpy_expect_eta6_sq {n : ℕ} (hn1 : 1 ≤ n) (x : List Bool) (r : Fin n → Bool) :
    (∑ H : llpyHashType n, ‖llpyPsiEta6 n x r H‖ ^ 2) / (Fintype.card (llpyHashType n) : ℝ) =
    ∑ e ∈ llpyBadSet n,
        ∏ i : Fin n, blockFourierProb (llpyBlockBits n) (llpyBlockOfWord n e i) := by
  classical
  let N := llpyWordBits n
  let L := llpyBlockBits n
  let d := llpyDualK n * llpyT n
  have hinj := llpyWriteState_injective_e n x r
  have hDcard : ((llpyDset n).card : ℝ) = (2 : ℝ) ^ d := by
    obtain ⟨_, _, _, _, _, hinjG, hiffG⟩ := llpyDualGenRref_spec hn1
    let genMap : (Fin d → ZMod 2) → (Fin N → ZMod 2) := fun u col =>
      ∑ row : Fin d, u row * bitToZ2 ((llpyDualGenRref n).1.getD (row.1 * N + col.1) false)
    have hbij : (llpyDset n).card = (Finset.univ : Finset (Fin d → ZMod 2)).card :=
      (Finset.card_bij (s := Finset.univ) (t := llpyDset n) (fun u _ => genMap u)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiffG (genMap u)).mpr ⟨u, rfl⟩⟩)
        (fun _ _ _ _ h => hinjG h)
        (fun c hc => by
          obtain ⟨u, rfl⟩ := (hiffG c).mp (Finset.mem_filter.mp hc).2
          exact ⟨u, Finset.mem_univ _, rfl⟩)).symm
    rw [hbij]; simp
  have hnorm_C (H : llpyHashType n) :
      ((‖llpyPsiEta6 n x r H‖ : ℂ) ^ 2) =
        (((2 : ℝ) ^ d : ℂ))⁻¹ *
          ∑ e₁ ∈ llpyBadSet n, ∑ e₂ ∈ llpyBadSet n,
            star (llpyAlpha r H e₁) * llpyAlpha r H e₂ *
              ((Finset.univ.filter fun p : (Fin N → ZMod 2) × (Fin N → ZMod 2) =>
                p.1 ∈ llpyDset n ∧ p.2 ∈ llpyDset n ∧
                (fun k => e₁ k ^^ boolOfZ2Vec n p.1 k) =
                  (fun k => e₂ k ^^ boolOfZ2Vec n p.2 k)).card : ℂ) := by
    have hscale : ‖llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d‖ ^ 2 = ((2 : ℝ) ^ d)⁻¹ := by
      rw [norm_mul, norm_llpySgnR, one_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_pow, inv_pow, ← pow_mul, mul_comm d 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
    have h1 : ((‖llpyPsiEta6 n x r H‖ : ℂ) ^ 2) =
        (((2 : ℝ) ^ d : ℂ))⁻¹ *
          @inner ℂ _ _
            (∑ e₁ ∈ llpyBadSet n, llpyAlpha r H e₁ •
              ∑ c₁ ∈ llpyDset n, ket (llpyWriteState n x
                (fun k => e₁ k ^^ boolOfZ2Vec n c₁ k) r (fun _ => false)))
            (∑ e₂ ∈ llpyBadSet n, llpyAlpha r H e₂ •
              ∑ c₂ ∈ llpyDset n, ket (llpyWriteState n x
                (fun k => e₂ k ^^ boolOfZ2Vec n c₂ k) r (fun _ => false))) := by
      unfold llpyPsiEta6
      let v : Qubits (llpyVerifierWidth n) :=
        ∑ e₁ ∈ llpyBadSet n, llpyAlpha r H e₁ •
          ∑ c₁ ∈ llpyDset n, ket (llpyWriteState n x
            (fun k => e₁ k ^^ boolOfZ2Vec n c₁ k) r (fun _ => false))
      change (‖(llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d) • v‖ : ℂ) ^ 2 =
        (((2 : ℝ) ^ d : ℂ))⁻¹ * @inner ℂ _ _ v v
      rw [norm_smul, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, hscale]
      push_cast
      congr 1
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
    have hinner_ket (a b : Fin (llpyVerifierWidth n) → Bool) :
        @inner ℂ _ _ (ket a) (ket b) = if a = b then 1 else 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl, Finset.sum_eq_single a] <;> simp [ket_apply]
      · rw [ite_eq_right hab]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hya : y = a
        · subst hya; simp [ket_apply, hab]
        · simp [ket_apply, hya]
    rw [h1]; congr 1
    rw [sum_inner]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [inner_smul_left, inner_smul_right,
      show starRingEnd ℂ (llpyAlpha r H e₁) = star (llpyAlpha r H e₁) from rfl, ← mul_assoc]
    congr 1
    rw [sum_inner]
    simp_rw [inner_sum, hinner_ket]
    have hket_eq (c₁ c₂ : Fin N → ZMod 2) :
        (if llpyWriteState n x (fun k => e₁ k ^^ boolOfZ2Vec n c₁ k) r (fun _ => false) =
            llpyWriteState n x (fun k => e₂ k ^^ boolOfZ2Vec n c₂ k) r (fun _ => false) then
          (1 : ℂ) else 0) =
        if (fun k => e₁ k ^^ boolOfZ2Vec n c₁ k) =
          (fun k => e₂ k ^^ boolOfZ2Vec n c₂ k) then 1 else 0 := by
      by_cases he : (fun k => e₁ k ^^ boolOfZ2Vec n c₁ k) = (fun k => e₂ k ^^ boolOfZ2Vec n c₂ k)
      · rw [ite_eq_left he,
          ite_eq_left (congrArg (fun e => llpyWriteState n x e r (fun _ => false)) he)]
      · rw [ite_eq_right he, ite_eq_right (fun h => he (hinj h))]
    simp_rw [hket_eq]
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext p; simp [Finset.mem_product, and_assoc]
  have hdiag_cnt (e : Fin N → Bool) :
      ((Finset.univ.filter fun p : (Fin N → ZMod 2) × (Fin N → ZMod 2) =>
        p.1 ∈ llpyDset n ∧ p.2 ∈ llpyDset n ∧
        (fun k => e k ^^ boolOfZ2Vec n p.1 k) = (fun k => e k ^^ boolOfZ2Vec n p.2 k)).card : ℂ) =
      ((2 : ℝ) ^ d : ℂ) := by
    have hfilt : (Finset.univ.filter fun p : (Fin N → ZMod 2) × (Fin N → ZMod 2) =>
        p.1 ∈ llpyDset n ∧ p.2 ∈ llpyDset n ∧
        (fun k => e k ^^ boolOfZ2Vec n p.1 k) = (fun k => e k ^^ boolOfZ2Vec n p.2 k)) =
        (llpyDset n).image fun c => (c, c) := by
      ext ⟨c₁, c₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hc₁, _, heq⟩
        have hceq : c₁ = c₂ := by
          funext k
          have hk := congrFun heq k
          have h1 : boolOfZ2Vec n c₁ k = boolOfZ2Vec n c₂ k := by
            cases hek : e k <;> simpa [hek] using hk
          have h2 := congrArg bitToZ2 h1
          simpa [boolOfZ2Vec_apply] using h2
        exact ⟨c₁, hc₁, rfl, hceq⟩
      · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨hc, hc, rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    exact_mod_cast hDcard
  have hEqC : (((∑ H : llpyHashType n, ‖llpyPsiEta6 n x r H‖ ^ 2) /
        (Fintype.card (llpyHashType n) : ℝ) : ℝ) : ℂ) =
      ((∑ e ∈ llpyBadSet n, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) : ℝ) : ℂ) := by
    push_cast
    simp_rw [hnorm_C, ← Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_comm, Finset.sum_div]
    have hswap : ∀ e₁ ∈ llpyBadSet n,
        (∑ H : llpyHashType n, ∑ e₂ ∈ llpyBadSet n,
            star (llpyAlpha r H e₁) * llpyAlpha r H e₂ *
              ((Finset.univ.filter fun p : (Fin N → ZMod 2) × (Fin N → ZMod 2) =>
                p.1 ∈ llpyDset n ∧ p.2 ∈ llpyDset n ∧
                (fun k => e₁ k ^^ boolOfZ2Vec n p.1 k) =
                  (fun k => e₂ k ^^ boolOfZ2Vec n p.2 k)).card : ℂ)) /
          (Fintype.card (llpyHashType n) : ℂ) =
        ((2 : ℝ) ^ d : ℂ) * ∏ i : Fin n, (blockFourierProb L (llpyBlockOfWord n e₁ i) : ℂ) := by
      intro e₁ he₁
      rw [Finset.sum_comm, Finset.sum_div]
      simp_rw [← Finset.sum_mul, mul_div_right_comm]
      have hdiv_orth (e₂ : Fin N → Bool) :
          (∑ H : llpyHashType n, star (llpyAlpha r H e₁) * llpyAlpha r H e₂) /
            (Fintype.card (llpyHashType n) : ℂ) =
          if e₁ = e₂ then ((∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e₁ i) : ℝ) : ℂ)
          else 0 := by
        simpa using llpy_alpha_orth n r e₁ e₂
      simp_rw [hdiv_orth]
      rw [Finset.sum_eq_single e₁]
      · rw [ite_eq_left rfl, hdiag_cnt e₁, mul_comm]; push_cast; rfl
      · intro e₂ _ hne; rw [ite_eq_right hne.symm, zero_mul]
      · intro h; exact absurd he₁ h
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0))), one_mul]
  exact_mod_cast hEqC

/-! ### 2. Main Expected-Rejection Bound & Lemma 5.2 (Item 1) -/

/-- **Core completeness theorem**: for `n ≥ 100`, any fixed `x` of length `n`, any fixed `r`, and
any classical oracle family `O : llpyHashType n → ClassicalOracle` that answers `r` on Type-0
queries and `decide (llpyRelation n H v r)` on Type-1 queries at level `n`,
`𝔼_H[1 - llpyQMAVerifier.acceptProb (classicalPhaseOracle (O H)) x (llpyWitnessState n H)]
 ≤ 12 n² · 2^{-L} + 8 · (exp(-n / 1250) + 2^{-n})`. -/
theorem llpy_expect_reject_le {n : ℕ} (hn : 100 ≤ n) {x : List Bool} (hx : x.length = n)
    (r : Fin n → Bool) (O : llpyHashType n → ClassicalOracle)
    (hO0 : ∀ H (j : Fin n), O H (type0Query n j.1) = r j)
    (hO1 : ∀ H (v : Fin (llpyWordBits n) → Bool),
      O H (type1Query n (List.ofFn v)) =
        @decide (llpyRelation n H v r) (Classical.propDecidable _)) :
    (∑ H : llpyHashType n,
        (1 - llpyQMAVerifier.acceptProb (classicalPhaseOracle (O H)) x
          (hx ▸ llpyWitnessState n H))) / (Fintype.card (llpyHashType n) : ℝ) ≤
      12 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (llpyBlockBits n))⁻¹ +
        8 * (Real.exp (-(n : ℝ) / 1250) + ((2 : ℝ)⁻¹) ^ n) := by
  classical
  subst hx
  let n := x.length
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  let L := llpyBlockBits n
  let d := llpyDualK n * llpyT n
  have hn1 : 1 ≤ n := by omega
  let U36 (H : llpyHashType n) : Qubits W ≃ₗᵢ[ℂ] Qubits W :=
    (ofOracleCodes W (classicalPhaseOracle (O H))
      (llpyStepHadE n ++ llpyStep4PrepDual n ++ llpyStep5CopyCE n ++ llpyStep6UncompC n)).eval
  let U46 (H : llpyHashType n) : Qubits W ≃ₗᵢ[ℂ] Qubits W :=
    (ofOracleCodes W (classicalPhaseOracle (O H))
      (llpyStep4PrepDual n ++ llpyStep5CopyCE n ++ llpyStep6UncompC n)).eval
  let U78 (H : llpyHashType n) : Qubits W ≃ₗᵢ[ℂ] Qubits W :=
    (ofOracleCodes W (classicalPhaseOracle (O H)) (llpyStepHadE n ++ llpyStep8Check n)).eval
  let wit (H : llpyHashType n) : Qubits (llpyQMAVerifier.witnessLength n) := llpyWitnessState n H
  let φInit (H : llpyHashType n) : Qubits W :=
    embedState (llpyQMAVerifier.witnessQubits n) (inputState (llpyQMAVerifier.width n) x) (wit H)
  have hStage12 (H : llpyHashType n) :
      (ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle (O H))
          (llpyStep1LoadR n ++ llpyStep2Grover n)).eval (φInit H) = llpyPsiPost2 n x r H := by
    rw [ofOracleCodes_append, Circuit.eval_append]
    have hinit : φInit H =
        ∑ e : Fin (llpyWordBits n) → Bool,
          (∏ i : Fin n, blockWitnessAmp (H i) (llpyBlockOfWord n e i)) •
            ket (llpyWriteState n x e (fun _ => false) (fun _ => false)) := by
      have h1 := embedState_eq_sum (llpyQMAVerifier.witnessQubits n)
        (inputState (llpyQMAVerifier.width n) x) (wit H)
      change embedState (llpyQMAVerifier.witnessQubits n)
        (inputState (llpyQMAVerifier.width n) x) (wit H) = _
      rw [h1]
      exact Finset.sum_congr rfl fun e _ => by
        have h2 : glue (llpyQMAVerifier.witnessQubits n) e
            (inputState (llpyQMAVerifier.width n) x) =
            llpyWriteState n x e (fun _ => false) (fun _ => false) :=
          (llpyWriteState_eq_glue (hx := rfl) e).symm
        exact congrArg₂ (· • ·) rfl (congrArg ket h2)
    rw [hinit, map_sum]
    simp_rw [map_smul]
    have hs1 (e : Fin (llpyWordBits n) → Bool) :
        (ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle (O H)) (llpyStep1LoadR n)).eval
            (ket (llpyWriteState n x e (fun _ => false) (fun _ => false))) =
          ket (llpyWriteState n x e r (fun _ => false)) :=
      eval_llpyStep1LoadR_ket (hO0 H) x e
    simp_rw [hs1]
    exact eval_llpyStep2Grover_prod (classicalPhaseOracle (O H)) n x r
      (fun i => blockWitnessAmp (H i))
  have hU36_diff (H : llpyHashType n) :
      U36 H (llpyPsiProx2 n x r H) - llpyPsiIdeal6 n x r H =
        U46 H (llpyPsiBad3 n x r H) - llpyPsiEta6 n x r H := by
    have hsplit36 : U36 H (llpyPsiProx2 n x r H) =
        U46 H ((ofOracleCodes W (classicalPhaseOracle (O H)) (llpyStepHadE n)).eval
          (llpyPsiProx2 n x r H)) := by
      dsimp only [U36, U46]
      rw [show llpyStepHadE n ++ llpyStep4PrepDual n ++ llpyStep5CopyCE n ++ llpyStep6UncompC n =
          llpyStepHadE n ++ (llpyStep4PrepDual n ++ llpyStep5CopyCE n ++ llpyStep6UncompC n) by
            simp [List.append_assoc],
        ofOracleCodes_append, Circuit.eval_append]
    rw [hsplit36, llpy_stage3_prox]
    have hgood (e : Fin N → Bool) (he : e ∉ llpyBadSet n) :
        U46 H (ket (llpyWriteState n x e r (fun _ => false))) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d •
            ∑ c ∈ llpyDset n, ket (llpyWriteState n x
              (fun k => e k ^^ boolOfZ2Vec n c k) r (fun _ => false)) := by
      dsimp only [U46]
      rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
        eval_llpyStep4PrepDual_ket _ hn1 x e r, map_smul, map_sum, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [eval_llpyStep5CopyCE_ket,
        eval_llpyStep6UncompC_ket_good _ hn1 x he r (Finset.mem_filter.mp hc).2]
    have hsum_split {β : Type} [AddCommGroup β] (f : (Fin N → Bool) → β) :
        ∑ e : Fin N → Bool, f e = (∑ e ∈ (llpyBadSet n)ᶜ, f e) + ∑ e ∈ llpyBadSet n, f e := by
      rw [Finset.sum_compl_add_sum]
    have hU46_good :
        U46 H (llpySgnR r • ∑ e ∈ (llpyBadSet n)ᶜ,
          llpyAlpha r H e • ket (llpyWriteState n x e r (fun _ => false))) =
        (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d) •
          ∑ e ∈ (llpyBadSet n)ᶜ, llpyAlpha r H e •
            ∑ c ∈ llpyDset n, ket (llpyWriteState n x
              (fun k => e k ^^ boolOfZ2Vec n c k) r (fun _ => false)) := by
      rw [map_smul, map_sum, mul_smul]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_smul, hgood e (Finset.mem_compl.mp he), smul_comm]
    have hLHS : U46 H (llpySgnR r • ∑ e : Fin N → Bool,
          llpyAlpha r H e • ket (llpyWriteState n x e r (fun _ => false))) =
        U46 H (llpySgnR r • ∑ e ∈ (llpyBadSet n)ᶜ,
          llpyAlpha r H e • ket (llpyWriteState n x e r (fun _ => false))) +
          U46 H (llpyPsiBad3 n x r H) := by
      rw [hsum_split, smul_add, map_add]; rfl
    have hRHS : llpyPsiIdeal6 n x r H =
        (llpySgnR r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d) •
          ∑ e ∈ (llpyBadSet n)ᶜ, llpyAlpha r H e •
            ∑ c ∈ llpyDset n, ket (llpyWriteState n x
              (fun k => e k ^^ boolOfZ2Vec n c k) r (fun _ => false)) +
        llpyPsiEta6 n x r H := by
      unfold llpyPsiIdeal6 llpyPsiEta6; rw [hsum_split, smul_add]
    rw [hLHS, hU46_good, hRHS]
    abel
  have hpoint (H : llpyHashType n) :
      1 - llpyQMAVerifier.acceptProb (classicalPhaseOracle (O H)) x (llpyWitnessState n H) ≤
        2 * ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ ^ 2 +
          4 * ‖llpyPsiBad3 n x r H‖ ^ 2 + 4 * ‖llpyPsiEta6 n x r H‖ ^ 2 := by
    let φFinal : Qubits W :=
      (ofOracleCodes W (classicalPhaseOracle (O H)) (llpyVerifierGates n)).eval (φInit H)
    have hnormF : ‖φFinal‖ = 1 := by
      dsimp only [φFinal]
      rw [LinearIsometryEquiv.norm_map]
      change ‖embedState (llpyQMAVerifier.witnessQubits n)
        (inputState (llpyQMAVerifier.width n) x) (wit H)‖ = 1
      rw [LinearIsometry.norm_map]
      exact norm_llpyWitnessState n H
    have hacc_eq :
        llpyQMAVerifier.acceptProb (classicalPhaseOracle (O H)) x (llpyWitnessState n H) =
        measureProb φFinal (accepting W) := rfl
    have hrej : 1 - measureProb φFinal (accepting W) ≤
        ‖φFinal - U78 H (llpyPsiIdeal6 n x r H)‖ ^ 2 := by
      have htot : measureProb φFinal (accepting W) + measureProb φFinal (accepting W)ᶜ = 1 := by
        unfold measureProb
        rw [Finset.sum_add_sum_compl, ← EuclideanSpace.norm_sq_eq, hnormF, one_pow]
      have h1 : 1 - measureProb φFinal (accepting W) = measureProb φFinal (accepting W)ᶜ := by
        linarith
      rw [h1, measureProb, EuclideanSpace.norm_sq_eq]
      calc ∑ y ∈ (accepting W)ᶜ, ‖φFinal.ofLp y‖ ^ 2
          = ∑ y ∈ (accepting W)ᶜ, ‖(φFinal - U78 H (llpyPsiIdeal6 n x r H)).ofLp y‖ ^ 2 := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [WithLp.ofLp_sub, Pi.sub_apply,
              llpy_stage78_ideal_acc hn1 x r H (O H) (hO1 H) y (Finset.mem_compl.mp hy), sub_zero]
        _ ≤ ∑ y : Fin W → Bool, ‖(φFinal - U78 H (llpyPsiIdeal6 n x r H)).ofLp y‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hsplitF : φFinal = U78 H (U36 H (llpyPsiPost2 n x r H)) := by
      dsimp only [φFinal, U78, U36]
      have hcat : llpyVerifierGates n =
          (llpyStep1LoadR n ++ llpyStep2Grover n) ++
          (llpyStepHadE n ++ llpyStep4PrepDual n ++ llpyStep5CopyCE n ++ llpyStep6UncompC n) ++
          (llpyStepHadE n ++ llpyStep8Check n) := by
        simp only [llpyVerifierGates_eq]; simp [List.append_assoc]
      rw [hcat, ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append,
        Circuit.eval_append, hStage12 H]
    have hdiff_le : ‖φFinal - U78 H (llpyPsiIdeal6 n x r H)‖ ≤
        ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ +
          (‖llpyPsiBad3 n x r H‖ + ‖llpyPsiEta6 n x r H‖) := by
      rw [hsplitF, ← map_sub, LinearIsometryEquiv.norm_map]
      calc ‖U36 H (llpyPsiPost2 n x r H) - llpyPsiIdeal6 n x r H‖
          = ‖(U36 H (llpyPsiPost2 n x r H) - U36 H (llpyPsiProx2 n x r H)) +
              (U36 H (llpyPsiProx2 n x r H) - llpyPsiIdeal6 n x r H)‖ := by congr 1; abel
        _ ≤ ‖U36 H (llpyPsiPost2 n x r H) - U36 H (llpyPsiProx2 n x r H)‖ +
              ‖U36 H (llpyPsiProx2 n x r H) - llpyPsiIdeal6 n x r H‖ := norm_add_le _ _
        _ = ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ +
              ‖U46 H (llpyPsiBad3 n x r H) - llpyPsiEta6 n x r H‖ := by
            rw [← map_sub, LinearIsometryEquiv.norm_map, hU36_diff H]
        _ ≤ ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ +
              (‖U46 H (llpyPsiBad3 n x r H)‖ + ‖llpyPsiEta6 n x r H‖) :=
            add_le_add le_rfl (norm_sub_le _ _)
        _ = ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ +
              (‖llpyPsiBad3 n x r H‖ + ‖llpyPsiEta6 n x r H‖) := by
            rw [LinearIsometryEquiv.norm_map]
    rw [hacc_eq]
    refine hrej.trans ?_
    have hsq1 : ‖φFinal - U78 H (llpyPsiIdeal6 n x r H)‖ ^ 2 ≤
        (‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ +
          (‖llpyPsiBad3 n x r H‖ + ‖llpyPsiEta6 n x r H‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    nlinarith [sq_nonneg (‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ -
      (‖llpyPsiBad3 n x r H‖ + ‖llpyPsiEta6 n x r H‖)),
      sq_nonneg (‖llpyPsiBad3 n x r H‖ - ‖llpyPsiEta6 n x r H‖)]
  have hE1 := llpy_expect_post2_sub_prox2_le n x r
  have hE2 := llpy_expect_bad3_sq n x r
  have hE3 := llpy_expect_eta6_sq hn1 x r
  calc (∑ H : llpyHashType n,
          (1 - llpyQMAVerifier.acceptProb (classicalPhaseOracle (O H)) x (llpyWitnessState n H))) /
        (Fintype.card (llpyHashType n) : ℝ)
      ≤ (∑ H : llpyHashType n,
          (2 * ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ ^ 2 +
            4 * ‖llpyPsiBad3 n x r H‖ ^ 2 + 4 * ‖llpyPsiEta6 n x r H‖ ^ 2)) /
          (Fintype.card (llpyHashType n) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => hpoint H) (Nat.cast_nonneg _)
    _ = 2 * ((∑ H : llpyHashType n, ‖llpyPsiPost2 n x r H - llpyPsiProx2 n x r H‖ ^ 2) /
          (Fintype.card (llpyHashType n) : ℝ)) +
        4 * ((∑ H : llpyHashType n, ‖llpyPsiBad3 n x r H‖ ^ 2) /
          (Fintype.card (llpyHashType n) : ℝ)) +
        4 * ((∑ H : llpyHashType n, ‖llpyPsiEta6 n x r H‖ ^ 2) /
          (Fintype.card (llpyHashType n) : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    _ ≤ 2 * (6 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ L)⁻¹) +
        4 * (Real.exp (-(n : ℝ) / 1250) + ((2 : ℝ)⁻¹) ^ n) +
        4 * (Real.exp (-(n : ℝ) / 1250) + ((2 : ℝ)⁻¹) ^ n) := by
        rw [hE2, hE3]
        have hbad := sum_badSet_fourierProb_le hn
        linarith
    _ = 12 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ L)⁻¹ +
        8 * (Real.exp (-(n : ℝ) / 1250) + ((2 : ℝ)⁻¹) ^ n) := by ring

/-- Elementary exponential decay: `12 n² · 2^{-L} + 8 (exp(-n/1250) + 2^{-n}) ≤ (P.eval n + 1)⁻¹`
for all sufficiently large `n`. -/
theorem llpy_reject_bound_le_inv_poly (P : Polynomial ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      12 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (llpyBlockBits n))⁻¹ +
        8 * (Real.exp (-(n : ℝ) / 1250) + ((2 : ℝ)⁻¹) ^ n) ≤
        (((P.eval n + 1 : ℕ) : ℝ))⁻¹ := by
  let D := P.natDegree + P.eval 1 + 2
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  let k := D + 4
  let N₀ := max 2500 (300 * k.factorial * 1250 ^ k)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_ge : 2500 ≤ n := le_trans (le_max_left _ _) hn
  have hP_le : P.eval n + 1 ≤ (n + 2) ^ D := by
    have h1 : P.eval n ≤ P.eval 1 * (n + 2) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj; simp only [one_pow, mul_one]
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by omega : n ≤ n + 2) j).trans
          (Nat.pow_le_pow_right (by omega : 0 < n + 2) (by omega : j ≤ P.natDegree)))
    have h2 : P.eval 1 < 2 ^ (P.eval 1 + 1) := by
      have := Nat.lt_two_pow_self (n := P.eval 1 + 1); omega
    have h3 : P.eval 1 ≤ (n + 2) ^ (P.eval 1 + 1) :=
      h2.le.trans (Nat.pow_le_pow_left (by omega) _)
    have h4 : P.eval n ≤ (n + 2) ^ (P.natDegree + P.eval 1 + 1) := by
      calc P.eval n ≤ (n + 2) ^ (P.eval 1 + 1) * (n + 2) ^ P.natDegree :=
            h1.trans (Nat.mul_le_mul_right _ h3)
        _ = (n + 2) ^ (P.natDegree + P.eval 1 + 1) := by rw [← pow_add]; congr 1; omega
    have h5 : (n + 2) ^ (P.natDegree + P.eval 1 + 1) + 1 ≤ (n + 2) ^ D := by
      conv_rhs => rw [show D = (P.natDegree + P.eval 1 + 1) + 1 from rfl, pow_succ]
      have hpos : 1 ≤ (n + 2) ^ (P.natDegree + P.eval 1 + 1) := Nat.one_le_pow _ _ (by omega)
      have hn2 : 2 ≤ n + 2 := by omega
      nlinarith
    omega
  have hfact_bound : 30 * ((n + 2 : ℝ) ^ (D + 2)) ≤ Real.exp ((n : ℝ) / 1250) := by
    have hpow := Real.pow_div_factorial_le_exp ((n : ℝ) / 1250) (by positivity) k
    have hnr : (n + 2 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have h2k : (2 : ℝ) ^ (D + 2) ≤ (n : ℝ) := by
      have hN : 300 * k.factorial * 1250 ^ k ≤ n := le_trans (le_max_right _ _) hn
      have hpow2 : 2 ^ (D + 2) ≤ 1250 ^ k := by
        calc 2 ^ (D + 2) ≤ 1250 ^ (D + 2) := Nat.pow_le_pow_left (by omega) _
          _ ≤ 1250 ^ k := Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega)
      have hfac1 : 1 ≤ k.factorial := Nat.factorial_pos k
      have : 2 ^ (D + 2) ≤ n := by nlinarith
      exact_mod_cast this
    have hbig : 30 * (k.factorial : ℝ) * (1250 : ℝ) ^ k * ((n + 2 : ℝ) ^ (D + 2)) ≤
      (n : ℝ) ^ k := by
      have h1 : (n + 2 : ℝ) ^ (D + 2) ≤ (2 : ℝ) ^ (D + 2) * (n : ℝ) ^ (D + 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnr _
      have hN : (300 * (k.factorial : ℝ) * (1250 : ℝ) ^ k) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hn)
      have hkp : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (D + 2) := by
        rw [show k = D + 2 + 1 + 1 from rfl, pow_succ, pow_succ]; ring
      rw [hkp]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (D + 2) := by positivity
      have h30 : 30 * (k.factorial : ℝ) * (1250 : ℝ) ^ k ≤ (n : ℝ) := by linarith [hN]
      calc 30 * (k.factorial : ℝ) * (1250 : ℝ) ^ k * (n + 2 : ℝ) ^ (D + 2)
          ≤ 30 * (k.factorial : ℝ) * (1250 : ℝ) ^ k * ((2 : ℝ) ^ (D + 2) * (n : ℝ) ^ (D + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (30 * (k.factorial : ℝ) * (1250 : ℝ) ^ k) * (2 : ℝ) ^ (D + 2) * (n : ℝ) ^ (D + 2) := by
          ring
        _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (D + 2) := by
            refine mul_le_mul_of_nonneg_right ?_ hnn
            exact mul_le_mul h30 h2k (by positivity) (by positivity)
    refine le_trans ?_ hpow
    rw [div_pow, div_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (1250 : ℝ) ^ k * (k.factorial : ℝ))]
    linarith
  have hexp_inv : Real.exp (-(n : ℝ) / 1250) ≤ (30 * ((n + 2 : ℝ) ^ (D + 2)))⁻¹ := by
    rw [show -(n : ℝ) / 1250 = -((n : ℝ) / 1250) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) hfact_bound
  have h2n_ge : Real.exp ((n : ℝ) / 1250) ≤ (2 : ℝ) ^ n := by
    have h1 : Real.exp ((n : ℝ) / 1250) ≤ Real.exp ((n : ℝ) * (1 / 2)) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : Real.exp ((n : ℝ) * (1 / 2)) = (Real.exp (1 / 2)) ^ n := by
      rw [Real.exp_nat_mul]
    exact h1.trans (h2.le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half n))
  have h2n_inv : ((2 : ℝ)⁻¹) ^ n ≤ (30 * ((n + 2 : ℝ) ^ (D + 2)))⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (hfact_bound.trans h2n_ge)
  have hL_ge : n ≤ llpyBlockBits n := by
    simp only [llpyBlockBits_eq, llpyM_eq]
    have ht := eight_le_llpyT n
    have hmod := Nat.div_add_mod n (llpyT n)
    have hlt := Nat.mod_lt n (by omega : 0 < llpyT n)
    nlinarith
  have h2L_inv : ((2 : ℝ) ^ (llpyBlockBits n))⁻¹ ≤ (30 * ((n + 2 : ℝ) ^ (D + 2)))⁻¹ := by
    have h1 : ((2 : ℝ) ^ (llpyBlockBits n))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hL_ge)
    exact h1.trans (by rwa [← inv_pow])
  have hP_real : ((P.eval n + 1 : ℕ) : ℝ) ≤ (n + 2 : ℝ) ^ D := by exact_mod_cast hP_le
  have hterm1 : 12 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (llpyBlockBits n))⁻¹ ≤
      (12 / 30 : ℝ) * (((P.eval n + 1 : ℕ) : ℝ))⁻¹ := by
    have hn2_le : (n : ℝ) ^ 2 ≤ (n + 2 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc 12 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (llpyBlockBits n))⁻¹
        ≤ 12 * (n + 2 : ℝ) ^ 2 * (30 * ((n + 2 : ℝ) ^ (D + 2)))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn2_le (by norm_num)) h2L_inv (by positivity)
            (by positivity)
      _ = (12 / 30 : ℝ) * ((n + 2 : ℝ) ^ D)⁻¹ := by
          rw [pow_add]; field_simp [show (n + 2 : ℝ) ≠ 0 by positivity]
      _ ≤ (12 / 30 : ℝ) * (((P.eval n + 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hP_real) (by norm_num)
  have h1le : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hterm2 : Real.exp (-(n : ℝ) / 1250) ≤ (30 : ℝ)⁻¹ * (((P.eval n + 1 : ℕ) : ℝ))⁻¹ := by
    refine hexp_inv.trans ?_
    rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (hP_real.trans (pow_le_pow_right₀ h1le (by omega)))
  have hterm3 : ((2 : ℝ)⁻¹) ^ n ≤ (30 : ℝ)⁻¹ * (((P.eval n + 1 : ℕ) : ℝ))⁻¹ := by
    refine h2n_inv.trans ?_
    rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (hP_real.trans (pow_le_pow_right₀ h1le (by omega)))
  have hinv_nn : (0 : ℝ) ≤ (((P.eval n + 1 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

/-- **Lemma 5.2 (Item 1)** (`arXiv:2504.19470`, `[LLPY24]` Lemma 6.1 Item 1):
1. (**Soundness**): for EVERY `H`, EVERY `r`, and EVERY quantum witness `ψ`,
   `llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n false H r)) x ψ = 0`.
2. (**Completeness**): for any polynomial `P`, for all sufficiently large `n` and every `x` of
   length `n`, all but at most a `1 / (P(n) + 1)` fraction of `H : llpyHashType n` satisfy
   `𝔼_r[llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x |z_H⟩]
    ≥ 1 - 1 / (P(n) + 1)`. -/
theorem llpy_lemma52_item1 (P : Polynomial ℕ) :
    (∀ (n : ℕ) (H : llpyHashType n) (r : Fin n → Bool) (x : List Bool) (_hx : x.length = n)
      (ψ : Qubits (llpyQMAVerifier.witnessLength x.length)),
      llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n false H r)) x ψ = 0) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (x : List Bool) (hx : x.length = n),
      ((Finset.univ.filter fun H : llpyHashType n =>
          (∑ r : Fin n → Bool,
            llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
              (hx ▸ llpyWitnessState n H)) / ((2 : ℝ) ^ n) <
            1 - (((P.eval n + 1 : ℕ) : ℝ))⁻¹).card : ℝ) /
        (Fintype.card (llpyHashType n) : ℝ) ≤ (((P.eval n + 1 : ℕ) : ℝ))⁻¹ := by
  constructor
  · intro n H r x hx ψ
    refine llpyQMAVerifier_acceptProb_false (fun v hv => ?_) hx ψ
    have hof : List.ofFn (fun k : Fin (llpyWordBits n) => v.getD k.1 false) = v := by
      refine List.ext_getElem (by simp [hv]) fun i hi1 hi2 => ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    by_cases hn0 : n = 0
    · subst hn0; simp [llpyOracle_eq, llpyGlobalOracle_true, type1Query_eq, parseUnaryStrict_false]
    · rw [← hof, llpyOracle_type1 (by omega : 1 ≤ n)]; rfl
  · obtain ⟨N₁, hN₁⟩ := llpy_reject_bound_le_inv_poly ((P + 1) ^ 2)
    refine ⟨max 100 N₁, fun n hn x hx => ?_⟩
    have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := by omega
    let ε : ℝ := (((P.eval n + 1 : ℕ) : ℝ))⁻¹
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hjoint :
        (∑ H : llpyHashType n,
            (1 - (∑ r : Fin n → Bool,
              llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
                (hx ▸ llpyWitnessState n H)) / ((2 : ℝ) ^ n))) /
          (Fintype.card (llpyHashType n) : ℝ) ≤ ε ^ 2 := by
      have hcardR : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have hrew (H : llpyHashType n) :
          1 - (∑ r : Fin n → Bool,
            llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
              (hx ▸ llpyWitnessState n H)) / ((2 : ℝ) ^ n) =
          (∑ r : Fin n → Bool,
            (1 - llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
              (hx ▸ llpyWitnessState n H))) / ((2 : ℝ) ^ n) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          hcardR, sub_div, div_self (by positivity : (2 : ℝ) ^ n ≠ 0)]
      simp_rw [hrew]
      rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
      have hper_r (r : Fin n → Bool) :
          (∑ H : llpyHashType n,
              (1 - llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
                (hx ▸ llpyWitnessState n H))) / (Fintype.card (llpyHashType n) : ℝ) ≤ ε ^ 2 := by
        have h1 := llpy_expect_reject_le hn100 hx r (fun H => llpyOracle n true H r)
          (fun H j => llpyOracle_type0 true H r j)
          (fun H v => by simpa using llpyOracle_type1 hn1 true H r v)
        have h2 := hN₁ n (le_trans (le_max_right _ _) hn)
        refine h1.trans (h2.trans ?_)
        have hden : ((P.eval n + 1 : ℕ) : ℝ) ^ 2 ≤ ((((P + 1) ^ 2).eval n + 1 : ℕ) : ℝ) := by
          simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
          push_cast; linarith
        rw [show ε ^ 2 = (((P.eval n + 1 : ℕ) : ℝ) ^ 2)⁻¹ by dsimp only [ε]; rw [inv_pow]]
        exact inv_anti₀ (by positivity) hden
      calc (∑ r : Fin n → Bool, _) / ((2 : ℝ) ^ n)
          ≤ (∑ _r : Fin n → Bool, ε ^ 2) / ((2 : ℝ) ^ n) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hper_r r) (by positivity)
        _ = ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardR,
              mul_div_cancel_left₀ _ (by positivity)]
    have hnn (H : llpyHashType n) :
        0 ≤ 1 - (∑ r : Fin n → Bool,
          llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
            (hx ▸ llpyWitnessState n H)) / ((2 : ℝ) ^ n) := by
      have hle1 (r : Fin n → Bool) :
          llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
            (hx ▸ llpyWitnessState n H) ≤ 1 := by
        refine (measureProb_le_norm_sq _ _).trans_eq ?_
        rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
        cases hx
        change ‖llpyWitnessState x.length H‖ ^ 2 = 1
        rw [norm_llpyWitnessState, one_pow]
      have hsum_le : (∑ r : Fin n → Bool,
          llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
            (hx ▸ llpyWitnessState n H)) ≤ (2 : ℝ) ^ n := by
        calc _ ≤ ∑ _r : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun r _ => hle1 r
          _ = (2 : ℝ) ^ n := by simp
      have hdiv_le : _ / ((2 : ℝ) ^ n) ≤ 1 := (div_le_one (by positivity)).mpr hsum_le
      linarith
    set Bad := Finset.univ.filter fun H : llpyHashType n =>
      (∑ r : Fin n → Bool,
        llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
          (hx ▸ llpyWitnessState n H)) / ((2 : ℝ) ^ n) < 1 - ε
    have hmarkov : ε * ((Bad.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ)) ≤ ε ^ 2 := by
      rw [← mul_div_assoc]
      refine le_trans ?_ hjoint
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      calc ε * (Bad.card : ℝ) = ∑ _H ∈ Bad, ε := by simp [mul_comm]
        _ ≤ ∑ H ∈ Bad, (1 - (∑ r : Fin n → Bool,
              llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
                (hx ▸ llpyWitnessState n H)) / ((2 : ℝ) ^ n)) :=
            Finset.sum_le_sum fun H hH => by linarith [(Finset.mem_filter.mp hH).2]
        _ ≤ ∑ H : llpyHashType n, (1 - (∑ r : Fin n → Bool,
              llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true H r)) x
                (hx ▸ llpyWitnessState n H)) / ((2 : ℝ) ^ n)) :=
            Finset.sum_le_univ_sum_of_nonneg hnn
    have hfin : (Bad.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ) ≤ ε := by
      nlinarith [hε_pos]
    exact hfin

/-- **Multi-level `llpyDistOracle` completeness and zero-soundness** (used directly in Theorem 5.3):
1. When `b n = false`, `D.verifierAcceptProb llpyQMAVerifier x ψ = 0` for EVERY unit witness `ψ`.
2. For all `n ≥ N₀` (universal constant!), for any background `(b, H_bg)` with `b n = true` and
   any `x` of length `n`, at most a `1 / 10` fraction of `H_n : llpyHashType n` fail
   `2 / 3 ≤ (llpyDistOracle b (H_at H_n)).verifierAcceptProb llpyQMAVerifier x |z_{H_n}⟩`. -/
theorem llpy_distOracle_qma_good_H :
    (∀ (b : ℕ → Bool) (H : ∀ m, llpyHashType m) (n : ℕ) (_hb : b n = false)
      (x : List Bool) (_hx : x.length = n)
      (ψ : Qubits (llpyQMAVerifier.witnessLength x.length)),
      (llpyDistOracle b H).verifierAcceptProb llpyQMAVerifier x ψ = 0) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (b : ℕ → Bool) (_hb : b n = true)
      (H_bg : ∀ m, llpyHashType m) (x : List Bool) (hx : x.length = n),
      let H_at (Hn : llpyHashType n) : ∀ m, llpyHashType m :=
        fun m => if h : m = n then h ▸ Hn else H_bg m
      ((Finset.univ.filter fun Hn : llpyHashType n =>
          (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
            (hx ▸ llpyWitnessState n Hn) < (2 : ℝ) / 3).card : ℝ) /
        (Fintype.card (llpyHashType n) : ℝ) ≤ 1 / 10 := by
  constructor
  · intro b H n hb x hx ψ
    simp only [DistributionalOracle.verifierAcceptProb_eq_expectUpTo,
      DistributionalOracle.expectUpTo_eq_div]
    rw [Finset.sum_eq_zero, zero_div]
    intro r _
    refine llpyQMAVerifier_acceptProb_false (fun v hv => ?_) hx ψ
    have hof : List.ofFn (fun k : Fin (llpyWordBits n) => v.getD k.1 false) = v := by
      refine List.ext_getElem (by simp [hv]) fun i hi1 hi2 => ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    let rExt : ∀ m : ℕ, Fin m → Bool :=
      fun m => (llpyDistOracle b H).extendPrefix (llpyQMAVerifier.width x.length) r m
    have hor (q : List Bool) :
        (llpyDistOracle b H).oracle
          ((llpyDistOracle b H).extendPrefix (llpyQMAVerifier.width x.length) r) q =
        llpyGlobalOracle b H rExt q :=
      congrFun (llpyDistOracle_oracle b H rExt) q
    by_cases hn0 : n = 0
    · subst hn0; rw [hor]; simp [llpyGlobalOracle_true, type1Query_eq, parseUnaryStrict_false]
    · rw [← hof, hor, llpyGlobalOracle_type1 _ _ _ (by omega : 1 ≤ n), hb]; rfl
  · obtain ⟨N₁, hN₁⟩ := llpy_reject_bound_le_inv_poly (Polynomial.C 30)
    refine ⟨max 100 N₁, fun n hn b hb H_bg x hx => ?_⟩
    intro H_at
    have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := by omega
    let M := llpyQMAVerifier.width x.length
    have hnM : n ≤ M := by
      have h1 := llpyQMAVerifier.add_witnessLength_le x.length; omega
    let RAll := ∀ m : Fin (M + 1), Fin m.1 → Bool
    let extR (r : RAll) : ∀ m : ℕ, Fin m → Bool :=
      fun m => if h : m ≤ M then r ⟨m, Nat.lt_succ_of_le h⟩ else fun _ => false
    have hjoint :
        (∑ Hn : llpyHashType n,
            (1 - (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
              (hx ▸ llpyWitnessState n Hn))) / (Fintype.card (llpyHashType n) : ℝ) ≤ 1 / 31 := by
      have hcardR : (0 : ℝ) < (Fintype.card RAll : ℝ) := by exact_mod_cast Fintype.card_pos
      have hrew (Hn : llpyHashType n) :
          1 - (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
            (hx ▸ llpyWitnessState n Hn) =
          (∑ r : RAll,
            (1 - llpyQMAVerifier.acceptProb
              (classicalPhaseOracle (llpyGlobalOracle b (H_at Hn) (extR r))) x
              (hx ▸ llpyWitnessState n Hn))) / (Fintype.card RAll : ℝ) := by
        have hdef : (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
              (hx ▸ llpyWitnessState n Hn) =
            (∑ r : RAll, llpyQMAVerifier.acceptProb
              (classicalPhaseOracle (llpyGlobalOracle b (H_at Hn) (extR r))) x
              (hx ▸ llpyWitnessState n Hn)) / (Fintype.card RAll : ℝ) := rfl
        rw [hdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, sub_div, div_self hcardR.ne']
      simp_rw [hrew]
      rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
      have hper_r (r : RAll) :
          (∑ Hn : llpyHashType n,
            (1 - llpyQMAVerifier.acceptProb
              (classicalPhaseOracle (llpyGlobalOracle b (H_at Hn) (extR r))) x
              (hx ▸ llpyWitnessState n Hn))) / (Fintype.card (llpyHashType n) : ℝ) ≤ 1 / 31 := by
        let rn : Fin n → Bool := r ⟨n, Nat.lt_succ_of_le hnM⟩
        have hr_ext : extR r n = rn := by
          dsimp only [extR, rn]; rw [dite_eq_left hnM]
        have h1 := llpy_expect_reject_le hn100 hx rn
          (fun Hn => llpyGlobalOracle b (H_at Hn) (extR r))
          (fun Hn j => by rw [llpyGlobalOracle_type0, hr_ext])
          (fun Hn v => by
            rw [llpyGlobalOracle_type1 _ _ _ hn1 v, hb, hr_ext]
            simp [H_at])
        have h2 := hN₁ n (le_trans (le_max_right _ _) hn)
        simp only [Polynomial.eval_C] at h2
        refine h1.trans (h2.trans ?_)
        norm_num
      calc (∑ r : RAll, _) / (Fintype.card RAll : ℝ)
          ≤ (∑ _r : RAll, (1 / 31 : ℝ)) / (Fintype.card RAll : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hper_r r) hcardR.le
        _ = 1 / 31 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcardR.ne']
    have hnn (Hn : llpyHashType n) :
        0 ≤ 1 - (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
          (hx ▸ llpyWitnessState n Hn) := by
      have hle : (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
          (hx ▸ llpyWitnessState n Hn) ≤ 1 :=
        (llpyDistOracle b (H_at Hn)).expectUpTo_le_one M
          (f := fun r => llpyQMAVerifier.acceptProb
            (classicalPhaseOracle ((llpyDistOracle b (H_at Hn)).oracle r)) x
            (hx ▸ llpyWitnessState n Hn))
          (fun r => by
            refine (measureProb_le_norm_sq _ _).trans_eq ?_
            rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
            cases hx
            change ‖llpyWitnessState x.length Hn‖ ^ 2 = 1
            rw [norm_llpyWitnessState, one_pow])
      linarith
    set Bad := Finset.univ.filter fun Hn : llpyHashType n =>
      (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
        (hx ▸ llpyWitnessState n Hn) < (2 : ℝ) / 3
    have hmarkov : (1 / 3 : ℝ) * ((Bad.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ)) ≤
      1 / 31 := by
      rw [← mul_div_assoc]
      refine le_trans ?_ hjoint
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      calc (1 / 3 : ℝ) * (Bad.card : ℝ) = ∑ _Hn ∈ Bad, (1 / 3 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ Hn ∈ Bad, (1 - (llpyDistOracle b (H_at Hn)).verifierAcceptProb llpyQMAVerifier x
              (hx ▸ llpyWitnessState n Hn)) :=
            Finset.sum_le_sum fun Hn hHn => by linarith [(Finset.mem_filter.mp hHn).2]
        _ ≤ ∑ Hn : llpyHashType n, (1 - (llpyDistOracle b (H_at Hn)).verifierAcceptProb
              llpyQMAVerifier x (hx ▸ llpyWitnessState n Hn)) :=
            Finset.sum_le_univ_sum_of_nonneg hnn
    linarith

end LLPY

end Papers.arxiv_2504_19470
