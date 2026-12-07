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
public import Papers.arxiv_2504_19470.LLPYOracleItem1Eval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2504_19470.Prelims

/-!
# `[LLPY24]` Quantum Verifier Completeness and Lemma 5.2 (Item 1)

This module proves the completeness analysis for `llpyQMAVerifier` using the unnormalized proxy
state `|Φ̃_{H, r}⟩`, exact `L²(H)` pairwise Fourier orthogonality, Chernoff concentration on the
dual-code decoding radius, and Markov's inequality, establishing **Lemma 5.2 (Item 1)** of Agarwal
and Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`), as
well as the multi-level `llpyDistOracle` completeness corollary used in **Theorem 5.3**.

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyWitnessState`: the `H`-dependent (and `r`-independent!)
  unit quantum witness `|z_H⟩ = ⨂_{i < n} |φ_{H, i, 0}⟩`.

## Main results

* `Papers.arxiv_2504_19470.LLPY.llpy_expect_reject_le`: explicit finite-`n` bound on
  `𝔼_H[1 - acceptProb(O[H, r], x, |z_H⟩)] ≤ 12 n² · 2^{-L} + 8 (exp(-n / 1250) + 2^{-n})`.
* `Papers.arxiv_2504_19470.LLPY.llpy_lemma52_item1`: **Lemma 5.2 (Item 1)** — exact `0`
  acceptance on `b = false` for every quantum witness, and inverse-polynomial-close to `1`
  acceptance on `b = true` for all but an inverse-polynomial fraction of `H`.
* `Papers.arxiv_2504_19470.LLPY.llpy_distOracle_qma_good_H`: multi-level `llpyDistOracle`
  completeness and soundness bounds used directly in Theorem 5.3.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Quantum Cslib.Complexity Finset
open scoped BigOperators

/-! ### 1. Block Witness, Unnormalized Proxy, and Grover Approximation Error -/

/-- Preimage finset `{x : Fin L → Bool | h x = b}` of a single-block hash function `h`. -/
@[expose] def blockPreimage {L : ℕ} (h : (Fin L → Bool) → Bool) (b : Bool) :
    Finset (Fin L → Bool) :=
  Finset.univ.filter fun x => h x = b

/-- Normalized single-block quantum witness amplitude `|φ_{h, 0}⟩` (falling back to `|0^L⟩` on the
measure-`2^{-2^L}` empty-preimage event). -/
@[expose] noncomputable def blockWitnessAmp {L : ℕ} (h : (Fin L → Bool) → Bool) :
    (Fin L → Bool) → ℂ := fun x =>
  if (blockPreimage h false).Nonempty then
    if h x = false then ((Real.sqrt ((blockPreimage h false).card : ℝ))⁻¹ : ℝ) else 0
  else if x = fun _ => false then 1 else 0

/-- Unnormalized single-block proxy amplitude `|Φ̃_{h, b}⟩ = √(2 / 2^L) ∑_{h x = b} |x⟩`. -/
@[expose] noncomputable def blockProxyAmp {L : ℕ} (h : (Fin L → Bool) → Bool) (b : Bool) :
    (Fin L → Bool) → ℂ := fun x =>
  if h x = b then (Real.sqrt (2 / (2 : ℝ) ^ L) : ℝ) else 0

theorem blockProxyAmp_apply {L : ℕ} (h : (Fin L → Bool) → Bool) (b : Bool) (x : Fin L → Bool) :
    blockProxyAmp h b x = if h x = b then ((Real.sqrt (2 / (2 : ℝ) ^ L) : ℝ) : ℂ) else 0 := rfl

/-- Full `N`-qubit unit quantum witness `|z_H⟩ = ⨂_{i < n} |φ_{H_i, 0}⟩` (depends only on `H`,
completely independent of `r`!). -/
@[expose] noncomputable def llpyWitnessState (n : ℕ) (H : llpyHashType n) :
    Qubits (llpyWordBits n) :=
  WithLp.toLp 2 fun e => ∏ i : Fin n, blockWitnessAmp (H i) (llpyBlockOfWord n e i)

theorem sum_norm_sq_blockWitnessAmp {L : ℕ} (h : (Fin L → Bool) → Bool) :
    ∑ x : Fin L → Bool, ‖blockWitnessAmp h x‖ ^ 2 = 1 := by
  unfold blockWitnessAmp
  split_ifs with hne
  · have hpos : (0 : ℝ) < ((blockPreimage h false).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos hne
    have hterm (x : Fin L → Bool) :
        ‖(if h x = false then
            (((Real.sqrt ((blockPreimage h false).card : ℝ))⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 =
          if x ∈ blockPreimage h false then (((blockPreimage h false).card : ℝ))⁻¹ else 0 := by
      by_cases hx : h x = false
      · have hmem : x ∈ blockPreimage h false := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [ite_eq_left hx, ite_eq_left hmem, Complex.norm_real,
          Real.norm_of_nonneg (by positivity),
          inv_pow, Real.sq_sqrt hpos.le]
      · have hnot : x ∉ blockPreimage h false := fun hm => hx (Finset.mem_filter.mp hm).2
        rw [ite_eq_right hx, ite_eq_right hnot, norm_zero, zero_pow two_ne_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · rw [Finset.sum_eq_single (fun _ : Fin L => false)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h0; exact absurd (Finset.mem_univ _) h0

theorem norm_llpyWitnessState (n : ℕ) (H : llpyHashType n) : ‖llpyWitnessState n H‖ = 1 := by
  have hsq : ‖llpyWitnessState n H‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [llpyWitnessState, WithLp.ofLp_toLp, norm_prod, ← Finset.prod_pow]
    rw [← Equiv.sum_comp (wordBlockEquiv n).symm]
    have hblk (f : Fin n → Fin (llpyBlockBits n) → Bool) (i : Fin n) :
        llpyBlockOfWord n ((wordBlockEquiv n).symm f) i = f i := by
      change wordBlockEquiv n ((wordBlockEquiv n).symm f) i = f i; simp
    simp_rw [hblk]
    rw [← Fintype.prod_sum (fun i x => ‖blockWitnessAmp (H i) x‖ ^ 2)]
    simp [sum_norm_sq_blockWitnessAmp]
  have hnn : 0 ≤ ‖llpyWitnessState n H‖ := norm_nonneg _
  nlinarith

/-- `negGroverAmp` preserves the `L²` norm on `Fin L → Bool`. -/
theorem sum_norm_sq_negGroverAmp {L : ℕ} (g : (Fin L → Bool) → ℂ) :
    ∑ x : Fin L → Bool, ‖negGroverAmp g x‖ ^ 2 = ∑ x : Fin L → Bool, ‖g x‖ ^ 2 := by
  set S : ℂ := ∑ v : Fin L → Bool, g v
  set c : ℝ := 2 / (2 : ℝ) ^ L
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hcard : (Fintype.card (Fin L → Bool) : ℝ) = (2 : ℝ) ^ L := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hterm (x : Fin L → Bool) :
      ‖negGroverAmp g x‖ ^ 2 = ‖g x‖ ^ 2 - 2 * c * (g x * star S).re + c ^ 2 * ‖S‖ ^ 2 := by
    have h1 : ‖g x - (c : ℂ) * S‖ ^ 2 =
        ((g x - (c : ℂ) * S) * star (g x - (c : ℂ) * S)).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ‖g x‖ ^ 2 = (g x * star (g x)).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h3 : ‖S‖ ^ 2 = (S * star S).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsym : (star (g x) * S).re = (g x * star S).re := by
      have := Complex.conj_re (g x * star S)
      simp only [map_mul, Complex.star_def, Complex.conj_conj] at this
      rw [← Complex.star_def] at this
      exact this
    simp only [negGroverAmp_apply]
    rw [show ((2 : ℝ) / (2 : ℝ) ^ L : ℂ) = (c : ℂ) by simp [c], h1, h2, h3]
    have h4 : ((c : ℂ) * S * star (g x)).re = c * (g x * star S).re := by
      rw [show (c : ℂ) * S * star (g x) = (c : ℂ) * (star (g x) * S) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsym]
    have h5 : (g x * ((c : ℂ) * star S)).re = c * (g x * star S).re := by
      rw [show g x * ((c : ℂ) * star S) = (c : ℂ) * (g x * star S) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h6 : ((c : ℂ) * S * ((c : ℂ) * star S)).re = c ^ 2 * (S * star S).re := by
      rw [show (c : ℂ) * S * ((c : ℂ) * star S) = ((c ^ 2 : ℝ) : ℂ) * (S * star S) by
          push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hexp : (g x - (c : ℂ) * S) * star (g x - (c : ℂ) * S) =
        g x * star (g x) - g x * ((c : ℂ) * star S) - (c : ℂ) * S * star (g x) +
          (c : ℂ) * S * ((c : ℂ) * star S) := by
      rw [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
    rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re, h4, h5, h6]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.sum_mul]
  have hSre : (S * star S).re = ‖S‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hSre, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hcancel : (2 : ℝ) ^ L * (c ^ 2 * ‖S‖ ^ 2) = 2 * c * ‖S‖ ^ 2 := by
    dsimp only [c]; field_simp [hc_pos.ne']
  linarith

/-- Elementary inequality `(1 - √a)^2 ≤ (1 - a)^2` for all `a ≥ 0`. -/
private theorem one_sub_sqrt_sq_le {a : ℝ} (ha : 0 ≤ a) :
    (1 - Real.sqrt a) ^ 2 ≤ (1 - a) ^ 2 := by
  have hs : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  nlinarith

/-- Single-block Grover approximation error: `‖(if b then -D_L else I) |φ_0⟩ - (-1)^b |Φ̃_b⟩‖² ≤
6 * (1 - 2 |S_0| / 2^L)²`. -/
theorem block_grover_err_le {L : ℕ} (h : (Fin L → Bool) → Bool) (b : Bool) :
    ∑ x : Fin L → Bool,
      ‖(if b then negGroverAmp (blockWitnessAmp h) else blockWitnessAmp h) x -
        (if b then (-1 : ℂ) else 1) * blockProxyAmp h b x‖ ^ 2 ≤
      6 * (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) ^ 2 := by
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  -- Step 1: `‖blockWitnessAmp h - blockProxyAmp h false‖² ≤ (1 - 2|S_0|/2^L)²`.
  have herr0 : ∑ x : Fin L → Bool, ‖blockWitnessAmp h x - blockProxyAmp h false x‖ ^ 2 ≤
      (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) ^ 2 := by
    unfold blockWitnessAmp blockProxyAmp
    split_ifs with hne
    · have hpos : (0 : ℝ) < ((blockPreimage h false).card : ℝ) := by
        exact_mod_cast Finset.Nonempty.card_pos hne
      have hterm (x : Fin L → Bool) :
          ‖(if h x = false then
              (((Real.sqrt ((blockPreimage h false).card : ℝ))⁻¹ : ℝ) : ℂ) else 0) -
            (if h x = false then ((Real.sqrt (2 / (2 : ℝ) ^ L) : ℝ) : ℂ) else 0)‖ ^ 2 =
          if x ∈ blockPreimage h false then
            ((Real.sqrt ((blockPreimage h false).card : ℝ))⁻¹ - Real.sqrt (2 / (2 : ℝ) ^ L)) ^ 2
          else 0 := by
        by_cases hx : h x = false
        · have hmem : x ∈ blockPreimage h false := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hmem, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · have hnot : x ∉ blockPreimage h false := fun hm => hx (Finset.mem_filter.mp hm).2
          rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hnot, sub_self, norm_zero,
            zero_pow two_ne_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      have hrew : ((blockPreimage h false).card : ℝ) *
            ((Real.sqrt ((blockPreimage h false).card : ℝ))⁻¹ - Real.sqrt (2 / (2 : ℝ) ^ L)) ^ 2 =
          (1 - Real.sqrt (2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L)) ^ 2 := by
        have hsqrt_ne : Real.sqrt ((blockPreimage h false).card : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr hpos).ne'
        have hmul : Real.sqrt ((blockPreimage h false).card : ℝ) * Real.sqrt (2 / (2 : ℝ) ^ L) =
            Real.sqrt (2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) := by
          rw [← Real.sqrt_mul hpos.le]; congr 1; ring
        calc ((blockPreimage h false).card : ℝ) *
              ((Real.sqrt ((blockPreimage h false).card : ℝ))⁻¹ - Real.sqrt (2 / (2 : ℝ) ^ L)) ^ 2
            = (Real.sqrt ((blockPreimage h false).card : ℝ) *
                ((Real.sqrt ((blockPreimage h false).card : ℝ))⁻¹ -
                  Real.sqrt (2 / (2 : ℝ) ^ L))) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hpos.le]
          _ = (1 - Real.sqrt (2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L)) ^ 2 := by
                rw [mul_sub, mul_inv_cancel₀ hsqrt_ne, hmul]
      rw [hrew]
      exact one_sub_sqrt_sq_le (by positivity)
    · have hempty : blockPreimage h false = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hcard0 : ((blockPreimage h false).card : ℝ) = 0 := by rw [hempty]; simp
      have hno (x : Fin L → Bool) : h x ≠ false := fun hx =>
        hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have hzero (x : Fin L → Bool) :
          (if h x = false then ((Real.sqrt (2 / (2 : ℝ) ^ L) : ℝ) : ℂ) else 0) = 0 :=
        ite_eq_right (hno x)
      simp only [hzero, sub_zero]
      rw [Finset.sum_eq_single (fun _ : Fin L => false)]
      · simp [hcard0]
      · intro x _ hx; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    nlinarith [sq_nonneg (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L)]
  · simp only [↓reduceIte, neg_mul, one_mul, sub_neg_eq_add]
    -- Split `negGroverAmp w + proxy_true = negGroverAmp (w - proxy_false) + (negGroverAmp
    -- proxy_false + proxy_true)`.
    have hdecomp (x : Fin L → Bool) :
        negGroverAmp (blockWitnessAmp h) x + blockProxyAmp h true x =
          negGroverAmp (fun y => blockWitnessAmp h y - blockProxyAmp h false y) x +
            (negGroverAmp (blockProxyAmp h false) x + blockProxyAmp h true x) := by
      simp only [negGroverAmp_apply]
      rw [Finset.sum_sub_distrib]
      ring
    have hsq_add (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have h1 := norm_add_le u v
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]
    have hproxy_err (x : Fin L → Bool) :
        negGroverAmp (blockProxyAmp h false) x + blockProxyAmp h true x =
          ((Real.sqrt (2 / (2 : ℝ) ^ L) *
            (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) : ℝ) : ℂ) := by
      simp only [negGroverAmp_apply]
      have hsum : ∑ v : Fin L → Bool, blockProxyAmp h false v =
          (((blockPreimage h false).card : ℝ) * Real.sqrt (2 / (2 : ℝ) ^ L) : ℂ) := by
        have h1 (v : Fin L → Bool) : blockProxyAmp h false v =
            if v ∈ blockPreimage h false then (Real.sqrt (2 / (2 : ℝ) ^ L) : ℂ) else 0 := by
          unfold blockProxyAmp; by_cases hv : h v = false
          · simp [hv, blockPreimage]
          · simp [hv, blockPreimage]
        simp_rw [h1]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        push_cast; rfl
      have hadd : blockProxyAmp h false x + blockProxyAmp h true x =
          (Real.sqrt (2 / (2 : ℝ) ^ L) : ℂ) := by
        unfold blockProxyAmp; cases h x <;> simp
      rw [hsum]
      have : blockProxyAmp h false x - ((2 : ℝ) / (2 : ℝ) ^ L : ℂ) *
            (((blockPreimage h false).card : ℝ) * Real.sqrt (2 / (2 : ℝ) ^ L) : ℂ) +
          blockProxyAmp h true x =
          (blockProxyAmp h false x + blockProxyAmp h true x) -
            ((2 : ℝ) / (2 : ℝ) ^ L : ℂ) *
            (((blockPreimage h false).card : ℝ) * Real.sqrt (2 / (2 : ℝ) ^ L) : ℂ) := by ring
      rw [this, hadd]
      push_cast; ring
    have hpart2 : ∑ x : Fin L → Bool,
        ‖negGroverAmp (blockProxyAmp h false) x + blockProxyAmp h true x‖ ^ 2 =
        2 * (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) ^ 2 := by
      simp_rw [hproxy_err, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 / (2 : ℝ) ^ L)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Fin L → Bool) : ℝ) = (2 : ℝ) ^ L := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcard]; field_simp [h2L.ne']
    calc ∑ x : Fin L → Bool, ‖negGroverAmp (blockWitnessAmp h) x + blockProxyAmp h true x‖ ^ 2
        ≤ ∑ x : Fin L → Bool,
            (2 * ‖negGroverAmp (fun y => blockWitnessAmp h y - blockProxyAmp h false y) x‖ ^ 2 +
              2 * ‖negGroverAmp (blockProxyAmp h false) x + blockProxyAmp h true x‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => by rw [hdecomp x]; exact hsq_add _ _
      _ = 2 * (∑ x, ‖negGroverAmp (fun y => blockWitnessAmp h y - blockProxyAmp h false y) x‖ ^ 2) +
            2 * (∑ x, ‖negGroverAmp (blockProxyAmp h false) x + blockProxyAmp h true x‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (∑ x, ‖blockWitnessAmp h x - blockProxyAmp h false x‖ ^ 2) +
            2 * (2 * (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) ^ 2) := by
          rw [sum_norm_sq_negGroverAmp, hpart2]
      _ ≤ 6 * (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) ^ 2 := by linarith

/-- Positivity and cardinality identities for single-block inputs and truth tables. -/
private theorem card_block_and_hash_pos (L : ℕ) :
    (0 : ℝ) < (2 : ℝ) ^ L ∧
      (Fintype.card (Fin L → Bool) : ℝ) = (2 : ℝ) ^ L ∧
      (0 : ℝ) < (Fintype.card ((Fin L → Bool) → Bool) : ℝ) :=
  ⟨by positivity, by simp [Fintype.card_bool, Fintype.card_fin], by exact_mod_cast Fintype.card_pos⟩

/-- Exact single-block Rademacher second moment:
`𝔼_{h}[(1 - 2 |S_0| / 2^L)²] = (2^L)⁻¹`. -/
theorem avg_balance_sq_eq (L : ℕ) :
    (∑ h : (Fin L → Bool) → Bool,
        (1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L) ^ 2) /
      (Fintype.card ((Fin L → Bool) → Bool) : ℝ) = ((2 : ℝ) ^ L)⁻¹ := by
  obtain ⟨h2L, hcardB, hcardH⟩ := card_block_and_hash_pos L
  have hrew (h : (Fin L → Bool) → Bool) :
      1 - 2 * ((blockPreimage h false).card : ℝ) / (2 : ℝ) ^ L =
        ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, (if h x then (1 : ℝ) else -1) := by
    have hsum : (∑ x : Fin L → Bool, (if h x then (1 : ℝ) else -1)) =
        (2 : ℝ) ^ L - 2 * ((blockPreimage h false).card : ℝ) := by
      have h1 (x : Fin L → Bool) :
          (if h x then (1 : ℝ) else -1) = 1 - (if x ∈ blockPreimage h false then 2 else 0) := by
        cases hx : h x <;> simp [blockPreimage, hx]; norm_num
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardB,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_comm _ (2 : ℝ)]
    rw [hsum]; field_simp [h2L.ne']
  have hpair (x y : Fin L → Bool) :
      (∑ h : (Fin L → Bool) → Bool,
          (if h x then (1 : ℝ) else -1) * (if h y then (1 : ℝ) else -1)) /
        (Fintype.card ((Fin L → Bool) → Bool) : ℝ) = if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · subst hxy
      have h1 : ∀ h : (Fin L → Bool) → Bool,
          (if h x then (1 : ℝ) else -1) * (if h x then (1 : ℝ) else -1) = 1 := fun h => by
        cases h x <;> norm_num
      simp_rw [h1]
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        div_self hcardH.ne']
    · rw [ite_eq_right hxy]
      -- Flip `h x` via involution `h ↦ update h x (!h x)`!
      let flip (h : (Fin L → Bool) → Bool) : (Fin L → Bool) → Bool := Function.update h x (!h x)
      have hsum_neg : (∑ h : (Fin L → Bool) → Bool,
            (if h x then (1 : ℝ) else -1) * (if h y then (1 : ℝ) else -1)) =
          -(∑ h : (Fin L → Bool) → Bool,
            (if h x then (1 : ℝ) else -1) * (if h y then (1 : ℝ) else -1)) := by
        have hbij : (∑ h : (Fin L → Bool) → Bool,
              (if h x then (1 : ℝ) else -1) * (if h y then (1 : ℝ) else -1)) =
            ∑ h : (Fin L → Bool) → Bool,
              (if flip h x then (1 : ℝ) else -1) * (if flip h y then (1 : ℝ) else -1) :=
          (Finset.sum_bij (fun h _ => flip h) (fun _ _ => Finset.mem_univ _)
            (fun h₁ _ h₂ _ heq => by
              funext z; by_cases hz : z = x
              · rw [hz]; have := congrFun heq x; simpa [flip] using this
              · have := congrFun heq z; simpa [flip, hz] using this)
            (fun h _ => ⟨flip h, Finset.mem_univ _, by
              funext z; by_cases hz : z = x <;> simp [flip, hz]⟩)
            (fun _ _ => rfl)).symm
        conv_lhs => rw [hbij]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [flip, Function.update_self, Function.update_of_ne (Ne.symm hxy)]
        cases h x <;> cases h y <;> norm_num
      have h0 : (∑ h : (Fin L → Bool) → Bool,
          (if h x then (1 : ℝ) else -1) * (if h y then (1 : ℝ) else -1)) = 0 := by linarith
      rw [h0, zero_div]
  simp_rw [hrew, mul_pow, sq (∑ x, _), Finset.sum_mul, Finset.mul_sum, ← Finset.mul_sum,
    mul_div_assoc]
  rw [Finset.sum_comm]
  have hswap : (∑ x : Fin L → Bool, ∑ h : (Fin L → Bool) → Bool,
        (if h x then (1 : ℝ) else -1) * ∑ y : Fin L → Bool, (if h y then (1 : ℝ) else -1)) =
      ∑ x : Fin L → Bool, ∑ y : Fin L → Bool, ∑ h : (Fin L → Bool) → Bool,
        (if h x then (1 : ℝ) else -1) * (if h y then (1 : ℝ) else -1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_div]
  have hdiv (x : Fin L → Bool) :
      (∑ y : Fin L → Bool, ∑ h : (Fin L → Bool) → Bool,
          (if h x then (1 : ℝ) else -1) * (if h y then (1 : ℝ) else -1)) /
        (Fintype.card ((Fin L → Bool) → Bool) : ℝ) =
      ∑ y : Fin L → Bool, if x = y then (1 : ℝ) else 0 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => hpair x y
  simp_rw [hdiv]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hcardB]
  field_simp [h2L.ne']

/-- Exact single-block expected squared norm of the unnormalized proxy:
`𝔼_h[‖|Φ̃_{h, b}⟩‖²] = 1`. -/
theorem avg_norm_sq_blockProxyAmp (L : ℕ) (b : Bool) :
    (∑ h : (Fin L → Bool) → Bool, ∑ x : Fin L → Bool, ‖blockProxyAmp h b x‖ ^ 2) /
      (Fintype.card ((Fin L → Bool) → Bool) : ℝ) = 1 := by
  obtain ⟨h2L, hcardB, hcardH⟩ := card_block_and_hash_pos L
  have hterm (h : (Fin L → Bool) → Bool) (x : Fin L → Bool) :
      ‖blockProxyAmp h b x‖ ^ 2 = if h x = b then 2 / (2 : ℝ) ^ L else 0 := by
    unfold blockProxyAmp; split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.sum_div]
  have hper_x (x : Fin L → Bool) :
      (∑ h : (Fin L → Bool) → Bool, if h x = b then 2 / (2 : ℝ) ^ L else 0) /
        (Fintype.card ((Fin L → Bool) → Bool) : ℝ) = ((2 : ℝ) ^ L)⁻¹ := by
    -- Bijection `h ↦ update h x (!h x)` shows half of all `h` have `h x = b`!
    let flip (h : (Fin L → Bool) → Bool) : (Fin L → Bool) → Bool := Function.update h x (!h x)
    have hhalf : (∑ h : (Fin L → Bool) → Bool, if h x = b then (1 : ℝ) else 0) =
        (∑ h : (Fin L → Bool) → Bool, if h x = !b then (1 : ℝ) else 0) :=
      Finset.sum_bij (fun h _ => flip h) (fun _ _ => Finset.mem_univ _)
        (fun h₁ _ h₂ _ heq => by
          funext z; by_cases hz : z = x
          · rw [hz]; have := congrFun heq x; simpa [flip] using this
          · have := congrFun heq z; simpa [flip, hz] using this)
        (fun h _ => ⟨flip h, Finset.mem_univ _, by funext z; by_cases hz : z =
          x <;> simp [flip, hz]⟩)
        (fun h _ => by simp only [flip, Function.update_self]; cases h x <;> cases b <;> simp)
    have hsum : (∑ h : (Fin L → Bool) → Bool, if h x = b then (1 : ℝ) else 0) +
        (∑ h : (Fin L → Bool) → Bool, if h x = !b then (1 : ℝ) else 0) =
        (Fintype.card ((Fin L → Bool) → Bool) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 (h : (Fin L → Bool) → Bool) :
          (if h x = b then (1 : ℝ) else 0) + (if h x = !b then (1 : ℝ) else 0) = 1 := by
        cases h x <;> cases b <;> norm_num
      simp_rw [h1]; simp
    have hcnt : (∑ h : (Fin L → Bool) → Bool, if h x = b then (1 : ℝ) else 0) =
        (Fintype.card ((Fin L → Bool) → Bool) : ℝ) / 2 := by linarith
    have hscale : (∑ h : (Fin L → Bool) → Bool, if h x = b then 2 / (2 : ℝ) ^ L else 0) =
        (2 / (2 : ℝ) ^ L) * ∑ h : (Fin L → Bool) → Bool, if h x = b then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    rw [hscale, hcnt]; field_simp [hcardH.ne', h2L.ne']
  simp_rw [hper_x]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardB, mul_inv_cancel₀ h2L.ne']

/-! ### 2. Exact `L²(H)` Pairwise Fourier Orthogonality and Bad-Set Measure Bound -/

/-- Single-block Walsh–Fourier coefficient of the unnormalized proxy `|Φ̃_{h, b}⟩`. -/
@[expose] noncomputable def blockFourierAmp {L : ℕ} (h : (Fin L → Bool) → Bool) (b : Bool)
    (a : Fin L → Bool) : ℝ :=
  (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹ *
    ∑ x : Fin L → Bool, (if h x = b then (1 : ℝ) else 0) * (2 : ℝ) *
      (if (bitDot x a) % 2 = 0 then (1 : ℝ) else -1)

/-- Single-block expected Fourier probability weight `q_0 = 1/2 + 1/(2·2^L)`, `q_≠0 = 1/(2·2^L)`. -/
@[expose] noncomputable def blockFourierProb (L : ℕ) (a : Fin L → Bool) : ℝ :=
  if a = fun _ => false then 1 / 2 + (2 * (2 : ℝ) ^ L)⁻¹ else (2 * (2 : ℝ) ^ L)⁻¹

private theorem blockFourierProb_nonneg (L : ℕ) (a : Fin L → Bool) : 0 ≤ blockFourierProb L a := by
  unfold blockFourierProb; split_ifs <;> positivity

private theorem sum_blockFourierProb (L : ℕ) :
    ∑ a : Fin L → Bool, blockFourierProb L a = 1 := by
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hcard : (Fintype.card (Fin L → Bool) : ℝ) = (2 : ℝ) ^ L := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have h1 (a : Fin L → Bool) : blockFourierProb L a =
      (if a = fun _ => false then (1 / 2 : ℝ) else 0) + (2 * (2 : ℝ) ^ L)⁻¹ := by
    unfold blockFourierProb; split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [h2L.ne']; ring

/-- Connection between `blockFourierAmp` and complex Walsh–Hadamard transform of `blockProxyAmp`. -/
theorem blockFourierAmp_eq_hadamard {L : ℕ} (h : (Fin L → Bool) → Bool) (b : Bool)
    (a : Fin L → Bool) :
    (blockFourierAmp h b a : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L *
        ∑ x : Fin L → Bool, blockProxyAmp h b x * (-1 : ℂ) ^ bitDot x a := by
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hsign (x : Fin L → Bool) :
      (-1 : ℂ) ^ bitDot x a = ((if bitDot x a % 2 = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
    rcases Nat.even_or_odd (bitDot x a) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show (k + k) % 2 = 0 by omega, ite_eq_left rfl, ← two_mul, pow_mul]; norm_num
    · rw [hk, show (2 * k + 1) % 2 = 1 by omega, ite_eq_right (by omega : 1 ≠ 0), pow_add,
        pow_mul]; norm_num
  have hpow : ((Real.sqrt 2)⁻¹ : ℝ) ^ L * Real.sqrt (2 / (2 : ℝ) ^ L) =
      Real.sqrt 2 * ((2 : ℝ) ^ L)⁻¹ := by
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ L) = (Real.sqrt 2) ^ L := by
      have hsq : (2 : ℝ) ^ L = ((Real.sqrt 2) ^ L) ^ 2 := by
        rw [← pow_mul, mul_comm L 2, pow_mul, Real.sq_sqrt (by norm_num)]
      exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr hsq
    have h1 : ((Real.sqrt 2)⁻¹ : ℝ) ^ L = (Real.sqrt ((2 : ℝ) ^ L))⁻¹ := by
      rw [inv_pow, hsqrt_pow]
    rw [h1, Real.sqrt_div (by norm_num)]
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Real.sqrt ((2 : ℝ) ^ L))⁻¹, mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h2L.le]
  have h2s : (Real.sqrt 2)⁻¹ * (2 : ℝ) = Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]; exact (Real.sq_sqrt (by norm_num)).symm
  have hreal : blockFourierAmp h b a =
      ((Real.sqrt 2)⁻¹ : ℝ) ^ L *
        ∑ x : Fin L → Bool, (if h x = b then Real.sqrt (2 / (2 : ℝ) ^ L) else 0) *
          (if bitDot x a % 2 = 0 then (1 : ℝ) else -1) := by
    unfold blockFourierAmp
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : h x = b
    · rw [ite_eq_left hx, ite_eq_left hx]
      conv_rhs => rw [← mul_assoc, hpow]
      calc (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹ *
              (1 * 2 * (if bitDot x a % 2 = 0 then (1 : ℝ) else -1))
          = ((Real.sqrt 2)⁻¹ * 2) * ((2 : ℝ) ^ L)⁻¹ *
              (if bitDot x a % 2 = 0 then (1 : ℝ) else -1) := by ring
        _ = Real.sqrt 2 * ((2 : ℝ) ^ L)⁻¹ *
              (if bitDot x a % 2 = 0 then (1 : ℝ) else -1) := by rw [h2s]
    · rw [ite_eq_right hx, ite_eq_right hx]; ring
  rw [hreal]; push_cast
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [hsign x]; unfold blockProxyAmp
  by_cases hx : h x = b
  · rw [ite_eq_left hx, ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right hx]; simp

/-- **Exact single-block `L²(h)` Fourier orthogonality**:
`𝔼_h[β(h, b, a) · β(h, b, a')] = if a = a' then blockFourierProb L a else 0`! -/
theorem avg_blockFourierAmp_mul (L : ℕ) (b : Bool) (a a' : Fin L → Bool) :
    (∑ h : (Fin L → Bool) → Bool, blockFourierAmp h b a * blockFourierAmp h b a') /
      (Fintype.card ((Fin L → Bool) → Bool) : ℝ) =
      if a = a' then blockFourierProb L a else 0 := by
  obtain ⟨h2L, hcardB, hcardH⟩ := card_block_and_hash_pos L
  -- Rewrite `2 * 1_{h x = b} = 1 + s(h x)` where `s(h x) = if h x = b then 1 else -1`.
  let s (h : (Fin L → Bool) → Bool) (x : Fin L → Bool) : ℝ := if h x = b then 1 else -1
  let χ (x c : Fin L → Bool) : ℝ := if bitDot x c % 2 = 0 then 1 else -1
  have hsum_χ (c : Fin L → Bool) : ∑ x : Fin L → Bool, χ x c =
      if c = fun _ => false then (2 : ℝ) ^ L else 0 := by
    have hC : ((∑ x : Fin L → Bool, χ x c : ℝ) : ℂ) =
        ∑ x : Fin L → Bool, (-1 : ℂ) ^ bitDot x c := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [χ]
      rcases Nat.even_or_odd (bitDot x c) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show (k + k) % 2 = 0 by omega, ite_eq_left rfl, ← two_mul, pow_mul]; norm_num
      · rw [hk, show (2 * k + 1) % 2 = 1 by omega, ite_eq_right (by omega : 1 ≠ 0), pow_add,
          pow_mul]; norm_num
    have hfact : ∑ x : Fin L → Bool, (-1 : ℂ) ^ bitDot x c =
        if c = fun _ => false then ((2 : ℝ) ^ L : ℂ) else 0 := by
      simp_rw [neg_one_pow_bitDot_eq_prod]
      rw [← Fintype.prod_sum fun k bit => if bit && c k then (-1 : ℂ) else 1]
      by_cases hc : c = fun _ => false
      · subst hc; simp
      · rw [ite_eq_right hc]
        have hex : ∃ k : Fin L, c k = true := by
          by_contra hall; push Not at hall
          exact hc (funext fun k => Bool.eq_false_iff.mpr (hall k))
        obtain ⟨k₀, hk₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
    have hEq : ((∑ x : Fin L → Bool, χ x c : ℝ) : ℂ) =
        ((if c = fun _ => false then (2 : ℝ) ^ L else 0 : ℝ) : ℂ) := by
      rw [hC, hfact]; split_ifs <;> simp
    exact_mod_cast hEq
  have hχ_mul (x : Fin L → Bool) : χ x a * χ x a' = χ x (fun k => a k ^^ a' k) := by
    have hC : ((χ x a * χ x a' : ℝ) : ℂ) = ((χ x (fun k => a k ^^ a' k) : ℝ) : ℂ) := by
      have h1 (c : Fin L → Bool) : (χ x c : ℂ) = (-1 : ℂ) ^ bitDot x c := by
        dsimp only [χ]
        rcases Nat.even_or_odd (bitDot x c) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, show (k + k) % 2 = 0 by omega, ite_eq_left rfl, ← two_mul, pow_mul]; norm_num
        · rw [hk, show (2 * k + 1) % 2 = 1 by omega, ite_eq_right (by omega : 1 ≠ 0), pow_add,
            pow_mul]; norm_num
      push_cast; rw [h1, h1, h1, neg_one_pow_bitDot_eq_prod, neg_one_pow_bitDot_eq_prod,
        neg_one_pow_bitDot_eq_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      cases x k <;> cases a k <;> cases a' k <;> norm_num
    exact_mod_cast hC
  -- Rademacher first and second moments for `s h x`.
  have hs_zero (x : Fin L → Bool) : ∑ h : (Fin L → Bool) → Bool, s h x = 0 := by
    let flip (h : (Fin L → Bool) → Bool) : (Fin L → Bool) → Bool := Function.update h x (!h x)
    have hneg : ∑ h : (Fin L → Bool) → Bool, s h x = -(∑ h : (Fin L → Bool) → Bool, s h x) := by
      have hbij : ∑ h : (Fin L → Bool) → Bool, s h x = ∑ h : (Fin L → Bool) → Bool, s (flip h) x :=
        (Finset.sum_bij (fun h _ => flip h) (fun _ _ => Finset.mem_univ _)
          (fun h₁ _ h₂ _ heq => by
            funext z; by_cases hz : z = x
            · rw [hz]; have := congrFun heq x; simpa [flip] using this
            · have := congrFun heq z; simpa [flip, hz] using this)
          (fun h _ => ⟨flip h, Finset.mem_univ _, by funext z; by_cases hz : z =
            x <;> simp [flip, hz]⟩)
          (fun _ _ => rfl)).symm
      conv_lhs => rw [hbij]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [s, flip, Function.update_self]; cases h x <;> cases b <;> norm_num
    linarith
  have hs_pair (x y : Fin L → Bool) :
      (∑ h : (Fin L → Bool) → Bool, s h x * s h y) / (Fintype.card ((Fin L → Bool) → Bool) : ℝ) =
        if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · subst hxy
      have h1 : ∀ h, s h x * s h x = 1 := fun h => by simp only [s]; split_ifs <;> norm_num
      simp_rw [h1]
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        div_self hcardH.ne']
    · rw [ite_eq_right hxy]
      let flip (h : (Fin L → Bool) → Bool) : (Fin L → Bool) → Bool := Function.update h x (!h x)
      have hneg : ∑ h, s h x * s h y = -(∑ h, s h x * s h y) := by
        have hbij : ∑ h, s h x * s h y = ∑ h, s (flip h) x * s (flip h) y :=
          (Finset.sum_bij (fun h _ => flip h) (fun _ _ => Finset.mem_univ _)
            (fun h₁ _ h₂ _ heq => by
              funext z; by_cases hz : z = x
              · rw [hz]; have := congrFun heq x; simpa [flip] using this
              · have := congrFun heq z; simpa [flip, hz] using this)
            (fun h _ => ⟨flip h, Finset.mem_univ _, by funext z; by_cases hz : z =
              x <;> simp [flip, hz]⟩)
            (fun _ _ => rfl)).symm
        conv_lhs => rw [hbij]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [s, flip, Function.update_self, Function.update_of_ne (Ne.symm hxy)]
        cases h x <;> cases h y <;> cases b <;> norm_num
      have h0 : ∑ h : (Fin L → Bool) → Bool, s h x * s h y = 0 := by linarith
      rw [h0, zero_div]
  -- Rewrite `blockFourierAmp h b c = (Real.sqrt 2)⁻¹ * (2^L)⁻¹ * ∑ x, (1 + s h x) * χ x c`.
  have hrew (h : (Fin L → Bool) → Bool) (c : Fin L → Bool) :
      blockFourierAmp h b c =
        (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, (1 + s h x) * χ x c := by
    unfold blockFourierAmp; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [s, χ]; split_ifs <;> ring
  -- Expand the product and average over `h`!
  have hprod (h : (Fin L → Bool) → Bool) :
      blockFourierAmp h b a * blockFourierAmp h b a' =
        (2 * ((2 : ℝ) ^ L) ^ 2)⁻¹ *
          ∑ x : Fin L → Bool, ∑ y : Fin L → Bool, (1 + s h x) * (1 + s h y) * (χ x a * χ y a') := by
    rw [hrew h a, hrew h a']
    have hcoeff : ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹) * ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹) =
        (2 * ((2 : ℝ) ^ L) ^ 2)⁻¹ := by
      have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      calc ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹) * ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹)
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ L)⁻¹) := by ring
        _ = (2 : ℝ)⁻¹ * (((2 : ℝ) ^ L) ^ 2)⁻¹ := by rw [hs2, ← mul_inv, sq]
        _ = (2 * ((2 : ℝ) ^ L) ^ 2)⁻¹ := by rw [mul_inv]
    rw [show (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹ * (∑ x, (1 + s h x) * χ x a) *
          ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹ * (∑ y, (1 + s h y) * χ y a')) =
        (((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹) * ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ L)⁻¹)) *
          ((∑ x, (1 + s h x) * χ x a) * (∑ y, (1 + s h y) * χ y a')) by ring,
      hcoeff, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hprod, ← Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_comm]
  have hswap : (∑ x : Fin L → Bool, ∑ h : (Fin L → Bool) → Bool, ∑ y : Fin L → Bool,
        (1 + s h x) * (1 + s h y) * (χ x a * χ y a')) =
      ∑ x : Fin L → Bool, ∑ y : Fin L → Bool,
        (∑ h : (Fin L → Bool) → Bool, (1 + s h x) * (1 + s h y)) * (χ x a * χ y a') := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
  rw [hswap, Finset.sum_div]
  simp_rw [Finset.sum_div, mul_div_right_comm]
  have havg_pair (x y : Fin L → Bool) :
      (∑ h : (Fin L → Bool) → Bool, (1 + s h x) * (1 + s h y)) /
        (Fintype.card ((Fin L → Bool) → Bool) : ℝ) = 1 + (if x = y then 1 else 0) := by
    have hexp : ∀ h, (1 + s h x) * (1 + s h y) = 1 + s h x + s h y + s h x * s h y :=
      fun _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hs_zero x,
      hs_zero y, add_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      add_div, div_self hcardH.ne', hs_pair x y]
  simp_rw [havg_pair, add_mul, one_mul, Finset.sum_add_distrib]
  have hpart1 : (∑ x : Fin L → Bool, ∑ y : Fin L → Bool, χ x a * χ y a') =
      (if a = fun _ => false then (2 : ℝ) ^ L else 0) *
      (if a' = fun _ => false then (2 : ℝ) ^ L else 0) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_χ]
  have hpart2 : (∑ x : Fin L → Bool, ∑ y : Fin L →
    Bool, (if x = y then (1 : ℝ) else 0) * (χ x a * χ y a')) =
      if a = a' then (2 : ℝ) ^ L else 0 := by
    have hinner (x : Fin L → Bool) :
        (∑ y : Fin L → Bool, (if x = y then (1 : ℝ) else 0) * (χ x a * χ y a')) =
          χ x (fun k => a k ^^ a' k) := by
      rw [Finset.sum_eq_single x]
      · simp [hχ_mul x]
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, hsum_χ]
    have hiff : (fun k => a k ^^ a' k) = (fun _ => false) ↔ a = a' := by
      constructor
      · intro h; funext k; have := congrFun h k; simpa using this
      · intro h; subst h; funext k; simp
    by_cases haa' : a = a'
    · rw [ite_eq_left (hiff.mpr haa'), ite_eq_left haa']
    · rw [ite_eq_right (mt hiff.mp haa'), ite_eq_right haa']
  rw [hpart1, hpart2]
  by_cases haa' : a = a'
  · subst haa'
    rw [ite_eq_left rfl, ite_eq_left rfl]
    unfold blockFourierProb
    by_cases ha0 : a = fun _ => false
    · rw [ite_eq_left ha0, ite_eq_left ha0]; field_simp [h2L.ne']
    · rw [ite_eq_right ha0, ite_eq_right ha0]; field_simp [h2L.ne']; ring
  · rw [ite_eq_right haa', ite_eq_right haa', add_zero]
    by_cases ha0 : a = fun _ => false
    · have ha'0 : a' ≠ fun _ => false := fun h => haa' (ha0.trans h.symm)
      simp [ha0, ha'0]
    · simp [ha0]

/-- Union bound for nonnegative real sums over two finsets. -/
private theorem sum_union_le_add {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-- Union bound for nonnegative real sums over a finite `biUnion`. -/
private theorem sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_add hf).trans (add_le_add le_rfl ih)

/-- Bound on the expected Fourier mass inside `llpyBadSet n` for `n ≥ 100`:
`∑_{e ∈ llpyBadSet n} ∏_i blockFourierProb L (block e i) ≤ exp(-n / 1250) + (1/2)^n`. -/
theorem sum_badSet_fourierProb_le {n : ℕ} (hn : 100 ≤ n) :
    ∑ e ∈ llpyBadSet n, ∏ i : Fin n, blockFourierProb (llpyBlockBits n) (llpyBlockOfWord n e i) ≤
      Real.exp (-(n : ℝ) / 1250) + ((2 : ℝ)⁻¹) ^ n := by
  classical
  set L := llpyBlockBits n
  have hn1 : 1 ≤ n := by omega
  have hL_ge : 96 ≤ L := by
    have ht := eight_le_llpyT n; have hm := llpyM_ge n
    unfold L; simp only [llpyBlockBits_eq]; nlinarith
  let B1 : Finset (Fin (llpyWordBits n) → Bool) :=
    Finset.univ.filter fun e =>
      13 * n ≤ 25 * (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n e i ≠
        fun _ => false).card
  let B2 : Finset (Fin (llpyWordBits n) → Bool) :=
    Finset.univ.filter fun e =>
      ∃ c' : Fin (llpyWordBits n) → ZMod 2, c' ∈ dualBitCode n ∧ c' ≠ 0 ∧
        25 * (Finset.univ.filter fun i : Fin n =>
          llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card < 13 * n
  have hsub : llpyBadSet n ⊆ B1 ∪ B2 := by
    intro e he
    simp only [mem_llpyBadSet_iff, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
      at he ⊢
    exact he
  -- Part 1: Chernoff upper bound on `B1` via `Prelims.chernoff_upper_pmf`!
  have hB1 : ∑ e ∈ B1, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) ≤
      Real.exp (-(n : ℝ) / 1250) := by
    let qPMF : PMF (Fin L → Bool) :=
      PMF.ofFintype (fun a => ENNReal.ofReal (blockFourierProb L a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => blockFourierProb_nonneg L a),
          sum_blockFourierProb, ENNReal.ofReal_one])
    let pPi : ∀ _ : Fin n, PMF (Fin L → Bool) := fun _ => qPMF
    let X : ∀ _ : Fin n, (Fin L → Bool) → ℝ := fun _ a => if a = fun _ => false then 0 else 1
    have hX_mem : ∀ (i : Fin n) (a : Fin L → Bool), a ∈ (pPi i).support → X i a ∈ Set.Icc 0 1 :=
      fun _ a _ => by dsimp only [X]; split_ifs <;> constructor <;> norm_num
    have hch := chernoff_upper_pmf pPi X hX_mem (t := (n : ℝ) / 50) (by positivity)
    have hmean_i (i : Fin n) : ∑ a : Fin L → Bool, (qPMF a).toReal * X i a =
        1 / 2 - (2 * (2 : ℝ) ^ L)⁻¹ := by
      have hterm (a : Fin L → Bool) : (qPMF a).toReal * X i a =
          blockFourierProb L a - (if a = fun _ => false then blockFourierProb L a else 0) := by
        have htr : (qPMF a).toReal = blockFourierProb L a :=
          ENNReal.toReal_ofReal (blockFourierProb_nonneg L a)
        rw [htr]; dsimp only [X]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, sum_blockFourierProb, Finset.sum_ite_eq' Finset.univ]
      simp only [Finset.mem_univ, ↓reduceIte, blockFourierProb]
      ring
    have hmean_le : (∑ i : Fin n, ∑ a : Fin L → Bool, (pPi i a).toReal * X i a) + (n : ℝ) / 50 ≤
        13 * (n : ℝ) / 25 := by
      simp_rw [show ∀ i, pPi i = qPMF from fun _ => rfl, hmean_i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (0 : ℝ) ≤ (2 * (2 : ℝ) ^ L)⁻¹ := by positivity
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hpi_toReal (ω : Fin n → Fin L → Bool) :
        (Cslib.Probability.PMF.pi pPi ω).toReal = ∏ i : Fin n, blockFourierProb L (ω i) := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact ENNReal.toReal_ofReal (blockFourierProb_nonneg L (ω i))
    have hset_eq : (∑ e ∈ B1, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)) =
        ((Cslib.Probability.PMF.pi pPi).toOuterMeasure
          {ω : Fin n → Fin L → Bool |
            13 * n ≤ 25 * (Finset.univ.filter fun i : Fin n => ω i ≠
              fun _ => false).card}).toReal := by
      rw [PMF.toOuterMeasure_apply_fintype]
      simp only [Set.indicator, Set.mem_ofPred_eq]
      rw [ENNReal.toReal_sum (fun _ _ => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, hpi_toReal]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => wordBlockEquiv n e)
        (fun e he => by
          rw [Finset.mem_filter] at he ⊢
          exact ⟨Finset.mem_univ _, he.2⟩)
        (fun _ _ _ _ h => (wordBlockEquiv n).injective h)
        (fun ω hω => ⟨(wordBlockEquiv n).symm ω, by
          rw [Finset.mem_filter] at hω ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hblk : ∀ i, llpyBlockOfWord n ((wordBlockEquiv n).symm ω) i = ω i := fun i => by
            change wordBlockEquiv n ((wordBlockEquiv n).symm ω) i = ω i; simp
          simpa [hblk] using hω.2, (wordBlockEquiv n).apply_symm_apply ω⟩)
        (fun _ _ => rfl)
    have hsub_ev : {ω : Fin n → Fin L → Bool |
          13 * n ≤ 25 * (Finset.univ.filter fun i : Fin n => ω i ≠ fun _ => false).card} ⊆
        {ω : Fin n → Fin L → Bool |
          (∑ i, ∑ a, (pPi i a).toReal * X i a) + (n : ℝ) / 50 ≤ ∑ i, X i (ω i)} := by
      intro ω hω
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      have hXsum : (∑ i : Fin n, X i (ω i)) =
          ((Finset.univ.filter fun i : Fin n => ω i ≠ fun _ => false).card : ℝ) := by
        dsimp only [X]
        rw [← Finset.sum_filter_ne_zero]
        have hfilt : (Finset.univ.filter fun i : Fin n =>
            (if ω i = fun _ => false then (0 : ℝ) else 1) ≠ 0) =
            Finset.univ.filter fun i : Fin n => ω i ≠ fun _ => false := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          split_ifs with h <;> simp [h]
        rw [hfilt]
        have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ω i ≠ fun _ => false),
            (if ω i = fun _ => false then (0 : ℝ) else 1) = 1 := fun i hi => by
          rw [ite_eq_right (Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hreal : 13 * (n : ℝ) ≤
        25 * ((Finset.univ.filter fun i : Fin n => ω i ≠ fun _ => false).card : ℝ) := by
        exact_mod_cast hω
      linarith
    rw [hset_eq]
    have hne_top : (Cslib.Probability.PMF.pi pPi).toOuterMeasure
        {ω : Fin n → Fin L → Bool |
          (∑ i, ∑ a, (pPi i a).toReal * X i a) + (n : ℝ) / 50 ≤ ∑ i, X i (ω i)} ≠ ⊤ := by
      let ev : Set (Fin n → Fin L → Bool) :=
        {ω | (∑ i, ∑ a, (pPi i a).toReal * X i a) + (n : ℝ) / 50 ≤ ∑ i, X i (ω i)}
      change (Cslib.Probability.PMF.pi pPi).toOuterMeasure ev ≠ ⊤
      rw [PMF.toOuterMeasure_apply_fintype]
      exact ENNReal.sum_ne_top.mpr fun ω _ => by
        by_cases h : ω ∈ ev
        · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top _ _
        · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top
    have hmono := ENNReal.toReal_mono hne_top
      ((Cslib.Probability.PMF.pi pPi).toOuterMeasure.mono hsub_ev)
    refine hmono.trans (hch.trans_eq ?_)
    congr 1
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hnne]; ring
  -- Part 2: union bound over all `c' ∈ dualBitCode n \ {0}` using `dualBitCode_blockWeight_ge`!
  have hB2 : ∑ e ∈ B2, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) ≤
      ((2 : ℝ)⁻¹) ^ n := by
    let Dnz : Finset (Fin (llpyWordBits n) → ZMod 2) :=
      Finset.univ.filter fun c' => c' ∈ dualBitCode n ∧ c' ≠ 0
    have hper_c (c' : Fin (llpyWordBits n) → ZMod 2) (hc' : c' ∈ Dnz) :
        (∑ e ∈ Finset.univ.filter (fun e : Fin (llpyWordBits n) → Bool =>
            25 * (Finset.univ.filter fun i : Fin n =>
              llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card < 13 * n),
          ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)) ≤
        ((2 : ℝ) ^ n) * (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25) := by
      have hc_mem := (Finset.mem_filter.mp hc').2.1
      have hc_ne := (Finset.mem_filter.mp hc').2.2
      have hwt := dualBitCode_blockWeight_ge hn1 hc_mem hc_ne
      let Inz : Finset (Fin n) := Finset.univ.filter fun i =>
        llpyBlockOfWord n (boolOfZ2Vec n c') i ≠ fun _ => false
      let EqSet (e : Fin (llpyWordBits n) → Bool) : Finset (Fin n) :=
        Inz.filter fun i => llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n c') i
      -- Every `e` in the filter has `(7 * n) / 25 ≤ (EqSet e).card`!
      have heq_ge (e : Fin (llpyWordBits n) → Bool)
          (he : 25 * (Finset.univ.filter fun i : Fin n =>
            llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card < 13 * n) :
          (7 * n) / 25 ≤ (EqSet e).card := by
        have hcomp : (EqSet e).card +
            (Inz.filter fun i => llpyBlockOfWord n e i ≠
              llpyBlockOfWord n (boolOfZ2Vec n c') i).card =
            Inz.card :=
          Finset.card_filter_add_card_filter_not _
        have hInz_wt : 4 * n ≤ 5 * Inz.card := hwt
        have hle : (Inz.filter fun i =>
              llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card ≤
            (Finset.univ.filter fun i : Fin n =>
              llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card :=
          Finset.card_le_card fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
        have h25 : 7 * n ≤ 25 * (EqSet e).card := by omega
        omega
      -- Group by `J = EqSet e`, bounding each `J` of size `≥ 7n/25` by `((2^L)⁻¹)^{7n/25}`!
      let GoodJ : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun J => J ⊆ Inz ∧ (7 * n) / 25 ≤ J.card
      have hper_J (J : Finset (Fin n)) (hJ : J ∈ GoodJ) :
          (∑ e ∈ Finset.univ.filter (fun e : Fin (llpyWordBits n) → Bool =>
              ∀ i ∈ J, llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n c') i),
            ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)) ≤
          (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25) := by
        have hJ_sub := (Finset.mem_filter.mp hJ).2.1
        have hJ_card := (Finset.mem_filter.mp hJ).2.2
        -- Switch via `wordBlockEquiv n` and factor the product sum!
        have hbij : (∑ e ∈ Finset.univ.filter (fun e : Fin (llpyWordBits n) → Bool =>
              ∀ i ∈ J, llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n c') i),
            ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)) =
          ∑ ω : Fin n → Fin L → Bool,
            ∏ i : Fin n,
              if i ∈ J then
                if ω i = llpyBlockOfWord n (boolOfZ2Vec n c') i then blockFourierProb L (ω i) else 0
              else blockFourierProb L (ω i) := by
          have hfilt_eq : (∑ e ∈ Finset.univ.filter (fun e : Fin (llpyWordBits n) → Bool =>
                ∀ i ∈ J, llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n c') i),
              ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)) =
            ∑ ω : Fin n → Fin L → Bool,
              if ∀ i ∈ J, ω i = llpyBlockOfWord n (boolOfZ2Vec n c') i then
                ∏ i : Fin n, blockFourierProb L (ω i)
              else 0 := by
            rw [← Finset.sum_filter]
            exact Finset.sum_bij (fun e _ => wordBlockEquiv n e)
              (fun e he => by rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2⟩)
              (fun _ _ _ _ h => (wordBlockEquiv n).injective h)
              (fun ω hω => ⟨(wordBlockEquiv n).symm ω, by
                rw [Finset.mem_filter] at hω ⊢
                refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
                change wordBlockEquiv n ((wordBlockEquiv n).symm ω) i = _
                simpa using hω.2 i hi, (wordBlockEquiv n).apply_symm_apply ω⟩)
              (fun _ _ => rfl)
          rw [hfilt_eq]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hall : ∀ i ∈ J, ω i = llpyBlockOfWord n (boolOfZ2Vec n c') i
          · rw [ite_eq_left hall]
            refine Finset.prod_congr rfl fun i _ => ?_
            split_ifs with hi1 hi2
            · rfl
            · exact absurd (hall i hi1) hi2
            · rfl
          · rw [ite_eq_right hall]
            push Not at hall
            obtain ⟨i₀, hi₀, hne⟩ := hall
            exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hne])).symm
        rw [hbij, ← Fintype.prod_sum (fun (i : Fin n) (a : Fin L → Bool) =>
          if i ∈ J then
            if a = llpyBlockOfWord n (boolOfZ2Vec n c') i then blockFourierProb L a else 0
          else blockFourierProb L a)]
        have hfactor (i : Fin n) :
            (∑ a : Fin L → Bool,
              if i ∈ J then
                if a = llpyBlockOfWord n (boolOfZ2Vec n c') i then blockFourierProb L a else 0
              else blockFourierProb L a) =
            if i ∈ J then (2 * (2 : ℝ) ^ L)⁻¹ else 1 := by
          by_cases hi : i ∈ J
          · rw [ite_eq_left hi]
            simp_rw [ite_eq_left hi]
            rw [Finset.sum_ite_eq' Finset.univ]
            simp only [Finset.mem_univ, ↓reduceIte]
            have hnz : llpyBlockOfWord n (boolOfZ2Vec n c') i ≠ fun _ => false :=
              (Finset.mem_filter.mp (hJ_sub hi)).2
            unfold blockFourierProb
            rw [ite_eq_right hnz]
          · rw [ite_eq_right hi]
            simp_rw [ite_eq_right hi]
            exact sum_blockFourierProb L
        simp_rw [hfactor]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hcardJ : (Finset.univ.filter fun i : Fin n => i ∈ J).card = J.card := by
          simp
        rw [hcardJ]
        have hle1 : (2 * (2 : ℝ) ^ L)⁻¹ ≤ ((2 : ℝ) ^ L)⁻¹ := by
          have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
          exact inv_anti₀ h2L (by linarith)
        have hpow1 : ((2 * (2 : ℝ) ^ L)⁻¹) ^ J.card ≤ (((2 : ℝ) ^ L)⁻¹) ^ J.card :=
          pow_le_pow_left₀ (by positivity) hle1 _
        have hle_one : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
          exact inv_le_one_of_one_le₀ this
        exact hpow1.trans (pow_le_pow_of_le_one (by positivity) hle_one hJ_card)
      -- Union bound over `J ∈ GoodJ` (at most `2^n` subsets)!
      have hsub_e : (Finset.univ.filter fun e : Fin (llpyWordBits n) → Bool =>
            25 * (Finset.univ.filter fun i : Fin n =>
              llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card < 13 * n) ⊆
          GoodJ.biUnion fun J => Finset.univ.filter fun e =>
            ∀ i ∈ J, llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n c') i := by
        intro e he
        refine Finset.mem_biUnion.mpr ⟨EqSet e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.filter_subset _ _, heq_ge e (Finset.mem_filter.mp he).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.mp hi).2⟩⟩
      calc _ ≤ ∑ e ∈ GoodJ.biUnion (fun J => Finset.univ.filter fun e =>
              ∀ i ∈ J, llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n c') i),
              ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => blockFourierProb_nonneg L _
        _ ≤ ∑ J ∈ GoodJ, ∑ e ∈ Finset.univ.filter (fun e : Fin (llpyWordBits n) → Bool =>
              ∀ i ∈ J, llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n c') i),
              ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) :=
            sum_biUnion_le_sum fun _ => Finset.prod_nonneg fun _ _ => blockFourierProb_nonneg L _
        _ ≤ ∑ _J ∈ GoodJ, (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25) := Finset.sum_le_sum hper_J
        _ = (GoodJ.card : ℝ) * (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25) := by simp
        _ ≤ ((2 : ℝ) ^ n) * (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hG : GoodJ.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
              Finset.card_le_univ _
            have h2n : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by simp
            exact_mod_cast (hG.trans_eq h2n)
    -- Union bound over `c' ∈ Dnz` (`Dnz.card ≤ 2 ^ (llpyDualK n * llpyT n)`)!
    have hDnz_card : Dnz.card ≤ 2 ^ (llpyDualK n * llpyT n) := by
      obtain ⟨_, _, _, _, _, hinj, hiff⟩ := llpyDualGenRref_spec hn1
      let d := llpyDualK n * llpyT n
      let N := llpyWordBits n
      let genMap : (Fin d → ZMod 2) → (Fin N → ZMod 2) := fun u col =>
        ∑ row : Fin d, u row * bitToZ2 ((llpyDualGenRref n).1.getD (row.1 * N + col.1) false)
      have hle : Dnz.card ≤ (Finset.univ.filter fun c : Fin N → ZMod 2 => c ∈ dualBitCode n).card :=
        Finset.card_le_card fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hc).2.1⟩
      have hcard : (Finset.univ.filter fun c : Fin N →
        ZMod 2 => c ∈ dualBitCode n).card = 2 ^ d := by
        have hbij : (Finset.univ.filter fun c : Fin N → ZMod 2 => c ∈ dualBitCode n).card =
            (Finset.univ : Finset (Fin d → ZMod 2)).card :=
          (Finset.card_bij (fun u _ => genMap u)
            (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (genMap u)).mpr ⟨u, rfl⟩⟩)
            (fun _ _ _ _ h => hinj h)
            (fun c hc => by
              obtain ⟨u, rfl⟩ := (hiff c).mp (Finset.mem_filter.mp hc).2
              exact ⟨u, Finset.mem_univ _, rfl⟩)).symm
        rw [hbij]; simp
      exact hle.trans_eq hcard
    have hsub_B2 : B2 ⊆ Dnz.biUnion fun c' => Finset.univ.filter fun e =>
        25 * (Finset.univ.filter fun i : Fin n =>
          llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card < 13 * n := by
      intro e he
      obtain ⟨c', hc_mem, hc_ne, hdist⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_biUnion.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_mem, hc_ne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩⟩
    have hexp_le : llpyDualK n * llpyT n + 2 * n ≤ L * (7 * n / 25) := by
      have hDK5 : 5 * llpyDualK n ≤ llpyM n * n := (llpyK_bounds hn1).2.2.1
      have hDKt : 5 * (llpyDualK n * llpyT n) ≤ L * n := by
        unfold L; simp only [llpyBlockBits_eq]; nlinarith
      have h7 : 7 * n ≤ 25 * (7 * n / 25) + 24 := by omega
      have hL25 : L * (7 * n) ≤ 25 * (L * (7 * n / 25)) + 24 * L := by nlinarith
      nlinarith
    calc ∑ e ∈ B2, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)
        ≤ ∑ e ∈ Dnz.biUnion _, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_B2 fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => blockFourierProb_nonneg L _
      _ ≤ ∑ c' ∈ Dnz, ∑ e ∈ Finset.univ.filter _,
            ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) :=
          sum_biUnion_le_sum fun _ => Finset.prod_nonneg fun _ _ => blockFourierProb_nonneg L _
      _ ≤ ∑ _c' ∈ Dnz, ((2 : ℝ) ^ n) * (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25) :=
          Finset.sum_le_sum hper_c
      _ = (Dnz.card : ℝ) * (((2 : ℝ) ^ n) * (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25)) := by simp
      _ ≤ ((2 : ℝ) ^ (llpyDualK n * llpyT n)) *
            (((2 : ℝ) ^ n) * (((2 : ℝ) ^ L)⁻¹) ^ ((7 * n) / 25)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hDnz_card) (by positivity)
      _ ≤ ((2 : ℝ)⁻¹) ^ n := by
          rw [inv_pow, inv_pow, ← pow_mul]
          have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (L * (7 * n / 25)) := by positivity
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [show (2 : ℝ) ^ (llpyDualK n * llpyT n) *
              ((2 : ℝ) ^ n * ((2 : ℝ) ^ (L * (7 * n / 25)))⁻¹) =
              ((2 : ℝ) ^ (llpyDualK n * llpyT n + n)) / (2 : ℝ) ^ (L * (7 * n / 25)) by
                rw [pow_add]; ring,
            show ((2 : ℝ) ^ n)⁻¹ = 1 / (2 : ℝ) ^ n by ring,
            div_le_div_iff₀ hpos1 hpos2, one_mul, ← pow_add]
          rw [show llpyDualK n * llpyT n + n + n = llpyDualK n * llpyT n + 2 * n by omega]
          exact pow_le_pow_right₀ (by norm_num) hexp_le
  calc ∑ e ∈ llpyBadSet n, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)
      ≤ ∑ e ∈ B1 ∪ B2, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => blockFourierProb_nonneg L _
    _ ≤ (∑ e ∈ B1, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)) +
        (∑ e ∈ B2, ∏ i : Fin n, blockFourierProb L (llpyBlockOfWord n e i)) :=
        sum_union_le_add fun _ => Finset.prod_nonneg fun _ _ => blockFourierProb_nonneg L _
    _ ≤ Real.exp (-(n : ℝ) / 1250) + ((2 : ℝ)⁻¹) ^ n := add_le_add hB1 hB2


end LLPY

end Papers.arxiv_2504_19470
