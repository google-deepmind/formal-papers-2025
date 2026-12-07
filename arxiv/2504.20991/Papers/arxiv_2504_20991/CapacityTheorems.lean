module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pau Colomer, Christian Deppe, Holger Boche,
   Andreas Winter, "Quantum Hypothesis Testing Lemma for Deterministic Identification over
   Quantum Channels", arXiv:2504.20991 (v2), https://arxiv.org/abs/2504.20991v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20991.CapacityBounds

/-!
# Achievability and Optimistic CQ-Channel DI Capacity Bounds

This module formalizes the finite-blocklength packing-to-DI-code construction, the pessimistic and
optimistic achievability lower bounds, Section I Equation (1), and
Section IV Theorem IV.2 and Theorem IV.4 (Part 1) of Colomer, Deppe, Boche, and Winter
(`arXiv:2504.20991v2`).

## Main results

- `Papers.arxiv_2504_20991.IsCQChannel.exists_diCode_card_ge_of_le_packingNumber`:
  finite-blocklength packing-to-DI-code cardinality bound combining Equations (9)–(11) and
  Theorem IV.1.
- `Papers.arxiv_2504_20991.quarter_lowerMinkowskiDim_le_superlinearDICapacity`,
  `Papers.arxiv_2504_20991.quarter_upperMinkowskiDim_le_optimisticDICapacity`:
  achievability lower bounds for pessimistic and optimistic DI capacities.
- `Papers.arxiv_2504_20991.cq_di_capacity_bounds` (Theorem IV.2,
  and Equation (1)):
  $$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
    \le \dot{C}_{\mathrm{DI}}(W)
    \le \liminf_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}
    \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$
- `Papers.arxiv_2504_20991.optimistic_cq_di_capacity_bounds` (Theorem IV.4, Part 1):
  $$\frac{1}{4}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
    \le \dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W)
    \le \limsup_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}
    \le \frac{1}{2}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$

## Attribution

The mathematical content formalized in this file is due to Pau Colomer, Christian Deppe,
Holger Boche, and Andreas Winter, *"Quantum Hypothesis Testing Lemma for Deterministic
Identification over Quantum Channels"*, `arXiv:2504.20991v2` (2025), licensed under CC BY 4.0.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Bornology Filter Matrix Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder NNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. Core Finite-Blocklength Packing-to-DI-Code Construction -/

/-- When $|B| \le 1$, the square-root output state space $\sqrt{\widetilde{\mathcal{X}}}$ of any
cq-channel $W : X \to \mathcal{S}(B)$ has at most one element. -/
theorem IsCQChannel.subsingleton_sqrtOutputStateSet_of_card_le_one {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (hB : Fintype.card B ≤ 1) :
    (sqrtOutputStateSet W).Subsingleton := by
  intro A₁ hA₁ A₂ hA₂
  obtain ⟨x₁, rfl⟩ := mem_sqrtOutputStateSet_iff.mp hA₁
  obtain ⟨x₂, rfl⟩ := mem_sqrtOutputStateSet_iff.mp hA₂
  have hcard : Fintype.card B = 1 := by
    have htr := (hW.apply x₁).re_trace
    by_contra hne
    have h0 : Fintype.card B = 0 := by omega
    have : IsEmpty B := Fintype.card_eq_zero_iff.mp h0
    simp [Matrix.trace] at htr
  let : Unique B := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  suffices hEq : W x₁ = W x₂ by rw [hEq]
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  have h1 : W x₁ default default = 1 := by
    have htr : (W x₁).trace = W x₁ default default := by simp [Matrix.trace]
    have hre : (W x₁ default default).re = 1 := by
      rw [← RCLike.re_eq_complex_re, ← htr]; exact (hW.apply x₁).re_trace
    have him : (W x₁ default default).im = 0 := by
      have hh := congrFun (congrFun (hW.apply x₁).isHermitian.eq default) default
      have him' : -(W x₁ default default).im = (W x₁ default default).im := by
        simpa [Complex.ext_iff] using hh
      linarith
    exact Complex.ext hre him
  have h2 : W x₂ default default = 1 := by
    have htr : (W x₂).trace = W x₂ default default := by simp [Matrix.trace]
    have hre : (W x₂ default default).re = 1 := by
      rw [← RCLike.re_eq_complex_re, ← htr]; exact (hW.apply x₂).re_trace
    have him : (W x₂ default default).im = 0 := by
      have hh := congrFun (congrFun (hW.apply x₂).isHermitian.eq default) default
      have him' : -(W x₂ default default).im = (W x₂ default default).im := by
        simpa [Complex.ext_iff] using hh
      linarith
    exact Complex.ext hre him
  rw [h1, h2]

/-- Explicit typical-projector witness for the core finite-blocklength packing-to-DI-code
construction (combining Equations (9)–(11) and Theorem IV.1): given a scale $\varepsilon > 0$ with
$M \le \Pi_\varepsilon(\sqrt{\widetilde{\mathcal{X}}})$ and
$12 \delta (\log 2) \sqrt{n} \le t n \varepsilon^2$, there exists an
$(n, K, \lambda_1, \lambda_2)$-DI code of size
$K \ge \frac{2^{-n} M^{n(1 - t)}}{\lceil n \log_2 |B| \rceil}$ whose decoding effects are the
entropy-typical projectors $\Pi_{u_j}^\delta$. -/
theorem IsCQChannel.exists_entropyTypicalProjector_diCode_card_ge_of_le_packingNumber
    {X B : Type*} [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W)
    {n M : ℕ} (hn : 1 ≤ n) (hM_pos : 1 ≤ M) {δ t : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ε : ℝ≥0} (hε0 : 0 < ε)
    (hpack_M : (M : ℕ∞) ≤ Metric.packingNumber ε (sqrtOutputStateSet W))
    (hscale : 12 * δ * Real.log 2 * Real.sqrt n ≤ t * (n : ℝ) * (ε : ℝ) ^ 2)
    {lam₁ lam₂ : ℝ} (hlam₁ : typicalityError (Fintype.card B) δ ≤ lam₁)
    (hlam₂ : typicalityError (Fintype.card B) δ + 6 * (2 : ℝ) ^ (-δ * Real.sqrt n) ≤ lam₂) :
    ∃ (K : ℕ) (code : DICode W n K lam₁ lam₂),
      (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) /
          (Nat.ceil ((n : ℝ) * Real.logb 2 (Fintype.card B)) : ℝ) ≤ (K : ℝ) ∧
      ∀ i : Fin K, code.E i = entropyTypicalProjector W n δ (code.u i) := by
  classical
  have hpack_fin : Metric.packingNumber ε (sqrtOutputStateSet W) ≠ ⊤ :=
    packingNumber_ne_top_of_totallyBounded hW.totallyBounded_sqrtOutputStateSet hε0
  let Pset : Set (Matrix B B ℂ) := Metric.maximalSeparatedSet ε (sqrtOutputStateSet W)
  have hP_sub : Pset ⊆ sqrtOutputStateSet W := Metric.maximalSeparatedSet_subset
  have hP_sep : Metric.IsSeparated ε Pset := Metric.isSeparated_maximalSeparatedSet
  have hP_card : Pset.encard = Metric.packingNumber ε (sqrtOutputStateSet W) :=
    Metric.encard_maximalSeparatedSet hpack_fin
  have hP_fin : Pset.Finite := Set.encard_ne_top_iff.mp (hP_card ▸ hpack_fin)
  let P : Finset (Matrix B B ℂ) := hP_fin.toFinset
  have hM_le_P : M ≤ P.card := by
    have h1 : (M : ℕ∞) ≤ (P.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hP_card]
      exact hpack_M
    exact Nat.cast_le.mp h1
  have : Nonempty P := by
    have hP_pos : 0 < P.card := lt_of_lt_of_le Nat.zero_lt_one (hM_pos.trans hM_le_P)
    rcases Finset.card_pos.mp hP_pos with ⟨a, ha⟩
    exact ⟨⟨a, ha⟩⟩
  have hex_x (a : P) : ∃ x : X, CFC.sqrt (W x) = a.1 :=
    mem_sqrtOutputStateSet_iff.mp (hP_sub ((Set.Finite.mem_toFinset hP_fin).mp a.2))
  choose x_of hx_of using hex_x
  obtain ⟨Ct, hCt_ham, hCt_card⟩ := exists_hammingSeparated_code_card_ge (A := P) n ht0
  let eCt : Fin Ct.card ≃ {v : Fin n → P // v ∈ Ct} := Ct.equivFin.symm
  let u : Fin Ct.card → Fin n → X := fun j i ↦ x_of ((eCt j).1 i)
  have hpack_out (j k : Fin Ct.card) (hjk : j ≠ k) :
      1 - (1 / 2 : ℝ) *
          Matrix.traceNorm (cqChannelExtend W n (u j) - cqChannelExtend W n (u k)) ≤
        (2 : ℝ) ^ (-3 * δ * Real.sqrt n) := by
    have hne_v : (eCt j).1 ≠ (eCt k).1 := fun h ↦ hjk (eCt.injective (Subtype.ext h))
    have hham := hCt_ham (eCt j).1 (eCt j).2 (eCt k).1 (eCt k).2 hne_v
    have hcoord (i : Fin n) :
        (if (eCt j).1 i ≠ (eCt k).1 i then (ε : ℝ) ^ 2 else 0) ≤
          ‖CFC.sqrt (W (u j i)) - CFC.sqrt (W (u k i))‖ ^ 2 := by
      split_ifs with hne_i
      · have hne_val : ((eCt j).1 i).1 ≠ ((eCt k).1 i).1 := fun h ↦ hne_i (Subtype.ext h)
        have hmem_j : ((eCt j).1 i).1 ∈ Pset :=
          (Set.Finite.mem_toFinset hP_fin).mp ((eCt j).1 i).2
        have hmem_k : ((eCt k).1 i).1 ∈ Pset :=
          (Set.Finite.mem_toFinset hP_fin).mp ((eCt k).1 i).2
        have hdist : (ε : ℝ) < dist ((eCt j).1 i).1 ((eCt k).1 i).1 := by
          have hed : (ε : ℝ≥0∞) < edist ((eCt j).1 i).1 ((eCt k).1 i).1 :=
            hP_sep hmem_j hmem_k hne_val
          rwa [edist_dist, ENNReal.coe_lt_ofReal] at hed
        rw [dist_eq_norm, ← hx_of ((eCt j).1 i), ← hx_of ((eCt k).1 i)] at hdist
        exact pow_le_pow_left₀ (NNReal.coe_nonneg ε) hdist.le 2
      · positivity
    have hsum_ge :
        t * (n : ℝ) * (ε : ℝ) ^ 2 ≤
          ∑ i : Fin n, ‖CFC.sqrt (W (u j i)) - CFC.sqrt (W (u k i))‖ ^ 2 := by
      calc t * (n : ℝ) * (ε : ℝ) ^ 2
          ≤ (hammingDist (eCt j).1 (eCt k).1 : ℝ) * (ε : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hham (sq_nonneg _)
        _ = ∑ i : Fin n, (if (eCt j).1 i ≠ (eCt k).1 i then (ε : ℝ) ^ 2 else 0) := by
            rw [hammingDist, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, ‖CFC.sqrt (W (u j i)) - CFC.sqrt (W (u k i))‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
    have hexp_le := hW.one_sub_half_traceNorm_cqChannelExtend_le_exp n (u j) (u k)
    have hpow_eq :
        (2 : ℝ) ^ (-3 * δ * Real.sqrt n) = Real.exp (-(3 * δ * Real.log 2 * Real.sqrt n)) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
    rw [hpow_eq]
    exact hexp_le.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨C, e, hC_card, code, hcode_u, hcode_E⟩ :=
    exists_diCode_of_output_packing hW n Ct.card hδ_pos hδ_le u hpack_out
  have hS_pos : 0 < (Nat.ceil ((n : ℝ) * Real.logb 2 (Fintype.card B)) : ℝ) := by
    have : 0 < Real.sqrt n * Real.logb 2 (Fintype.card B) := hδ_pos.trans_le hδ_le
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hlog_pos : 0 < Real.logb 2 (Fintype.card B) :=
      pos_of_mul_pos_right this hsqrt_pos.le
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hlog_pos))
  have hM_le_card : (M : ℝ) ≤ (Fintype.card P : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast hM_le_P
  have hrpow : (M : ℝ) ^ ((n : ℝ) * (1 - t)) ≤ (Fintype.card P : ℝ) ^ ((n : ℝ) * (1 - t)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_card
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ht1))
  have hCt_ge :
      (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) ≤ (Ct.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans hCt_card
  exact ⟨C.card, code.mono_errors hlam₁ hlam₂,
    (div_le_div_of_nonneg_right hCt_ge hS_pos.le).trans hC_card,
    fun i ↦ by
      change code.E i = entropyTypicalProjector W n δ (code.u i)
      rw [hcode_E i, ← hcode_u i]⟩

/-- Core finite-blocklength packing-to-DI-code construction (combining Equations (9)–(11) and
Theorem IV.1): given a scale $\varepsilon > 0$ with
$M \le \Pi_\varepsilon(\sqrt{\widetilde{\mathcal{X}}})$ and
$12 \delta (\log 2) \sqrt{n} \le t n \varepsilon^2$, there exists an
$(n, N, \lambda_1, \lambda_2)$-DI code of size
$N \ge \frac{2^{-n} M^{n(1 - t)}}{\lceil n \log_2 |B| \rceil}$. -/
theorem IsCQChannel.exists_diCode_card_ge_of_le_packingNumber {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n M : ℕ} (hn : 1 ≤ n)
    (hM_pos : 1 ≤ M) {δ t : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ε : ℝ≥0} (hε0 : 0 < ε)
    (hpack_M : (M : ℕ∞) ≤ Metric.packingNumber ε (sqrtOutputStateSet W))
    (hscale : 12 * δ * Real.log 2 * Real.sqrt n ≤ t * (n : ℝ) * (ε : ℝ) ^ 2)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1)
    (hlam₁ : typicalityError (Fintype.card B) δ ≤ lam₁)
    (hlam₂ : typicalityError (Fintype.card B) δ + 6 * (2 : ℝ) ^ (-δ * Real.sqrt n) ≤ lam₂) :
    (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) /
        (Nat.ceil ((n : ℝ) * Real.logb 2 (Fintype.card B)) : ℝ) ≤
      (maxDICodeSize W n lam₁ lam₂ : ℝ) := by
  obtain ⟨K, code, hK_ge, _⟩ :=
    hW.exists_entropyTypicalProjector_diCode_card_ge_of_le_packingNumber hn hM_pos hδ_pos hδ_le
      ht0 ht1 hε0 hpack_M hscale hlam₁ hlam₂
  have hK_le : K ≤ maxDICodeSize W n lam₁ lam₂ :=
    le_csSup (hW.bddAbove_diCode_set n hlam) ⟨code⟩
  exact hK_ge.trans (by exact_mod_cast hK_le)

private lemma rate_ge_of_le_codeSize (cardB : ℕ) {n M N_max : ℕ} (hn : 2 ≤ n) (hB : 2 ≤ cardB)
    {t c s : ℝ} (ht1 : t ≤ 1) (hc_pos : 0 < c)
    (hM_ge : c * (n : ℝ) ^ ((1 / 4 : ℝ) * s) ≤ (M : ℝ))
    (hcode_ge :
      (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) /
          (Nat.ceil ((n : ℝ) * Real.logb 2 cardB) : ℝ) ≤
        (N_max : ℝ)) :
    (1 / 4 : ℝ) * (1 - t) * s +
        ((1 - t) * Real.logb 2 c - Real.logb 2 (4 * (cardB : ℝ))) /
          Real.logb 2 (n : ℝ) ≤
      Real.logb 2 (N_max : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two (by exact_mod_cast hn)
  have hB_pos : 0 < cardB := by omega
  have hceil_le :
      (Nat.ceil ((n : ℝ) * Real.logb 2 cardB) : ℝ) ≤
        (2 * (cardB : ℝ)) ^ n := by
    have hlogB_le : Real.logb 2 (cardB : ℝ) ≤ (cardB : ℝ) := by
      have hpow : (cardB : ℝ) ≤ (2 : ℝ) ^ cardB := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cardB)).le
      have h1 := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hB_pos) hpow
      rwa [← Real.rpow_natCast, Real.logb_rpow two_pos one_lt_two.ne'] at h1
    have hmul_le : (n : ℝ) * Real.logb 2 cardB ≤ ((n * cardB : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hlogB_le hn_pos.le
    have hnat_ceil :
        Nat.ceil ((n : ℝ) * Real.logb 2 cardB) ≤ (2 * cardB) ^ n := by
      calc Nat.ceil ((n : ℝ) * Real.logb 2 cardB)
          ≤ n * cardB := Nat.ceil_le.mpr hmul_le
        _ ≤ 2 ^ n * cardB ^ n :=
            Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.le_self_pow hn_pos_nat.ne' _)
        _ = (2 * cardB) ^ n := (Nat.mul_pow 2 cardB n).symm
    exact_mod_cast hnat_ceil
  have hceil_pos : 0 < (Nat.ceil ((n : ℝ) * Real.logb 2 cardB) : ℝ) := by
    have hlogB_pos : 0 < Real.logb 2 cardB :=
      Real.logb_pos one_lt_two (by exact_mod_cast hB)
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (mul_pos hn_pos hlogB_pos))
  have hbase_pos : 0 < c * (n : ℝ) ^ ((1 / 4 : ℝ) * s) :=
    mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
  have h4B_pos : 0 < 4 * (cardB : ℝ) := by positivity
  have hmax_ge :
      (4 * (cardB : ℝ)) ^ (-(n : ℝ)) *
          (c * (n : ℝ) ^ ((1 / 4 : ℝ) * s)) ^ ((n : ℝ) * (1 - t)) ≤
        (N_max : ℝ) := by
    have h1 :
        (4 * (cardB : ℝ)) ^ (-(n : ℝ)) =
          (2 : ℝ) ^ (-(n : ℝ)) / (2 * (cardB : ℝ)) ^ n := by
      rw [show (4 * (cardB : ℝ)) = 2 * (2 * (cardB : ℝ)) by ring,
        Real.mul_rpow two_pos.le (by positivity),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (cardB : ℝ)),
        Real.rpow_natCast, div_eq_mul_inv]
    rw [h1, div_mul_eq_mul_div]
    calc (2 : ℝ) ^ (-(n : ℝ)) * (c * (n : ℝ) ^ ((1 / 4 : ℝ) * s)) ^ ((n : ℝ) * (1 - t)) /
            (2 * (cardB : ℝ)) ^ n
        ≤ (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) /
            (2 * (cardB : ℝ)) ^ n := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          exact Real.rpow_le_rpow hbase_pos.le hM_ge (mul_nonneg hn_pos.le (sub_nonneg.mpr ht1))
      _ ≤ (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) /
            (Nat.ceil ((n : ℝ) * Real.logb 2 cardB) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hceil_pos hceil_le
      _ ≤ (N_max : ℝ) := hcode_ge
  have hlog_ge :
      -(n : ℝ) * Real.logb 2 (4 * (cardB : ℝ)) +
          ((n : ℝ) * (1 - t)) * (Real.logb 2 c + ((1 / 4 : ℝ) * s) * Real.logb 2 (n : ℝ)) ≤
        Real.logb 2 (N_max : ℝ) := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hmax_ge
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos h4B_pos,
      Real.logb_rpow_eq_mul_logb_of_pos hbase_pos,
      Real.logb_mul hc_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog
    exact hlog
  rw [le_div_iff₀ (mul_pos hn_pos hlogn_pos)]
  calc ((1 / 4 : ℝ) * (1 - t) * s +
          ((1 - t) * Real.logb 2 c - Real.logb 2 (4 * (cardB : ℝ))) /
            Real.logb 2 (n : ℝ)) * ((n : ℝ) * Real.logb 2 (n : ℝ))
      = -(n : ℝ) * Real.logb 2 (4 * (cardB : ℝ)) +
          ((n : ℝ) * (1 - t)) * (Real.logb 2 c + ((1 / 4 : ℝ) * s) * Real.logb 2 (n : ℝ)) := by
        field_simp [hlogn_pos.ne']; ring
    _ ≤ Real.logb 2 (N_max : ℝ) := hlog_ge

private lemma exists_delta_typicalityError_le (d : ℕ) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    ∃ δ : ℝ, 0 < δ ∧ typicalityError d δ ≤ min lam₁ (lam₂ / 2) := by
  let μ : ℝ := min lam₁ (lam₂ / 2)
  have hμ_pos : 0 < μ := lt_min hlam₁ (half_pos hlam₂)
  have hK_pos : 0 < typicalityConst d := typicalityConst_pos d
  let δ : ℝ := Real.sqrt (36 * typicalityConst d * max 0 (-Real.logb 2 (μ / 2))) + 1
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩
  have hsq : 36 * typicalityConst d * (-Real.logb 2 (μ / 2)) ≤ δ ^ 2 := by
    have h1 : Real.sqrt (36 * typicalityConst d * max 0 (-Real.logb 2 (μ / 2))) ≤ δ := by
      dsimp [δ]; linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)).trans h2
  have hexp_le : -δ ^ 2 / (36 * typicalityConst d) ≤ Real.logb 2 (μ / 2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [typicalityError_def]
  calc 2 * (2 : ℝ) ^ (-δ ^ 2 / (36 * typicalityConst d))
      ≤ 2 * (2 : ℝ) ^ (Real.logb 2 (μ / 2)) := by
        gcongr; exact one_le_two
    _ = 2 * (μ / 2) := by rw [Real.rpow_logb two_pos one_lt_two.ne' (half_pos hμ_pos)]
    _ = μ := by ring

private lemma delta_and_lam2_bounds_of_ge {B : Type*} [Fintype B] (hB2 : 2 ≤ Fintype.card B)
    {n : ℕ} {δ lam₁ lam₂ : ℝ} (hδ_pos : 0 < δ) (hlam₂ : 0 < lam₂)
    (hδ_err : typicalityError (Fintype.card B) δ ≤ min lam₁ (lam₂ / 2))
    (hn_N₂ : Nat.ceil (δ ^ 2) + 1 ≤ n)
    (hn_N₃ : Nat.ceil ((max 0 (-Real.logb 2 (lam₂ / 12)) / δ) ^ 2) + 1 ≤ n) :
    δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B) ∧
    typicalityError (Fintype.card B) δ + 6 * (2 : ℝ) ^ (-δ * Real.sqrt n) ≤ lam₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlogB_ge1 : 1 ≤ Real.logb 2 (Fintype.card B) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hB2)
  constructor
  · have hceil : Nat.ceil (δ ^ 2) ≤ n := by omega
    have h1 : δ ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : δ ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq hδ_pos.le]; exact Real.sqrt_le_sqrt h1
    calc δ ≤ Real.sqrt n * 1 := by linarith
      _ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B) :=
          mul_le_mul_of_nonneg_left hlogB_ge1 hsqrt_pos.le
  · have hA₀_nn : 0 ≤ max 0 (-Real.logb 2 (lam₂ / 12)) / δ :=
      div_nonneg (le_max_left 0 _) hδ_pos.le
    have hceil : Nat.ceil ((max 0 (-Real.logb 2 (lam₂ / 12)) / δ) ^ 2) ≤ n := by omega
    have h1 : (max 0 (-Real.logb 2 (lam₂ / 12)) / δ) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : max 0 (-Real.logb 2 (lam₂ / 12)) / δ ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq hA₀_nn]; exact Real.sqrt_le_sqrt h1
    have h2' : max 0 (-Real.logb 2 (lam₂ / 12)) ≤ Real.sqrt n * δ := (div_le_iff₀ hδ_pos).mp h2
    have h3 : -Real.logb 2 (lam₂ / 12) ≤ δ * Real.sqrt n := by
      linarith [le_max_right 0 (-Real.logb 2 (lam₂ / 12))]
    have h4 : (2 : ℝ) ^ (-δ * Real.sqrt n) ≤ lam₂ / 12 := by
      calc (2 : ℝ) ^ (-δ * Real.sqrt n)
          ≤ (2 : ℝ) ^ (Real.logb 2 (lam₂ / 12)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = lam₂ / 12 := Real.rpow_logb two_pos one_lt_two.ne' (by positivity)
    have h5 : typicalityError (Fintype.card B) δ ≤ lam₂ / 2 := hδ_err.trans (min_le_right _ _)
    linarith

private lemma rate_ge_of_cov_gt {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (hB2 : 2 ≤ Fintype.card B)
    {n N_max : ℕ} (hn2 : 2 ≤ n) {s ε : ℝ≥0} {δ t c₀ lam₁ lam₂ : ℝ}
    (hδ_pos : 0 < δ) (ht_pos : 0 < t) (ht_lt1 : t < 1) (hc₀_pos : 0 < c₀) (hε0 : 0 < ε)
    (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B))
    (hlam₁_n : typicalityError (Fintype.card B) δ ≤ lam₁)
    (hlam₂_n : typicalityError (Fintype.card B) δ + 6 * (2 : ℝ) ^ (-δ * Real.sqrt n) ≤ lam₂)
    (hcov_gt : ↑(1 * ε⁻¹ ^ (s : ℝ)) < (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞))
    (hε_ge_scale : Real.sqrt (12 * δ * Real.log 2 / t) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (ε : ℝ))
    (hε_inv_ge : c₀⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (ε : ℝ)⁻¹)
    (hlift : ∀ (K : ℕ) (code : DICode W n K lam₁ lam₂),
      (∀ i : Fin K, code.E i = entropyTypicalProjector W n δ (code.u i)) → K ≤ N_max) :
    (1 / 4 : ℝ) * (1 - t) * (s : ℝ) +
        ((1 - t) * Real.logb 2 (c₀ ^ (-(s : ℝ))) - Real.logb 2 (4 * (Fintype.card B : ℝ))) /
          Real.logb 2 (n : ℝ) ≤
      Real.logb 2 (N_max : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := c₀ ^ (-(s : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hc₀_pos _
  have hpack_fin : Metric.packingNumber ε (sqrtOutputStateSet W) ≠ ⊤ :=
    packingNumber_ne_top_of_totallyBounded hW.totallyBounded_sqrtOutputStateSet hε0
  let M : ℕ := (Metric.packingNumber ε (sqrtOutputStateSet W)).toNat
  have hpack_M : (M : ℕ∞) ≤ Metric.packingNumber ε (sqrtOutputStateSet W) := by
    rw [ENat.natCast_toNat hpack_fin]
  have hM_ge : c * (n : ℝ) ^ ((1 / 4 : ℝ) * (s : ℝ)) ≤ (M : ℝ) := by
    have hle_pack :
        (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
      have := ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber ε (sqrtOutputStateSet W))
      simpa [M, ENat.natCast_toNat hpack_fin] using this
    have hlt_M := hcov_gt.trans_le hle_pack
    rw [one_mul, ← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt_M
    push_cast at hlt_M
    have hrpow := Real.rpow_le_rpow (by positivity) hε_inv_ge s.coe_nonneg
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hc₀_pos.le, ← Real.rpow_neg hc₀_pos.le,
      ← Real.rpow_mul hn_pos.le] at hrpow
    exact hrpow.trans hlt_M.le
  have hM_pos : 1 ≤ M := by
    by_contra! hM0
    have h0 : M = 0 := by omega
    have : (M : ℝ) = 0 := by simp [h0]
    have : 0 < c * (n : ℝ) ^ ((1 / 4 : ℝ) * (s : ℝ)) :=
      mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
    linarith
  have hscale : 12 * δ * Real.log 2 * Real.sqrt n ≤ t * (n : ℝ) * (ε : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hε_ge_scale 2
    have hhalf : (n : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2,
        ← Real.rpow_mul hn_pos.le]
      conv_lhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    have h1 :
        t * (n : ℝ) * (Real.sqrt (12 * δ * Real.log 2 / t) * (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 =
          12 * δ * Real.log 2 * Real.sqrt n := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show t * (n : ℝ) * (12 * δ * Real.log 2 / t * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) =
          t * (12 * δ * Real.log 2 / t) * ((n : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) by ring,
        hhalf, mul_div_cancel₀ _ ht_pos.ne']
    have hmul :
        t * (n : ℝ) * (Real.sqrt (12 * δ * Real.log 2 / t) * (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 ≤
          t * (n : ℝ) * (ε : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  obtain ⟨K, code, hK_ge, hcode_E⟩ :=
    hW.exists_entropyTypicalProjector_diCode_card_ge_of_le_packingNumber hn1 hM_pos hδ_pos hδ_le
      ht_pos.le ht_lt1.le hε0 hpack_M hscale hlam₁_n hlam₂_n
  have hcode_ge :
      (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) /
          (Nat.ceil ((n : ℝ) * Real.logb 2 (Fintype.card B)) : ℝ) ≤ (N_max : ℝ) :=
    hK_ge.trans (by exact_mod_cast hlift K code hcode_E)
  exact rate_ge_of_le_codeSize (Fintype.card B) hn2 hB2 ht_lt1.le hc_pos hM_ge hcode_ge

private lemma diRate_ge_of_cov_gt {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (hB2 : 2 ≤ Fintype.card B)
    {n : ℕ} (hn2 : 2 ≤ n) {s ε : ℝ≥0} {δ t c₀ lam₁ lam₂ : ℝ}
    (hδ_pos : 0 < δ) (ht_pos : 0 < t) (ht_lt1 : t < 1) (hc₀_pos : 0 < c₀) (hε0 : 0 < ε)
    (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B))
    (hlam : lam₁ + lam₂ < 1)
    (hlam₁_n : typicalityError (Fintype.card B) δ ≤ lam₁)
    (hlam₂_n : typicalityError (Fintype.card B) δ + 6 * (2 : ℝ) ^ (-δ * Real.sqrt n) ≤ lam₂)
    (hcov_gt : ↑(1 * ε⁻¹ ^ (s : ℝ)) < (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞))
    (hε_ge_scale : Real.sqrt (12 * δ * Real.log 2 / t) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (ε : ℝ))
    (hε_inv_ge : c₀⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (ε : ℝ)⁻¹) :
    (1 / 4 : ℝ) * (1 - t) * (s : ℝ) +
        ((1 - t) * Real.logb 2 (c₀ ^ (-(s : ℝ))) - Real.logb 2 (4 * (Fintype.card B : ℝ))) /
          Real.logb 2 (n : ℝ) ≤
      diRate W n lam₁ lam₂ :=
  rate_ge_of_cov_gt hW hB2 hn2 hδ_pos ht_pos ht_lt1 hc₀_pos hε0 hδ_le hlam₁_n hlam₂_n hcov_gt
    hε_ge_scale hε_inv_ge fun _ code _ ↦ le_csSup (hW.bddAbove_diCode_set n hlam) ⟨code⟩

/-! ### 2. Pessimistic and Optimistic Achievability Bounds and Main Capacity Theorems -/

/-- General pessimistic achievability bound for any code-size functional `N_max n lam₁ lam₂` that
dominates the cardinality of every entropy-typical-projector DI code over `W`. -/
theorem quarter_lowerMinkowskiDim_le_sInf_liminf_of_entropyTypical_lift
    {X B : Type*} [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W)
    (N_max : ℕ → ℝ → ℝ → ℕ)
    (hbdd : ∀ {lam₁ lam₂ : ℝ}, lam₁ + lam₂ < 1 →
      IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ Real.logb 2 (N_max n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ))))
    (hlift : ∀ (n K : ℕ) (δ lam₁ lam₂ : ℝ), lam₁ + lam₂ < 1 →
      ∀ code : DICode W n K lam₁ lam₂,
        (∀ i : Fin K, code.E i = entropyTypicalProjector W n δ (code.u i)) →
        K ≤ N_max n lam₁ lam₂) :
    (1 / 4 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) ≤
      sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf
          (fun n : ℕ ↦ Real.logb 2 (N_max n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
          atTop} := by
  have hrate_nn (n : ℕ) (l₁ l₂ : ℝ) :
      0 ≤ Real.logb 2 (N_max n l₁ l₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hlog_nn (m : ℕ) : 0 ≤ Real.logb 2 (m : ℝ) := by
      rcases m.eq_zero_or_pos with rfl | hm
      · simp
      · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hm)
    exact div_nonneg (hlog_nn _) (mul_nonneg (Nat.cast_nonneg n) (hlog_nn n))
  have hne_set :
      ({R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf
          (fun n : ℕ ↦ Real.logb 2 (N_max n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
          atTop}).Nonempty :=
    ⟨_, 1 / 3, by norm_num, 1 / 3, by norm_num, by norm_num, rfl⟩
  refine le_csInf hne_set ?_
  rintro R ⟨lam₁, hlam₁, lam₂, hlam₂, hlam, rfl⟩
  rcases eq_or_lt_of_le (lowerMinkowskiDim_nonneg (sqrtOutputStateSet W)) with hd0 | hd_pos
  · rw [← hd0, mul_zero]
    exact le_liminf_of_le (hbdd hlam).isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ hrate_nn n lam₁ lam₂)
  · have hB2 : 2 ≤ Fintype.card B := by
      by_contra! hlt
      have hsub := hW.subsingleton_sqrtOutputStateSet_of_card_le_one (by omega)
      have hdim0 : Metric.lowerBoxDim (sqrtOutputStateSet W) = 0 :=
        hsub.finite.lowerBoxDim_eq_zero
      rw [lowerMinkowskiDim_def, hdim0, ENNReal.toReal_zero] at hd_pos
      exact lt_irrefl 0 hd_pos
    suffices hmain : ∀ (s : ℝ≥0) (t : ℝ),
        0 < s → (s : ℝ) < lowerMinkowskiDim (sqrtOutputStateSet W) →
        0 < t → t < 1 →
        (1 / 4 : ℝ) * (1 - t) * (s : ℝ) ≤
          liminf
            (fun n : ℕ ↦ Real.logb 2 (N_max n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
            atTop by
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      let d := lowerMinkowskiDim (sqrtOutputStateSet W)
      let s_real : ℝ := max (d / 2) (d - η)
      have hs_pos : 0 < s_real := lt_of_lt_of_le (half_pos hd_pos) (le_max_left _ _)
      have hs_lt : s_real < d := max_lt (half_lt_self hd_pos) (sub_lt_self d hη)
      let s : ℝ≥0 := Real.toNNReal s_real
      have hs_coe : (s : ℝ) = s_real := Real.coe_toNNReal s_real hs_pos.le
      let t : ℝ := min (1 / 2) (η / d)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη hd_pos)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hle := hmain s t (Real.toNNReal_pos.mpr hs_pos) (hs_coe.trans_lt hs_lt) ht_pos ht_lt1
      have hts_ge : d - 2 * η ≤ (1 - t) * (s : ℝ) := by
        rw [hs_coe]
        have h1 : d - η ≤ s_real := le_max_right _ _
        have h2 : t * d ≤ η := (le_div_iff₀ hd_pos).mp (min_le_right _ _)
        have h3 : t * s_real ≤ η :=
          (mul_le_mul_of_nonneg_left hs_lt.le ht_pos.le).trans h2
        linarith
      linarith
    intro s t hs_pos hs_lt ht_pos ht_lt1
    have hs_enn_lt : (s : ℝ≥0∞) < Metric.lowerBoxDim (sqrtOutputStateSet W) := by
      rw [← ENNReal.ofReal_toReal hW.lowerBoxDim_sqrtOutputStateSet_lt_top.ne,
        ← lowerMinkowskiDim_def]
      exact (ENNReal.ofReal_coe_nnreal ▸
        (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hs_lt)
    have hnot_low : ¬ Metric.HasLowerBoxScaling 1 s (sqrtOutputStateSet W) :=
      fun h ↦ hs_enn_lt.not_ge (Metric.lowerBoxDim_le_of_hasLowerBoxScaling h)
    rw [Metric.hasLowerBoxScaling_iff, not_and, not_forall] at hnot_low
    rcases hnot_low hW.isBounded_sqrtOutputStateSet with ⟨δ₀, hδ₀_imp⟩
    rw [not_imp, not_exists] at hδ₀_imp
    rcases hδ₀_imp with ⟨hδ₀_pos, hforall_ε⟩
    obtain ⟨δ, hδ_pos, hδ_err⟩ := exists_delta_typicalityError_le (Fintype.card B) hlam₁ hlam₂
    let κ : ℝ := Real.sqrt (12 * δ * Real.log 2 / t)
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
    have hev : ∀ᶠ n : ℕ in atTop,
        (1 / 4 : ℝ) * (1 - t) * (s : ℝ) +
          ((1 - t) * Real.logb 2 (κ ^ (-(s : ℝ))) - Real.logb 2 (4 * (Fintype.card B : ℝ))) /
            Real.logb 2 (n : ℝ) ≤
          Real.logb 2 (N_max n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      let N₁ : ℕ := Nat.ceil ((κ / (δ₀ : ℝ)) ^ 4) + 1
      let N₂ : ℕ := Nat.ceil (δ ^ 2) + 1
      let N₃ : ℕ := Nat.ceil ((max 0 (-Real.logb 2 (lam₂ / 12)) / δ) ^ 2) + 1
      filter_upwards [eventually_ge_atTop (max (max 2 N₁) (max N₂ N₃))] with n hn
      have hn2 : 2 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_N₁ : N₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
      have hn_N₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hn_N₃ : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      obtain ⟨hδ_le, hlam₂_n⟩ :=
        delta_and_lam2_bounds_of_ge hB2 hδ_pos hlam₂ hδ_err hn_N₂ hn_N₃
      let ε_real : ℝ := κ * (n : ℝ) ^ (-(1 / 4 : ℝ))
      have hε_real_pos : 0 < ε_real := mul_pos hκ_pos (Real.rpow_pos_of_pos hn_pos _)
      have hε_le_δ₀ : ε_real ≤ (δ₀ : ℝ) := by
        have hceil : Nat.ceil ((κ / (δ₀ : ℝ)) ^ 4) ≤ n := by omega
        have h1 : (κ / (δ₀ : ℝ)) ^ 4 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have h2 : κ / (δ₀ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have hcancel : ((κ / (δ₀ : ℝ)) ^ 4) ^ (1 / 4 : ℝ) = κ / (δ₀ : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          rwa [hcancel] at hpow
        have h3 : κ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (δ₀ : ℝ) :=
          (div_le_iff₀ (NNReal.coe_pos.mpr hδ₀_pos)).mp h2
        dsimp [ε_real]
        rw [Real.rpow_neg hn_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith
      let ε : ℝ≥0 := Real.toNNReal ε_real
      have hε0 : 0 < ε := Real.toNNReal_pos.mpr hε_real_pos
      have hεδ₀ : ε ≤ δ₀ := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hε_real_pos.le]; exact hε_le_δ₀
      have hcov_gt :
          ↑(1 * ε⁻¹ ^ (s : ℝ)) < (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞) := by
        by_contra! hle
        exact hforall_ε ε ⟨hε0, hεδ₀, hle⟩
      have hε_coe : (ε : ℝ) = ε_real := Real.coe_toNNReal _ hε_real_pos.le
      refine rate_ge_of_cov_gt hW hB2 hn2 hδ_pos ht_pos ht_lt1 hκ_pos hε0 hδ_le
        (hδ_err.trans (min_le_left _ _)) hlam₂_n hcov_gt (by rw [hε_coe]) ?_
        (hlift n · δ lam₁ lam₂ hlam)
      rw [hε_coe]
      dsimp [ε_real]
      rw [mul_inv, Real.rpow_neg hn_pos.le, inv_inv]
    rw [← (tendsto_add_div_logb_nat ((1 / 4 : ℝ) * (1 - t) * (s : ℝ))
      ((1 - t) * Real.logb 2 (κ ^ (-(s : ℝ))) -
        Real.logb 2 (4 * (Fintype.card B : ℝ)))).liminf_eq]
    exact liminf_le_liminf hev
      ((tendsto_add_div_logb_nat _ _).isBoundedUnder_ge)
      (hbdd hlam).isCoboundedUnder_ge

/-- **Pessimistic Achievability Bound** (Theorem IV.2 lower bound): for any cq-channel $W$,
$$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) \le
  \dot{C}_{\mathrm{DI}}(W).$$ -/
theorem quarter_lowerMinkowskiDim_le_superlinearDICapacity {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    (1 / 4 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) ≤ superlinearDICapacity W :=
  quarter_lowerMinkowskiDim_le_sInf_liminf_of_entropyTypical_lift hW (maxDICodeSize W)
    (fun hlam ↦ hW.isBoundedUnder_diRate hlam)
    (fun n _ _ _ _ hlam code _ ↦ le_csSup (hW.bddAbove_diCode_set n hlam) ⟨code⟩)

/-- **Optimistic Achievability Bound** (Theorem IV.4 lower bound): for any cq-channel $W$,
$$\frac{1}{4}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) \le
  \dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W).$$ -/
theorem quarter_upperMinkowskiDim_le_optimisticDICapacity {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    (1 / 4 : ℝ) * upperMinkowskiDim (sqrtOutputStateSet W) ≤ optimisticDICapacity W := by
  have hne_set :
      ({R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop}).Nonempty :=
    ⟨_, 1 / 3, by norm_num, 1 / 3, by norm_num, by norm_num, rfl⟩
  refine le_csInf hne_set ?_
  rintro R ⟨lam₁, hlam₁, lam₂, hlam₂, hlam, rfl⟩
  rcases eq_or_lt_of_le (upperMinkowskiDim_nonneg (sqrtOutputStateSet W)) with hd0 | hd_pos
  · rw [← hd0, mul_zero]
    exact le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ diRate_nonneg W n lam₁ lam₂)
      (hW.isBoundedUnder_diRate hlam)
  · have hB2 : 2 ≤ Fintype.card B := by
      by_contra! hlt
      have hsub := hW.subsingleton_sqrtOutputStateSet_of_card_le_one (by omega)
      have hdim0 : Metric.upperBoxDim (sqrtOutputStateSet W) = 0 :=
        hsub.finite.upperBoxDim_eq_zero
      rw [upperMinkowskiDim_def, hdim0, ENNReal.toReal_zero] at hd_pos
      exact lt_irrefl 0 hd_pos
    suffices hmain : ∀ (s : ℝ≥0) (t : ℝ),
        0 < s → (s : ℝ) < upperMinkowskiDim (sqrtOutputStateSet W) →
        0 < t → t < 1 →
        (1 / 4 : ℝ) * (1 - t) * (s : ℝ) ≤ limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop by
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      let d := upperMinkowskiDim (sqrtOutputStateSet W)
      let s_real : ℝ := max (d / 2) (d - η)
      have hs_pos : 0 < s_real := lt_of_lt_of_le (half_pos hd_pos) (le_max_left _ _)
      have hs_lt : s_real < d := max_lt (half_lt_self hd_pos) (sub_lt_self d hη)
      let s : ℝ≥0 := Real.toNNReal s_real
      have hs_coe : (s : ℝ) = s_real := Real.coe_toNNReal s_real hs_pos.le
      let t : ℝ := min (1 / 2) (η / d)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη hd_pos)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hle := hmain s t (Real.toNNReal_pos.mpr hs_pos) (hs_coe.trans_lt hs_lt) ht_pos ht_lt1
      have hts_ge : d - 2 * η ≤ (1 - t) * (s : ℝ) := by
        rw [hs_coe]
        have h1 : d - η ≤ s_real := le_max_right _ _
        have h2 : t * d ≤ η := (le_div_iff₀ hd_pos).mp (min_le_right _ _)
        have h3 : t * s_real ≤ η :=
          (mul_le_mul_of_nonneg_left hs_lt.le ht_pos.le).trans h2
        linarith
      linarith
    intro s t hs_pos hs_lt ht_pos ht_lt1
    have hs_enn_lt : (s : ℝ≥0∞) < Metric.upperBoxDim (sqrtOutputStateSet W) := by
      rw [← ENNReal.ofReal_toReal hW.upperBoxDim_sqrtOutputStateSet_lt_top.ne,
        ← upperMinkowskiDim_def]
      exact (ENNReal.ofReal_coe_nnreal ▸
        (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hs_lt)
    have hex_small : ∀ δ₀ : ℝ≥0, 0 < δ₀ →
        ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ δ₀ ∧
          ↑(1 * ε⁻¹ ^ (s : ℝ)) < (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞) := by
      intro δ₀ hδ₀_pos
      by_contra! hle
      let δ₁ : ℝ≥0 := min δ₀ 1
      have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos zero_lt_one
      have hcov_fin : Metric.coveringNumber δ₁ (sqrtOutputStateSet W) ≠ ⊤ :=
        coveringNumber_ne_top_of_totallyBounded hW.totallyBounded_sqrtOutputStateSet hδ₁_pos
      let C : ℝ≥0 := max 1 ((Metric.coveringNumber δ₁ (sqrtOutputStateSet W)).toNat : ℝ≥0)
      have hbox : Metric.HasBoxScaling C s (sqrtOutputStateSet W) := by
        refine ⟨hW.isBounded_sqrtOutputStateSet, fun ε hε0 hε1 ↦ ?_⟩
        rcases le_or_gt ε δ₁ with hεδ₁ | hδ₁ε
        · refine (hle ε hε0 (hεδ₁.trans (min_le_left _ _))).trans ?_
          exact ENNReal.coe_le_coe.mpr
            (mul_le_mul_of_nonneg_right (le_max_left 1 _) zero_le)
        · have hanti : Metric.coveringNumber ε (sqrtOutputStateSet W) ≤
              Metric.coveringNumber δ₁ (sqrtOutputStateSet W) :=
            Metric.coveringNumber_anti hδ₁ε.le
          have h1 : (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞) ≤ ↑C := by
            calc (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞)
                ≤ (Metric.coveringNumber δ₁ (sqrtOutputStateSet W) : ℝ≥0∞) :=
                  ENat.toENNReal_mono hanti
              _ = ↑((Metric.coveringNumber δ₁ (sqrtOutputStateSet W)).toNat : ℝ≥0) := by
                  rw [← ENat.natCast_toNat hcov_fin]; simp
              _ ≤ ↑C := ENNReal.coe_le_coe.mpr (le_max_right 1 _)
          have hone_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := by
            simpa only [NNReal.one_rpow] using
              NNReal.rpow_le_rpow ((one_le_inv₀ hε0).mpr hε1) s.coe_nonneg
          exact h1.trans (ENNReal.coe_le_coe.mpr
            ((mul_one C).symm.trans_le (mul_le_mul_of_nonneg_left hone_le zero_le)))
      exact hs_enn_lt.not_ge (Metric.upperBoxDim_le_of_hasBoxScaling hbox)
    obtain ⟨δ, hδ_pos, hδ_err⟩ := exists_delta_typicalityError_le (Fintype.card B) hlam₁ hlam₂
    let κ : ℝ := Real.sqrt (12 * δ * Real.log 2 / t)
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
    let c : ℝ := (2 * κ) ^ (-(s : ℝ))
    let B_const : ℝ := (1 - t) * Real.logb 2 c - Real.logb 2 (4 * (Fintype.card B : ℝ))
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hfreq : ∃ᶠ n : ℕ in atTop,
        (1 / 4 : ℝ) * (1 - t) * (s : ℝ) - η / 2 ≤ diRate W n lam₁ lam₂ := by
      rw [Filter.frequently_atTop]
      intro N₀
      let N₂ : ℕ := Nat.ceil (δ ^ 2) + 1
      let N₃ : ℕ := Nat.ceil ((max 0 (-Real.logb 2 (lam₂ / 12)) / δ) ^ 2) + 1
      let N₄ : ℕ := Nat.ceil ((2 : ℝ) ^ (2 * |B_const| / η)) + 1
      let N_min : ℕ := max (max (max N₀ 4) N₂) (max N₃ N₄)
      have hN_min_pos : 0 < (N_min : ℝ) := by positivity
      let δ₀ : ℝ≥0 := Real.toNNReal (κ / (N_min : ℝ) ^ (1 / 4 : ℝ))
      have hδ₀_pos : 0 < δ₀ := Real.toNNReal_pos.mpr (by positivity)
      obtain ⟨ε, hε0, hεδ₀, hcov_gt⟩ := hex_small δ₀ hδ₀_pos
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
      have hε_le : (ε : ℝ) ≤ κ / (N_min : ℝ) ^ (1 / 4 : ℝ) := by
        have h := NNReal.coe_le_coe.mpr hεδ₀
        rwa [Real.coe_toNNReal _ (by positivity)] at h
      let m : ℝ := (κ / (ε : ℝ)) ^ 4
      have hm_ge : (N_min : ℝ) ≤ m := by
        have h1 : (N_min : ℝ) ^ (1 / 4 : ℝ) ≤ κ / (ε : ℝ) :=
          (le_div_iff₀ hε_pos).mpr ((mul_comm _ _).trans_le
            ((le_div_iff₀ (Real.rpow_pos_of_pos hN_min_pos _)).mp hε_le))
        have h2 := pow_le_pow_left₀ (by positivity) h1 4
        have hcancel : ((N_min : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N_min : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_min_pos.le]
          norm_num
        rwa [hcancel] at h2
      let n : ℕ := Nat.ceil m
      have hN_min_le_n : N_min ≤ n := Nat.cast_le.mp (hm_ge.trans (Nat.le_ceil m))
      have hN₀_le_n : N₀ ≤ n :=
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN_min_le_n
      have hn4 : 4 ≤ n :=
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN_min_le_n
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_N₂ : N₂ ≤ n :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hN_min_le_n
      have hn_N₃ : N₃ ≤ n :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hN_min_le_n
      have hn_N₄ : N₄ ≤ n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hN_min_le_n
      obtain ⟨hδ_le, hlam₂_n⟩ :=
        delta_and_lam2_bounds_of_ge hB2 hδ_pos hlam₂ hδ_err hn_N₂ hn_N₃
      have hm_le_n : m ≤ (n : ℝ) := Nat.le_ceil m
      have hn_le_2m : (n : ℝ) ≤ 16 * m := by
        have h1 : (n : ℝ) < m + 1 := Nat.ceil_lt_add_one (by positivity)
        have h4_nat : 4 ≤ N_min :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
        have h4 : (4 : ℝ) ≤ m := ((by exact_mod_cast h4_nat) : (4 : ℝ) ≤ N_min).trans hm_ge
        linarith
      have hcancel_m : m ^ (1 / 4 : ℝ) = κ / (ε : ℝ) := by
        dsimp [m]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hε_ge_scale : κ * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (ε : ℝ) := by
        have h1 : κ / (ε : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have hpow := Real.rpow_le_rpow (by positivity) hm_le_n (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [hcancel_m] at hpow
        have h2 : κ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (ε : ℝ) := (div_le_iff₀ hε_pos).mp h1
        rw [Real.rpow_neg hn_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith
      have hε_inv_ge : (2 * κ)⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (ε : ℝ)⁻¹ := by
        have h1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (κ / (ε : ℝ)) := by
          have hpow := Real.rpow_le_rpow (by positivity) hn_le_2m (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have h16 : (16 * m) ^ (1 / 4 : ℝ) = 2 * (κ / (ε : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), hcancel_m,
              show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
              ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul two_pos.le]
            norm_num
          rwa [h16] at hpow
        have h1' : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * κ) / (ε : ℝ) := by
          calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (κ / (ε : ℝ)) := h1
            _ = (2 * κ) / (ε : ℝ) := by ring
        have h2 : (n : ℝ) ^ (1 / 4 : ℝ) * (ε : ℝ) ≤ 2 * κ := (le_div_iff₀ hε_pos).mp h1'
        have h3 : (n : ℝ) ^ (1 / 4 : ℝ) / (2 * κ) ≤ 1 / (ε : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hε_pos]; linarith
        calc (2 * κ)⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ)
            = (n : ℝ) ^ (1 / 4 : ℝ) / (2 * κ) := by ring
          _ ≤ 1 / (ε : ℝ) := h3
          _ = (ε : ℝ)⁻¹ := one_div _
      have hrate := diRate_ge_of_cov_gt hW hB2 hn2 hδ_pos ht_pos ht_lt1 (mul_pos two_pos hκ_pos)
        hε0 hδ_le hlam (hδ_err.trans (min_le_left _ _)) hlam₂_n hcov_gt hε_ge_scale hε_inv_ge
      have hn_gt_pow : (2 : ℝ) ^ (2 * |B_const| / η) < (n : ℝ) := by
        have hceil : Nat.ceil ((2 : ℝ) ^ (2 * |B_const| / η)) < n :=
          lt_of_lt_of_le (Nat.lt_succ_self _) hn_N₄
        exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hceil)
      have hlogn_gt : 2 * |B_const| / η < Real.logb 2 (n : ℝ) := by
        have := Real.logb_lt_logb one_lt_two (by positivity) hn_gt_pow
        rwa [Real.logb_rpow two_pos one_lt_two.ne'] at this
      have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
        Real.logb_pos one_lt_two (by exact_mod_cast hn2)
      have hdiv_lt : |B_const| / Real.logb 2 (n : ℝ) < η / 2 := by
        have h1 := (div_lt_iff₀ hη).mp hlogn_gt
        rw [div_lt_iff₀ hlogn_pos]; linarith
      have hB_ge : -(η / 2) ≤ B_const / Real.logb 2 (n : ℝ) := by
        have : -|B_const| ≤ B_const := neg_abs_le B_const
        have : -(|B_const| / Real.logb 2 (n : ℝ)) ≤ B_const / Real.logb 2 (n : ℝ) := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right this hlogn_pos.le
        linarith
      exact ⟨n, hN₀_le_n, by linarith⟩
    have hlim_ge := le_limsup_of_frequently_le hfreq (hW.isBoundedUnder_diRate hlam)
    linarith

/-- **Section IV, Theorem IV.2** and **Section I, Equation (1)**: for any cq-channel $W : X \to
\mathcal{S}(B)$ and any error thresholds
$\lambda_1, \lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$,
$$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}(W)
  \le \liminf_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}
  \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem cq_di_capacity_bounds {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) :
    (1 / 4 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) ≤ superlinearDICapacity W ∧
    superlinearDICapacity W ≤ liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ∧
    liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ≤
      (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) :=
  ⟨quarter_lowerMinkowskiDim_le_superlinearDICapacity hW,
   superlinearDICapacity_le_liminf_diRate hW hlam₁ hlam₂ hlam,
   liminf_diRate_le_half_lowerMinkowskiDim hW hlam⟩

/-- **Section IV, Theorem IV.4 (Part 1)**: for any cq-channel
$W : X \to \mathcal{S}(B)$ and any error thresholds $\lambda_1, \lambda_2 > 0$ with
$\lambda_1 + \lambda_2 < 1$, the slightly superlinear optimistic DI capacity satisfies
$$\frac{1}{4}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W)
  \le \limsup_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}
  \le \frac{1}{2}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem optimistic_cq_di_capacity_bounds {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) :
    (1 / 4 : ℝ) * upperMinkowskiDim (sqrtOutputStateSet W) ≤ optimisticDICapacity W ∧
    optimisticDICapacity W ≤ limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ∧
    limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ≤
      (1 / 2 : ℝ) * upperMinkowskiDim (sqrtOutputStateSet W) :=
  ⟨quarter_upperMinkowskiDim_le_optimisticDICapacity hW,
   optimisticDICapacity_le_limsup_diRate hW hlam₁ hlam₂ hlam,
   limsup_diRate_le_half_upperMinkowskiDim hW hlam⟩

end Papers.arxiv_2504_20991
