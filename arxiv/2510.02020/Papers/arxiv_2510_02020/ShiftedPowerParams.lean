module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Nung-Sing Sze, Zejun Huang, "The
   dimension and Bose distance of some BCH codes of length $\frac{q^{m}-1}λ$", arXiv:2510.02020
   (v2), https://arxiv.org/abs/2510.02020. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02020.NarrowSenseBose

import Mathlib.Tactic

/-!
# Shifted-Power Narrow-Sense BCH Parameters ($\lambda \delta = a q^{h + k} + b$)

Formalizes Bose distance formulas and dimension-parameter evaluations for narrow-sense BCH codes
$\mathcal{C}_{(q, n, \delta)}$ of length $n = (q^m - 1) / \lambda$ with $\lambda \mid q - 1$ and
$\lambda \delta = a q^{\lfloor m/2 \rfloor + k} + b$ from Section 7 of Run Zheng, Nung-Sing Sze,
and Zejun Huang, *The dimension and Bose distance of some BCH codes of length
$\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `dvd_b_iff_dvd_delta_of_shiftedPower`,
  `narrowSenseBCHCode_eq_succ_of_dvd_shiftedPower`, `bchBoseDistance_shiftedPower_odd`,
  `fDelta_shiftedPower_odd`, `NCount_sub_fDelta_shiftedPower_odd`,
  `bchBoseDistance_shiftedPower_even_zero`, `fTildeDelta_shiftedPower_even_zero`,
  `gDelta_shiftedPower_even_zero`, `counterexample_shiftedPower_eq69_unfloored`,
  `bchBoseDistance_shiftedPower_even_pos`, `gDelta_shiftedPower_even_pos`,
  `fTildeDelta_shiftedPower_even_pos`, `evenDefect_shiftedPower_pos`,
  `counterexample_shiftedPower_db2`, `exists_counterexample_shiftedPower_db2`.
* **Source correspondence**: Section 7 Remark (`L1469–1475`), Corollary `example1`
  (Eqs. `(cor51)`, `(cor52)`), Corollary `example2` (Eqs. `(db1)`, repaired `(69)`, repaired
  `(db2)`, literal-`\tilde{f}` Eq. `(cor5e1)`).
* **Source notes**: (1) Corollary `example2` (`k ≥ 1`, Eq. `(db2)`, `L1505–1511`) splits
  $b \le a q^{2k}$ by $a + \lambda - q = 2a \bmod \lambda$, whereas $\delta_{h-k} = 0$ ($b <
  q^{h-k}$) forces $d_B = \lfloor (a q^{h+k} + a q^{2k}) / \lambda \rfloor + 1$
  (`counterexample_shiftedPower_db2`). (2) Eq. `(69)` (`k = 0`, `L1494–1502`, `L1555–1558`) omits
  the floor around $(a - 1)(3 + (-1)^\lambda) / (2\lambda)$ in $g(\delta)$
  (`counterexample_shiftedPower_eq69_unfloored`). (3) `evenDefect_shiftedPower_pos` matches
  literal Eq. `(cor5e1)` only relative to the faulty literal Eq. `(wf)` `fTildeDelta`; when `k ≥ 2`
  and `lam` is even, the true dimension omits the `-m(q-1)(q^(k-1)-1)/(2*lam)` term.
-/

public section

namespace Papers.arxiv_2510_02020

open Finset

/-! ### Divisibility remark and unified shifted-power base-$q$ helpers -/

/-- When `2 ≤ q`, `lam ∣ q - 1`, `1 ≤ K`, and `lam * δ = a * q ^ K + b`, divisibility by `q`
satisfies `q ∣ b ↔ q ∣ lam * δ`, `q ∣ lam * δ ↔ q ∣ δ`, and `q ∣ δ → ¬ q ∣ (δ + 1)`. -/
theorem dvd_b_iff_dvd_delta_of_shiftedPower {q lam K a b δ : ℕ} (hq : 2 ≤ q) (hdvd : lam ∣ q - 1)
    (hK : 1 ≤ K) (hδ_eq : lam * δ = a * q ^ K + b) :
    (q ∣ b ↔ q ∣ lam * δ) ∧ (q ∣ lam * δ ↔ q ∣ δ) ∧ (q ∣ δ → ¬ q ∣ (δ + 1)) := by
  have hqK : q ∣ a * q ^ K := dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) a
  refine ⟨by rw [hδ_eq]; exact (Nat.dvd_add_right hqK).symm,
    ⟨fun h ↦ by by_contra hnd; exact not_dvd_mul_of_dvd_sub_one hq hdvd hnd h,
     fun h ↦ dvd_mul_of_dvd_right h lam⟩, fun hδ hδ1 ↦ ?_⟩
  have := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right hδ).mp hδ1); omega

/-- When `lam * δ = a * q ^ (m / 2 + k) + b` with `1 ≤ m / 2 + k`, `2 ≤ δ ≤ n`, and `q ∣ b`
(`q = Fintype.card F`), the narrow-sense BCH codes at `δ` and `δ + 1` coincide and
`q ∤ (δ + 1)`. -/
theorem narrowSenseBCHCode_eq_succ_of_dvd_shiftedPower (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n k a b δ : ℕ} [NeZero n]
    (hm : 1 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hK : 1 ≤ m / 2 + k) (hδ2 : 2 ≤ δ) (hδn : δ ≤ n)
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2 + k) + b) (hdvd_b : Fintype.card F ∣ b) :
    narrowSenseBCHCode F n β δ = narrowSenseBCHCode F n β (δ + 1) ∧
      ¬ Fintype.card F ∣ (δ + 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let _ : NeZero n := ⟨(pos_and_mul_eq_pow_sub_one hm hlam hdvd hq hn).1.ne'⟩
  have hcop := (orderOf_of_eq_pow_sub_one_div hm hlam hdvd hq hn).1.symm
  obtain ⟨hb_iff, hmul_iff, hsucc⟩ := dvd_b_iff_dvd_delta_of_shiftedPower hq hdvd hK hδ_eq
  have hdvd_δ : Fintype.card F ∣ δ := hmul_iff.mp (hb_iff.mp hdvd_b)
  exact ⟨narrowSenseBCHCode_eq_succ_of_dvd F hcop hβ hδ2 hδn hdvd_δ, hsucc hdvd_δ⟩

private lemma NCount_eq (q a : ℕ) : NCount q a = (a - 1) - (a - 1) / q := rfl
private lemma natCast_div_eq_div_of_dvd {x lam : ℕ} (hlam : 1 ≤ lam) (hd : lam ∣ x) :
    ((x / lam : ℕ) : ℚ) = (x : ℚ) / (lam : ℚ) :=
  eq_div_of_mul_eq (by exact_mod_cast (by omega : lam ≠ 0))
    (by exact_mod_cast Nat.div_mul_cancel hd)
private lemma shifted_bounds_and_digits {q K L a c y : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha2 : a ≤ q - 1) (hLK : L ≤ K) (hc : c < q ^ L) (hy : y = a * q ^ K + c) :
    q ^ K ≤ y ∧ y < q ^ (K + 1) ∧ (∀ ℓ < L, digit q y ℓ = digit q c ℓ) ∧
      (∀ ℓ, L ≤ ℓ → ℓ < K → digit q y ℓ = 0) ∧ digit q y K = a := by
  have hcK : c < q ^ K := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hLK)
  have hlo : q ^ K ≤ y := hy ▸ le_trans (Nat.le_mul_of_pos_left _ ha1) (Nat.le_add_right _ _)
  have hhi : y < q ^ (K + 1) := by
    rw [hy, pow_succ']; have hmul : a * q ^ K ≤ (q - 1) * q ^ K := Nat.mul_le_mul_right _ ha2
    have : (q - 1) * q ^ K + q ^ K = q * q ^ K := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  refine ⟨hlo, hhi, fun ℓ _ ↦ ?_, fun ℓ hL hK ↦ ?_, ?_⟩
  · rw [hy, digit_add_mul_pow (by omega) a c K ℓ hcK, ite_eq_left_iff.mpr fun _ ↦ by omega]
  · rw [hy, digit_add_mul_pow (by omega) a c K ℓ hcK, ite_eq_left_iff.mpr fun h ↦ absurd hK h]
    exact digit_eq_zero_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hL))
  · rw [hy, digit_add_mul_pow (by omega) a c K K hcK, ite_eq_right_iff.mpr fun h ↦
      absurd h (Nat.lt_irrefl K), Nat.sub_self, digit_zero_eq, Nat.mod_eq_of_lt (by omega)]
private lemma shifted_logOffset_minPosShift {m q k L a c y : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha2 : a ≤ q - 1) (hLk : L ≤ m / 2 + k) (hc : c < q ^ L) (hy : y = a * q ^ (m / 2 + k) + c)
    (hpk : m % 2 ≤ k) (hL_sh : L ≤ (((m / 2 : ℕ) : ℤ) - (k : ℤ) + m % 2).toNat) :
    logOffset m q y = k ∧ minPosShift m q y = (k : ℤ) := by
  obtain ⟨hlo, hhi, _, hzero, htop⟩ := shifted_bounds_and_digits hq ha1 ha2 hLk hc hy
  have hx0 := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right (m / 2) k)) hlo
  obtain ⟨hlog_lo, hlog_hi⟩ := pow_logOffset_bounds hq hx0
  have hlog : logOffset m q y = k := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_le_of_gt hlog_hi (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hlo)
    · exact not_le_of_gt hhi (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hlog_lo)
  refine ⟨hlog, minPosShift_eq_of_digits hq hx0 (by omega) (by omega) ?_ fun s hs1 hs2 ↦ ?_⟩
  · rw [show (((m / 2 : ℕ) : ℤ) + (k : ℤ)).toNat = m / 2 + k by omega, htop]; omega
  · rw [hlog] at hs1; exact hzero _ (by omega) (by omega)
private lemma shifted_sums {q K L M a c y : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1)
    (hLM : L ≤ M) (hMK : M ≤ K) (hc : c < q ^ L) (hy : y = a * q ^ K + c) :
    ∑ ℓ ∈ range L, digit q y ℓ * q ^ ℓ = c ∧ ∑ ℓ ∈ Ico K (K + 1), digit q y ℓ * q ^ ℓ = a * q ^ K ∧
      ∑ ℓ ∈ Ico M (K + 1), digit q y ℓ * q ^ (ℓ - M) = a * q ^ (K - M) := by
  obtain ⟨_, _, hlow, hzero, htop⟩ := shifted_bounds_and_digits hq ha1 ha2 (hLM.trans hMK) hc hy
  refine ⟨?_, by simp [htop], ?_⟩
  · rw [sum_congr rfl fun ℓ hℓ ↦ by rw [hlow ℓ (mem_range.mp hℓ)]]
    exact sum_digit_mul_pow_eq_self hq hc
  · rw [← Finset.sum_Ico_consecutive _ hMK (Nat.le_succ K),
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        rw [Finset.mem_Ico] at hℓ; rw [hzero ℓ (hLM.trans hℓ.1) hℓ.2, zero_mul],
      zero_add]; simp [htop]
private lemma shifted_TiSet {m q lam k a δ : ℕ} {i : ℤ} (hq : 2 ≤ q)
    (hk_eq : kDelta m q lam δ = k) (hw_eq : wDelta m q lam δ = a * q ^ (m / 2 + k))
    (hik : i ≤ k) (hhi : 0 ≤ (m / 2 : ℤ) + i) :
    TiSet m q lam δ i =
      (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (a * q ^ ((k : ℤ) - i).toNat)).filter (¬ q ∣ ·) := by
  ext t; rw [mem_TiSet (by omega), hk_eq, hw_eq, Finset.mem_filter, Finset.mem_Ico]
  have hexp : ((k : ℤ) - i).toNat + (((m / 2 : ℕ) : ℤ) + i).toNat = m / 2 + k := by omega
  rw [show a * q ^ (m / 2 + k) = a * q ^ ((k : ℤ) - i).toNat *
      q ^ (((m / 2 : ℕ) : ℤ) + i).toNat by rw [mul_assoc, ← pow_add, hexp],
    Nat.mul_lt_mul_right (pow_pos (by omega : 0 < q) _), and_assoc]
private lemma cast_sub_mulPowFloor_div {q lam t : ℕ} (hq : 2 ≤ q) (s : ℤ) :
    ((((mulPowFloor q t (s + 1) + t) / lam : ℕ) : ℚ) -
      (((mulPowFloor q t s + t) / lam : ℕ) : ℚ)) =
    ((((mulPowFloor q t (s + 1) + t) / lam - (mulPowFloor q t s + t) / lam : ℕ) : ℚ)) :=
  (Nat.cast_sub (Nat.div_le_div_right
    (Nat.add_le_add_right (mulPowFloor_le_succ (by omega) t s) t))).symm
private lemma add_mul_div_sub_one {q lam x y : ℕ} (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) :
    (x * (q - 1) + y) / lam = x * ((q - 1) / lam) + y / lam := by
  rcases hdvd with ⟨d, hd⟩; rw [hd, Nat.mul_div_cancel_left _ hlam, add_comm,
    show x * (lam * d) = lam * (x * d) by ring, Nat.add_mul_div_left _ _ hlam, add_comm]
private lemma tail_diff_of_eq_pow {q lam a M w : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hM : 1 ≤ M) :
    ((((a * q ^ M + w) / lam : ℕ) : ℚ) - ((((a * q ^ M) / q + w) / lam : ℕ) : ℚ)) =
      ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (M - 1) := by
  have hpow : q ^ M = q ^ (M - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hM]
  have hdivq : (a * q ^ M) / q = a * q ^ (M - 1) := by
    rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
  have hsplit : a * q ^ M + w = (a * q ^ (M - 1)) * (q - 1) + (a * q ^ (M - 1) + w) := by
    rw [hpow]; zify [show 1 ≤ q by omega]; ring
  rw [hdivq, hsplit, add_mul_div_sub_one hlam hdvd, Nat.cast_add, add_sub_cancel_right]
  push_cast; rw [natCast_div_eq_div_of_dvd hlam hdvd, Nat.cast_sub (by omega : 1 ≤ q)]; ring
private lemma NCount_sub_tail_diff_of_eq_sub {q lam K a c δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hK : 1 ≤ K) (hx : lam * (δ - 1) = a * q ^ K + c) :
    (NCount q δ : ℚ) -
        ((((c + a * q ^ K) / lam : ℕ) : ℚ) - (((c / q + a * q ^ K) / lam : ℕ) : ℚ)) =
      ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (K - 1) := by
  have hq0 : 0 < q := by omega
  have hpow : q ^ K = q ^ (K - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hK]
  have hdiv1 : (c + a * q ^ K) / lam = δ - 1 := by rw [add_comm, ← hx, Nat.mul_div_right _ hlam]
  have hsplit : c / q + a * q ^ K = (a * q ^ (K - 1)) * (q - 1) + (a * q ^ (K - 1) + c / q) := by
    rw [hpow]; zify [hq0]; ring
  have hdiv2 : (a * q ^ (K - 1) + c / q) / lam = (δ - 1) / q := by
    rw [show a * q ^ (K - 1) + c / q = (lam * (δ - 1)) / q by
        rw [hx, hpow, show a * (q ^ (K - 1) * q) + c = q * (a * q ^ (K - 1)) + c by ring,
          Nat.mul_add_div hq0],
      Nat.div_div_eq_div_mul, mul_comm q lam, Nat.mul_div_mul_left _ _ hlam]
  rw [NCount_eq, Nat.cast_sub (Nat.div_le_self _ _), hdiv1, hsplit, add_mul_div_sub_one hlam hdvd,
    hdiv2]; push_cast; rw [natCast_div_eq_div_of_dvd hlam hdvd, Nat.cast_sub (by omega : 1 ≤ q)]
  ring
private lemma delta_gt_div_add_one {q lam K M δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hKM : M ≤ K) (hδ1 : 1 ≤ δ) (hx_lo : q ^ K ≤ lam * (δ - 1)) :
    (q ^ M - 1) / lam + 1 < δ := by
  by_contra hle; exact not_le_of_gt
    ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd M) hδ1).mp
      (not_lt.mp hle))
    (le_trans (Nat.pow_le_pow_right (by omega) hKM) hx_lo)
private lemma shifted_pred_pos_setup {m q lam k L M a b δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ L)
    (hLk : L ≤ m / 2 + k) (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) (hM_le : M ≤ m / 2 + k)
    (hpk : m % 2 ≤ k) (hL_sh : L ≤ (((m / 2 : ℕ) : ℤ) - (k : ℤ) + m % 2).toNat) :
    lam * (δ - 1) = a * q ^ (m / 2 + k) + (b - lam) ∧ (q ^ M - 1) / lam + 1 < δ ∧
      kDelta m q lam δ = k ∧ sDelta m q lam δ = (k : ℤ) ∧ wDelta m q lam δ = a * q ^ (m / 2 + k) ∧
      ∑ ℓ ∈ Finset.range L, digit q (lam * (δ - 1)) ℓ * q ^ ℓ = b - lam ∧
      ∑ ℓ ∈ Finset.Ico L (m / 2 + k + 1),
        digit q (lam * (δ - 1)) ℓ * q ^ (ℓ - L) = a * q ^ (m / 2 + k - L) ∧
      (∀ ℓ, L ≤ ℓ → ℓ < m / 2 + k → digit q (lam * (δ - 1)) ℓ = 0) := by
  have hδ1 : 1 ≤ δ := by
    by_contra h0; rw [show δ = 0 by omega, mul_zero] at hδ_eq
    have := Nat.one_le_pow (m / 2 + k) q (by omega); nlinarith
  have hx_eq : lam * (δ - 1) = a * q ^ (m / 2 + k) + (b - lam) := by
    rw [Nat.mul_sub_one, hδ_eq]; omega
  obtain ⟨hx_lo, _, _, hzero, _⟩ := shifted_bounds_and_digits hq ha1 ha2 hLk (by omega) hx_eq
  obtain ⟨hk_log, hs_min⟩ :=
    shifted_logOffset_minPosShift hq ha1 ha2 hLk (by omega) hx_eq hpk hL_sh
  obtain ⟨hlow, hup, hmir⟩ := shifted_sums hq ha1 ha2 (le_refl L) hLk (by omega) hx_eq
  exact ⟨hx_eq, delta_gt_div_add_one hq hlam hdvd hM_le hδ1 hx_lo, by rw [kDelta_def, hk_log],
    by rw [sDelta_def, hs_min],
    by rw [wDelta_def, kDelta_def, sDelta_def, hk_log, hs_min,
      show (((m / 2 : ℕ) : ℤ) + (k : ℤ)).toNat = m / 2 + k by omega, hup],
    hlow, hmir, hzero⟩
private lemma shifted_bose_pos_setup {m q lam k L M a b δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ L)
    (hL1 : 1 ≤ L) (hLk : L < m / 2 + k) (hnd_b : ¬ q ∣ b)
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) (hM_le : M ≤ m / 2 + k)
    (hhi_le : m / 2 + k + 1 ≤ (2 * m - 1) / 3 + 1) (hpk : m % 2 ≤ k)
    (hL_eq : (((m / 2 : ℕ) : ℤ) - (k : ℤ) + m % 2).toNat = L) :
    ¬ q ∣ δ ∧ (q ^ M - 1) / lam + 1 ≤ δ ∧ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam ∧
      jBose m q lam δ = k ∧ rBose m q lam δ = (k : ℤ) ∧
      ∑ ℓ ∈ Finset.range L, digit q (lam * δ) ℓ * q ^ ℓ = b ∧
      ∑ ℓ ∈ Finset.Ico (m / 2 + k) (m / 2 + k + 1),
        digit q (lam * δ) ℓ * q ^ ℓ = a * q ^ (m / 2 + k) ∧
      ∑ ℓ ∈ Finset.Ico L (m / 2 + k + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - L) = a * q ^ (m / 2 + k - L) ∧
      (∀ d : ℕ, (digit q (lam * δ) L : ℤ) + lam - q ≠ (d : ℤ) % lam) := by
  have hb_lt : b < q ^ L := lt_of_le_of_ne hb2 fun heq ↦ hnd_b (heq ▸ dvd_pow_self q (by omega))
  have hnd_δ : ¬ q ∣ δ := fun hδ ↦ hnd_b
    ((dvd_b_iff_dvd_delta_of_shiftedPower hq hdvd (by omega) hδ_eq).1.mpr
      (dvd_mul_of_dvd_right hδ lam))
  obtain ⟨_, hx_hi, _, hzero, _⟩ := shifted_bounds_and_digits hq ha1 ha2 hLk.le hb_lt hδ_eq
  obtain ⟨hj_eq, hr_eq⟩ :=
    shifted_logOffset_minPosShift hq ha1 ha2 hLk.le hb_lt hδ_eq hpk (by omega)
  obtain ⟨hlow, hup, hmir⟩ := shifted_sums hq ha1 ha2 (le_refl L) hLk.le hb_lt hδ_eq
  have hgt :=
    (shifted_pred_pos_setup hq hlam hdvd ha1 ha2 hb1 hb2 hLk.le hδ_eq hM_le hpk (by omega)).2.1
  refine ⟨hnd_δ, hgt.le,
    (le_div_iff_mul_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd ((2 * m - 1) / 3 + 1))).mpr
      (lt_of_lt_of_le hx_hi (Nat.pow_le_pow_right (by omega) hhi_le)),
    by rw [jBose_def, hj_eq], by rw [rBose_def, hr_eq], hlow, hup, hmir, fun d ↦ ?_⟩
  have hlam_lt : lam < q := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have := Int.emod_nonneg (d : ℤ) (by omega : (lam : ℤ) ≠ 0); rw [hzero _ le_rfl hLk]; omega

/-! ### Odd degree $m \ge 5$: Bose distance and `fDelta` evaluation -/

/-- Closed-form Bose distance of the narrow-sense BCH code `C_{(q, n, δ)}` of length
`n = (q ^ m - 1) / lam` for odd `m ≥ 5`, `1 ≤ lam`, `lam ∣ q - 1`, and `lam * δ = a * q ^ (h + k)
+ b` (`h = m / 2`) with `1 ≤ k ≤ (2 * m - 1) / 3 - h`, `1 ≤ a ≤ q - 1`, `lam ≤ b ≤ q ^ (h - k +
1)`, and `q ∤ b` (`q = Fintype.card F`). -/
theorem bchBoseDistance_shiftedPower_odd (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n k a b δ : ℕ} [NeZero n]
    (hm : Odd m) (hm5 : 5 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1)
    (hb1 : lam ≤ b) (hb2 : b ≤ Fintype.card F ^ (m / 2 - k + 1)) (hnd_b : ¬ Fintype.card F ∣ b)
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2 + k) + b) :
    bchBoseDistance F n β δ 1 =
      if a * Fintype.card F ^ (2 * k - 1) < b then δ
      else (a * Fintype.card F ^ (m / 2 + k) + a * Fintype.card F ^ (2 * k - 1)) / lam + 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have hp : m % 2 = 1 := Nat.odd_iff.mp hm
  have hto1 : (((m / 2 : ℕ) : ℤ) + (k : ℤ)).toNat = m / 2 + k := by omega
  have hto2 : (((m / 2 : ℕ) : ℤ) - (k : ℤ) + 1).toNat = m / 2 - k + 1 := by omega
  obtain ⟨hnd_δ, hδ_lo, hδ_hi, hjB, hrB, hlow, hup, hmir, hne_all⟩ :=
    shifted_bose_pos_setup hq hlam hdvd ha1 ha2 hb1 hb2 (by omega) (by omega) hnd_b hδ_eq
      (by omega : m / 2 + 1 ≤ m / 2 + k) (by omega) (by omega) (by omega)
  rw [show m / 2 + k - (m / 2 - k + 1) = 2 * k - 1 by omega] at hmir
  have hdHat : deltaHatOdd m (Fintype.card F) lam δ =
      a * Fintype.card F ^ (m / 2 + k) + a * Fintype.card F ^ (2 * k - 1) := by
    rw [deltaHatOdd_def, hjB, hrB, hto1, hto2, hup, hmir]
  rw [bchBoseDistance_narrowSense_odd F hm hm5 hlam hdvd hn hβ hδ_lo hδ_hi hnd_δ]
  dsimp only; rw [hjB, hrB, hto2, hmir, hlow, hdHat]
  by_cases hgt : a * Fintype.card F ^ (2 * k - 1) < b
  · simp [hgt]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
      ite_eq_left_iff.mpr fun h ↦ absurd (hne_all _) h]

private lemma sum_le5_eq1_Icc {m q lam k a δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (h3k : 3 * k ≤ m / 2 + 1)
    (hk_eq : kDelta m q lam δ = k) (hw_eq : wDelta m q lam δ = a * q ^ (m / 2 + k)) :
    ∑ i ∈ Finset.Icc (-(k : ℤ) + 1) k, ∑ t ∈ TiSet m q lam δ i,
        ((((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ) -
          (((mulPowFloor q t (2 * i - 2) + t) / lam : ℕ) : ℚ)) =
      ((a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * (k : ℤ) - 2) +
        ((a : ℚ) ^ 2 - 1) * ((k : ℚ) - 1) * ((q : ℚ) - 1) ^ 2 *
          (q : ℚ) ^ (2 * (k : ℤ) - 3)) / (lam : ℚ) := by
  trans ∑ i ∈ Finset.Icc (-(k : ℤ) + 1) k,
    if -(k : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) - 1 then
      ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 3) / (2 * (lam : ℚ))
    else (a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ))
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; rw [shifted_TiSet hq hk_eq hw_eq hi.2 (by omega),
      Finset.sum_congr rfl (fun t _ ↦ by
        simpa [show (2 * i - 2) + 1 = 2 * i - 1 by ring] using
          (cast_sub_mulPowFloor_div (lam := lam) (t := t) hq (2 * i - 2)))]
    exact le5_eq1 q lam k a i hq hlam hdvd hk1 ha1 (by omega) hi.1 hi.2
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  have hzpow2 : (q : ℚ) ^ (2 * k - 2) = (q : ℚ) ^ (2 * (k : ℤ) - 2) := by
    rw [← zpow_natCast, show ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 by omega]
  rcases eq_or_lt_of_le hk1 with rfl | hk2_lt
  · rw [show Finset.Icc (-((1 : ℕ) : ℤ) + 1) ((1 : ℕ) : ℤ) = {0, 1} by decide,
      Finset.sum_pair (by decide), hzpow2]; norm_num; field_simp [hlamQ]; ring
  · have hsplit : Finset.Icc (-(k : ℤ) + 1) k =
        insert (-(k : ℤ) + 1) (insert (k : ℤ) (Finset.Icc (-(k : ℤ) + 2) ((k : ℤ) - 1))) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hi) h,
      Finset.sum_const, Int.card_Icc,
      show ((k : ℤ) - 1 + 1 - (-(k : ℤ) + 2)).toNat = 2 * (k - 1) by omega, nsmul_eq_mul, hzpow2,
      show (q : ℚ) ^ (2 * k - 3) = (q : ℚ) ^ (2 * (k : ℤ) - 3) by
        rw [← zpow_natCast, show ((2 * k - 3 : ℕ) : ℤ) = 2 * (k : ℤ) - 3 by omega],
      Nat.cast_mul, Nat.cast_sub hk1]; push_cast; field_simp [hlamQ]; ring
private lemma odd_shifted_fDelta_decomp {m q lam k a b δ : ℕ} (hm : Odd m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2 - k + 1))
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    let mu := min (b - lam) (a * q ^ (2 * k - 1)); let w := a * q ^ (m / 2 + k)
    lam * (δ - 1) = w + (b - lam) ∧ fDelta m q lam δ =
      ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (2 * (k : ℤ) - 3) *
        ((a : ℚ) * ((q : ℚ) - 1) * (k : ℚ) + (a : ℚ) - (q : ℚ)) +
        ((((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ)) := by
  have hp : m % 2 = 1 := Nat.odd_iff.mp hm
  obtain ⟨hx_eq, hgt_δ, hk_eq, hs_eq, hw_eq, hlow, hmir, _⟩ :=
    shifted_pred_pos_setup hq hlam hdvd ha1 ha2 hb1 hb2 (by omega) hδ_eq
      (by omega : m / 2 + 1 ≤ m / 2 + k) (by omega) (by omega)
  rw [show m / 2 + k - (m / 2 - k + 1) = 2 * k - 1 by omega] at hmir
  have hmu_eq : muOdd m q lam δ = min (b - lam) (a * q ^ (2 * k - 1)) := by
    rw [muOdd_def, hk_eq, hs_eq, show (((m / 2 : ℕ) : ℤ) - (k : ℤ) + 1).toNat = m / 2 - k + 1 by
      omega, hlow, hmir]
  refine ⟨hx_eq, ?_⟩; rw [fDelta_of_gt hgt_δ]; dsimp only
  rw [hk_eq, sum_le5_eq1_Icc hq hlam hdvd hk1 ha1 ha2 (by omega) hk_eq hw_eq, hw_eq, hmu_eq]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  rw [show (q : ℚ) ^ (2 * (k : ℤ) - 2) = (q : ℚ) ^ (2 * (k : ℤ) - 3) * (q : ℚ) by
    rw [show 2 * (k : ℤ) - 2 = (2 * (k : ℤ) - 3) + 1 by ring, zpow_add₀ hq0, zpow_one]]
  field_simp [hlamQ]; ring

/-- Closed-form evaluation of `fDelta m q lam δ` when `m` is odd (`m ≥ 5`),
`lam * δ = a * q ^ (m / 2 + k) + b`, and `a * q ^ (2 * k - 1) + lam ≤ b`. -/
theorem fDelta_shiftedPower_odd {m q lam k a b δ : ℕ} (hm : Odd m) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ q - 1) (hb_ge : a * q ^ (2 * k - 1) + lam ≤ b) (hb2 : b ≤ q ^ (m / 2 - k + 1))
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    fDelta m q lam δ =
      ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) ^ 2 * (q : ℚ) ^ (2 * (k : ℤ) - 3) *
        (((q : ℚ) - 1) * (k : ℚ) + 1) := by
  obtain ⟨_, hf⟩ := odd_shifted_fDelta_decomp hm hq hlam hdvd hk1 hk2 ha1 ha2 (by omega) hb2 hδ_eq
  rw [min_eq_right (by omega), tail_diff_of_eq_pow hq hlam hdvd (by omega : 1 ≤ 2 * k - 1)] at hf
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [hf, show (q : ℚ) ^ (2 * k - 1 - 1) = (q : ℚ) ^ (2 * (k : ℤ) - 3) * (q : ℚ) by
    rw [← zpow_natCast, show ((2 * k - 1 - 1 : ℕ) : ℤ) = (2 * (k : ℤ) - 3) + 1 by omega,
      zpow_add₀ hq0, zpow_one]]; ring

/-- Closed-form evaluation of `(NCount q δ : ℚ) - fDelta m q lam δ` for odd `m` across both
regimes `a * q ^ (2 * k - 1) + lam ≤ b` and `b < a * q ^ (2 * k - 1) + lam`. -/
theorem NCount_sub_fDelta_shiftedPower_odd {m q lam k a b δ : ℕ} (hm : Odd m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2 - k + 1))
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    (NCount q δ : ℚ) - fDelta m q lam δ =
      if a * q ^ (2 * k - 1) + lam ≤ b then
        (NCount q δ : ℚ) - ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) ^ 2 *
          (q : ℚ) ^ (2 * (k : ℤ) - 3) * (((q : ℚ) - 1) * (k : ℚ) + 1)
      else
        ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) -
          ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (2 * (k : ℤ) - 3) *
            ((a : ℚ) * ((q : ℚ) - 1) * (k : ℚ) + (a : ℚ) - (q : ℚ)) := by
  by_cases hb_ge : a * q ^ (2 * k - 1) + lam ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb_ge h,
      fDelta_shiftedPower_odd hm hq hlam hdvd hk1 hk2 ha1 ha2 hb_ge hb2 hδ_eq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_ge]
    obtain ⟨hx_eq, hf⟩ := odd_shifted_fDelta_decomp hm hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq
    rw [min_eq_left (by omega)] at hf
    linarith [NCount_sub_tail_diff_of_eq_sub hq hlam hdvd (by omega) hx_eq, hf]

/-! ### Even degree $m \ge 4$, case $k = 0$: Bose distance, `fTildeDelta`, `gDelta`, and notes -/

private lemma even_zero_setup {m q lam a b δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b)
    (hb2 : b ≤ q ^ (m / 2)) (hδ_eq : lam * δ = a * q ^ (m / 2) + b) :
    1 ≤ δ ∧ (q ^ (m / 2) - 1) / lam + 1 < δ ∧ δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 ∧
      kDelta m q lam δ = 0 ∧ sDelta m q lam δ = 0 ∧ digit q (lam * (δ - 1)) (m / 2) = a ∧
      ∑ ℓ ∈ Finset.range (m / 2), digit q (lam * (δ - 1)) ℓ * q ^ ℓ = b - lam ∧
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + 1), digit q (lam * (δ - 1)) ℓ * q ^ ℓ = a * q ^ (m / 2) ∧
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + 1), digit q (lam * (δ - 1)) ℓ * q ^ (ℓ - m / 2) = a := by
  have hδ1 : 1 ≤ δ := by
    by_contra h0; rw [show δ = 0 by omega, mul_zero] at hδ_eq
    have := Nat.one_le_pow (m / 2) q (by omega); nlinarith
  have hx_eq : lam * (δ - 1) = a * q ^ (m / 2) + (b - lam) := by rw [Nat.mul_sub_one, hδ_eq]; omega
  obtain ⟨hx_lo, hx_hi, _, _, htop⟩ :=
    shifted_bounds_and_digits hq ha1 ha2 (le_refl (m / 2)) (by omega) hx_eq
  have hk0 : kDelta m q lam δ = 0 := by rw [kDelta_def]; exact logOffset_eq_zero hq hx_lo hx_hi
  have hs0 : sDelta m q lam δ = 0 := by
    rw [sDelta_def, minPosShift_def, logOffset_eq_zero hq hx_lo hx_hi]; dsimp only
    split_ifs with hne
    · have hm0 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
      have : 0 ≤ (m : ℤ) % 2 := Int.emod_nonneg _ (by omega); omega
    · rfl
  obtain ⟨hlow, hup, hmir⟩ :=
    shifted_sums hq ha1 ha2 (le_refl (m / 2)) (le_refl (m / 2)) (by omega) hx_eq
  rw [Nat.sub_self, pow_zero, mul_one] at hmir
  exact ⟨hδ1, delta_gt_div_add_one hq hlam hdvd (le_refl (m / 2)) hδ1 hx_lo,
    (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd (m / 2 + 1)) hδ1).mpr
      hx_hi, hk0, hs0, htop, hlow, hup, hmir⟩

/-- Closed-form Bose distance of the narrow-sense BCH code `C_{(q, n, δ)}` of length
`n = (q ^ m - 1) / lam` for even `m ≥ 4`, `1 ≤ lam`, `lam ∣ q - 1`, and `lam * δ = a * q ^ (m / 2)
+ b` with `1 ≤ a ≤ q - 1`, `lam ≤ b ≤ q ^ (m / 2)`, and `q ∤ b` (`q = Fintype.card F`). -/
theorem bchBoseDistance_shiftedPower_even_zero (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n a b δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1) (hb1 : lam ≤ b)
    (hb2 : b ≤ Fintype.card F ^ (m / 2)) (hnd_b : ¬ Fintype.card F ∣ b)
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2) + b) :
    bchBoseDistance F n β δ 1 = let q := Fintype.card F; let h := m / 2
      if a ≤ b then δ
      else if lam ∣ 2 * a then (a * q ^ h + a) / lam
      else if (a : ℤ) + lam - q ≠ (2 * a : ℤ) % lam then (a * q ^ h + a) / lam + 1
      else (a * q ^ h + a) / lam + 2 := by
  dsimp only; have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hb_lt : b < Fintype.card F ^ (m / 2) := lt_of_le_of_ne hb2 fun heq ↦
    hnd_b (heq ▸ dvd_pow_self (Fintype.card F) (by omega))
  have hnd_δ : ¬ Fintype.card F ∣ δ := fun hδ ↦ hnd_b
    ((dvd_b_iff_dvd_delta_of_shiftedPower hq hdvd (by omega) hδ_eq).1.mpr
      (dvd_mul_of_dvd_right hδ lam))
  obtain ⟨hx_lo, hx_hi, _, _, htop⟩ :=
    shifted_bounds_and_digits hq ha1 ha2 (le_refl (m / 2)) hb_lt hδ_eq
  have hgt_lo := (even_zero_setup hq hlam hdvd ha1 ha2 hb1 hb2 hδ_eq).2.1
  have hh_le : m / 2 + 1 ≤ (2 * m - 1) / 3 + 1 := by rcases hm with ⟨u, rfl⟩; omega
  have hδ_hi := (le_div_iff_mul_lt_pow hq hlam
    (dvd_pow_sub_one_of_dvd hdvd ((2 * m - 1) / 3 + 1))).mpr
    (lt_of_lt_of_le hx_hi (Nat.pow_le_pow_right (by omega) hh_le))
  have hj0 : logOffset m (Fintype.card F) (lam * δ) = 0 := logOffset_eq_zero hq hx_lo hx_hi
  have hr0 : rBose m (Fintype.card F) lam δ = 0 := by
    rw [rBose_def]; exact minPosShift_eq_zero_of_logOffset_zero hm hq hx_lo hj0
  have hjB : jBose m (Fintype.card F) lam δ = 0 := by rw [jBose_def, hj0]
  obtain ⟨hlow, hup, hmir⟩ :=
    shifted_sums hq ha1 ha2 (le_refl (m / 2)) (le_refl (m / 2)) hb_lt hδ_eq
  rw [Nat.sub_self, pow_zero, mul_one] at hmir
  have hdHat : deltaHatEven m (Fintype.card F) lam δ = a * Fintype.card F ^ (m / 2) + a := by
    rw [deltaHatEven_of_rBose_eq_zero hr0, hjB, add_zero, hup, hmir]
  have hsplit : a * Fintype.card F ^ (m / 2) + a =
      a * (Fintype.card F ^ (m / 2) - 1) + 2 * a := by
    zify [Nat.one_le_pow (m / 2) (Fintype.card F) (by omega)]; ring
  have hdvd_qh := dvd_mul_of_dvd_right (dvd_pow_sub_one_of_dvd hdvd (m / 2)) a
  have hdvd_iff : lam ∣ a * Fintype.card F ^ (m / 2) + a ↔ lam ∣ 2 * a :=
    hsplit ▸ Nat.dvd_add_right hdvd_qh
  have hmod_eq : ((a * Fintype.card F ^ (m / 2) + a : ℕ) : ℤ) % lam = (2 * (a : ℤ)) % lam := by
    rcases hdvd_qh with ⟨d, hd⟩; rw [hsplit, hd, show ((lam * d + 2 * a : ℕ) : ℤ) =
      2 * (a : ℤ) + (lam : ℤ) * d by push_cast; ring, Int.add_mul_emod_self_left]
  rw [bchBoseDistance_narrowSense_even_r_eq_zero F hm hm4 hlam hdvd hn hβ hgt_lo.le hδ_hi hnd_δ hr0]
  dsimp only; simp only [hjB, add_zero, Nat.sub_zero, hmir, hlow, htop, hdHat, hdvd_iff, hmod_eq]

/-- Closed-form evaluation of `fTildeDelta m q lam δ` when `lam * δ = a * q ^ (m / 2) + b` with
`1 ≤ a ≤ q - 1` and `lam ≤ b ≤ q ^ (m / 2)`. -/
theorem fTildeDelta_shiftedPower_even_zero {m q lam a b δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2))
    (hδ_eq : lam * δ = a * q ^ (m / 2) + b) :
    fTildeDelta m q lam δ =
      if b < a + lam then
        ((a : ℚ) + (b : ℚ) - (lam : ℚ)) / (lam : ℚ) - (((2 * a) / lam : ℕ) : ℚ) +
          ∑ t ∈ Finset.Icc 1 a, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ))
      else ∑ t ∈ Finset.Icc 1 a, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) := by
  obtain ⟨hδ1, hgt_lo, hle_hi, hk0, hs0, htop, hlow, hup, hmir⟩ :=
    even_zero_setup hq hlam hdvd ha1 ha2 hb1 hb2 hδ_eq
  have hw_eq : wDelta m q lam δ = a * q ^ (m / 2) := by
    rw [wDelta_def, hk0, hs0, add_zero, Int.toNat_natCast, add_zero, hup]
  have hmu_eq : muEven m q lam δ = min (b - lam) a := by
    rw [muEven_def, hk0, hs0, Nat.sub_zero, sub_zero, Int.toNat_natCast, add_zero, hlow, hmir]
  have hmu_div : muEven m q lam δ / q = 0 :=
    Nat.div_eq_of_lt (by rw [hmu_eq]; exact lt_of_le_of_lt (min_le_right _ _) (by omega))
  have hdiv_shift : ∀ u : ℕ,
      (u + a * q ^ (m / 2)) / lam = a * ((q ^ (m / 2) - 1) / lam) + (u + a) / lam := fun u ↦ by
    rcases dvd_pow_sub_one_of_dvd hdvd (m / 2) with ⟨d, hd⟩
    rw [show u + a * q ^ (m / 2) = (u + a) + lam * (a * d) by
        rw [show q ^ (m / 2) = lam * d + 1 by omega]; ring,
      Nat.add_mul_div_left _ _ hlam, hd, Nat.mul_div_cancel_left _ hlam, add_comm]
  have hsum_top := Finset.sum_Ico_succ_top ha1
    (fun t ↦ ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)))
  rw [show Finset.Ico 1 (a + 1) = Finset.Icc 1 a by
    ext t; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega] at hsum_top
  rw [fTildeDelta_of_Ioc hgt_lo hle_hi]; dsimp only
  rw [hmu_div, zero_add, hw_eq, htop, hdiv_shift,
    show a * q ^ (m / 2) / lam = a * ((q ^ (m / 2) - 1) / lam) + a / lam by
      simpa using hdiv_shift 0, hmu_eq]
  by_cases hlt : b < a + lam
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, min_eq_left (by omega)]
    have hdvd_ab : lam ∣ a + b - lam := by
      have h1 : a * (q ^ (m / 2) - 1) + (a + b - lam) = lam * (δ - 1) := by
        zify [Nat.one_le_pow (m / 2) q (by omega), show lam ≤ a + b by omega, hδ1]
        linarith [congrArg (Nat.cast (R := ℤ)) hδ_eq]
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_sub_one_of_dvd hdvd (m / 2)) a)).mp
        ⟨δ - 1, h1⟩
    rw [show b - lam + a = a + b - lam by omega, Nat.cast_add, Nat.cast_add,
      natCast_div_eq_div_of_dvd hlam hdvd_ab, Nat.cast_sub (by omega : lam ≤ a + b),
      Nat.cast_add]; linarith [hsum_top]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, min_eq_right (by omega), ← two_mul]
    push_cast; linarith [hsum_top]

/-- Closed-form evaluation of `gDelta m q lam δ` when `lam * δ = a * q ^ (m / 2) + b` with
`1 ≤ a ≤ q - 1` and `lam ≤ b ≤ q ^ (m / 2)`, preserving the exact floor around
`(a - 1)(3 + (-1) ^ lam) / (2 * lam)`. -/
theorem gDelta_shiftedPower_even_zero {m q lam a b δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2))
    (hδ_eq : lam * δ = a * q ^ (m / 2) + b) :
    gDelta m q lam δ =
      ⌊(((a : ℤ) - 1 : ℤ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ +
        if a + lam ≤ b ∧ lam ∣ 2 * a then 1 else 0 := by
  obtain ⟨_, hgt_lo, hle_hi, hk0, _, htop, hlow, _, hmir⟩ :=
    even_zero_setup hq hlam hdvd ha1 ha2 hb1 hb2 hδ_eq
  have htau : (tauDelta m q lam δ : ℤ) = if a + lam ≤ b ∧ lam ∣ 2 * a then 1 else 0 := by
    rw [tauDelta_def, hk0, add_zero, hmir, hlow, htop,
      show ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + 1), digit q (lam * (δ - 1)) ℓ = a by simp [htop]]
    have hiff : (a ≤ b - lam ∧ 0 < a ∧ lam ∣ 2 * a) ↔ (a + lam ≤ b ∧ lam ∣ 2 * a) :=
      ⟨fun ⟨h1, _, h3⟩ ↦ ⟨by omega, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨by omega, by omega, h3⟩⟩
    by_cases hcond : a + lam ≤ b ∧ lam ∣ 2 * a <;> simp [hcond, hiff.mpr, mt hiff.mp]
  rw [gDelta_of_Ioc hgt_lo hle_hi, htop, htau]

/-- Over `F = ZMod 7` (`q = 7`), with `m = 4`, `lam = 3`, `n = 800`, `k = 0`, `a = 2`, `b = 10`,
and `δ = 36`, all shifted-power `k = 0` hypotheses hold with `a + lam ≤ b` and `lam ∤ 2 * a`, yet
`gDelta 4 7 3 36 = 0` while the unfloored `(a - 1)(3 + (-1) ^ lam) / (2 * lam)` equals `1 / 3`,
and the unfloored dimension formula equals `2050 / 3 ≠ Module.finrank (ZMod 7) _`. -/
theorem counterexample_shiftedPower_eq69_unfloored :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    Even 4 ∧ 4 ≤ 4 ∧ 1 ≤ 3 ∧ 3 ∣ Fintype.card (ZMod 7) - 1 ∧
      800 = (Fintype.card (ZMod 7) ^ 4 - 1) / 3 ∧ 1 ≤ 2 ∧ 2 ≤ Fintype.card (ZMod 7) - 1 ∧
      3 ≤ 10 ∧ 10 ≤ Fintype.card (ZMod 7) ^ (4 / 2) ∧ ¬ Fintype.card (ZMod 7) ∣ 10 ∧
      3 * 36 = 2 * Fintype.card (ZMod 7) ^ (4 / 2) + 10 ∧ 2 + 3 ≤ 10 ∧ ¬ 3 ∣ 2 * 2 ∧
      gDelta 4 7 3 36 = 0 ∧
      (gDelta 4 7 3 36 : ℚ) ≠ ((2 : ℚ) - 1) * (3 + (-1 : ℚ) ^ (3 : ℕ)) / (2 * 3) ∧
      ∀ {E : Type} [Field E] [Algebra (ZMod 7) E] {β : E},
        IsPrimitiveRoot β 800 →
          (Module.finrank (ZMod 7) (narrowSenseBCHCode (ZMod 7) 800 β 36) : ℚ) ≠
            (800 : ℚ) - 4 * (NCount 7 36 : ℚ) +
              4 * (∑ t ∈ Finset.Icc 1 2, ((((2 * t) / 3 : ℕ) : ℚ) - ((t / 3 : ℕ) : ℚ))) -
              4 * ((2 : ℚ) - 1) * (3 + (-1 : ℚ) ^ (3 : ℕ)) / (4 * 3) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hg : gDelta 4 7 3 36 = 0 := by
    rw [gDelta_shiftedPower_even_zero (m := 4) (q := 7) (lam := 3) (a := 2) (b := 10) (δ := 36)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), add_zero]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, hg, by rw [hg]; norm_num,
    fun _ heq ↦ ?_⟩
  have hden := congrArg Rat.den heq
  have hsum : (∑ t ∈ Icc (1 : ℕ) 2, ((((2 * t) / 3 : ℕ) : ℚ) - ((t / 3 : ℕ) : ℚ))) = 1 := by
    rw [show Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]; norm_num
  rw [Rat.den_natCast, show NCount 7 36 = 30 by decide, hsum] at hden; norm_num at hden

/-! ### Even degree $m \ge 4$, case $k \ge 1$: Bose distance, defect, and counterexample -/

/-- Closed-form Bose distance of the narrow-sense BCH code `C_{(q, n, δ)}` of length
`n = (q ^ m - 1) / lam` for even `m ≥ 4`, `1 ≤ lam`, `lam ∣ q - 1`, and `lam * δ = a * q ^ (h + k)
+ b` (`h = m / 2`) with `1 ≤ k ≤ (2 * m - 1) / 3 - h`, `1 ≤ a ≤ q - 1`, `lam ≤ b ≤ q ^ (h - k)`,
and `q ∤ b` (`q = Fintype.card F`). Because `digit q (lam * δ) (h - k) = 0`, only the `δ` and
`⌊(a * q ^ (h + k) + a * q ^ (2 * k)) / lam⌋ + 1` regimes occur. -/
theorem bchBoseDistance_shiftedPower_even_pos (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n k a b δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1)
    (hb1 : lam ≤ b) (hb2 : b ≤ Fintype.card F ^ (m / 2 - k)) (hnd_b : ¬ Fintype.card F ∣ b)
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2 + k) + b) :
    bchBoseDistance F n β δ 1 =
      if a * Fintype.card F ^ (2 * k) < b then δ
      else (a * Fintype.card F ^ (m / 2 + k) + a * Fintype.card F ^ (2 * k)) / lam + 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have hp : m % 2 = 0 := Nat.even_iff.mp hm
  have h3k : 3 * k + 1 ≤ m / 2 := by rcases hm with ⟨u, rfl⟩; omega
  have hto1 : (((m / 2 : ℕ) : ℤ) + (k : ℤ)).toNat = m / 2 + k := by omega
  have hto2 : (((m / 2 : ℕ) : ℤ) - (k : ℤ)).toNat = m / 2 - k := by omega
  obtain ⟨hnd_δ, hδ_lo, hδ_hi, hjB, hrB, hlow, hup, hmir, hne_all⟩ :=
    shifted_bose_pos_setup hq hlam hdvd ha1 ha2 hb1 hb2 (by omega) (by omega) hnd_b hδ_eq
      (by omega : m / 2 ≤ m / 2 + k) (by omega) (by omega) (by omega)
  rw [show m / 2 + k - (m / 2 - k) = 2 * k by omega] at hmir
  have hr_ne : rBose m (Fintype.card F) lam δ ≠ 0 := by rw [hrB]; omega
  have hdHat : deltaHatEven m (Fintype.card F) lam δ =
      a * Fintype.card F ^ (m / 2 + k) + a * Fintype.card F ^ (2 * k) := by
    rw [deltaHatEven_def, hjB, hrB, hto1, hto2, hup, hmir]
  rw [bchBoseDistance_narrowSense_even_r_ne_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd_δ hr_ne]
  dsimp only; rw [hjB, hrB, hto2, hmir, hlow, hdHat]
  by_cases hgt : a * Fintype.card F ^ (2 * k) < b
  · simp [hgt]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
      ite_eq_left_iff.mpr fun h ↦ absurd (hne_all _) h]
private lemma even_pos_setup {m q lam k a b δ : ℕ} (hm : Even m) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2 - k))
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    3 * k + 1 ≤ m / 2 ∧ lam * (δ - 1) = a * q ^ (m / 2 + k) + (b - lam) ∧
      (q ^ (m / 2) - 1) / lam + 1 < δ ∧ (q ^ (m / 2 + 1) - 1) / lam + 1 < δ ∧
      kDelta m q lam δ = k ∧ wDelta m q lam δ = a * q ^ (m / 2 + k) ∧
      muEven m q lam δ = min (b - lam) (a * q ^ (2 * k)) ∧ digit q (lam * (δ - 1)) (m / 2) = 0 ∧
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + k + 1),
        digit q (lam * (δ - 1)) ℓ * q ^ (ℓ - m / 2) = a * q ^ k := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  have h3k : 3 * k + 1 ≤ m / 2 := by rcases hm with ⟨u, rfl⟩; omega
  obtain ⟨hx_eq, hgt_hi, hk_eq, hs_eq, hw_eq, hlow, hmir, hzero⟩ :=
    shifted_pred_pos_setup hq hlam hdvd ha1 ha2 hb1 hb2 (by omega) hδ_eq
      (by omega : m / 2 + 1 ≤ m / 2 + k) (by omega) (by omega)
  have hgt_lo := lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) 1)) 1) hgt_hi
  obtain ⟨_, _, hmir_h⟩ := shifted_sums hq ha1 ha2 (by omega : m / 2 - k ≤ m / 2) (by omega)
    (by omega : b - lam < q ^ (m / 2 - k)) hx_eq
  rw [show m / 2 + k - (m / 2 - k) = 2 * k by omega] at hmir
  rw [Nat.add_sub_cancel_left] at hmir_h
  have hto2 : (((m / 2 : ℕ) : ℤ) - (k : ℤ)).toNat = m / 2 - k := by omega
  exact ⟨h3k, hx_eq, hgt_lo, hgt_hi, hk_eq, hw_eq,
    by rw [muEven_def, hk_eq, hs_eq, hto2, hlow, hmir], hzero _ (by omega) (by omega), hmir_h⟩

/-- Closed-form evaluation of `gDelta m q lam δ` for even `m` (`1 ≤ k`),
`lam * δ = a * q ^ (m / 2 + k) + b`: `(a * (q - 1) * q ^ (k - 1)) / lam` when `lam` is odd and
`(2 * a * (q - 1) * q ^ (k - 1)) / lam` when `lam` is even. -/
theorem gDelta_shiftedPower_even_pos {m q lam k a b δ : ℕ} (hm : Even m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2 - k))
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    gDelta m q lam δ =
      if Odd lam then ((a * (q - 1) * q ^ (k - 1) / lam : ℕ) : ℤ)
      else ((2 * a * (q - 1) * q ^ (k - 1) / lam : ℕ) : ℤ) := by
  obtain ⟨_, _, hgt_lo, hgt_hi, hk_eq, _, _, hdig_h, hmir_h⟩ :=
    even_pos_setup hm hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq
  have htau0 : tauDelta m q lam δ = 0 := by rw [tauDelta_def, hdig_h]; simp
  have hphi : phiDelta m q lam δ = a * q ^ k - 1 := by rw [phiDelta_def, hk_eq, hmir_h]
  have hpowZ : (q : ℤ) ^ k = (q : ℤ) ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk1]
  have haqk1 : 1 ≤ a * q ^ (k - 1) := Nat.mul_pos ha1 (pow_pos (by omega) _)
  have haqk : 1 ≤ a * q ^ k := Nat.mul_pos ha1 (pow_pos (by omega) _)
  have hphi_split : a * q ^ k - 1 = (a * q ^ (k - 1)) * (q - 1) + (a * q ^ (k - 1) - 1) := by
    zify [haqk, haqk1, show 1 ≤ q by omega]; rw [hpowZ]; ring
  have hphi_div : (a * q ^ k - 1) / q = a * q ^ (k - 1) - 1 := by
    rw [show a * q ^ k - 1 = q * (a * q ^ (k - 1) - 1) + (q - 1) by
        zify [haqk, haqk1, show 1 ≤ q by omega]; rw [hpowZ]; ring,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [gDelta_of_gt hgt_lo hgt_hi]; dsimp only; rw [hphi, hphi_div, htau0, Nat.cast_zero, add_zero,
    floor_mul_three_add_neg_one_pow, floor_mul_three_add_neg_one_pow]
  rcases hdvd with ⟨d, hd⟩; by_cases hO : Odd lam <;> simp only [hO, ↓reduceIte]
  · rw [hphi_split, add_mul_div_sub_one hlam ⟨d, hd⟩, hd, Nat.mul_div_cancel_left _ hlam,
      show a * (lam * d) * q ^ (k - 1) = lam * (a * d * q ^ (k - 1)) by ring,
      Nat.mul_div_right _ hlam]; push_cast; ring
  · rw [show 2 * (a * q ^ k - 1) = (2 * a * q ^ (k - 1)) * (q - 1) + 2 * (a * q ^ (k - 1) - 1) by
        rw [hphi_split]; ring,
      add_mul_div_sub_one hlam ⟨d, hd⟩, hd, Nat.mul_div_cancel_left _ hlam,
      show 2 * a * (lam * d) * q ^ (k - 1) = lam * (2 * a * d * q ^ (k - 1)) by ring,
      Nat.mul_div_right _ hlam]; push_cast; ring
private lemma sum_le5_eq15_Icc {m q lam k a δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (h3k : 3 * k + 1 ≤ m / 2)
    (hk_eq : kDelta m q lam δ = k) (hw_eq : wDelta m q lam δ = a * q ^ (m / 2 + k)) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) k, ∑ t ∈ TiSet m q lam δ i,
        ((((mulPowFloor q t (2 * i) + t) / lam : ℕ) : ℚ) -
          (((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ)) =
      ((k : ℚ) - 1 / 2) * ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 *
          (q : ℚ) ^ (2 * k - 2) / (lam : ℚ) +
        (a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * k - 1) / (lam : ℚ) +
        (3 + (-1 : ℚ) ^ lam) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 1) /
          (4 * (lam : ℚ)) := by
  have hsub : ∀ (i : ℤ) (t : ℕ), ((((mulPowFloor q t (2 * i) + t) / lam : ℕ) : ℚ) -
      (((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ)) =
      (((mulPowFloor q t (2 * i) + t) / lam - (mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ) :=
    fun i t ↦ by simpa [show (2 * i - 1) + 1 = 2 * i by ring] using
      cast_sub_mulPowFloor_div (lam := lam) (t := t) hq (2 * i - 1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (0 : ℤ) ∈ _)]
  trans (((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ)) +
      (3 + (-1 : ℚ) ^ lam) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 1) /
        (4 * (lam : ℚ))) + ∑ i ∈ (Finset.Icc (-(k : ℤ)) k).erase 0,
      if -(k : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) - 1 then
        ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ))
      else (a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * k - 1) / (2 * (lam : ℚ))
  · congr 1
    · rw [shifted_TiSet hq hk_eq hw_eq (by omega) (by omega), sub_zero, Int.toNat_natCast]
      simp_rw [hsub 0]; rw [← lema12 q lam k a hq hlam hdvd hk1 ha1]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp [mulPowFloor_of_nonneg, mulPowFloor_of_neg, ← two_mul]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi_ne, hi_mem⟩ := Finset.mem_erase.mp hi; rw [Finset.mem_Icc] at hi_mem
      rw [shifted_TiSet hq hk_eq hw_eq hi_mem.2 (by omega)]; simp_rw [hsub i]
      exact le5_eq15 q lam k a i hq hlam hdvd hk1 ha1 (by omega) hi_mem.1 hi_mem.2 hi_ne
  have herase : (Finset.Icc (-(k : ℤ)) k).erase 0 =
      insert (-(k : ℤ)) (insert (k : ℤ) ((Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1)).erase 0)) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
  rw [herase,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_erase, Finset.mem_Icc]; omega),
    ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
    Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2) h,
    Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (0 : ℤ) ∈ _),
    Int.card_Icc, show ((k : ℤ) - 1 + 1 - (-(k : ℤ) + 1)).toNat - 1 = 2 * (k - 1) by omega,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hk1]
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  push_cast; field_simp [hlamQ]; ring

/-- Closed-form evaluation of `fTildeDelta m q lam δ` for even `m` (`1 ≤ k`),
`lam * δ = a * q ^ (m / 2 + k) + b`, across `a * q ^ (2 * k) + lam < b` and
`b ≤ a * q ^ (2 * k) + lam`. -/
theorem fTildeDelta_shiftedPower_even_pos {m q lam k a b δ : ℕ} (hm : Even m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2 - k))
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    fTildeDelta m q lam δ =
      (if a * q ^ (2 * k) + lam < b then
        ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) ^ 2 * (q : ℚ) ^ (2 * k - 2) *
          (((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + (q : ℚ))
      else
        (NCount q δ : ℚ) - ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) +
          ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (2 * k - 2) *
            ((a : ℚ) * ((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + ((a : ℚ) - 1) * (q : ℚ))) +
      if Odd lam then ((q : ℚ) - 1) / (2 * (lam : ℚ)) * (a : ℚ) * (q : ℚ) ^ (k - 1)
      else ((q : ℚ) - 1) / (2 * (lam : ℚ)) * ((2 * (a : ℚ) - 1) * (q : ℚ) ^ (k - 1) + 1) := by
  obtain ⟨h3k, hx_eq, hgt_lo, hgt_hi, hk_eq, hw_eq, hmu_eq, _, _⟩ :=
    even_pos_setup hm hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq
  rw [fTildeDelta_of_gt hgt_lo hgt_hi]; dsimp only
  rw [hk_eq, sum_le5_eq15_Icc hq hlam hdvd hk1 ha1 ha2 h3k hk_eq hw_eq, hw_eq, hmu_eq]
  have hpow2k : (q : ℚ) ^ (2 * k - 1) = (q : ℚ) ^ (2 * k - 2) * (q : ℚ) := by
    rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  have hpar : ((q : ℚ) - 1) / (2 * (lam : ℚ)) * ((q : ℚ) ^ (k - 1) + (1 + (-1 : ℚ) ^ lam) / 2) +
      (3 + (-1 : ℚ) ^ lam) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 1) / (4 * (lam : ℚ)) =
      if Odd lam then ((q : ℚ) - 1) / (2 * (lam : ℚ)) * (a : ℚ) * (q : ℚ) ^ (k - 1)
      else ((q : ℚ) - 1) / (2 * (lam : ℚ)) * ((2 * (a : ℚ) - 1) * (q : ℚ) ^ (k - 1) + 1) := by
    rcases Nat.even_or_odd lam with hE | hO
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hE), hE.neg_one_pow]
      field_simp [hlamQ]; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hO h, hO.neg_one_pow]; field_simp [hlamQ]; ring
  rw [show (q : ℚ) ^ (2 * (k : ℤ) - 2) = (q : ℚ) ^ (2 * k - 2) by
      rw [← zpow_natCast, show ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 by omega],
    show (q : ℚ) ^ ((k : ℤ) - 1) = (q : ℚ) ^ (k - 1) by
      rw [← zpow_natCast, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega], hpow2k,
    show ∀ x y z w : ℚ, x + y + z - w = x + y + (z - w) by intros; ring]
  by_cases hgt : a * q ^ (2 * k) + lam < b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, min_eq_right (by omega),
      tail_diff_of_eq_pow hq hlam hdvd (by omega : 1 ≤ 2 * k), hpow2k, ← hpar]
    field_simp [hlamQ]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, min_eq_left (by omega), ← hpar]
    have htail := NCount_sub_tail_diff_of_eq_sub hq hlam hdvd (by omega) hx_eq
    have hdiff : ((((b - lam + a * q ^ (m / 2 + k)) / lam : ℕ) : ℚ) -
        ((((b - lam) / q + a * q ^ (m / 2 + k)) / lam : ℕ) : ℚ)) =
        (NCount q δ : ℚ) - ((q : ℚ) - 1) / (lam : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) := by
      linarith
    rw [hdiff]; field_simp [hlamQ]; ring

/-- Four-regime closed-form identity for the even-degree dimension defect
`(m : ℚ) * ((NCount q δ : ℚ) - fTildeDelta m q lam δ) + (m : ℚ) / 2 * (gDelta m q lam δ : ℚ)` when
`1 ≤ k` and `lam * δ = a * q ^ (m / 2 + k) + b`. -/
theorem evenDefect_shiftedPower_pos {m q lam k a b δ : ℕ} (hm : Even m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2 - k))
    (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    (m : ℚ) * ((NCount q δ : ℚ) - fTildeDelta m q lam δ) +
        (m : ℚ) / 2 * (gDelta m q lam δ : ℚ) =
      if a * q ^ (2 * k) + lam < b ∧ Odd lam then
        (m : ℚ) * (NCount q δ : ℚ) - (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) ^ 2 *
          (q : ℚ) ^ (2 * k - 2) * (((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + (q : ℚ))
      else if a * q ^ (2 * k) + lam < b then
        (m : ℚ) * (NCount q δ : ℚ) - (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) ^ 2 *
          (q : ℚ) ^ (2 * k - 2) * (((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + (q : ℚ)) +
          (m : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) ^ (k - 1) - 1) / (2 * (lam : ℚ))
      else if Odd lam then
        (m : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) * (((q : ℚ) - 1) / (lam : ℚ)) -
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) * (q : ℚ) ^ (2 * k - 2) *
            ((a : ℚ) * ((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + ((a : ℚ) - 1) * (q : ℚ))
      else
        (m : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) * (((q : ℚ) - 1) / (lam : ℚ)) -
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) * (q : ℚ) ^ (2 * k - 2) *
            ((a : ℚ) * ((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + ((a : ℚ) - 1) * (q : ℚ)) +
          (m : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) ^ (k - 1) - 1) / (2 * (lam : ℚ)) := by
  rw [fTildeDelta_shiftedPower_even_pos hm hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq,
    gDelta_shiftedPower_even_pos hm hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq]
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  have hg : ∀ c : ℕ, (((c * (q - 1) * q ^ (k - 1) / lam : ℕ) : ℤ) : ℚ) =
      (c : ℚ) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 1) / (lam : ℚ) := fun c ↦ by
    rw [Int.cast_natCast,
      natCast_div_eq_div_of_dvd hlam (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd c) _)]
    push_cast [show 1 ≤ q by omega]; rfl
  by_cases hgt : a * q ^ (2 * k) + lam < b <;> by_cases hO : Odd lam <;>
    simp only [hgt, hO, and_self, and_false, false_and, ↓reduceIte, hg a, hg (2 * a),
      Nat.cast_mul, Nat.cast_ofNat] <;> (field_simp [hlamQ]; ring)

/-- Over `F = ZMod 3` (`q = 3`), with `m = 8`, `lam = 2`, `n = 3280`, `k = 1`, `a = 1`, `b = 5`,
and `δ = 124`, all hypotheses of the even-degree `1 ≤ k` shifted-power regime hold together with
`b ≤ a * 3 ^ (2 * k)` and `(a : ℤ) + lam - 3 = (2 * a : ℤ) % lam`, yet
`bchBoseDistance (ZMod 3) 3280 β 124 1 = 127 ≠ 128`. -/
theorem counterexample_shiftedPower_db2 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 3280) :
    Even 8 ∧ 4 ≤ 8 ∧ 1 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧
      3280 = (Fintype.card (ZMod 3) ^ 8 - 1) / 2 ∧ 1 ≤ 1 ∧ 1 ≤ (2 * 8 - 1) / 3 - 8 / 2 ∧
      1 ≤ 1 ∧ 1 ≤ Fintype.card (ZMod 3) - 1 ∧ 2 ≤ 5 ∧ 5 ≤ Fintype.card (ZMod 3) ^ (8 / 2 - 1) ∧
      ¬ Fintype.card (ZMod 3) ∣ 5 ∧ 2 * 124 = 1 * Fintype.card (ZMod 3) ^ (8 / 2 + 1) + 5 ∧
      5 ≤ 1 * Fintype.card (ZMod 3) ^ (2 * 1) ∧
      (1 : ℤ) + 2 - (Fintype.card (ZMod 3) : ℤ) = (2 * (1 : ℤ)) % 2 ∧
      bchBoseDistance (ZMod 3) 3280 β 124 1 = 127 ∧ bchBoseDistance (ZMod 3) 3280 β 124 1 ≠
        (1 * Fintype.card (ZMod 3) ^ (8 / 2 + 1) +
          1 * Fintype.card (ZMod 3) ^ (2 * 1)) / 2 + 2 := by
  have hdB : bchBoseDistance (ZMod 3) 3280 β 124 1 = 127 := by
    rw [bchBoseDistance_shiftedPower_even_pos (ZMod 3) (m := 8) (lam := 2) (n := 3280)
      (k := 1) (a := 1) (b := 5) (δ := 124) (by decide) (by decide) (by decide) (by decide)
      (by decide) hβ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, hdB, ?_⟩
  rw [hdB]; decide

/-- Unconditional existence of a finite extension `E` of `ZMod 3` and a primitive `3280`-th root
of unity `β : E` realizing `bchBoseDistance (ZMod 3) 3280 β 124 1 = 127 ≠ 128`. -/
theorem exists_counterexample_shiftedPower_db2 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (β : E),
      IsPrimitiveRoot β 3280 ∧ bchBoseDistance (ZMod 3) 3280 β 124 1 = 127 ∧
        bchBoseDistance (ZMod 3) 3280 β 124 1 ≠
          (1 * Fintype.card (ZMod 3) ^ (8 / 2 + 1) +
            1 * Fintype.card (ZMod 3) ^ (2 * 1)) / 2 + 2 := by
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (ZMod 3) (m := 8) (lam := 2) (by decide) (by decide)
      (by decide)
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra (ZMod 3) E := fAlg
  rw [show (Fintype.card (ZMod 3) ^ 8 - 1) / 2 = 3280 by decide] at hβ
  have hce := counterexample_shiftedPower_db2 hβ
  exact ⟨E, fField, fFin, fAlg, β, hβ, hce.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2510_02020
