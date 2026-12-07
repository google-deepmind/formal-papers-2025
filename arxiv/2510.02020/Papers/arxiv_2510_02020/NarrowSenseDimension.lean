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

public import Papers.arxiv_2510_02020.DimensionAssertions

import Mathlib.Tactic

/-!
# Dimension of Narrow-Sense BCH Codes of Length $(q^m - 1) / \lambda$

Formalizes the exact interval counts and Section 5 dimension theorem (Theorem `odda`, Eqs.
`(th31)` and repaired `(th311)`) for narrow-sense BCH codes $\mathcal{C}_{(q, n, \delta)}$ of
length $n = (q^m - 1) / \lambda$ with $\lambda \mid q - 1$ and $2 \le \delta \le
(q^{\lfloor (2m - 1)/3 \rfloor + 1} - 1) / \lambda + 1$ from Run Zheng, Nung-Sing Sze, and
Zejun Huang, *The dimension and Bose distance of some BCH codes of length
$\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `fTildeDeltaRepaired`, `fTildeDeltaRepaired_sub_fTildeDelta`,
  `fTildeDeltaRepaired_eq_fTildeDelta_of`, `card_Icc_inter_S_dvd_odd`,
  `card_Icc_inter_SH_dvd_even`, `card_Icc_inter_H_dvd_even`, `finrank_narrowSenseBCHCode_odd`,
  `finrank_narrowSenseBCHCode_even`, `finrank_narrowSenseBCHCode_even_eq_literal`,
  `counterexample_even_wf_th311`, `exists_counterexample_even_wf_th311`.
* **Source correspondence**: Section 5 proof of Theorem `odda` (Eqs. `(dz)`, `(ssxx)`, `(v7)`,
  repaired `(w3)`, `(even1)`, `(even2)`, `(j1)`, `(j2)`, `(jj1)`, `(jj2)`, `(th31)`, repaired
  `(th311)`).
* **Source notes**: In Section 5 (`L1018–1035`), `L1019` omits the parity factor
  $(3 + (-1)^\lambda) / 2$ multiplying $\frac{1}{2} q^{k - 1}$ in Assertion `as3` (dropping
  $\frac{1 - (-1)^\lambda}{2} \cdot \frac{(q - 1)^2}{2\lambda} q^{k - 1}$ for $1 \le k < k_\delta$
  when $\lambda$ is even). Consequently, Eq. `(wf)` (`fTildeDelta`) undercounts
  $|[1, \lambda(\delta - 1)] \cap (\mathcal{S} \cup \mathcal{H}) \cap \mathcal{D}_\lambda|$ by
  $\frac{q - 1}{2\lambda}(q^{k_\delta - 1} - 1)$ whenever $m \ge 14$ is even, $\lambda$ is even, and
  $k_\delta \ge 2$ (`counterexample_even_wf_th311`).
-/

public section

namespace Papers.arxiv_2510_02020

open Finset

/-! ### Repaired even-degree correction function `fTildeDeltaRepaired` -/

section RepairedCorrection

/-- Repaired $\widetilde{f}(\delta)$ matching the exact count
`|[1, lam * (δ - 1)] ∩ (S_set m q ∪ H_set m q) ∩ D_lam|` for even `m ≥ 4`. Differs from literal
Eq. `(wf)` (`fTildeDelta`) by `((q - 1) / (2 * lam)) * (q ^ (k_δ - 1) - 1)` when `lam` is even and
`k_δ ≥ 2`. -/
noncomputable def fTildeDeltaRepaired (m q lam delta : ℕ) : ℚ :=
  let h := m / 2
  if delta ≤ (q ^ h - 1) / lam + 1 then 0
  else if delta ≤ (q ^ (h + 1) - 1) / lam + 1 then fTildeDelta m q lam delta
  else
    let k := kDelta m q lam delta; let w := wDelta m q lam delta; let mu := muEven m q lam delta
    (q : ℚ) ^ (2 * (k : ℤ) - 2) * ((k : ℚ) - 1 / 2) * (((q : ℚ) - 1) ^ 2 / (lam : ℚ)) +
      ((q : ℚ) - 1) / (4 * (lam : ℚ)) * (3 + (-1 : ℚ) ^ lam) * (q : ℚ) ^ ((k : ℤ) - 1) +
      (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
      ∑ i ∈ Finset.Icc (-(k : ℤ)) k, ∑ t ∈ TiSet m q lam delta i,
        ((((mulPowFloor q t (2 * i) + t) / lam : ℕ) : ℚ) -
          (((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ))

/-- First branch lemma for `fTildeDeltaRepaired` when `δ ≤ (q ^ (m / 2) - 1) / lam + 1`. -/
theorem fTildeDeltaRepaired_of_le {m q lam delta : ℕ} (h : delta ≤ (q ^ (m / 2) - 1) / lam + 1) :
    fTildeDeltaRepaired m q lam delta = 0 := by simp [fTildeDeltaRepaired, h]

/-- Middle branch lemma for `fTildeDeltaRepaired` when
`(q ^ (m / 2) - 1) / lam + 1 < δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1`. -/
theorem fTildeDeltaRepaired_of_Ioc {m q lam delta : ℕ} (h1 : (q ^ (m / 2) - 1) / lam + 1 < delta)
    (h2 : delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1) :
    fTildeDeltaRepaired m q lam delta = fTildeDelta m q lam delta := by
  simp [fTildeDeltaRepaired, not_le.mpr h1, h2]

/-- Upper branch lemma for `fTildeDeltaRepaired` when `(q ^ (m / 2 + 1) - 1) / lam + 1 < δ`. -/
theorem fTildeDeltaRepaired_of_gt {m q lam delta : ℕ} (h1 : (q ^ (m / 2) - 1) / lam + 1 < delta)
    (h2 : (q ^ (m / 2 + 1) - 1) / lam + 1 < delta) :
    fTildeDeltaRepaired m q lam delta =
      let k := kDelta m q lam delta; let w := wDelta m q lam delta; let mu := muEven m q lam delta
      (q : ℚ) ^ (2 * (k : ℤ) - 2) * ((k : ℚ) - 1 / 2) * (((q : ℚ) - 1) ^ 2 / (lam : ℚ)) +
        ((q : ℚ) - 1) / (4 * (lam : ℚ)) * (3 + (-1 : ℚ) ^ lam) * (q : ℚ) ^ ((k : ℤ) - 1) +
        (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
        ∑ i ∈ Finset.Icc (-(k : ℤ)) k, ∑ t ∈ TiSet m q lam delta i,
          ((((mulPowFloor q t (2 * i) + t) / lam : ℕ) : ℚ) -
            (((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ)) := by
  simp [fTildeDeltaRepaired, not_le.mpr h1, not_le.mpr h2]

/-- Exact discrepancy between `fTildeDeltaRepaired` and literal `fTildeDelta` (Eq. `(wf)`). -/
theorem fTildeDeltaRepaired_sub_fTildeDelta (m q lam delta : ℕ) :
    fTildeDeltaRepaired m q lam delta - fTildeDelta m q lam delta =
      if delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 ∨ Odd lam then 0
      else ((q : ℚ) - 1) / (2 * (lam : ℚ)) * ((q : ℚ) ^ ((kDelta m q lam delta : ℤ) - 1) - 1) := by
  by_cases h1 : delta ≤ (q ^ (m / 2) - 1) / lam + 1
  · have h2 : delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 := by
      have : (q ^ (m / 2) - 1) / lam ≤ (q ^ (m / 2 + 1) - 1) / lam := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · exact Nat.div_le_div_right (by cases m / 2 <;> simp)
        · exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right hq (by omega)) 1)
      omega
    rw [fTildeDeltaRepaired_of_le h1, fTildeDelta_of_le h1, sub_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h2) h]
  · by_cases h2 : delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1
    · rw [fTildeDeltaRepaired_of_Ioc (not_le.mp h1) h2, sub_self,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h2) h]
    · rw [fTildeDeltaRepaired_of_gt (not_le.mp h1) (not_le.mp h2),
        fTildeDelta_of_gt (not_le.mp h1) (not_le.mp h2)]
      dsimp only
      rcases Nat.even_or_odd lam with hE | hO
      · simp only [h2, Nat.not_odd_iff_even.mpr hE, or_self, ↓reduceIte, hE.neg_one_pow]
        ring
      · simp only [h2, hO, or_true, ↓reduceIte, hO.neg_one_pow]; ring

/-- `fTildeDeltaRepaired` equals literal `fTildeDelta` whenever `lam` is odd,
`δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1`, or `kDelta m q lam δ = 1`. -/
theorem fTildeDeltaRepaired_eq_fTildeDelta_of {m q lam delta : ℕ}
    (h : Odd lam ∨ delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 ∨ kDelta m q lam delta = 1) :
    fTildeDeltaRepaired m q lam delta = fTildeDelta m q lam delta := by
  have hsub := fTildeDeltaRepaired_sub_fTildeDelta m q lam delta
  rcases h with hO | hle | hk1
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (Or.inr hO) hc] at hsub; linarith
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (Or.inl hle) hc] at hsub; linarith
  · split_ifs at hsub
    · linarith
    · rw [hk1, Nat.cast_one, sub_self, zpow_zero, sub_self, mul_zero] at hsub; linarith

/-- For even `m` with `4 ≤ m ≤ 12` and `δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1`,
`fTildeDeltaRepaired` agrees unconditionally with literal `fTildeDelta`. -/
theorem fTildeDeltaRepaired_eq_fTildeDelta_of_le_twelve {m q lam delta : ℕ} (hm : Even m)
    (hm4 : 4 ≤ m) (hm12 : m ≤ 12) (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1)
    (hδ1 : 1 ≤ delta) (hδ_hi : delta ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    fTildeDeltaRepaired m q lam delta = fTildeDelta m q lam delta := by
  by_cases hle : delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1
  · exact fTildeDeltaRepaired_eq_fTildeDelta_of (Or.inr (Or.inl hle))
  · have hx_hi := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
      hδ1).mp hδ_hi
    have hx_lo : q ^ (m / 2 + 1) ≤ lam * (delta - 1) := by_contra fun hlt ↦
      hle ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mpr
        (not_le.mp hlt))
    have hx_half : q ^ (m / 2) ≤ lam * (delta - 1) :=
      le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) hx_lo
    have hk_lo : 1 ≤ kDelta m q lam delta := by
      have := sub_le_logOffset_of_pow_le (m := m) hq hx_lo; rw [kDelta_def]; omega
    have hk_hi : kDelta m q lam delta ≤ (2 * m - 1) / 3 - m / 2 := by
      have := add_logOffset_lt_of_lt_pow hq hx_half hx_hi; rw [kDelta_def]; omega
    rcases hm with ⟨u, rfl⟩
    have hk1 : kDelta (u + u) q lam delta = 1 := by omega
    exact fTildeDeltaRepaired_eq_fTildeDelta_of (Or.inr (Or.inr hk1))

end RepairedCorrection

/-! ### Exact interval counts `(dz)`, `(even1)`, and `(even2)` -/

section IntervalCounts

private lemma filter_inter_Ico_add_Icc {a b c : ℕ} (S : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hab : a ≤ b) (hbc : b ≤ c) :
    #(((Finset.Icc a c) ∩ S).filter P) =
      #(((Finset.Ico a b) ∩ S).filter P) + #(((Finset.Icc b c) ∩ S).filter P) := by
  have hun : Finset.Icc a c = Finset.Ico a b ∪ Finset.Icc b c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hun, Finset.union_inter_distrib_right, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
  omega

private lemma filter_inter_Ico_add_Ico {a b c : ℕ} (S : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hab : a ≤ b) (hbc : b ≤ c) :
    #(((Finset.Ico a c) ∩ S).filter P) =
      #(((Finset.Ico a b) ∩ S).filter P) + #(((Finset.Ico b c) ∩ S).filter P) := by
  have hun : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  rw [hun, Finset.union_inter_distrib_right, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at hx1 hx2; omega

private lemma Ico_inter_S_small_odd_eq_empty {m q : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hq : 2 ≤ q) :
    Finset.Ico 1 (q ^ (m / 2 + 1)) ∩ S_set m q = ∅ := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
  rw [Finset.mem_inter, Finset.mem_Ico, mem_S_set] at ha
  exact ha.2.2.2.2 ((isCosetLeader_iff_not_dvd_odd_of_three_le hm (by omega) hq
    ha.1.1 ha.1.2.le).mpr ha.2.2.2.1)

private lemma Ico_inter_SH_small_even_eq_empty {m q : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q) :
    Finset.Ico 1 (q ^ (m / 2)) ∩ (S_set m q ∪ H_set m q) = ∅ := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
  rw [Finset.mem_inter, Finset.mem_Ico, Finset.mem_union] at ha
  have ha_le2 : a ≤ 2 * q ^ (m / 2) := ha.1.2.le.trans (by omega)
  rcases ha.2 with haS | haH
  · rw [mem_S_set] at haS
    exact haS.2.2.2 ((isCosetLeader_iff_not_dvd_even_of_four_le hm hm4 hq ha.1.1 ha_le2).mpr
      haS.2.2.1)
  · rw [mem_H_set] at haH
    have ha_lt3 : a < q ^ (m - m / 3) :=
      lt_of_lt_of_le ha.1.2 (Nat.pow_le_pow_right (by omega) (by omega))
    have hcard := card_coset_even_lt_of_four_le hm hm4 hq ha.1.1 ha_lt3
    rw [haH.2.2.2] at hcard
    have hfix : (a * q ^ (m / 2)) % (q ^ m - 1) = a := by split_ifs at hcard with hc <;> omega
    have hqm : q ^ m = q ^ (m / 2) * q ^ (m / 2) := by
      rw [← pow_add]; congr 1; rcases hm with ⟨u, rfl⟩; omega
    have hqh : 2 ≤ q ^ (m / 2) := hq.trans (Nat.le_self_pow (by omega) q)
    have hmul_lt : a * q ^ (m / 2) < q ^ m - 1 := by
      have h1 : a * q ^ (m / 2) ≤ (q ^ (m / 2) - 1) * q ^ (m / 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.sub_mul, one_mul, ← hqm] at h1; omega
    rw [Nat.mod_eq_of_lt hmul_lt] at hfix
    have : a * 2 ≤ a * q ^ (m / 2) := Nat.mul_le_mul_left a hqh; omega

private lemma card_Ico_pow_inter_S_dvd_odd {m q lam k : ℕ} (hm : Odd m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) :
    (#(((Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1))) ∩ S_set m q).filter
      (fun a ↦ lam ∣ a)) : ℚ) =
      (((q : ℚ) - 1) ^ 3 * ((q : ℚ) + 1) * ((k : ℚ) - 1) * (q : ℚ) ^ (2 * k - 3) +
        ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 1)) / (lam : ℚ) := by
  rw [Finset.inter_comm, S_inter_Ico_eq_biUnion_AkSet hm (by omega) hq hk1 hk2,
    Finset.filter_biUnion, Finset.card_biUnion]
  · push_cast
    have hterm : ∑ i ∈ Finset.Icc (-(k : ℤ) + 1) k,
        (#((AkSet m q k i).filter (fun a ↦ lam ∣ a)) : ℚ) =
        ∑ i ∈ Finset.Icc (-(k : ℤ) + 1) k,
          if -(k : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) - 1 then
            ((q : ℚ) - 1) ^ 3 * ((q : ℚ) + 1) * (q : ℚ) ^ (2 * k - 3) / (2 * (lam : ℚ))
          else ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 1) / (2 * (lam : ℚ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact card_AkSet_dvd_odd hm hm4 hq hlam hdvd hk1 hk2 hi.1 hi.2
    rw [hterm]
    have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
    rcases eq_or_lt_of_le hk1 with rfl | hk2_lt
    · rw [show Finset.Icc (-((1 : ℕ) : ℤ) + 1) ((1 : ℕ) : ℤ) = {0, 1} by decide,
        Finset.sum_pair (by decide)]
      norm_num; field_simp [hlamQ]; ring
    · have hsplit : Finset.Icc (-(k : ℤ) + 1) k =
          insert (-(k : ℤ) + 1) (insert (k : ℤ) (Finset.Icc (-(k : ℤ) + 2) ((k : ℤ) - 1))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hi) h,
        Finset.sum_const, Int.card_Icc,
        show ((k : ℤ) - 1 + 1 - (-(k : ℤ) + 2)).toNat = 2 * (k - 1) by omega, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_sub hk1]
      push_cast; field_simp [hlamQ]; ring
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]; intro a hai haj
    exact Finset.disjoint_left.mp (pairwiseDisjoint_AkSet (by omega) hk1 hk2 hi hj hij)
      (Finset.mem_filter.mp hai).1 (Finset.mem_filter.mp haj).1

private lemma card_Ico_pow_kDelta_inter_S_dvd_odd {m q lam K : ℕ} (hm : Odd m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hK1 : 1 ≤ K)
    (hK2 : K ≤ (2 * m - 1) / 3 - m / 2 + 1) :
    (#(((Finset.Ico (q ^ (m / 2 + 1)) (q ^ (m / 2 + K))) ∩ S_set m q).filter
      (fun a ↦ lam ∣ a)) : ℚ) =
      ((q : ℚ) - 1) ^ 2 / (lam : ℚ) * ((K : ℚ) - 1) * (q : ℚ) ^ (2 * (K : ℤ) - 3) := by
  revert hK2
  induction K, hK1 using Nat.le_induction with
  | base => intro _; simp
  | succ K hK1 ih =>
    intro hK2
    have hq0 : 0 < q := by omega
    have hsplit := filter_inter_Ico_add_Ico (S := S_set m q) (fun a ↦ lam ∣ a)
      (Nat.pow_le_pow_right hq0 (by omega : m / 2 + 1 ≤ m / 2 + K))
      (Nat.pow_le_pow_right hq0 (by omega : m / 2 + K ≤ m / 2 + K + 1))
    rw [show m / 2 + (K + 1) = m / 2 + K + 1 by omega, hsplit, Nat.cast_add, ih (by omega),
      card_Ico_pow_inter_S_dvd_odd hm hm4 hq hlam hdvd hK1 (by omega)]
    have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
    rcases eq_or_lt_of_le hK1 with rfl | hK2_lt
    · norm_num [show (2 : ℤ) * ((1 + 1 : ℕ) : ℤ) - 3 = 1 by decide]
      field_simp [hlamQ]
    · rw [show (q : ℚ) ^ (2 * ((K + 1 : ℕ) : ℤ) - 3) = (q : ℚ) ^ (2 * K - 1) by
          rw [← zpow_natCast, show ((2 * K - 1 : ℕ) : ℤ) = 2 * ((K + 1 : ℕ) : ℤ) - 3 by omega],
        show (q : ℚ) ^ (2 * (K : ℤ) - 3) = (q : ℚ) ^ (2 * K - 3) by
          rw [← zpow_natCast, show ((2 * K - 3 : ℕ) : ℤ) = 2 * (K : ℤ) - 3 by omega],
        show (q : ℚ) ^ (2 * K - 1) = (q : ℚ) ^ (2 * K - 3) * (q : ℚ) ^ 2 by
          rw [← pow_add, show 2 * K - 3 + 2 = 2 * K - 1 by omega]]
      push_cast; field_simp [hlamQ]; ring

/-- **Eq. `(dz)`**: counts multiples of `lam` in `[1, lam * (δ - 1)] ∩ S_set m q` for odd
`m ≥ 5`. -/
theorem card_Icc_inter_S_dvd_odd {m q lam δ : ℕ} (hm : Odd m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ1 : 1 ≤ δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (#(((Finset.Icc 1 (lam * (δ - 1))) ∩ S_set m q).filter (fun a ↦ lam ∣ a)) : ℚ) =
      fDelta m q lam δ := by
  have hm5 : 5 ≤ m := by have := Nat.odd_iff.mp hm; omega
  by_cases hδ_lo : δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1
  · rw [fDelta_of_le hδ_lo]
    have hx_lt := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
      hδ1).mp hδ_lo
    have hsub : Finset.Icc 1 (lam * (δ - 1)) ∩ S_set m q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have ha' := Finset.mem_inter.mp ha
      have ha0 : a ∈ Finset.Ico 1 (q ^ (m / 2 + 1)) ∩ S_set m q :=
        Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ha'.1).1,
          lt_of_le_of_lt (Finset.mem_Icc.mp ha'.1).2 hx_lt⟩, ha'.2⟩
      rw [Ico_inter_S_small_odd_eq_empty hm hm5 hq] at ha0; simp at ha0
    simp [hsub]
  · have hδ_gt : (q ^ (m - m / 2) - 1) / lam + 1 < δ := by
      rw [show m - m / 2 = m / 2 + 1 by rcases hm with ⟨u, rfl⟩; omega]; exact not_le.mp hδ_lo
    have hx_lo : q ^ (m / 2 + 1) ≤ lam * (δ - 1) := by_contra fun hlt ↦
      hδ_lo ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mpr
        (not_le.mp hlt))
    have hx_half : q ^ (m / 2) ≤ lam * (δ - 1) :=
      le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) hx_lo
    have hx_hi := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
      hδ1).mp hδ_hi
    have hk1 : 1 ≤ kDelta m q lam δ := by
      have := sub_le_logOffset_of_pow_le (m := m) hq hx_lo; rw [kDelta_def]; omega
    have hk2 : kDelta m q lam δ ≤ (2 * m - 1) / 3 - m / 2 := by
      have := add_logOffset_lt_of_lt_pow hq hx_half hx_hi; rw [kDelta_def]; omega
    have hq_le_w : q ^ (m / 2 + kDelta m q lam δ) ≤ wDelta m q lam δ :=
      pow_le_wDelta hq hx_half (by rw [Nat.odd_iff.mp hm]; exact hk1)
    have hw_le : wDelta m q lam δ ≤ lam * (δ - 1) :=
      wDelta_le_self hq (kDelta_sDelta_bounds hq hx_half
        (by rw [Nat.odd_iff.mp hm]; exact hk1)).2.1
    have hpow_le : q ^ (m / 2 + 1) ≤ q ^ (m / 2 + kDelta m q lam δ) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [filter_inter_Ico_add_Icc (S := S_set m q) (fun a ↦ lam ∣ a) (Nat.one_le_pow _ _ (by omega))
        (le_trans hpow_le (le_trans hq_le_w hw_le)),
      Ico_inter_S_small_odd_eq_empty hm hm5 hq, Finset.filter_empty, Finset.card_empty,
      zero_add,
      filter_inter_Ico_add_Icc (S := S_set m q) (fun a ↦ lam ∣ a) hpow_le (le_trans hq_le_w hw_le),
      filter_inter_Ico_add_Icc (S := S_set m q) (fun a ↦ lam ∣ a) hq_le_w hw_le,
      Nat.cast_add, Nat.cast_add,
      card_Ico_pow_kDelta_inter_S_dvd_odd hm hm4 hq hlam hdvd hk1 (by omega),
      card_Ico_wDelta_inter_S_odd hm hm4 hq hlam hdvd hδ_gt hδ_hi,
      card_Icc_wDelta_inter_S_odd hm hm4 hq hlam hdvd hδ_gt hδ_hi,
      fDelta_of_gt (not_le.mp hδ_lo)]
    have hcast : (((muOdd m q lam δ + wDelta m q lam δ) / lam -
        (muOdd m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) =
        (((muOdd m q lam δ + wDelta m q lam δ) / lam : ℕ) : ℚ) -
        (((muOdd m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) :=
      Nat.cast_sub (Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_self _ _) _))
    dsimp only; rw [hcast]; ring

private lemma card_Ico_pow_inter_SH_dvd_even {m q lam k : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) :
    (#(((Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1))) ∩
        (S_set m q ∪ H_set m q)).filter (fun a ↦ lam ∣ a)) : ℚ) =
      ((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) ^ 3 * ((q : ℚ) + 1) * (q : ℚ) ^ (2 * k - 2) / (lam : ℚ) +
        ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k) / (lam : ℚ) +
        (3 + (-1 : ℚ) ^ lam) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (k - 1) / (4 * (lam : ℚ)) := by
  rw [Finset.inter_comm, SH_inter_Ico_eq_biUnion_BkSet hm hm4 hq hk2,
    Finset.filter_biUnion, Finset.card_biUnion]
  · push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (0 : ℤ) ∈ _)]
    have h0 := card_BkSet_zero_dvd_even hm hm4 hq hlam hdvd hk2
    have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
    have h0_eq : (#((BkSet m q k 0).filter (fun a ↦ lam ∣ a)) : ℚ) =
        ((q : ℚ) - 1) ^ 2 * ((q : ℚ) ^ (2 * k) - (q : ℚ) ^ (2 * k - 2)) / (2 * (lam : ℚ)) +
          (3 + (-1 : ℚ) ^ lam) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (k - 1) / (4 * (lam : ℚ)) := by
      rw [h0]; simp only [ite_eq_right (by omega : k ≠ 0)]
      rcases Nat.even_or_odd lam with hE | hO
      · simp only [Nat.not_odd_iff_even.mpr hE, ↓reduceIte, hE.neg_one_pow]
        field_simp [hlamQ]; ring
      · simp only [hO, ↓reduceIte, hO.neg_one_pow]; field_simp [hlamQ]; ring
    have hne : ∑ i ∈ (Finset.Icc (-(k : ℤ)) k).erase 0,
        (#((BkSet m q k i).filter (fun a ↦ lam ∣ a)) : ℚ) =
        ∑ i ∈ (Finset.Icc (-(k : ℤ)) k).erase 0,
          if -(k : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) - 1 then
            ((q : ℚ) - 1) ^ 3 * ((q : ℚ) + 1) * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ))
          else ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k) / (2 * (lam : ℚ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨hi0, hi_mem⟩ := Finset.mem_erase.mp hi; rw [Finset.mem_Icc] at hi_mem
        exact card_BkSet_dvd_even hm hm4 hq hlam hdvd hk1 hk2 hi_mem.1 hi_mem.2 hi0
    have herase : (Finset.Icc (-(k : ℤ)) k).erase 0 =
        insert (-(k : ℤ)) (insert (k : ℤ) ((Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1)).erase 0)) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hne, herase,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_erase, Finset.mem_Icc]; omega),
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2) h,
      Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (0 : ℤ) ∈ _),
      Int.card_Icc, show ((k : ℤ) - 1 + 1 - (-(k : ℤ) + 1)).toNat - 1 = 2 * (k - 1) by omega,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hk1, h0_eq]
    have hq_rel : (q : ℚ) ^ (2 * k) = (q : ℚ) ^ (2 * k - 2) * (q : ℚ) ^ 2 := by
      rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
    push_cast; rw [hq_rel]; field_simp [hlamQ]; ring
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]; intro a hai haj
    exact Finset.disjoint_left.mp (pairwiseDisjoint_BkSet hm hm4 hk2 hi hj hij)
      (Finset.mem_filter.mp hai).1 (Finset.mem_filter.mp haj).1

private lemma card_Ico_pow_kDelta_inter_SH_dvd_even {m q lam K : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hK1 : 1 ≤ K)
    (hK2 : K ≤ (2 * m - 1) / 3 - m / 2 + 1) :
    (#(((Finset.Ico (q ^ (m / 2)) (q ^ (m / 2 + K))) ∩ (S_set m q ∪ H_set m q)).filter
      (fun a ↦ lam ∣ a)) : ℚ) =
      (q : ℚ) ^ (2 * (K : ℤ) - 2) * ((K : ℚ) - 1 / 2) * (((q : ℚ) - 1) ^ 2 / (lam : ℚ)) +
        ((q : ℚ) - 1) / (4 * (lam : ℚ)) * (3 + (-1 : ℚ) ^ lam) * (q : ℚ) ^ ((K : ℤ) - 1) := by
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  have hq0 : 0 < q := by omega
  induction K, hK1 using Nat.le_induction with
  | base =>
    rw [show Finset.Ico (q ^ (m / 2)) (q ^ (m / 2 + 1)) ∩ (S_set m q ∪ H_set m q) =
        BkSet m q 0 0 by
      rw [Finset.inter_comm, show m / 2 = m / 2 + 0 by rfl,
        SH_inter_Ico_eq_biUnion_BkSet hm hm4 hq (by omega)]
      simp [Finset.Icc_self]]
    rw [card_BkSet_zero_dvd_even hm hm4 hq hlam hdvd (by omega)]
    simp only [↓reduceIte, Nat.cast_one, mul_one, sub_self, zpow_zero]
    rcases Nat.even_or_odd lam with hE | hO
    · simp only [Nat.not_odd_iff_even.mpr hE, ↓reduceIte, hE.neg_one_pow]
      field_simp [hlamQ]; ring
    · simp only [hO, ↓reduceIte, hO.neg_one_pow]; field_simp [hlamQ]; ring
  | succ K hK1 ih =>
    have hsplit := filter_inter_Ico_add_Ico (S := S_set m q ∪ H_set m q) (fun a ↦ lam ∣ a)
      (Nat.pow_le_pow_right hq0 (by omega : m / 2 ≤ m / 2 + K))
      (Nat.pow_le_pow_right hq0 (by omega : m / 2 + K ≤ m / 2 + K + 1))
    rw [show m / 2 + (K + 1) = m / 2 + K + 1 by omega, hsplit, Nat.cast_add, ih (by omega),
      card_Ico_pow_inter_SH_dvd_even hm hm4 hq hlam hdvd hK1 (by omega)]
    rw [show (q : ℚ) ^ (2 * ((K + 1 : ℕ) : ℤ) - 2) = (q : ℚ) ^ (2 * K) by
        rw [← zpow_natCast, show ((2 * K : ℕ) : ℤ) = 2 * ((K + 1 : ℕ) : ℤ) - 2 by omega],
      show (q : ℚ) ^ (2 * (K : ℤ) - 2) = (q : ℚ) ^ (2 * K - 2) by
        rw [← zpow_natCast, show ((2 * K - 2 : ℕ) : ℤ) = 2 * (K : ℤ) - 2 by omega],
      show (q : ℚ) ^ (((K + 1 : ℕ) : ℤ) - 1) = (q : ℚ) ^ K by
        rw [← zpow_natCast, show (K : ℤ) = ((K + 1 : ℕ) : ℤ) - 1 by omega],
      show (q : ℚ) ^ ((K : ℤ) - 1) = (q : ℚ) ^ (K - 1) by
        rw [← zpow_natCast, show ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 by omega],
      show (q : ℚ) ^ (2 * K) = (q : ℚ) ^ (2 * K - 2) * (q : ℚ) ^ 2 by
        rw [← pow_add, show 2 * K - 2 + 2 = 2 * K by omega],
      show (q : ℚ) ^ K = (q : ℚ) ^ (K - 1) * (q : ℚ) by
        rw [← pow_succ, Nat.sub_add_cancel hK1]]
    push_cast; field_simp [hlamQ]; ring

/-- **Repaired Eq. `(even1)`**: exact count of multiples of `lam` in
`[1, lam * (δ - 1)] ∩ (S_set m q ∪ H_set m q)` for even `m ≥ 4`. -/
theorem card_Icc_inter_SH_dvd_even {m q lam δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ1 : 1 ≤ δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (#(((Finset.Icc 1 (lam * (δ - 1))) ∩ (S_set m q ∪ H_set m q)).filter (fun a ↦ lam ∣ a)) : ℚ) =
      fTildeDeltaRepaired m q lam δ := by
  have hq0 : 0 < q := by omega
  have hm_even : m - m / 2 = m / 2 := by rcases hm with ⟨u, rfl⟩; omega
  by_cases h1 : δ ≤ (q ^ (m / 2) - 1) / lam + 1
  · rw [fTildeDeltaRepaired_of_le h1]
    have hx_lt := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
      hδ1).mp h1
    have hsub : Finset.Icc 1 (lam * (δ - 1)) ∩ (S_set m q ∪ H_set m q) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have ha' := Finset.mem_inter.mp ha
      have ha0 : a ∈ Finset.Ico 1 (q ^ (m / 2)) ∩ (S_set m q ∪ H_set m q) :=
        Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ha'.1).1,
          lt_of_le_of_lt (Finset.mem_Icc.mp ha'.1).2 hx_lt⟩, ha'.2⟩
      rw [Ico_inter_SH_small_even_eq_empty hm hm4 hq] at ha0; simp at ha0
    simp [hsub]
  · have hδ_gt1 : (q ^ (m - m / 2) - 1) / lam + 1 < δ := by rw [hm_even]; exact not_le.mp h1
    have hx_lo : q ^ (m / 2) ≤ lam * (δ - 1) := by_contra fun hlt ↦
      h1 ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mpr
        (not_le.mp hlt))
    have hx_hi := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
      hδ1).mp hδ_hi
    have hk_hi : kDelta m q lam δ ≤ (2 * m - 1) / 3 - m / 2 := by
      have := add_logOffset_lt_of_lt_pow hq hx_lo hx_hi; rw [kDelta_def]; omega
    have hhp : m % 2 = 0 := Nat.even_iff.mp hm
    have hhpz : (m : ℤ) % 2 = 0 := by exact_mod_cast hhp
    have hq_le_w : q ^ (m / 2 + kDelta m q lam δ) ≤ wDelta m q lam δ :=
      pow_le_wDelta hq hx_lo (by omega)
    have hw_le : wDelta m q lam δ ≤ lam * (δ - 1) :=
      wDelta_le_self hq (kDelta_sDelta_bounds hq hx_lo (by omega)).2.1
    have hcast_mu : (((muEven m q lam δ + wDelta m q lam δ) / lam -
        (muEven m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) =
        (((muEven m q lam δ + wDelta m q lam δ) / lam : ℕ) : ℚ) -
        (((muEven m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) :=
      Nat.cast_sub (Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_self _ _) _))
    by_cases h2 : δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1
    · have hx_lt1 := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
        hδ1).mp h2
      have hk0 : kDelta m q lam δ = 0 := by rw [kDelta_def]; exact logOffset_eq_zero hq hx_lo hx_lt1
      have hs0 : sDelta m q lam δ = 0 := by
        have hsp := (kDelta_sDelta_bounds hq hx_lo (by omega)).2.2.1
        have hsp2 := (kDelta_sDelta_bounds hq hx_lo (by omega)).2.2.2.1
        rw [hk0, hhpz] at hsp; rw [hk0] at hsp2; omega
      have hw0 : wDelta m q lam δ = digit q (lam * (δ - 1)) (m / 2) * q ^ (m / 2) := by
        rw [wDelta_def, hk0, hs0, add_zero, Int.toNat_natCast, add_zero,
          Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      have hTi0 : TiSet m q lam δ 0 = Finset.Ico 1 (digit q (lam * (δ - 1)) (m / 2)) := by
        ext t; rw [mem_TiSet hq0, hk0, sub_zero, Int.toNat_natCast, pow_zero, add_zero,
          Int.toNat_natCast, hw0, Nat.mul_lt_mul_right (pow_pos hq0 _), Finset.mem_Ico]
        exact ⟨fun ⟨h1', h2', _⟩ ↦ ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ ↦ ⟨h1', h2', fun hd ↦ by
          have := Nat.le_of_dvd h1' hd; have := digit_lt hq0 (lam * (δ - 1)) (m / 2); omega⟩⟩
      rw [fTildeDeltaRepaired_of_Ioc (not_le.mp h1) h2, fTildeDelta_of_Ioc (not_le.mp h1) h2]
      dsimp only
      have hq_le_w0 : q ^ (m / 2) ≤ wDelta m q lam δ := by simpa [hk0] using hq_le_w
      rw [filter_inter_Ico_add_Icc (S := S_set m q ∪ H_set m q) (fun a ↦ lam ∣ a)
          (Nat.one_le_pow _ _ hq0) (le_trans hq_le_w0 hw_le),
        Ico_inter_SH_small_even_eq_empty hm hm4 hq, Finset.filter_empty, Finset.card_empty,
        zero_add,
        filter_inter_Ico_add_Icc (S := S_set m q ∪ H_set m q) (fun a ↦ lam ∣ a) hq_le_w0 hw_le,
        show Finset.Ico (q ^ (m / 2)) (wDelta m q lam δ) =
          Finset.Ico (q ^ (m / 2 + kDelta m q lam δ)) (wDelta m q lam δ) by rw [hk0, add_zero],
        Nat.cast_add, card_Ico_wDelta_inter_SH_even hm hm4 hq hlam hdvd hδ_gt1 hδ_hi,
        card_Icc_wDelta_inter_SH_even hm hm4 hq hlam hdvd hδ_gt1 hδ_hi]
      rw [hk0, Int.ofNat_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, hTi0, hcast_mu]
      have hsumTi : ∑ t ∈ Finset.Ico 1 (digit q (lam * (δ - 1)) (m / 2)),
          ((((mulPowFloor q t (2 * (0 : ℤ)) + t) / lam : ℕ) : ℚ) -
            (((mulPowFloor q t (2 * (0 : ℤ) - 1) + t) / lam : ℕ) : ℚ)) =
          ∑ t ∈ Finset.Ico 1 (digit q (lam * (δ - 1)) (m / 2)),
            ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) :=
        Finset.sum_congr rfl fun t ht ↦ by
          have ht_lt : t < q := lt_trans (Finset.mem_Ico.mp ht).2 (digit_lt hq0 _ _)
          rw [mul_zero, mulPowFloor_of_nonneg q t le_rfl, Int.toNat_zero, pow_zero, mul_one,
            ← two_mul, zero_sub, mulPowFloor_of_neg q t (by omega),
            show (-(-1 : ℤ)).toNat = 1 by rfl, pow_one, Nat.div_eq_of_lt ht_lt, zero_add]
      rw [hsumTi]; ring
    · have hx_lo1 : q ^ (m / 2 + 1) ≤ lam * (δ - 1) := by_contra fun hlt ↦
        h2 ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mpr
          (not_le.mp hlt))
      have hk1 : 1 ≤ kDelta m q lam δ := by
        have := sub_le_logOffset_of_pow_le (m := m) hq hx_lo1; rw [kDelta_def]; omega
      have hpow_le : q ^ (m / 2) ≤ q ^ (m / 2 + kDelta m q lam δ) :=
        Nat.pow_le_pow_right hq0 (by omega)
      rw [filter_inter_Ico_add_Icc (S := S_set m q ∪ H_set m q) (fun a ↦ lam ∣ a)
          (Nat.one_le_pow _ _ hq0) (le_trans hpow_le (le_trans hq_le_w hw_le)),
        Ico_inter_SH_small_even_eq_empty hm hm4 hq, Finset.filter_empty, Finset.card_empty,
        zero_add,
        filter_inter_Ico_add_Icc (S := S_set m q ∪ H_set m q) (fun a ↦ lam ∣ a) hpow_le
          (le_trans hq_le_w hw_le),
        filter_inter_Ico_add_Icc (S := S_set m q ∪ H_set m q) (fun a ↦ lam ∣ a) hq_le_w hw_le,
        Nat.cast_add, Nat.cast_add,
        card_Ico_pow_kDelta_inter_SH_dvd_even hm hm4 hq hlam hdvd hk1 (by omega),
        card_Ico_wDelta_inter_SH_even hm hm4 hq hlam hdvd hδ_gt1 hδ_hi,
        card_Icc_wDelta_inter_SH_even hm hm4 hq hlam hdvd hδ_gt1 hδ_hi,
        fTildeDeltaRepaired_of_gt (not_le.mp h1) (not_le.mp h2)]
      dsimp only; rw [hcast_mu]; ring

private lemma card_Ico_pow_kDelta_inter_H_dvd_even {m q lam K : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hK : K ≤ (2 * m - 1) / 3 - m / 2 + 1) :
    (#(((Finset.Ico (q ^ (m / 2)) (q ^ (m / 2 + K))) ∩ H_set m q).filter (fun a ↦ lam ∣ a)) : ℚ) =
      if K = 0 then 0
      else (q : ℚ) ^ (K - 1) * ((q : ℚ) - 1) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ)) := by
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  have hq0 : 0 < q := by omega
  rcases Nat.eq_zero_or_pos K with rfl | hK1
  · simp
  · induction K, hK1 using Nat.le_induction with
    | base =>
      rw [show (1 : ℕ) - 1 = 0 by rfl, pow_zero, one_mul, ite_eq_right_iff.mpr (by omega)]
      rw [show m / 2 + Nat.succ 0 = m / 2 + 0 + 1 by rfl,
        show Finset.Ico (q ^ (m / 2)) (q ^ (m / 2 + 0 + 1)) =
          Finset.Ico (q ^ (m / 2 + 0)) (q ^ (m / 2 + 0 + 1)) by simp,
        card_Ico_pow_inter_H_dvd_even hm hm4 hq hlam hdvd (Nat.zero_le _)]
      simp only [↓reduceIte]
      rcases Nat.even_or_odd lam with hE | hO
      · simp only [Nat.not_odd_iff_even.mpr hE, ↓reduceIte, hE.neg_one_pow]
        field_simp [hlamQ]; ring
      · simp only [hO, ↓reduceIte, hO.neg_one_pow]; field_simp [hlamQ]; ring
    | succ K hK1 ih =>
      have hsplit := filter_inter_Ico_add_Ico (S := H_set m q) (fun a ↦ lam ∣ a)
        (Nat.pow_le_pow_right hq0 (by omega : m / 2 ≤ m / 2 + K))
        (Nat.pow_le_pow_right hq0 (by omega : m / 2 + K ≤ m / 2 + K + 1))
      rw [show m / 2 + (K + 1) = m / 2 + K + 1 by omega, hsplit, Nat.cast_add, ih (by omega),
        card_Ico_pow_inter_H_dvd_even hm hm4 hq hlam hdvd (by omega)]
      have hqK : (q : ℚ) ^ K = (q : ℚ) ^ (K - 1) * (q : ℚ) := by
        rw [← pow_succ, Nat.sub_add_cancel hK1]
      rcases Nat.even_or_odd lam with hE | hO
      · simp only [Nat.not_odd_iff_even.mpr hE, ↓reduceIte, hE.neg_one_pow]
        split_ifs <;> first
          | contradiction
          | (exfalso; omega)
          | (rw [show K + 1 - 1 = K by omega, hqK]; field_simp [hlamQ]; ring)
      · simp only [hO, ↓reduceIte, hO.neg_one_pow]
        split_ifs <;> first
          | contradiction
          | (exfalso; omega)
          | (rw [show K + 1 - 1 = K by omega, hqK]; field_simp [hlamQ]; ring)

/-- **Eq. `(even2)`**: exact count of multiples of `lam` in `[1, lam * (δ - 1)] ∩ H_set m q`
for even `m ≥ 4`. -/
theorem card_Icc_inter_H_dvd_even {m q lam δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ1 : 1 ≤ δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (#(((Finset.Icc 1 (lam * (δ - 1))) ∩ H_set m q).filter (fun a ↦ lam ∣ a)) : ℚ) =
      (gDelta m q lam δ : ℚ) := by
  have hq0 : 0 < q := by omega
  have hm_even : m - m / 2 = m / 2 := by rcases hm with ⟨u, rfl⟩; omega
  have hH_small : Finset.Ico 1 (q ^ (m / 2)) ∩ H_set m q = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    have ha' := Finset.mem_inter.mp ha
    have : a ∈ Finset.Ico 1 (q ^ (m / 2)) ∩ (S_set m q ∪ H_set m q) :=
      Finset.mem_inter.mpr ⟨ha'.1, Finset.mem_union_right _ ha'.2⟩
    rw [Ico_inter_SH_small_even_eq_empty hm hm4 hq] at this; simp at this
  by_cases h1 : δ ≤ (q ^ (m / 2) - 1) / lam + 1
  · rw [gDelta_of_le h1, Int.cast_zero]
    have hx_lt := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
      hδ1).mp h1
    have hsub : Finset.Icc 1 (lam * (δ - 1)) ∩ H_set m q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have ha' := Finset.mem_inter.mp ha
      have ha0 : a ∈ Finset.Ico 1 (q ^ (m / 2)) ∩ H_set m q :=
        Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ha'.1).1,
          lt_of_le_of_lt (Finset.mem_Icc.mp ha'.1).2 hx_lt⟩, ha'.2⟩
      rw [hH_small] at ha0; simp at ha0
    simp [hsub]
  · have hδ_gt1 : (q ^ (m - m / 2) - 1) / lam + 1 < δ := by rw [hm_even]; exact not_le.mp h1
    have hx_lo : q ^ (m / 2) ≤ lam * (δ - 1) := by_contra fun hlt ↦
      h1 ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mpr
        (not_le.mp hlt))
    have hx_hi := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
      hδ1).mp hδ_hi
    have hk_hi : kDelta m q lam δ ≤ (2 * m - 1) / 3 - m / 2 := by
      have := add_logOffset_lt_of_lt_pow hq hx_lo hx_hi; rw [kDelta_def]; omega
    have hhp : m % 2 = 0 := Nat.even_iff.mp hm
    obtain ⟨hlo, hhi, _, _, _, _⟩ := kDelta_sDelta_bounds hq hx_lo (by omega)
    let high := ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + kDelta m q lam δ + 1),
      digit q (lam * (δ - 1)) ℓ * q ^ ℓ
    have hpow_le_high : q ^ (m / 2 + kDelta m q lam δ) ≤ high :=
      le_trans (Nat.le_mul_of_pos_left _ (digit_top_pos_of_mem_Ico hq hlo hhi))
        (Finset.single_le_sum (f := fun ℓ ↦ digit q (lam * (δ - 1)) ℓ * q ^ ℓ)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self _⟩))
    have hhigh_le : high ≤ lam * (δ - 1) := by
      calc high ≤ ∑ ℓ ∈ Finset.range (m / 2 + kDelta m q lam δ + 1),
            digit q (lam * (δ - 1)) ℓ * q ^ ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2) (fun _ _ _ ↦ Nat.zero_le _)
        _ = lam * (δ - 1) := sum_digit_mul_pow_eq_self hq hhi
    have hpow_le : q ^ (m / 2) ≤ q ^ (m / 2 + kDelta m q lam δ) :=
      Nat.pow_le_pow_right hq0 (Nat.le_add_right _ _)
    rw [filter_inter_Ico_add_Icc (S := H_set m q) (fun a ↦ lam ∣ a) (Nat.one_le_pow _ _ hq0)
        (le_trans hpow_le (le_trans hpow_le_high hhigh_le)),
      hH_small, Finset.filter_empty, Finset.card_empty, zero_add,
      filter_inter_Ico_add_Icc (S := H_set m q) (fun a ↦ lam ∣ a) hpow_le
        (le_trans hpow_le_high hhigh_le),
      filter_inter_Ico_add_Icc (S := H_set m q) (fun a ↦ lam ∣ a) hpow_le_high hhigh_le,
      Nat.cast_add, Nat.cast_add,
      card_Ico_pow_kDelta_inter_H_dvd_even hm hm4 hq hlam hdvd (by omega),
      card_Ico_high_inter_H_even hm hm4 hq hlam hdvd hδ_gt1 hδ_hi,
      card_Icc_high_inter_H_even hm hm4 hq hlam hdvd hδ_gt1 hδ_hi]
    by_cases h2 : δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1
    · have hx_lt1 := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
        hδ1).mp h2
      have hk0 : kDelta m q lam δ = 0 := by rw [kDelta_def]; exact logOffset_eq_zero hq hx_lo hx_lt1
      rw [gDelta_of_Ioc (not_le.mp h1) h2]
      simp only [hk0, ↓reduceIte, Int.cast_add, Int.cast_natCast]; ring
    · have hx_lo1 : q ^ (m / 2 + 1) ≤ lam * (δ - 1) := by_contra fun hlt ↦
        h2 ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mpr
          (not_le.mp hlt))
      have hk1 : 1 ≤ kDelta m q lam δ := by
        have := sub_le_logOffset_of_pow_le (m := m) hq hx_lo1; rw [kDelta_def]; omega
      rw [gDelta_of_gt (not_le.mp h1) (not_le.mp h2)]
      dsimp only
      simp only [ite_eq_right (by omega : kDelta m q lam δ ≠ 0), Int.cast_add, Int.cast_sub,
        Int.cast_natCast]; ring

end IntervalCounts

/-! ### Main dimension formulas (`Theorem odda`) and `m = 14` counterexample -/

section MainTheoremOdda

private lemma dim_range_setup {m q lam n δ : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hn : n = (q ^ m - 1) / lam) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    0 < n ∧ lam * n = q ^ m - 1 ∧ q.Coprime n ∧ lam * (δ - 1) < q ^ (m - m / 3) ∧
      lam * (δ - 1) < q ^ m - 1 ∧ δ ≤ n := by
  obtain ⟨hn_pos, hmul_n⟩ := pos_and_mul_eq_pow_sub_one (by omega) hlam hdvd hq hn
  have hcop : q.Coprime n := (orderOf_of_eq_pow_sub_one_div (by omega) hlam hdvd hq hn).1.symm
  have hx_lt := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)
    (by omega : 1 ≤ δ)).mp hδ_hi
  have hpow_eq : (2 * m - 1) / 3 + 1 = m - m / 3 := by omega
  have hx_lt3 : lam * (δ - 1) < q ^ (m - m / 3) := hpow_eq ▸ hx_lt
  have hx_ltN : lam * (δ - 1) < q ^ m - 1 :=
    lt_of_lt_of_le hx_lt3 (pow_lt_pow_sub_one (by omega) hq (by omega)).le
  have hδn : δ ≤ n := by
    have hmul_lt : lam * (δ - 1) < lam * n := hmul_n.symm ▸ hx_ltN
    have hlt : δ - 1 < n := (Nat.mul_lt_mul_left hlam).mp hmul_lt
    omega
  exact ⟨hn_pos, hmul_n, hcop, hx_lt3, hx_ltN, hδn⟩

private lemma card_cosetLeaderSet_filter_lam {m q lam δ : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) [NeZero (q ^ m - 1)] :
    #((cosetLeaderSet (q ^ m - 1) q 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a)) +
        #(((Finset.Icc 1 (lam * (δ - 1))) ∩ S_set m q).filter (fun a ↦ lam ∣ a)) =
      NCount q δ := by
  let N := q ^ m - 1
  have hcopN : q.Coprime N := coprime_pow_sub_one (by omega) hq
  have hx_ltN : lam * (δ - 1) < N := lt_of_lt_of_le
    ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) (by omega)).mp
      hδ_hi) (by
        have : (2 * m - 1) / 3 + 1 ≤ m - 1 := by omega
        exact (Nat.pow_le_pow_right (by omega) this).trans
          (pow_lt_pow_sub_one (by omega) hq le_rfl).le)
  have hpart : (Finset.Icc 1 (lam * (δ - 1))).filter (fun a ↦ ¬ q ∣ a ∧ lam ∣ a) =
      (cosetLeaderSet N q 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a) ∪
        ((Finset.Icc 1 (lam * (δ - 1))) ∩ S_set m q).filter (fun a ↦ lam ∣ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, mem_cosetLeaderSet,
      Finset.mem_Icc, mem_S_set]
    refine ⟨fun ⟨⟨ha1, ha2⟩, hnd, hd⟩ ↦ ?_, ?_⟩
    · by_cases hlead : IsCosetLeader N q a
      · exact Or.inl ⟨⟨ha1, ha2, hlead⟩, hd⟩
      · exact Or.inr ⟨⟨⟨ha1, ha2⟩, ha1, lt_of_le_of_lt ha2 hx_ltN, hnd, hlead⟩, hd⟩
    · rintro (⟨⟨ha1, ha2, hlead⟩, hd⟩ | ⟨⟨⟨ha1, ha2⟩, _, _, hnd, _⟩, hd⟩)
      · exact ⟨⟨ha1, ha2⟩, fun hq_a ↦ not_isCosetLeader_of_dvd (by omega) hcopN ha1 hq_a hlead, hd⟩
      · exact ⟨⟨ha1, ha2⟩, hnd, hd⟩
  have hdisj : Disjoint ((cosetLeaderSet N q 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a))
      (((Finset.Icc 1 (lam * (δ - 1))) ∩ S_set m q).filter (fun a ↦ lam ∣ a)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_filter, mem_cosetLeaderSet, Finset.mem_inter, mem_S_set] at ha1 ha2
    exact ha2.1.2.2.2.2 ha1.1.2.2
  rw [← card_not_dvd_and_mul_dvd_of_dvd_sub_one hlam hdvd (by omega), hpart,
    Finset.card_union_of_disjoint hdisj]

private lemma card_cosetLeaderSet_eq_filter_lam_one {N lam q hi : ℕ} (hlam : 1 ≤ lam) :
    (cosetLeaderSet N q (lam * 1) hi).filter (fun a ↦ lam ∣ a) =
      (cosetLeaderSet N q 1 hi).filter (fun a ↦ lam ∣ a) := by
  ext a; simp only [Finset.mem_filter, mem_cosetLeaderSet]; constructor
  · rintro ⟨⟨h1, h2, h3⟩, hd⟩; exact ⟨⟨le_trans hlam (by simpa using h1), h2, h3⟩, hd⟩
  · rintro ⟨⟨h1, h2, h3⟩, hd⟩; exact ⟨⟨by simpa using Nat.le_of_dvd h1 hd, h2, h3⟩, hd⟩

private lemma card_cosetLeaderCardSet_eq_filter_lam_one {N lam q l hi : ℕ}
    (hlam : 1 ≤ lam) :
    (cosetLeaderCardSet N q l (lam * 1) hi).filter (fun a ↦ lam ∣ a) =
      (cosetLeaderCardSet N q l 1 hi).filter (fun a ↦ lam ∣ a) := by
  ext a; simp only [Finset.mem_filter, mem_cosetLeaderCardSet]; constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hd⟩; exact ⟨⟨le_trans hlam (by simpa using h1), h2, h3, h4⟩, hd⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hd⟩; exact ⟨⟨by simpa using Nat.le_of_dvd h1 hd, h2, h3, h4⟩, hd⟩

private lemma card_cyclotomicCoset_mul_eq {N lam n q a : ℕ} [NeZero n] [NeZero lam]
    (h : lam * n = N) :
    #(ZMod.cyclotomicCoset N q ((lam * a : ℕ) : ZMod N)) =
      #(ZMod.cyclotomicCoset n q (a : ZMod n)) := by
  subst h; exact card_cyclotomicCoset_mul n lam q a

private lemma cosetLeaderSet_eq_of_eq {N M q lo hi : ℕ}
    (h : N = M) : cosetLeaderSet N q lo hi = cosetLeaderSet M q lo hi :=
  h ▸ rfl

private lemma cosetLeaderCardSet_eq_of_eq {N M q l lo hi : ℕ}
    (h : N = M) : cosetLeaderCardSet N q l lo hi = cosetLeaderCardSet M q l lo hi :=
  h ▸ rfl

/-- **Theorem `odda` (odd `m`, Eq. `(th31)`)**: for odd `m ≥ 4` (hence `m ≥ 5`), `1 ≤ lam`,
`lam ∣ q - 1`, `n = (q ^ m - 1) / lam`, and `2 ≤ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1`,
`dim(C_{(q, n, δ)}) = n - m * (N(δ) - f(δ))`. -/
theorem finrank_narrowSenseBCHCode_odd (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Odd m) (hm4 : 4 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      (n : ℚ) - (m : ℚ) * ((NCount (Fintype.card F) δ : ℚ) -
        fDelta m (Fintype.card F) lam δ) := by
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hn_pos, hmul_n, hcop, hx_lt3, _, hδn⟩ := dim_range_setup hm4 hq hlam hdvd hn hδ2 hδ_hi
  have : NeZero n := ⟨hn_pos.ne'⟩; have : NeZero lam := ⟨by omega⟩
  have : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have hsum_le : ∑ a ∈ cosetLeaderSet n q 1 (δ - 1),
      #(ZMod.cyclotomicCoset n q (a : ZMod n)) ≤ n := by
    rw [← card_genCosetUnion_one_eq_sum_cosetLeaderSet hcop (by omega) hδn]
    exact (Finset.card_le_univ _).trans_eq (ZMod.card n)
  have hcard_each : ∀ a ∈ cosetLeaderSet n q 1 (δ - 1),
      #(ZMod.cyclotomicCoset n q (a : ZMod n)) = m := fun a ha ↦ by
    rw [mem_cosetLeaderSet] at ha
    have hc := card_coset_odd_lt hm hq (Nat.mul_pos hlam ha.1)
      (lt_of_le_of_lt (Nat.mul_le_mul_left lam ha.2.1) hx_lt3)
    rw [← hc, card_cyclotomicCoset_mul_eq hmul_n]
  have hscale : #(cosetLeaderSet n q 1 (δ - 1)) =
      #((cosetLeaderSet (q ^ m - 1) q 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a)) := by
    rw [card_cosetLeaderSet_eq_filter_dvd n lam q 1 (δ - 1),
      ← card_cosetLeaderSet_eq_filter_lam_one hlam, cosetLeaderSet_eq_of_eq hmul_n]
  have hpart := card_cosetLeaderSet_filter_lam hm4 hq hlam hdvd hδ2 hδ_hi
  have hS := card_Icc_inter_S_dvd_odd hm hm4 hq hlam hdvd (by omega) hδ_hi
  rw [finrank_narrowSenseBCHCode_eq_sub_sum F hcop hβ (by omega) hδn]
  rw [Nat.cast_sub hsum_le, Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul,
    hscale, Nat.cast_mul]
  have hpartQ : (#((cosetLeaderSet (q ^ m - 1) q 1 (lam * (δ - 1))).filter
      (fun a ↦ lam ∣ a)) : ℚ) = (NCount q δ : ℚ) -
        (#(((Finset.Icc 1 (lam * (δ - 1))) ∩ S_set m q).filter (fun a ↦ lam ∣ a)) : ℚ) := by
    have h1 := congrArg (Nat.cast (R := ℚ)) hpart; push_cast at h1; linarith
  rw [hpartQ, hS]; ring

/-- **Repaired Theorem `odda` (even `m`, Eq. `(th311)`)**: for even `m ≥ 4`, `1 ≤ lam`,
`lam ∣ q - 1`, `n = (q ^ m - 1) / lam`, and `2 ≤ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1`,
`dim(C_{(q, n, δ)}) = n - m * (N(δ) - fTildeDeltaRepaired(δ)) - (m / 2) * g(δ)`. -/
theorem finrank_narrowSenseBCHCode_even (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m) (hm4 : 4 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      (n : ℚ) - (m : ℚ) * ((NCount (Fintype.card F) δ : ℚ) -
          fTildeDeltaRepaired m (Fintype.card F) lam δ) -
        (m : ℚ) / 2 * (gDelta m (Fintype.card F) lam δ : ℚ) := by
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hn_pos, hmul_n, hcop, hx_lt3, hx_ltN, hδn⟩ :=
    dim_range_setup hm4 hq hlam hdvd hn hδ2 hδ_hi
  have : NeZero n := ⟨hn_pos.ne'⟩; have : NeZero lam := ⟨by omega⟩
  have : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have hsum_le : ∑ a ∈ cosetLeaderSet n q 1 (δ - 1),
      #(ZMod.cyclotomicCoset n q (a : ZMod n)) ≤ n := by
    rw [← card_genCosetUnion_one_eq_sum_cosetLeaderSet hcop (by omega) hδn]
    exact (Finset.card_le_univ _).trans_eq (ZMod.card n)
  have hm_ne : m / 2 ≠ m := by omega
  have hpart_n : cosetLeaderSet n q 1 (δ - 1) =
      cosetLeaderCardSet n q m 1 (δ - 1) ∪ cosetLeaderCardSet n q (m / 2) 1 (δ - 1) := by
    ext a; simp only [Finset.mem_union, mem_cosetLeaderSet, mem_cosetLeaderCardSet]
    refine ⟨fun ⟨ha1, ha2, hlead⟩ ↦ ?_, fun h ↦ by
        rcases h with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;> exact ⟨h1, h2, h3⟩⟩
    have hc := card_coset_even_lt_of_four_le hm hm4 hq (Nat.mul_pos hlam ha1)
      (lt_of_le_of_lt (Nat.mul_le_mul_left lam ha2) hx_lt3)
    rw [card_cyclotomicCoset_mul_eq hmul_n] at hc; split_ifs at hc
    · exact Or.inr ⟨ha1, ha2, hlead, hc⟩
    · exact Or.inl ⟨ha1, ha2, hlead, hc⟩
  have hdisj_n : Disjoint (cosetLeaderCardSet n q m 1 (δ - 1))
      (cosetLeaderCardSet n q (m / 2) 1 (δ - 1)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    rw [mem_cosetLeaderCardSet] at ha1 ha2; exact hm_ne (ha2.2.2.2.symm.trans ha1.2.2.2)
  have hsum_eq : ∑ a ∈ cosetLeaderSet n q 1 (δ - 1),
      #(ZMod.cyclotomicCoset n q (a : ZMod n)) =
      #(cosetLeaderCardSet n q m 1 (δ - 1)) * m +
        #(cosetLeaderCardSet n q (m / 2) 1 (δ - 1)) * (m / 2) := by
    rw [hpart_n, Finset.sum_union hdisj_n]
    congr 1 <;>
      [exact (Finset.sum_congr rfl fun a ha ↦ (mem_cosetLeaderCardSet.mp ha).2.2.2).trans
        (by simp);
       exact (Finset.sum_congr rfl fun a ha ↦ (mem_cosetLeaderCardSet.mp ha).2.2.2).trans
        (by simp)]
  have hscale_m : #(cosetLeaderCardSet n q m 1 (δ - 1)) =
      #((cosetLeaderCardSet (q ^ m - 1) q m 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a)) := by
    rw [card_cosetLeaderCardSet_eq_filter_dvd n lam q m 1 (δ - 1),
      ← card_cosetLeaderCardSet_eq_filter_lam_one hlam, cosetLeaderCardSet_eq_of_eq hmul_n]
  have hscale_h : #(cosetLeaderCardSet n q (m / 2) 1 (δ - 1)) =
      #(((Finset.Icc 1 (lam * (δ - 1))) ∩ H_set m q).filter (fun a ↦ lam ∣ a)) := by
    rw [card_cosetLeaderCardSet_eq_filter_dvd n lam q (m / 2) 1 (δ - 1),
      card_cosetLeaderCardSet_eq_filter_lam_one hlam, cosetLeaderCardSet_eq_of_eq hmul_n]
    congr 1; ext a
    simp only [Finset.mem_filter, mem_cosetLeaderCardSet, Finset.mem_inter, Finset.mem_Icc,
      mem_H_set]
    exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, hd⟩ ↦ ⟨⟨⟨h1, h2⟩, h1, lt_of_le_of_lt h2 hx_ltN, h3, h4⟩, hd⟩,
      fun ⟨⟨⟨h1, h2⟩, _, _, h3, h4⟩, hd⟩ ↦ ⟨⟨h1, h2, h3, h4⟩, hd⟩⟩
  have hcopN : q.Coprime (q ^ m - 1) := coprime_pow_sub_one (by omega) hq
  have hpart_N : (Finset.Icc 1 (lam * (δ - 1))).filter (fun a ↦ ¬ q ∣ a ∧ lam ∣ a) =
      (cosetLeaderCardSet (q ^ m - 1) q m 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a) ∪
        ((Finset.Icc 1 (lam * (δ - 1))) ∩ (S_set m q ∪ H_set m q)).filter (fun a ↦ lam ∣ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, mem_cosetLeaderCardSet,
      Finset.mem_Icc, mem_S_set, mem_H_set]
    refine ⟨fun ⟨⟨ha1, ha2⟩, hnd, hd⟩ ↦ ?_, ?_⟩
    · by_cases hlead : IsCosetLeader (q ^ m - 1) q a
      · have hc := card_coset_even_lt_of_four_le hm hm4 hq ha1
          (lt_of_le_of_lt ha2 hx_lt3)
        split_ifs at hc
        · exact Or.inr ⟨⟨⟨ha1, ha2⟩, Or.inr ⟨ha1, lt_of_le_of_lt ha2 hx_ltN, hlead, hc⟩⟩, hd⟩
        · exact Or.inl ⟨⟨ha1, ha2, hlead, hc⟩, hd⟩
      · exact Or.inr ⟨⟨⟨ha1, ha2⟩, Or.inl ⟨ha1, lt_of_le_of_lt ha2 hx_ltN, hnd, hlead⟩⟩, hd⟩
    · rintro (⟨⟨ha1, ha2, hlead, _⟩, hd⟩ |
          ⟨⟨⟨ha1, ha2⟩, ⟨_, _, hnd, _⟩ | ⟨_, _, hlead, _⟩⟩, hd⟩)
      · exact ⟨⟨ha1, ha2⟩, fun hq_a ↦ not_isCosetLeader_of_dvd (by omega) hcopN ha1 hq_a hlead, hd⟩
      · exact ⟨⟨ha1, ha2⟩, hnd, hd⟩
      · exact ⟨⟨ha1, ha2⟩, fun hq_a ↦ not_isCosetLeader_of_dvd (by omega) hcopN ha1 hq_a hlead, hd⟩
  have hdisj_N :
      Disjoint ((cosetLeaderCardSet (q ^ m - 1) q m 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a))
        (((Finset.Icc 1 (lam * (δ - 1))) ∩ (S_set m q ∪ H_set m q)).filter (fun a ↦ lam ∣ a)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_filter, mem_cosetLeaderCardSet, Finset.mem_inter, Finset.mem_union,
      mem_S_set, mem_H_set] at ha1 ha2
    rcases ha2.1.2 with ⟨_, _, _, hnl⟩ | ⟨_, _, _, hc⟩
    · exact hnl ha1.1.2.2.1
    · exact hm_ne (hc.symm.trans ha1.1.2.2.2)
  have hN_sum :
      #((cosetLeaderCardSet (q ^ m - 1) q m 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a)) +
        #(((Finset.Icc 1 (lam * (δ - 1))) ∩ (S_set m q ∪ H_set m q)).filter (fun a ↦ lam ∣ a)) =
        NCount q δ := by
    rw [← card_not_dvd_and_mul_dvd_of_dvd_sub_one hlam hdvd (by omega), hpart_N,
      Finset.card_union_of_disjoint hdisj_N]
  have hSH := card_Icc_inter_SH_dvd_even hm hm4 hq hlam hdvd (by omega) hδ_hi
  have hH := card_Icc_inter_H_dvd_even hm hm4 hq hlam hdvd (by omega) hδ_hi
  have hm2Q : ((m / 2 : ℕ) : ℚ) = (m : ℚ) / 2 := by
    rcases hm with ⟨u, rfl⟩; rw [show u + u = 2 * u by omega, Nat.mul_div_right _ (by decide)]
    push_cast; ring
  have hN_sumQ :
      (#((cosetLeaderCardSet (q ^ m - 1) q m 1 (lam * (δ - 1))).filter (fun a ↦ lam ∣ a)) : ℚ) =
        (NCount q δ : ℚ) - fTildeDeltaRepaired m q lam δ := by
    have h1 := congrArg (Nat.cast (R := ℚ)) hN_sum; push_cast at h1; linarith
  rw [finrank_narrowSenseBCHCode_eq_sub_sum F hcop hβ (by omega) hδn, Nat.cast_sub hsum_le,
    hsum_eq, hscale_m, hscale_h]
  push_cast; rw [hN_sumQ, hH, hm2Q]; ring

/-- Conditional match to literal Eq. `(th311)` whenever `lam` is odd,
`δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1`, or `kDelta m q lam δ = 1` (in particular for all `m ≤ 12`).
-/
theorem finrank_narrowSenseBCHCode_even_eq_literal (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m) (hm4 : 4 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1)
    (hcond : Odd lam ∨ δ ≤ (Fintype.card F ^ (m / 2 + 1) - 1) / lam + 1 ∨
      kDelta m (Fintype.card F) lam δ = 1) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      (n : ℚ) - (m : ℚ) * ((NCount (Fintype.card F) δ : ℚ) -
          fTildeDelta m (Fintype.card F) lam δ) -
        (m : ℚ) / 2 * (gDelta m (Fintype.card F) lam δ : ℚ) := by
  rw [finrank_narrowSenseBCHCode_even F hm hm4 hlam hdvd hn hβ hδ2 hδ_hi,
    fTildeDeltaRepaired_eq_fTildeDelta_of hcond]

/-- Unconditional specialization of `finrank_narrowSenseBCHCode_even_eq_literal` to even `m ≤ 12`.
-/
theorem finrank_narrowSenseBCHCode_even_of_le_twelve (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m) (hm4 : 4 ≤ m)
    (hm12 : m ≤ 12) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      (n : ℚ) - (m : ℚ) * ((NCount (Fintype.card F) δ : ℚ) -
          fTildeDelta m (Fintype.card F) lam δ) -
        (m : ℚ) / 2 * (gDelta m (Fintype.card F) lam δ : ℚ) := by
  rw [finrank_narrowSenseBCHCode_even F hm hm4 hlam hdvd hn hβ hδ2 hδ_hi,
    fTildeDeltaRepaired_eq_fTildeDelta_of_le_twelve hm hm4 hm12 Fintype.one_lt_card hlam hdvd
      (by omega) hδ_hi]

/-- Over `F = ZMod 3` (`q = 3`), with `m = 14`, `lam = 2`, `n = 2391484`, and `δ = 9884`
(`2 * 9884 = 1 * 3^9 + 85`, `kDelta = 2`), all hypotheses of Theorem `odda` hold, yet
`fTildeDeltaRepaired 14 3 2 9884 = 57 ≠ 56 = fTildeDelta 14 3 2 9884` and
`Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 ≠ 2299980`
(the literal Eq. `(th311)` evaluation). -/
theorem counterexample_even_wf_th311 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 2391484) :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Even 14 ∧ 4 ≤ 14 ∧ 1 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧
      2391484 = (Fintype.card (ZMod 3) ^ 14 - 1) / 2 ∧
      2 ≤ 9884 ∧ 9884 ≤ (Fintype.card (ZMod 3) ^ ((2 * 14 - 1) / 3 + 1) - 1) / 2 + 1 ∧
      kDelta 14 3 2 9884 = 2 ∧
      fTildeDeltaRepaired 14 3 2 9884 = 57 ∧ fTildeDelta 14 3 2 9884 = 56 ∧
      fTildeDeltaRepaired 14 3 2 9884 ≠ fTildeDelta 14 3 2 9884 ∧
      gDelta 14 3 2 9884 = 6 ∧
      Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 ∧
      (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) ≠
        (2391484 : ℚ) - 14 * ((NCount 3 9884 : ℚ) - fTildeDelta 14 3 2 9884) -
          (14 : ℚ) / 2 * (gDelta 14 3 2 9884 : ℚ) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlog : logOffset 14 3 (2 * (9884 - 1)) = 2 := by
    have h1 : 3 ^ 9 ≤ 2 * (9884 - 1) := by decide
    have h2 : 2 * (9884 - 1) < 3 ^ 10 := by decide
    have := Nat.le_log_of_pow_le (by decide : 1 < 3) h1
    have := Nat.log_lt_of_lt_pow (by decide : 2 * (9884 - 1) ≠ 0) h2
    rw [logOffset_def]; omega
  have hk2 : kDelta 14 3 2 9884 = 2 := by rw [kDelta_def, hlog]
  have hs2 : sDelta 14 3 2 9884 = 2 := by
    rw [sDelta_def]
    refine minPosShift_eq_of_digits (by decide) (by decide) (by rw [hlog]; decide)
      (by rw [hlog]; decide)
      (by rw [show (((14 / 2 : ℕ) : ℤ) + 2).toNat = 9 by decide, digit_def]; decide) ?_
    intro s hs1 hs2
    rw [hlog] at hs1
    have hge : 5 ≤ (((14 / 2 : ℕ) : ℤ) + s).toNat := by omega
    have hle : (((14 / 2 : ℕ) : ℤ) + s).toNat < 9 := by omega
    interval_cases k : (((14 / 2 : ℕ) : ℤ) + s).toNat <;> rw [digit_def] <;> decide
  have hw : wDelta 14 3 2 9884 = 3 ^ 9 := by
    rw [wDelta_def, hk2, hs2, show (((14 / 2 : ℕ) : ℤ) + 2).toNat = 9 by decide,
      Finset.sum_Ico_succ_top (by decide), Finset.Ico_self, Finset.sum_empty, zero_add,
      show digit 3 (2 * (9884 - 1)) 9 = 1 by rw [digit_def]; decide, one_mul]
  have hmu : muEven 14 3 2 9884 = 81 := by
    rw [muEven_def, hk2, hs2, show 14 / 2 - 2 = 5 by decide,
      show (((14 / 2 : ℕ) : ℤ) - 2).toNat = 5 by decide,
      show 14 / 2 + 2 + 1 = 10 by decide]
    have hdig : ∀ ℓ, digit 3 (2 * (9884 - 1)) ℓ = (2 * (9884 - 1) / 3 ^ ℓ) % 3 :=
      fun _ ↦ digit_def _ _ _
    have h1 : ∑ ℓ ∈ Finset.range 5, digit 3 (2 * (9884 - 1)) ℓ * 3 ^ ℓ = 83 := by
      simp_rw [hdig]; decide
    have h2 : ∑ ℓ ∈ Finset.Ico 5 10, digit 3 (2 * (9884 - 1)) ℓ * 3 ^ (ℓ - 5) = 81 := by
      simp_rw [hdig]; decide
    rw [h1, h2]; norm_num
  have hTi0 : ∀ i ∈ Finset.Icc (-(2 : ℤ)) 2, TiSet 14 3 2 9884 i = ∅ := fun i hi ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
    rw [mem_TiSet (by decide), hk2, hw] at ht
    simp only [Nat.cast_ofNat] at ht
    rw [Finset.mem_Icc] at hi
    have hexp : ((2 : ℤ) - i).toNat + (((14 / 2 : ℕ) : ℤ) + i).toNat = 9 := by omega
    have := Nat.mul_le_mul_right (3 ^ (((14 / 2 : ℕ) : ℤ) + i).toNat) ht.1
    rw [← pow_add, hexp] at this; omega
  have hft : fTildeDelta 14 3 2 9884 = 56 := by
    rw [fTildeDelta_of_gt (by decide) (by decide)]
    dsimp only; rw [hk2, hw, hmu,
      Finset.sum_congr rfl fun i hi ↦ by rw [hTi0 i hi, Finset.sum_empty]]
    norm_num
  have hsub := fTildeDeltaRepaired_sub_fTildeDelta 14 3 2 9884
  rw [ite_eq_right_iff.mpr (by decide), hk2, hft] at hsub
  have hftr : fTildeDeltaRepaired 14 3 2 9884 = 57 := by linarith
  have hg : gDelta 14 3 2 9884 = 6 := by
    have hphi : phiDelta 14 3 2 9884 = 8 := by
      rw [phiDelta_def, hk2]
      have hdig : ∀ ℓ, digit 3 (2 * (9884 - 1)) ℓ = (2 * (9884 - 1) / 3 ^ ℓ) % 3 :=
        fun _ ↦ digit_def _ _ _
      simp_rw [hdig]; decide
    have htau : tauDelta 14 3 2 9884 = 0 := by
      rw [tauDelta_def, hk2]
      have : digit 3 (2 * (9884 - 1)) (14 / 2) = 0 := by rw [digit_def]; decide
      rw [this]; simp
    rw [gDelta_of_gt (by decide) (by decide)]
    dsimp only; rw [hphi, htau, floor_mul_three_add_neg_one_pow, floor_mul_three_add_neg_one_pow]
    norm_num
  have hfinQ : (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) =
      2299994 := by
    rw [finrank_narrowSenseBCHCode_even (ZMod 3) (m := 14) (lam := 2) (n := 2391484) (δ := 9884)
      (by decide) (by decide) (by decide) (by decide) (by decide) hβ (by decide) (by decide),
      show Fintype.card (ZMod 3) = 3 by decide]
    have hN : NCount 3 9884 = 6589 := by decide
    rw [hN, hftr, hg]; norm_num
  have hfin : Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 := by
    exact_mod_cast hfinQ
  have hneq : (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) ≠
      (2391484 : ℚ) - 14 * ((NCount 3 9884 : ℚ) - fTildeDelta 14 3 2 9884) -
        (14 : ℚ) / 2 * (gDelta 14 3 2 9884 : ℚ) := by
    rw [hfinQ, show NCount 3 9884 = 6589 by decide, hft, hg]; norm_num
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hk2, hftr,
    hft, by rw [hftr, hft]; norm_num, hg, hfin, hneq⟩

/-- Unconditional existence of a degree-14 extension `E` of `ZMod 3` and primitive `2391484`-th
root of unity `β : E` realizing `counterexample_even_wf_th311`. -/
theorem exists_counterexample_even_wf_th311 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (β : E),
      IsPrimitiveRoot β 2391484 ∧
      Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 ∧
      (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) ≠
        (2391484 : ℚ) - 14 * ((NCount 3 9884 : ℚ) - fTildeDelta 14 3 2 9884) -
          (14 : ℚ) / 2 * (gDelta 14 3 2 9884 : ℚ) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (ZMod 3) (m := 14) (lam := 2) (by decide) (by decide)
      (by decide)
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra (ZMod 3) E := fAlg
  rw [show (Fintype.card (ZMod 3) ^ 14 - 1) / 2 = 2391484 by decide] at hβ
  have hce := counterexample_even_wf_th311 hβ
  exact ⟨E, fField, fFin, fAlg, β, hβ,
    hce.2.2.2.2.2.2.2.2.2.2.2.2.1, hce.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end MainTheoremOdda

end Papers.arxiv_2510_02020
