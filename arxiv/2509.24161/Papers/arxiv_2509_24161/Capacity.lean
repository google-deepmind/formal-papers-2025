module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   "Capacity-Achieving Codes for Noisy Insertion Channels", arXiv:2509.24161 (v2),
   https://arxiv.org/abs/2509.24161v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24161.BurstAndFinalCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Coding Capacity for Noisy Insertion Channels

This module formalizes the coding-capacity upper and lower bounds, the vanishing asymptotic rate
penalty of $C_B$ (Remark 6), and the asymptotic rate optimality of
$\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$ (Section 1, Theorem 7, and Remark 8) of Liu, Tang, and Fan,
*Capacity-Achieving Codes for Noisy Insertion Channels* (`arXiv:2509.24161v2`):

1. **Upper bounds on code sizes and capacities**: injective signature embedding of any exact
   complement insertion-correcting code into $\bigcup_{k=1}^n \mathrm{Irr}(k)$, yielding
   $A_q^{\mathrm{noisy}}(n) \le A_q^{\mathrm{exact}}(n) \le n q (q - 2)^{n-1}$ and hence
   $\mathsf{cap}_q^{\mathrm{noisy}} \le \mathsf{cap}_q^{\mathrm{exact}} \le \log_q(q - 2)$.
2. **Asymptotic lower bounds and exact capacity**: connecting `exists_card_codeCF_ge` and
   `codeCF_isNoisyInsCode` from `BurstAndFinalCodes` via `noisyInsCapacity_ge_of_even_lower_bound`
   to prove unconditionally that
   $$\mathsf{cap}_q^{\mathrm{noisy}} = \mathsf{cap}_q^{\mathrm{exact}} = \log_q(q - 2)$$
   for every even $q \ge 4$.
3. **Asymptotic rate optimality**: showing that the rate penalty $r(C_B)/n$ vanishes as
   $n \to \infty$ (Remark 6) and that code families satisfying the final-code size bound achieve
   rate $\lim_{m \to \infty} R(\mathcal{C}_F(2m)) = \log_q(q - 2)$ with zero asymptotic rate loss
   relative to the noise-free complement insertion channel (Remark 8).

## Main declarations

* `Papers.arxiv_2509_24161.card_le_of_isComplInsCode`,
  `Papers.arxiv_2509_24161.maxComplInsCodeSize_le`,
  `Papers.arxiv_2509_24161.one_le_maxNoisyInsCodeSize`,
  `Papers.arxiv_2509_24161.maxNoisyInsCodeSize_le_maxComplInsCodeSize`,
  `Papers.arxiv_2509_24161.card_le_maxNoisyInsCodeSize`: combinatorial code-size bounds.
* `Papers.arxiv_2509_24161.noisyInsCapacity_le_exactComplCapacity`,
  `Papers.arxiv_2509_24161.exactComplCapacity_le`: upper bounds on capacities.
* `Papers.arxiv_2509_24161.noisyInsCapacity_ge_of_even_lower_bound`,
  `Papers.arxiv_2509_24161.noisyInsCapacity_ge`,
  `Papers.arxiv_2509_24161.noisyInsCapacity_eq`,
  `Papers.arxiv_2509_24161.exactComplCapacity_eq`: exact coding capacity theorems.
* `Papers.arxiv_2509_24161.exists_vanishing_redundancy_codeCB_family`: Remark 6 vanishing
  asymptotic rate penalty $r(C_B)/(2m) \to 0$.
* `Papers.arxiv_2509_24161.tendsto_codeRate_of_codeCF_bound`,
  `Papers.arxiv_2509_24161.exists_asymptoticallyOptimal_codeCF_family`: Remark 8 asymptotic
  rate convergence of $\mathcal{C}_F(2m)$ to $\log_q(q - 2)$.

## Source correspondence

* `Capacity-Achieving_Codes_for_Noisy_Insertion_Channels_20260311164203.tex` (`arXiv:2509.24161v2`):
  * Section 1 (lines 90–91) and Section 3, Remark 6 (lines 460–464), Theorem 7 (`\label{main thm}`,
    lines 487–500), and Remark 8 (lines 501–511): `card_le_of_isComplInsCode`,
    `exactComplCapacity_le`, `noisyInsCapacity_le_exactComplCapacity`, `noisyInsCapacity_ge`,
    `noisyInsCapacity_eq`, `exactComplCapacity_eq`, `exists_vanishing_redundancy_codeCB_family`,
    `tendsto_codeRate_of_codeCF_bound`, `exists_asymptoticallyOptimal_codeCF_family`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_24161

/-! ### Upper bounds on code sizes and asymptotic coding capacities -/

private lemma card_complInsCode_le_pow {q n : ℕ} {C : Finset (List (Fin q))}
    (hC : IsComplInsCode n C) : C.card ≤ q ^ n :=
  (Finset.card_le_card hC.1).trans_eq (card_wordsOfLength q n)

private lemma card_noisyInsCode_le_pow {q n : ℕ} {C : Finset (List (Fin q))}
    (hC : IsNoisyInsCode n C) : C.card ≤ q ^ n :=
  card_complInsCode_le_pow hC.isComplInsCode

private lemma bddAbove_complInsCodeSizes (q n : ℕ) :
    BddAbove {M : ℕ | ∃ C : Finset (List (Fin q)), IsComplInsCode n C ∧ C.card = M} :=
  ⟨q ^ n, by
    rintro M ⟨C, hC, rfl⟩
    exact card_complInsCode_le_pow hC⟩

private lemma bddAbove_noisyInsCodeSizes (q n : ℕ) :
    BddAbove {M : ℕ | ∃ C : Finset (List (Fin q)), IsNoisyInsCode n C ∧ C.card = M} :=
  ⟨q ^ n, by
    rintro M ⟨C, hC, rfl⟩
    exact card_noisyInsCode_le_pow hC⟩

private lemma complInsCodeSizes_nonempty (q n : ℕ) :
    {M : ℕ | ∃ C : Finset (List (Fin q)), IsComplInsCode n C ∧ C.card = M}.Nonempty :=
  ⟨0, ∅, ⟨Finset.empty_subset _, fun _ hx ↦ by simp at hx⟩, rfl⟩

private lemma noisyInsCodeSizes_nonempty (q n : ℕ) :
    {M : ℕ | ∃ C : Finset (List (Fin q)), IsNoisyInsCode n C ∧ C.card = M}.Nonempty :=
  ⟨0, ∅, ⟨Finset.empty_subset _, fun _ hx ↦ by simp at hx⟩, rfl⟩

/-- Any exact complement insertion-correcting code of positive length $n \ge 1$ over an even
alphabet of size $q \ge 4$ has cardinality at most $n q (q - 2)^{n - 1}$, since the signature map
embeds the code injectively into $\bigcup_{k=1}^n \mathrm{Irr}(k)$. -/
theorem card_le_of_isComplInsCode {q n : ℕ} (hq : Even q) (hq4 : 4 ≤ q) (hn : 1 ≤ n)
    {C : Finset (List (Fin q))} (hC : IsComplInsCode n C) :
    C.card ≤ n * (q * (q - 2) ^ (n - 1)) := by
  let target : Finset (List (Fin q)) := (Finset.Icc 1 n).biUnion (irrWords q)
  have hmem : ∀ x ∈ C, signature x ∈ target := by
    intro x hx
    have hxlen : x.length = n := mem_wordsOfLength.mp (hC.1 hx)
    have hxne : x ≠ [] := by
      intro hnil
      simp only [hnil, List.length_nil] at hxlen
      omega
    have hsigne : signature x ≠ [] := fun hnil ↦ hxne (signature_eq_nil_iff.mp hnil)
    have hsig_pos : 1 ≤ (signature x).length := List.length_pos_of_ne_nil hsigne
    have hsig_le : (signature x).length ≤ n := (length_signature_le x).trans hxlen.le
    rw [Finset.mem_biUnion]
    refine ⟨(signature x).length, Finset.mem_Icc.mpr ⟨hsig_pos, hsig_le⟩, ?_⟩
    exact mem_irrWords.mpr ⟨rfl, isIrreducible_signature x⟩
  have hinj : Set.InjOn signature (C : Set (List (Fin q))) := by
    intro x hx y hy hsig
    by_contra hne
    have hne_cone : (cDescendantCone x ∩ cDescendantCone y).Nonempty :=
      (cDescendantCone_inter_nonempty_iff_signature_eq x y).mpr hsig
    have hdisj : Disjoint (cDescendantCone x) (cDescendantCone y) := hC.2 x hx y hy hne
    rw [Set.disjoint_iff_inter_eq_empty] at hdisj
    rw [hdisj] at hne_cone
    exact Set.not_nonempty_empty hne_cone
  have hcard_le : C.card ≤ target.card := Finset.card_le_card_of_injOn signature hmem hinj
  have hbi : target.card ≤ ∑ k ∈ Finset.Icc 1 n, (irrWords q k).card := Finset.card_biUnion_le
  have hsum :
      ∑ k ∈ Finset.Icc 1 n, (irrWords q k).card ≤
        ∑ _k ∈ Finset.Icc 1 n, q * (q - 2) ^ (n - 1) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [card_irrWords hq hk.1]
    exact Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by omega) (by omega))
  have hconst : ∑ _k ∈ Finset.Icc 1 n, q * (q - 2) ^ (n - 1) = n * (q * (q - 2) ^ (n - 1)) := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1
  exact hcard_le.trans (hbi.trans (hsum.trans_eq hconst))

/-- Upper bound $A_q^{\mathrm{exact}}(n) \le n q (q - 2)^{n - 1}$ for even $q \ge 4$ and
$n \ge 1$. -/
theorem maxComplInsCodeSize_le {q n : ℕ} (hq : Even q) (hq4 : 4 ≤ q) (hn : 1 ≤ n) :
    maxComplInsCodeSize q n ≤ n * (q * (q - 2) ^ (n - 1)) := by
  refine csSup_le (complInsCodeSizes_nonempty q n) ?_
  rintro M ⟨C, hC, rfl⟩
  exact card_le_of_isComplInsCode hq hq4 hn hC

/-- For any $q \ge 1$ and any $n$, $A_q^{\mathrm{noisy}}(n) \ge 1$ via a singleton code. -/
theorem one_le_maxNoisyInsCodeSize {q n : ℕ} (hq : 1 ≤ q) :
    1 ≤ maxNoisyInsCodeSize q n := by
  let w : List (Fin q) := List.replicate n ⟨0, hq⟩
  let C : Finset (List (Fin q)) := {w}
  have hC : IsNoisyInsCode n C := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simp [w]
    · intro x hx y hy hne
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hne
  exact le_csSup (bddAbove_noisyInsCodeSizes q n) ⟨C, hC, Finset.card_singleton w⟩

/-- Every noisy insertion-correcting code is an exact complement insertion-correcting code, so
$A_q^{\mathrm{noisy}}(n) \le A_q^{\mathrm{exact}}(n)$. -/
theorem maxNoisyInsCodeSize_le_maxComplInsCodeSize (q n : ℕ) :
    maxNoisyInsCodeSize q n ≤ maxComplInsCodeSize q n := by
  refine csSup_le (noisyInsCodeSizes_nonempty q n) ?_
  rintro M ⟨C, hC, rfl⟩
  exact le_csSup (bddAbove_complInsCodeSizes q n) ⟨C, hC.isComplInsCode, rfl⟩

/-- Any noisy insertion-correcting code satisfies $|C| \le A_q^{\mathrm{noisy}}(n)$. -/
theorem card_le_maxNoisyInsCodeSize {q n : ℕ} {C : Finset (List (Fin q))}
    (hC : IsNoisyInsCode n C) :
    C.card ≤ maxNoisyInsCodeSize q n :=
  le_csSup (bddAbove_noisyInsCodeSizes q n) ⟨C, hC, rfl⟩

private lemma maxComplInsCodeSize_le_pow (q n : ℕ) : maxComplInsCodeSize q n ≤ q ^ n := by
  refine csSup_le (complInsCodeSizes_nonempty q n) ?_
  rintro M ⟨C, hC, rfl⟩
  exact card_complInsCode_le_pow hC

private lemma rate_seq_bounds {q : ℕ} (hq4 : 4 ≤ q)
    (sz : ℕ → ℕ) (h1 : ∀ n, 1 ≤ sz n) (hle : ∀ n, sz n ≤ q ^ n) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ (1 / (n : ℝ)) * Real.logb (q : ℝ) (sz n : ℝ) ∧
        (1 / (n : ℝ)) * Real.logb (q : ℝ) (sz n : ℝ) ≤ 1 := by
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsz_ge : (1 : ℝ) ≤ (sz n : ℝ) := by exact_mod_cast h1 n
  have hsz_le : (sz n : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hle n
  have hlog_nonneg : 0 ≤ Real.logb (q : ℝ) (sz n : ℝ) := Real.logb_nonneg hq1 hsz_ge
  have hlog_le : Real.logb (q : ℝ) (sz n : ℝ) ≤ (n : ℝ) := by
    calc Real.logb (q : ℝ) (sz n : ℝ)
        ≤ Real.logb (q : ℝ) ((q : ℝ) ^ n) :=
          Real.logb_le_logb_of_le hq1 (by linarith) hsz_le
      _ = (n : ℝ) * Real.logb (q : ℝ) (q : ℝ) := Real.logb_pow _ _ _
      _ = (n : ℝ) := by rw [Real.logb_self_eq_one hq1, mul_one]
  constructor
  · positivity
  · rw [one_div, inv_mul_le_one₀ hn_pos]
    exact hlog_le

/-- The coding capacity of the noisy insertion channel never exceeds that of the exact complement
insertion channel: $\mathsf{cap}_q^{\mathrm{noisy}} \le \mathsf{cap}_q^{\mathrm{exact}}$. -/
theorem noisyInsCapacity_le_exactComplCapacity {q : ℕ} (hq4 : 4 ≤ q) :
    noisyInsCapacity q ≤ exactComplCapacity q := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hbn := rate_seq_bounds hq4 (maxNoisyInsCodeSize q)
    (fun _ ↦ one_le_maxNoisyInsCodeSize (by omega))
    (fun n ↦ (maxNoisyInsCodeSize_le_maxComplInsCodeSize q n).trans
      (maxComplInsCodeSize_le_pow q n))
  have hbe := rate_seq_bounds hq4 (maxComplInsCodeSize q)
    (fun n ↦ (one_le_maxNoisyInsCodeSize (by omega)).trans
      (maxNoisyInsCodeSize_le_maxComplInsCodeSize q n))
    (maxComplInsCodeSize_le_pow q)
  have hcob :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxNoisyInsCodeSize q n : ℝ)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (hbn.mono fun _ h ↦ h.1)
  have hbdd :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxComplInsCodeSize q n : ℝ)) :=
    Filter.isBoundedUnder_of_eventually_le (hbe.mono fun _ h ↦ h.2)
  refine Filter.limsup_le_limsup ?_ hcob hbdd
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hle_nat := maxNoisyInsCodeSize_le_maxComplInsCodeSize q n
  have h1 : (0 : ℝ) < (maxNoisyInsCodeSize q n : ℝ) := by
    exact_mod_cast (one_le_maxNoisyInsCodeSize (q := q) (n := n) (by omega))
  have hle_real : (maxNoisyInsCodeSize q n : ℝ) ≤ (maxComplInsCodeSize q n : ℝ) := by
    exact_mod_cast hle_nat
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le hq1 h1 hle_real) (by positivity)

private lemma tendsto_logb_div_nat (q : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb (q : ℝ) (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) :=
  ((Real.isLittleO_logb_id_atTop (b := (q : ℝ))).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop

private noncomputable def upperRatePenalty (q n : ℕ) : ℝ :=
  (Real.logb (q : ℝ) (n : ℝ) + 1 - Real.logb (q : ℝ) ((q : ℝ) - 2)) / (n : ℝ)

private lemma tendsto_upperRatePenalty (q : ℕ) :
    Filter.Tendsto (upperRatePenalty q) Filter.atTop (nhds 0) := by
  have hlog := tendsto_logb_div_nat q
  have hconst :
      Filter.Tendsto (fun n : ℕ ↦ (1 - Real.logb (q : ℝ) ((q : ℝ) - 2)) / (n : ℝ))
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := hlog.add hconst
  have heq :
      (fun n : ℕ ↦
        Real.logb (q : ℝ) (n : ℝ) / (n : ℝ) +
          (1 - Real.logb (q : ℝ) ((q : ℝ) - 2)) / (n : ℝ)) = upperRatePenalty q := by
    ext n
    dsimp [upperRatePenalty]
    ring
  rw [← heq]
  simpa only [add_zero] using hsum

private lemma rate_le_logb_sub_two_add_upperPenalty {q n M : ℕ}
    (hq4 : 4 ≤ q) (hn : 1 ≤ n) (hM1 : 1 ≤ M)
    (hM_ub : M ≤ n * (q * (q - 2) ^ (n - 1))) :
    (1 / (n : ℝ)) * Real.logb (q : ℝ) (M : ℝ) ≤
      Real.logb (q : ℝ) ((q : ℝ) - 2) + upperRatePenalty q n := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have hq2_real : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hM_real : (M : ℝ) ≤ (n : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) := by
    have hcast_r : ((n * (q * (q - 2) ^ (n - 1)) : ℕ) : ℝ) =
        (n : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) := by
      push_cast [hq2_real]
      rfl
    rw [← hcast_r]
    exact_mod_cast hM_ub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_ne : ((q : ℝ) - 2) ^ (n - 1) ≠ 0 := by positivity
  have hlog_ub :
      Real.logb (q : ℝ) (M : ℝ) ≤
        Real.logb (q : ℝ) ((n : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1))) :=
    Real.logb_le_logb_of_le hq1 hM_pos hM_real
  have hlog_expand :
      Real.logb (q : ℝ) ((n : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1))) =
        Real.logb (q : ℝ) (n : ℝ) + 1 +
          ((n : ℝ) - 1) * Real.logb (q : ℝ) ((q : ℝ) - 2) := by
    rw [Real.logb_mul hn_pos.ne' (mul_ne_zero hq_ne hpow_ne),
      Real.logb_mul hq_ne hpow_ne, Real.logb_self_eq_one hq1,
      Real.logb_pow, Nat.cast_sub hn]
    norm_num
    ring
  have hmul := mul_le_mul_of_nonneg_left (hlog_ub.trans_eq hlog_expand)
    (by positivity : 0 ≤ 1 / (n : ℝ))
  refine hmul.trans_eq ?_
  dsimp [upperRatePenalty]
  field_simp [hn_pos.ne']
  ring

/-- Upper bound on the exact complement insertion coding capacity: for even $q \ge 4$,
$\mathsf{cap}_q^{\mathrm{exact}} \le \log_q(q - 2)$. -/
theorem exactComplCapacity_le {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) :
    exactComplCapacity q ≤ Real.logb (q : ℝ) ((q : ℝ) - 2) := by
  let u : ℕ → ℝ := fun n ↦ Real.logb (q : ℝ) ((q : ℝ) - 2) + upperRatePenalty q n
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (Real.logb (q : ℝ) ((q : ℝ) - 2))) := by
    simpa only [u, add_zero] using tendsto_const_nhds.add (tendsto_upperRatePenalty q)
  have hbe := rate_seq_bounds hq4 (maxComplInsCodeSize q)
    (fun n ↦ (one_le_maxNoisyInsCodeSize (by omega)).trans
      (maxNoisyInsCodeSize_le_maxComplInsCodeSize q n))
    (maxComplInsCodeSize_le_pow q)
  have hcob :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxComplInsCodeSize q n : ℝ)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (hbe.mono fun _ h ↦ h.1)
  have hle :
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxComplInsCodeSize q n : ℝ) ≤ u n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hmax1 : 1 ≤ maxComplInsCodeSize q n :=
      (one_le_maxNoisyInsCodeSize (q := q) (n := n) (by omega)).trans
        (maxNoisyInsCodeSize_le_maxComplInsCodeSize q n)
    exact rate_le_logb_sub_two_add_upperPenalty hq4 hn hmax1
      (maxComplInsCodeSize_le hq hq4 hn)
  calc exactComplCapacity q
      ≤ Filter.limsup u Filter.atTop :=
        Filter.limsup_le_limsup hle hcob hu_lim.isBoundedUnder_le
    _ = Real.logb (q : ℝ) ((q : ℝ) - 2) := hu_lim.limsup_eq

/-! ### Asymptotic coding capacity lower bounds and exact capacities -/

private noncomputable def lowerRatePenalty (q n : ℕ) : ℝ :=
  let K : ℝ := 3 / Real.log (q : ℝ) + 4
  (Real.logb (q : ℝ) ((3 : ℝ) / 4) + Real.logb (q : ℝ) (q : ℝ) -
    Real.logb (q : ℝ) ((q : ℝ) - 2) - Real.logb (q : ℝ) (4 * (q : ℝ) ^ 3) -
    3 * Real.logb (q : ℝ) (n : ℝ) -
    (Real.logb (q : ℝ) K + Real.logb (q : ℝ) (n : ℝ))) / (n : ℝ)

private lemma tendsto_lowerRatePenalty (q : ℕ) :
    Filter.Tendsto (lowerRatePenalty q) Filter.atTop (nhds 0) := by
  let K : ℝ := 3 / Real.log (q : ℝ) + 4
  have hlog := tendsto_logb_div_nat q
  have hc : ∀ c : ℝ, Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
    fun c ↦ tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb := ((hc (Real.logb (q : ℝ) ((3 : ℝ) / 4) + Real.logb (q : ℝ) (q : ℝ) -
      Real.logb (q : ℝ) ((q : ℝ) - 2) - Real.logb (q : ℝ) (4 * (q : ℝ) ^ 3) -
      Real.logb (q : ℝ) K)).sub (hlog.const_mul 3)).sub hlog
  have heq :
      (fun n : ℕ ↦
        (Real.logb (q : ℝ) ((3 : ℝ) / 4) + Real.logb (q : ℝ) (q : ℝ) -
            Real.logb (q : ℝ) ((q : ℝ) - 2) - Real.logb (q : ℝ) (4 * (q : ℝ) ^ 3) -
            Real.logb (q : ℝ) K) / (n : ℝ) -
          3 * (Real.logb (q : ℝ) (n : ℝ) / (n : ℝ)) -
          Real.logb (q : ℝ) (n : ℝ) / (n : ℝ)) = lowerRatePenalty q := by
    ext n
    dsimp [lowerRatePenalty, K]
    ring
  rw [← heq]
  simpa only [mul_zero, sub_zero] using hcomb

private lemma rate_ge_of_lower_bound {q n M : ℕ} (hq4 : 4 ≤ q) (hn1 : 1 ≤ n)
    (hcard :
      ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) /
          (4 * (3 * Real.logb (q : ℝ) (n : ℝ) + 4) * (q : ℝ) ^ 3 * (n : ℝ) ^ 3) *
          (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ))) ≤ (M : ℝ)) :
    Real.logb (q : ℝ) ((q : ℝ) - 2) + lowerRatePenalty q n ≤
      (1 / (n : ℝ)) * Real.logb (q : ℝ) (M : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2_ge2 : (2 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  let K : ℝ := 3 / Real.log (q : ℝ) + 4
  have hK_pos : 0 < K := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn_ge1
  have hden_ge4 : (4 : ℝ) ≤ 2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ) := by nlinarith
  have herr_ge : (3 : ℝ) / 4 ≤ 1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ)) := by
    have h1 : 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ)) ≤ (1 : ℝ) / 4 :=
      one_div_le_one_div_of_le (by norm_num) hden_ge4
    linarith
  have hlogn_nonneg : 0 ≤ Real.logb (q : ℝ) (n : ℝ) := Real.logb_nonneg hq1 hn_ge1
  have hden_log_pos : 0 < 3 * Real.logb (q : ℝ) (n : ℝ) + 4 := by linarith
  have hden_log_le : 3 * Real.logb (q : ℝ) (n : ℝ) + 4 ≤ K * (n : ℝ) := by
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hlogb_le : Real.logb (q : ℝ) (n : ℝ) ≤ (n : ℝ) / Real.log (q : ℝ) := by
      rw [Real.logb]
      exact div_le_div_of_nonneg_right hlog_le_n hlogq_pos.le
    calc 3 * Real.logb (q : ℝ) (n : ℝ) + 4
        ≤ 3 * ((n : ℝ) / Real.log (q : ℝ)) + 4 * (n : ℝ) := by linarith
      _ = K * (n : ℝ) := by dsimp [K]; ring
  let rhs : ℝ :=
    ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) /
        (4 * (3 * Real.logb (q : ℝ) (n : ℝ) + 4) * (q : ℝ) ^ 3 * (n : ℝ) ^ 3) *
      ((3 : ℝ) / 4)
  have hrhs_pos : 0 < rhs := by positivity
  have hrhs_le_M : rhs ≤ (M : ℝ) := by
    have hfactor_pos :
        0 ≤ ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) /
          (4 * (3 * Real.logb (q : ℝ) (n : ℝ) + 4) * (q : ℝ) ^ 3 * (n : ℝ) ^ 3) := by
      positivity
    exact (mul_le_mul_of_nonneg_left herr_ge hfactor_pos).trans hcard
  have hlog_M : Real.logb (q : ℝ) rhs ≤ Real.logb (q : ℝ) (M : ℝ) :=
    Real.logb_le_logb_of_le hq1 hrhs_pos hrhs_le_M
  have hlog_rhs :
      Real.logb (q : ℝ) rhs =
        Real.logb (q : ℝ) (q : ℝ) + ((n : ℝ) - 1) * Real.logb (q : ℝ) ((q : ℝ) - 2) -
          (Real.logb (q : ℝ) (4 * (q : ℝ) ^ 3) + 3 * Real.logb (q : ℝ) (n : ℝ) +
            Real.logb (q : ℝ) (3 * Real.logb (q : ℝ) (n : ℝ) + 4)) +
          Real.logb (q : ℝ) ((3 : ℝ) / 4) := by
    dsimp [rhs]
    rw [Real.logb_mul (by positivity) (by norm_num),
      Real.logb_div (by positivity) (by positivity),
      Real.logb_mul hq_pos.ne' (by positivity),
      Real.logb_pow, Nat.cast_sub hn1]
    norm_num
    have hden_eq :
        4 * (3 * Real.logb (q : ℝ) (n : ℝ) + 4) * (q : ℝ) ^ 3 * (n : ℝ) ^ 3 =
          (4 * (q : ℝ) ^ 3) * ((n : ℝ) ^ 3 * (3 * Real.logb (q : ℝ) (n : ℝ) + 4)) := by
      ring
    rw [hden_eq, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) hden_log_pos.ne', Real.logb_pow]
    norm_num
    ring
  have hlog_den_le :
      Real.logb (q : ℝ) (3 * Real.logb (q : ℝ) (n : ℝ) + 4) ≤
        Real.logb (q : ℝ) K + Real.logb (q : ℝ) (n : ℝ) := by
    calc Real.logb (q : ℝ) (3 * Real.logb (q : ℝ) (n : ℝ) + 4)
        ≤ Real.logb (q : ℝ) (K * (n : ℝ)) :=
          Real.logb_le_logb_of_le hq1 hden_log_pos hden_log_le
      _ = Real.logb (q : ℝ) K + Real.logb (q : ℝ) (n : ℝ) :=
          Real.logb_mul hK_pos.ne' hn_pos.ne'
  have hlog_lb :
      (n : ℝ) * Real.logb (q : ℝ) ((q : ℝ) - 2) +
        (Real.logb (q : ℝ) ((3 : ℝ) / 4) + Real.logb (q : ℝ) (q : ℝ) -
          Real.logb (q : ℝ) ((q : ℝ) - 2) - Real.logb (q : ℝ) (4 * (q : ℝ) ^ 3) -
          3 * Real.logb (q : ℝ) (n : ℝ) -
          (Real.logb (q : ℝ) K + Real.logb (q : ℝ) (n : ℝ))) ≤
        Real.logb (q : ℝ) (M : ℝ) := by
    linarith [hlog_M, hlog_rhs, hlog_den_le]
  have hmul := mul_le_mul_of_nonneg_left hlog_lb (by positivity : 0 ≤ 1 / (n : ℝ))
  have hdiv_add : ∀ a b : ℝ, a + b / (n : ℝ) = (1 / (n : ℝ)) * ((n : ℝ) * a + b) :=
    fun a b ↦ by field_simp [hn_pos.ne']
  exact le_trans (hdiv_add _ _).le hmul

/-- General asymptotic lower-bound bridge for $\mathsf{cap}_q^{\mathrm{noisy}}$: if for every
sufficiently large even blocklength $n = 2m$ there exists a noisy insertion-correcting code of
cardinal size at least
$$\frac{q(q-2)^{n-1}}{4(3\log_q n + 4) q^3 n^3}\left(1 - \frac{1}{2(q-2)\sqrt{n}}\right),$$
then $\mathsf{cap}_q^{\mathrm{noisy}} \ge \log_q(q - 2)$. -/
theorem noisyInsCapacity_ge_of_even_lower_bound {q : ℕ} (hq4 : 4 ≤ q)
    (hbound : ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → 1 ≤ m →
      ∃ C : Finset (List (Fin q)), IsNoisyInsCode (2 * m) C ∧
        ((q : ℝ) * ((q : ℝ) - 2) ^ (2 * m - 1)) /
            (4 * (3 * Real.logb (q : ℝ) (2 * m : ℕ) + 4) * (q : ℝ) ^ 3 *
              ((2 * m : ℕ) : ℝ) ^ 3) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (2 * m : ℕ))) ≤ (C.card : ℝ)) :
    Real.logb (q : ℝ) ((q : ℝ) - 2) ≤ noisyInsCapacity q := by
  obtain ⟨M₀, hM₀⟩ := hbound
  have hpen_lim := tendsto_lowerRatePenalty q
  have hrate_even :
      ∀ m : ℕ, max M₀ 1 ≤ m →
        Real.logb (q : ℝ) ((q : ℝ) - 2) + lowerRatePenalty q (2 * m) ≤
          (1 / ((2 * m : ℕ) : ℝ)) *
            Real.logb (q : ℝ) (maxNoisyInsCodeSize q (2 * m) : ℝ) := by
    intro m hm
    obtain ⟨C, hC_code, hC_card⟩ := hM₀ m (le_trans (le_max_left _ _) hm)
      (le_trans (le_max_right _ _) hm)
    have hC_le_max : (C.card : ℝ) ≤ (maxNoisyInsCodeSize q (2 * m) : ℝ) := by
      exact_mod_cast card_le_maxNoisyInsCodeSize hC_code
    exact rate_ge_of_lower_bound hq4 (by omega) (hC_card.trans hC_le_max)
  have hbn := rate_seq_bounds hq4 (maxNoisyInsCodeSize q)
    (fun _ ↦ one_le_maxNoisyInsCodeSize (by omega))
    (fun n ↦ (maxNoisyInsCodeSize_le_maxComplInsCodeSize q n).trans
      (maxComplInsCodeSize_le_pow q n))
  have hbdd :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxNoisyInsCodeSize q n : ℝ)) :=
    Filter.isBoundedUnder_of_eventually_le (hbn.mono fun _ h ↦ h.2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices hsub : Real.logb (q : ℝ) ((q : ℝ) - 2) - ε ≤ noisyInsCapacity q by linarith
  have hpen_small : ∀ᶠ n : ℕ in Filter.atTop, -ε ≤ lowerRatePenalty q n :=
    ((tendsto_order.mp hpen_lim).1 (-ε) (by linarith)).mono fun _ h ↦ h.le
  rw [Filter.eventually_atTop] at hpen_small
  obtain ⟨N₀, hN₀⟩ := hpen_small
  have hfreq :
      ∃ᶠ n : ℕ in Filter.atTop,
        Real.logb (q : ℝ) ((q : ℝ) - 2) - ε ≤
          (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxNoisyInsCodeSize q n : ℝ) := by
    rw [Filter.frequently_atTop]
    intro N
    let m : ℕ := max (max M₀ 1) (max N N₀)
    refine ⟨2 * m, by omega, ?_⟩
    have h1 := hrate_even m (le_max_left _ _)
    have h2 := hN₀ (2 * m) (by omega)
    linarith
  exact Filter.le_limsup_of_frequently_le hfreq hbdd

/-- Lower bound on the noisy insertion coding capacity: for even $q \ge 4$,
$\mathsf{cap}_q^{\mathrm{noisy}} \ge \log_q(q - 2)$, proved directly from the explicit final code
family $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(2m)$. -/
theorem noisyInsCapacity_ge {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) :
    Real.logb (q : ℝ) ((q : ℝ) - 2) ≤ noisyInsCapacity q := by
  refine noisyInsCapacity_ge_of_even_lower_bound hq4 ⟨1, fun m _ hm1 ↦ ?_⟩
  obtain ⟨a, _, b, _, d, _, h, _, w, _, e, _, f, _, g, _, hcard⟩ :=
    exists_card_codeCF_ge hq hq4 (even_two_mul m) (by omega)
  exact ⟨codeCF q (2 * m) a b d h w e f g, codeCF_isNoisyInsCode hq, by simpa using hcard⟩

/-- Exact coding capacity of the noisy insertion channel: for even $q \ge 4$,
$\mathsf{cap}_q^{\mathrm{noisy}} = \log_q(q - 2)$. -/
theorem noisyInsCapacity_eq {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) :
    noisyInsCapacity q = Real.logb (q : ℝ) ((q : ℝ) - 2) :=
  le_antisymm
    ((noisyInsCapacity_le_exactComplCapacity hq4).trans (exactComplCapacity_le hq hq4))
    (noisyInsCapacity_ge hq hq4)

/-- Exact coding capacity of the idealized complement insertion channel: for even $q \ge 4$,
$\mathsf{cap}_q^{\mathrm{exact}} = \log_q(q - 2)$. -/
theorem exactComplCapacity_eq {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) :
    exactComplCapacity q = Real.logb (q : ℝ) ((q : ℝ) - 2) :=
  le_antisymm
    (exactComplCapacity_le hq hq4)
    ((noisyInsCapacity_ge hq hq4).trans (noisyInsCapacity_le_exactComplCapacity hq4))

/-! ### Asymptotic rate optimality of the final code family -/

/-- Any sequence of noisy insertion-correcting codes $C_m \subseteq \mathbb{Z}_q^{2m}$
eventually achieving the $\mathcal{C}_F(2m)$ size lower bound has asymptotic code rate
converging to $\log_q(q - 2)$ as $m \to \infty$. -/
theorem tendsto_codeRate_of_codeCF_bound {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q)
    (C : ℕ → Finset (List (Fin q)))
    (hcode : ∀ᶠ m : ℕ in Filter.atTop, IsNoisyInsCode (2 * m) (C m))
    (hlb : ∀ᶠ m : ℕ in Filter.atTop,
      ((q : ℝ) * ((q : ℝ) - 2) ^ (2 * m - 1)) /
          (4 * (3 * Real.logb (q : ℝ) (2 * m : ℕ) + 4) * (q : ℝ) ^ 3 *
            ((2 * m : ℕ) : ℝ) ^ 3) *
          (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (2 * m : ℕ))) ≤ ((C m).card : ℝ)) :
    Filter.Tendsto (fun m : ℕ ↦ codeRate q (2 * m) (C m)) Filter.atTop
      (nhds (Real.logb (q : ℝ) ((q : ℝ) - 2))) := by
  let lo : ℕ → ℝ := fun m ↦ Real.logb (q : ℝ) ((q : ℝ) - 2) + lowerRatePenalty q (2 * m)
  let hi : ℕ → ℝ := fun m ↦ Real.logb (q : ℝ) ((q : ℝ) - 2) + upperRatePenalty q (2 * m)
  have h2m : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun a ha ↦ by omega⟩
  have hlo : Filter.Tendsto lo Filter.atTop (nhds (Real.logb (q : ℝ) ((q : ℝ) - 2))) := by
    simpa only [lo, add_zero, Function.comp_def] using
      tendsto_const_nhds.add ((tendsto_lowerRatePenalty q).comp h2m)
  have hhi : Filter.Tendsto hi Filter.atTop (nhds (Real.logb (q : ℝ) ((q : ℝ) - 2))) := by
    simpa only [hi, add_zero, Function.comp_def] using
      tendsto_const_nhds.add ((tendsto_upperRatePenalty q).comp h2m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hlb] with m hm hcard
    rw [codeRate_def]
    exact rate_ge_of_lower_bound hq4 (by omega) hcard
  · filter_upwards [Filter.eventually_ge_atTop 1, hcode, hlb] with m hm hC hcard
    rw [codeRate_def]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq2_ge2 : (2 : ℝ) ≤ (q : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
      linarith
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ 2 * m))
    have hden_ge4 : (4 : ℝ) ≤ 2 * ((q : ℝ) - 2) * Real.sqrt ((2 * m : ℕ) : ℝ) := by nlinarith
    have herr_pos : 0 < 1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt ((2 * m : ℕ) : ℝ)) := by
      have h1 : 1 / (2 * ((q : ℝ) - 2) * Real.sqrt ((2 * m : ℕ) : ℝ)) ≤ (1 : ℝ) / 4 :=
        one_div_le_one_div_of_le (by norm_num) hden_ge4
      linarith
    have hlog_nn : 0 ≤ Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) :=
      Real.logb_nonneg hq1 (by exact_mod_cast (by omega : 1 ≤ 2 * m))
    have hrhs_pos :
        0 < ((q : ℝ) * ((q : ℝ) - 2) ^ (2 * m - 1)) /
            (4 * (3 * Real.logb (q : ℝ) (2 * m : ℕ) + 4) * (q : ℝ) ^ 3 *
              ((2 * m : ℕ) : ℝ) ^ 3) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (2 * m : ℕ))) := by
      positivity
    have hC1 : 1 ≤ (C m).card := by
      have hpos : (0 : ℝ) < ((C m).card : ℝ) := lt_of_lt_of_le hrhs_pos hcard
      exact Nat.cast_pos.mp hpos
    exact rate_le_logb_sub_two_add_upperPenalty hq4 (by omega) hC1
      (card_le_of_isComplInsCode hq hq4 (by omega) hC.isComplInsCode)

/-- Existence of an explicit family of final codes $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(2m)$
achieving the optimal asymptotic rate $\lim_{m \to \infty} R(\mathcal{C}_F(2m)) = \log_q(q - 2)$. -/
theorem exists_asymptoticallyOptimal_codeCF_family {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) :
    ∃ C : ℕ → Finset (List (Fin q)),
      (∀ m, 1 ≤ m →
        ∃ a b d h w e f g, C m = codeCF q (2 * m) a b d h w e f g) ∧
      Filter.Tendsto (fun m : ℕ ↦ codeRate q (2 * m) (C m)) Filter.atTop
        (nhds (Real.logb (q : ℝ) ((q : ℝ) - 2))) := by
  classical
  have hex : ∀ m : ℕ, 1 ≤ m →
      ∃ p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
        ((q : ℝ) * ((q : ℝ) - 2) ^ (2 * m - 1)) /
            (4 * (3 * Real.logb (q : ℝ) (2 * m : ℕ) + 4) * (q : ℝ) ^ 3 *
              ((2 * m : ℕ) : ℝ) ^ 3) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (2 * m : ℕ))) ≤
          ((codeCF q (2 * m) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
            p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2).card : ℝ) := by
    intro m hm
    obtain ⟨a, _, b, _, d, _, h, _, w, _, e, _, f, _, g, _, hcard⟩ :=
      exists_card_codeCF_ge hq hq4 (even_two_mul m) (by omega)
    exact ⟨(a, b, d, h, w, e, f, g), by simpa using hcard⟩
  let C : ℕ → Finset (List (Fin q)) := fun m ↦
    if hm : 1 ≤ m then
      let p := (hex m hm).choose
      codeCF q (2 * m) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2
    else ∅
  refine ⟨C, ?_, ?_⟩
  · intro m hm
    let p := (hex m hm).choose
    exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2, by simp [C, hm, p]⟩
  · refine tendsto_codeRate_of_codeCF_bound hq hq4 C ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      simp only [C, hm, ↓reduceDIte]
      exact codeCF_isNoisyInsCode hq
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      simp only [C, hm, ↓reduceDIte]
      exact (hex m hm).choose_spec

/-- Remark 6 vanishing asymptotic rate penalty for $C_B$: for every even $q \ge 4$, there exists a
family of $2$-burst-insertion-correcting codes $C_m = C_{B(h_m,w_m,e_m,f_m,g_m)}(2m)$ whose
asymptotic rate penalty relative to $\mathrm{Irr}(2m)$,
$$\frac{\log_q |\mathrm{Irr}(2m)| - \log_q |C_m|}{2m},$$
converges to $0$ as $m \to \infty$. -/
theorem exists_vanishing_redundancy_codeCB_family {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) :
    ∃ C : ℕ → Finset (List (Fin q)),
      (∀ m, 1 ≤ m →
        ∃ h w e f g, C m = codeCB q (2 * m) h w e f g) ∧
      Filter.Tendsto
        (fun m : ℕ ↦
          (Real.logb (q : ℝ) ((irrWords q (2 * m)).card : ℝ) -
            Real.logb (q : ℝ) ((C m).card : ℝ)) / ((2 * m : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
  classical
  have hex : ∀ m : ℕ, 1 ≤ m →
      ∃ p : ℕ × ℕ × ℕ × ℕ × ℕ,
        Real.logb (q : ℝ) ((irrWords q (2 * m)).card : ℝ) -
            Real.logb (q : ℝ)
              ((codeCB q (2 * m) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).card : ℝ) ≤
          Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) +
            Real.logb (q : ℝ) (3 * Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) + 4) + 3 := by
    intro m hm
    obtain ⟨h, _, w, _, e, _, f, _, g, _, hred⟩ :=
      redundancy_codeCB_le hq hq4 (even_two_mul m) (by omega)
    exact ⟨(h, w, e, f, g), by simpa using hred⟩
  let C : ℕ → Finset (List (Fin q)) := fun m ↦
    if hm : 1 ≤ m then
      let p := (hex m hm).choose
      codeCB q (2 * m) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    else ∅
  refine ⟨C, ?_, ?_⟩
  · intro m hm
    let p := (hex m hm).choose
    exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, by simp [C, hm, p]⟩
  · have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
    let K : ℝ := 3 / Real.log (q : ℝ) + 4
    have hK_pos : 0 < K := by positivity
    let hi : ℕ → ℝ := fun n ↦
      (2 * Real.logb (q : ℝ) (n : ℝ) + (Real.logb (q : ℝ) K + 3)) / (n : ℝ)
    have hhi_lim : Filter.Tendsto hi Filter.atTop (nhds 0) := by
      have hlog := (tendsto_logb_div_nat q).const_mul 2
      have hconst : Filter.Tendsto (fun n : ℕ ↦ (Real.logb (q : ℝ) K + 3) / (n : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have heq : (fun n : ℕ ↦ 2 * (Real.logb (q : ℝ) (n : ℝ) / (n : ℝ)) +
          (Real.logb (q : ℝ) K + 3) / (n : ℝ)) = hi := by
        ext n; dsimp [hi]; ring
      rw [← heq]
      simpa only [mul_zero, add_zero] using hlog.add hconst
    have h2m : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hhi_lim.comp h2m) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      simp only [C, hm, ↓reduceDIte]
      let p := (hex m hm).choose
      have hsub : codeCB q (2 * m) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ⊆
          irrWords q (2 * m) := fun x hx ↦ Finset.filter_subset _ _ (mem_codeCB.mp hx).1
      have hlog_le :
          Real.logb (q : ℝ)
              ((codeCB q (2 * m) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).card : ℝ) ≤
            Real.logb (q : ℝ) ((irrWords q (2 * m)).card : ℝ) := by
        by_cases h0 : (codeCB q (2 * m) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).card = 0
        · rw [h0, Nat.cast_zero, Real.logb_zero]
          have hge1 : (1 : ℝ) ≤ ((irrWords q (2 * m)).card : ℝ) := by
            have : 1 ≤ (irrWords q (2 * m)).card := by
              rw [card_irrWords hq (by omega)]
              exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
            exact_mod_cast this
          exact Real.logb_nonneg hq1 hge1
        · exact Real.logb_le_logb_of_le hq1
            (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast Finset.card_le_card hsub)
      exact div_nonneg (sub_nonneg.mpr hlog_le) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      simp only [C, hm, ↓reduceDIte, Function.comp_def, hi]
      have hspec := (hex m hm).choose_spec
      have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
      have hn_ge1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
      have hlog_nn : 0 ≤ Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) := Real.logb_nonneg hq1 hn_ge1
      have hden_pos : 0 < 3 * Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) + 4 := by linarith
      have hlog_le_n : Real.log ((2 * m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have hlogb_le : Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) ≤
          ((2 * m : ℕ) : ℝ) / Real.log (q : ℝ) := by
        rw [Real.logb]
        exact div_le_div_of_nonneg_right hlog_le_n hlogq_pos.le
      have hden_le : 3 * Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) + 4 ≤ K * ((2 * m : ℕ) : ℝ) := by
        calc 3 * Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) + 4
            ≤ 3 * (((2 * m : ℕ) : ℝ) / Real.log (q : ℝ)) + 4 * ((2 * m : ℕ) : ℝ) := by linarith
          _ = K * ((2 * m : ℕ) : ℝ) := by dsimp [K]; ring
      have hlog_den_le :
          Real.logb (q : ℝ) (3 * Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) + 4) ≤
            Real.logb (q : ℝ) K + Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) := by
        calc Real.logb (q : ℝ) (3 * Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) + 4)
            ≤ Real.logb (q : ℝ) (K * ((2 * m : ℕ) : ℝ)) :=
              Real.logb_le_logb_of_le hq1 hden_pos hden_le
          _ = Real.logb (q : ℝ) K + Real.logb (q : ℝ) ((2 * m : ℕ) : ℝ) :=
              Real.logb_mul hK_pos.ne' hn_pos.ne'
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

end Papers.arxiv_2509_24161
