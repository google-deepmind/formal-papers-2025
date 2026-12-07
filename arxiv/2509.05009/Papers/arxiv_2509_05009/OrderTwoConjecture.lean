module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, "Computing the Elementary
   Symmetric Polynomials in Positive Characteristics", arXiv:2509.05009v3,
   https://arxiv.org/abs/2509.05009v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05009.OrderTwoEsymmUpper

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Proof of the Repaired Conjecture 2.11 and Complete Positive-Characteristic Dichotomy

Complete unconditional proof of the repaired Conjecture 2.11 (`orderTwoEsymmDimConjectureRepaired`)
from Ian Orzel, *"Computing the Elementary Symmetric Polynomials in Positive Characteristics"*
(`arXiv:2509.05009v3`, `main.tex`, L610–618), together with the full characteristic-free
dichotomy `order_two_esp_iff`.

Specifically, over any field `F` of prime characteristic `p` and for any `2 ≤ d ≤ n` with
`¬ p ^ (Nat.log p d + 1) ∣ (n - d + 1)`, we prove `orderTwoDim (esymm (Fin n) F d) = d - 2`
(`orderTwoDim_esymm_eq_of_not_pow_dvd`), resolving the intermediate regime `p ∣ (n - d + 1)` and
`p ^ (Nat.log p d + 1) ∤ (n - d + 1)` left open in `v1`.
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial

/-! ### Base-`p` Lucas Binomial Non-Divisibility Helpers -/

section LucasDigits

private theorem not_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, ¬ p ∣ f i) : ¬ p ∣ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with ha' | hs'
    · exact hf a (Finset.mem_insert_self a s) ha'
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs'

/-- By Lucas's theorem, if every base-`p` digit of `b` is at most the corresponding base-`p` digit
of `a`, then `¬ p ∣ a.choose b`. -/
private theorem not_dvd_choose_of_digits_le {p a b : ℕ} [hp : Fact p.Prime]
    (hdig : ∀ i : ℕ, b / p ^ i % p ≤ a / p ^ i % p) : ¬ p ∣ a.choose b := by
  let M : ℕ := max a b + 1
  have hltM : ∀ x : ℕ, x < M → x < p ^ M := fun x hx ↦
    lt_of_lt_of_le hx (Nat.lt_pow_self hp.out.one_lt).le
  have haM : a < p ^ M := hltM a (Nat.lt_succ_of_le (le_max_left a b))
  have hbM : b < p ^ M := hltM b (Nat.lt_succ_of_le (le_max_right a b))
  have hluc := Choose.choose_modEq_prod_range_choose_nat haM hbM
  intro hdvd
  have hmod0 : a.choose b % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hprod0 : (∏ i ∈ Finset.range M, (a / p ^ i % p).choose (b / p ^ i % p)) % p = 0 := by
    rw [Nat.ModEq] at hluc
    rw [← hluc, hmod0]
  have hdvd_prod : p ∣ ∏ i ∈ Finset.range M, (a / p ^ i % p).choose (b / p ^ i % p) :=
    Nat.dvd_of_mod_eq_zero hprod0
  refine not_dvd_finset_prod hp.out (Finset.range M)
    (fun i ↦ (a / p ^ i % p).choose (b / p ^ i % p)) (fun i _ hi ↦ ?_) hdvd_prod
  have hle := hdig i
  have hlt : a / p ^ i % p < p := Nat.mod_lt _ hp.out.pos
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  have hpdvd_fac : p ∣ (a / p ^ i % p).factorial := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hi _) _
  have not_dvd_fact : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := by
    intro m hm
    induction m with
    | zero => simpa [Nat.factorial_zero] using hp.out.not_dvd_one
    | succ m ih =>
      rw [Nat.factorial_succ]
      intro hd
      rcases hp.out.dvd_mul.mp hd with h1 | h2
      · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm h1
      · exact ih (by omega) h2
  exact not_dvd_fact (a / p ^ i % p) hlt hpdvd_fac

/-- If the `t`-th base-`p` digit of `a` is nonzero (`1 ≤ a / p ^ t % p`), then
`¬ p ∣ a.choose (p ^ t)`. -/
private theorem not_dvd_choose_pow_of_digit_pos {p a t : ℕ} [hp : Fact p.Prime]
    (hdig : 1 ≤ a / p ^ t % p) : ¬ p ∣ a.choose (p ^ t) := by
  refine not_dvd_choose_of_digits_le fun i ↦ ?_
  rcases lt_trichotomy i t with hit | rfl | hti
  · have hsub : t = i + (t - i) := by omega
    have hdvd : p ∣ p ^ (t - i) := dvd_pow_self p (by omega)
    have hdiv : p ^ t / p ^ i = p ^ (t - i) := by
      nth_rw 1 [hsub]
      rw [pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos i)]
    rw [hdiv, Nat.mod_eq_zero_of_dvd hdvd]
    exact Nat.zero_le _
  · rw [Nat.div_self (pow_pos hp.out.pos i), Nat.mod_eq_of_lt hp.out.one_lt]
    exact hdig
  · have hlt : p ^ t < p ^ i := Nat.pow_lt_pow_right hp.out.one_lt hti
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    exact Nat.zero_le _

/-- If `1 ≤ a`, `p ^ k ∣ a`, and `b < p ^ k`, then all base-`p` digits of `a - 1` below `k` equal
`p - 1`, so `¬ p ∣ (a - 1).choose b`. -/
private theorem not_dvd_choose_sub_one_of_pow_dvd {p a b k : ℕ} [hp : Fact p.Prime]
    (ha : 1 ≤ a) (hpk : p ^ k ∣ a) (hb : b < p ^ k) : ¬ p ∣ (a - 1).choose b := by
  refine not_dvd_choose_of_digits_le fun i ↦ ?_
  by_cases hik : i < k
  · obtain ⟨q, hq⟩ := hpk
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq; omega
      · exact hqp
    have hk_sub : k = i + (k - i) := by omega
    have hsub_pos : 1 ≤ p ^ (k - i) := Nat.one_le_pow _ _ hp.out.pos
    have hpi_pos : 0 < p ^ i := pow_pos hp.out.pos i
    have hpki_dvd : p ∣ p ^ (k - i) := dvd_pow_self p (by omega)
    have hdiv_eq : (a - 1) / p ^ i = p ^ (k - i) * q - 1 := by
      have hdecomp : a - 1 = p ^ i * (p ^ (k - i) * q - 1) + (p ^ i - 1) := by
        zify [ha, hpi_pos, hsub_pos, hq_pos]
        have hmul_pos : 1 ≤ p ^ (k - i) * q := Nat.mul_pos hsub_pos hq_pos
        zify [hmul_pos]
        rw [hq]
        nth_rw 1 [hk_sub]
        rw [pow_add]
        push_cast
        ring
      have hlt_pi : p ^ i - 1 < p ^ i := Nat.sub_lt hpi_pos one_pos
      rw [hdecomp, Nat.mul_add_div hpi_pos, Nat.div_eq_of_lt hlt_pi, add_zero]
    have hmod_dig : (p ^ (k - i) * q - 1) % p = p - 1 := by
      obtain ⟨c, hc⟩ := hpki_dvd
      have hc_pos : 1 ≤ c * q := by
        rcases Nat.eq_zero_or_pos (c * q) with h0 | hpos
        · have h0' : p ^ (k - i) * q = 0 := by rw [hc, mul_assoc, h0, mul_zero]
          have hpos' : 0 < p ^ (k - i) * q := Nat.mul_pos hsub_pos hq_pos
          omega
        · exact hpos
      have heq : p ^ (k - i) * q - 1 = p * (c * q - 1) + (p - 1) := by
        rw [hc, mul_assoc]
        zify [hc_pos, hp.out.pos, show 1 ≤ p * (c * q) from Nat.mul_pos hp.out.pos hc_pos]
        ring
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos one_pos)]
    rw [hdiv_eq, hmod_dig]
    exact Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.out.pos)
  · have hle : p ^ k ≤ p ^ i := Nat.pow_le_pow_right hp.out.pos (not_lt.mp hik)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hb hle), Nat.zero_mod]
    exact Nat.zero_le _

/-- Core combinatorial witness for `p ^ (Nat.log p d + 1) ∤ (n - d + 1)`: given `(d - 1)` positive
block sizes `L r ≥ 1` with `¬ p ^ (Nat.log p d + 1) ∣ ∑ r, (L r - 1)`, either we can choose a
multi-index `j` summing to `d - 1` and a block `m` with `¬ p ∣ (L m - 1).choose (j m)` and
`∀ r ≠ m, ¬ p ∣ (L r).choose (j r)` (giving a nonzero partial derivative `∂_{i₀} e_d^n`), or
there exists a block `m` with `¬ p ∣ (L m).choose d` (giving nonzero `e_d^n` itself). -/
private theorem exists_choose_not_dvd_of_not_pow_dvd {p d : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (L : Fin (d - 1) → ℕ) (hL : ∀ r, 1 ≤ L r)
    (hndvd : ¬ p ^ (Nat.log p d + 1) ∣ ∑ r : Fin (d - 1), (L r - 1)) :
    (∃ (m : Fin (d - 1)) (j : Fin (d - 1) → ℕ),
      (∑ r, j r = d - 1) ∧ ¬ p ∣ (L m - 1).choose (j m) ∧
        ∀ r ≠ m, ¬ p ∣ (L r).choose (j r)) ∨
    (∃ m : Fin (d - 1), ¬ p ∣ (L m).choose d) := by
  classical
  let K : ℕ := Nat.log p d + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hd_lt_pK : d < p ^ K := Nat.lt_pow_succ_log_self hp.out.one_lt d
  have hd1_lt_pK : d - 1 < p ^ K := by omega
  by_cases hpowK : ∃ m : Fin (d - 1), p ^ K ∣ L m
  · obtain ⟨m, hm⟩ := hpowK
    refine Or.inl ⟨m, Pi.single m (d - 1), ?_, ?_, ?_⟩
    · simp
    · simp only [Pi.single_eq_same]
      exact not_dvd_choose_sub_one_of_pow_dvd (hL m) hm hd1_lt_pK
    · intro r hrm
      simp only [Pi.single_eq_of_ne hrm, Nat.choose_zero_right]
      exact hp.out.not_dvd_one
  · push Not at hpowK
    -- For each `r`, let `v r < K` be the largest exponent with `p ^ (v r) ∣ L r`.
    let S : Fin (d - 1) → Finset ℕ := fun r ↦ (Finset.range K).filter fun k ↦ p ^ k ∣ L r
    have hS_ne : ∀ r, (S r).Nonempty := fun r ↦
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, by simp⟩⟩
    let v : Fin (d - 1) → ℕ := fun r ↦ (S r).max' (hS_ne r)
    have hv_mem : ∀ r, v r ∈ S r := fun r ↦ Finset.max'_mem (S r) (hS_ne r)
    have hv_lt : ∀ r, v r < K := fun r ↦ Finset.mem_range.mp (Finset.mem_filter.mp (hv_mem r)).1
    have hv_dvd : ∀ r, p ^ v r ∣ L r := fun r ↦ (Finset.mem_filter.mp (hv_mem r)).2
    have hv_ndvd : ∀ r, ¬ p ^ (v r + 1) ∣ L r := by
      intro r hdvd
      have hvr := hv_lt r
      by_cases hltK : v r + 1 < K
      · have hmem : v r + 1 ∈ S r := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK, hdvd⟩
        have hle := Finset.le_max' (S r) _ hmem
        change v r + 1 ≤ v r at hle
        omega
      · have heq : v r + 1 = K := by omega
        exact hpowK r (heq ▸ hdvd)
    have hv_dig_pos : ∀ r, 1 ≤ (L r / p ^ v r) % p := by
      intro r
      obtain ⟨q', hq'⟩ := hv_dvd r
      have hdiv : L r / p ^ v r = q' := by
        rw [hq', Nat.mul_div_cancel_left _ (pow_pos hp.out.pos (v r))]
      have hndvd_q : ¬ p ∣ q' := by
        intro hq
        obtain ⟨c, rfl⟩ := hq
        apply hv_ndvd r
        refine ⟨c, ?_⟩
        rw [hq', pow_succ]
        ring
      rw [hdiv]
      have hmod_ne : q' % p ≠ 0 := fun h ↦ hndvd_q (Nat.dvd_of_mod_eq_zero h)
      omega
    have hchoose_u : ∀ r, ¬ p ∣ (L r).choose (p ^ v r) := fun r ↦
      not_dvd_choose_pow_of_digit_pos (hv_dig_pos r)
    by_cases hv_pos : ∃ r₀ : Fin (d - 1), 1 ≤ v r₀
    · obtain ⟨r₀, hr₀⟩ := hv_pos
      have huniv_ne : (Finset.univ : Finset (Fin (d - 1))).Nonempty :=
        ⟨r₀, Finset.mem_univ r₀⟩
      obtain ⟨m, _, hm_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin (d - 1))) v huniv_ne
      have hvm_pos : 1 ≤ v m := hr₀.trans (hm_max r₀ (Finset.mem_univ _))
      let M₀ : ℕ := p ^ v m
      have hM₀_ge_p : p ≤ M₀ := Nat.le_self_pow (by omega) p
      let u : Fin (d - 1) → ℕ := fun r ↦ p ^ v r
      have hu_pos : ∀ r, 1 ≤ u r := fun r ↦ Nat.one_le_pow _ _ hp.out.pos
      have hu_le : ∀ r, u r ≤ M₀ := fun r ↦
        Nat.pow_le_pow_right hp.out.pos (hm_max r (Finset.mem_univ r))
      -- Pick a subset `T ⊆ univ.erase m` of maximum cardinality with `∑ r ∈ T, u r ≤ d - 1`.
      let F_T : Finset (Finset (Fin (d - 1))) :=
        (Finset.univ.erase m).powerset.filter fun T ↦ ∑ r ∈ T, u r ≤ d - 1
      have hF_ne : F_T.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
      obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image F_T Finset.card hF_ne
      have hT_sub : T ⊆ Finset.univ.erase m :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
      have hT_sum : ∑ r ∈ T, u r ≤ d - 1 := (Finset.mem_filter.mp hT_mem).2
      have hm_not_T : m ∉ T := fun h ↦ (Finset.notMem_erase m Finset.univ) (hT_sub h)
      have hrem_lt : d - 1 - ∑ r ∈ T, u r < M₀ := by
        by_cases hfull : T = Finset.univ.erase m
        · have hcard : T.card = d - 2 := by
            rw [hfull, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
              Fintype.card_fin]
            omega
          have hsum_ge : d - 2 ≤ ∑ r ∈ T, u r := by
            calc d - 2 = ∑ _r ∈ T, 1 := by simp [hcard]
              _ ≤ ∑ r ∈ T, u r := Finset.sum_le_sum fun r _ ↦ hu_pos r
          have hp2 : 2 ≤ p := hp.out.two_le
          omega
        · have hssub : T ⊂ Finset.univ.erase m := ssubset_iff_subset_ne.mpr ⟨hT_sub, hfull⟩
          obtain ⟨r₀', hr₀'_erase, hr₀'_not⟩ := Finset.exists_of_ssubset hssub
          have hgt : d - 1 < (∑ r ∈ T, u r) + u r₀' := by
            by_contra hle
            have hle' : ∑ r ∈ insert r₀' T, u r ≤ d - 1 := by
              rw [Finset.sum_insert hr₀'_not]; omega
            have hins_mem : insert r₀' T ∈ F_T := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hr₀'_erase, hT_sub⟩), hle'⟩
            have hcard_le := hT_max (insert r₀' T) hins_mem
            rw [Finset.card_insert_of_notMem hr₀'_not] at hcard_le
            omega
          have hur₀ : u r₀' ≤ M₀ := hu_le r₀'
          omega
      let j : Fin (d - 1) → ℕ := fun r ↦
        if r = m then d - 1 - ∑ r' ∈ T, u r' else if r ∈ T then u r else 0
      refine Or.inl ⟨m, j, ?_, ?_, ?_⟩
      · have hsplit : ∑ r : Fin (d - 1), j r =
            j m + ∑ r ∈ Finset.univ.erase m, j r := by
          rw [← Finset.add_sum_erase Finset.univ j (Finset.mem_univ m)]
        have herase : ∑ r ∈ Finset.univ.erase m, j r = ∑ r ∈ T, u r := by
          rw [← Finset.sum_subset hT_sub]
          · refine Finset.sum_congr rfl fun r hrT ↦ ?_
            have hne : r ≠ m := fun h ↦ hm_not_T (h ▸ hrT)
            simp [j, hne, hrT]
          · intro r hr_erase hr_not
            have hne : r ≠ m := (Finset.mem_erase.mp hr_erase).1
            simp [j, hne, hr_not]
        rw [hsplit, herase]
        simp only [j, ↓reduceIte]
        omega
      · simp only [j, ↓reduceIte]
        exact not_dvd_choose_sub_one_of_pow_dvd (hL m) (hv_dvd m) hrem_lt
      · intro r hrm
        by_cases hrT : r ∈ T
        · simp only [j, hrm, hrT, ↓reduceIte]
          exact hchoose_u r
        · simp only [j, hrm, hrT, ↓reduceIte, Nat.choose_zero_right]
          exact hp.out.not_dvd_one
    · -- All `L r` are coprime to `p`.
      push Not at hv_pos
      have hv_zero : ∀ r, v r = 0 := fun r ↦ Nat.lt_one_iff.mp (hv_pos r)
      have hndvd_p : ∀ r, ¬ p ∣ L r := fun r ↦ by
        have h := hv_ndvd r
        rwa [hv_zero r, zero_add, pow_one] at h
      by_cases hex_mod : ∃ m : Fin (d - 1), ¬ p ∣ (L m - 1)
      · -- At least one `L m - 1` is not divisible by `p`: use `j = fun _ ↦ 1`.
        obtain ⟨m, hm⟩ := hex_mod
        refine Or.inl ⟨m, fun _ ↦ 1, ?_, ?_, ?_⟩
        · simp
        · rw [Nat.choose_one_right]; exact hm
        · intro r _; rw [Nat.choose_one_right]; exact hndvd_p r
      · -- Every `L r ≡ 1 (mod p)`. Since `¬ p ^ K ∣ ∑ r, (L r - 1)`, pick `m` with
        -- `¬ p ^ K ∣ (L m - 1)`.
        push Not at hex_mod
        have hex_m : ∃ m : Fin (d - 1), ¬ p ^ K ∣ (L m - 1) := by
          by_contra hall; push Not at hall
          exact hndvd (Finset.dvd_sum fun r _ ↦ hall r)
        obtain ⟨m, hm⟩ := hex_m
        have hm_ge2 : 2 ≤ L m := by
          by_contra hlt
          have h1 : L m = 1 := by have := hL m; omega
          exact hm (by rw [h1, Nat.sub_self]; exact dvd_zero _)
        have hm_mod_ne : (L m - 1) % p ^ K ≠ 0 := fun h ↦ hm (Nat.dvd_of_mod_eq_zero h)
        -- Find some digit `t < K` where `(L m - 1) / p ^ t % p ≠ 0`. Note `1 ≤ t`.
        have hex_t : ∃ t < K, 1 ≤ (L m - 1) / p ^ t % p := by
          by_contra hall; push Not at hall
          have hall0 : ∀ t ≤ K, (L m - 1) % p ^ t = 0 := by
            intro t htK
            induction t with
            | zero => simp only [pow_zero, Nat.mod_one]
            | succ k ih =>
              have hdig0 : (L m - 1) / p ^ k % p = 0 := by
                have := hall k (by omega); omega
              have h1 := Nat.div_add_mod (L m - 1) (p ^ k)
              have h2 := Nat.div_add_mod ((L m - 1) / p ^ k) p
              rw [hdig0, add_zero] at h2
              have hlt_pk : (L m - 1) % p ^ k = 0 := ih (by omega)
              rw [hlt_pk, add_zero] at h1
              rw [← h2] at h1
              have hpow : p ^ (k + 1) ∣ L m - 1 := ⟨(L m - 1) / p ^ k / p, by
                rw [pow_succ]; nlinarith⟩
              exact Nat.mod_eq_zero_of_dvd hpow
          exact hm_mod_ne (hall0 K le_rfl)
        obtain ⟨t, htK, hdig_pos⟩ := hex_t
        have ht_ge1 : 1 ≤ t := by
          by_contra ht0
          have h0 : t = 0 := by omega
          rw [h0, pow_zero, Nat.div_one] at hdig_pos
          have hdvd0 : (L m - 1) % p = 0 := Nat.mod_eq_zero_of_dvd (hex_mod m)
          omega
        let w : ℕ := p ^ t
        have hw_le_d : w ≤ d := by
          have ht_log : t ≤ Nat.log p d := by dsimp only [K] at htK; omega
          exact (Nat.pow_le_pow_right hp.out.pos ht_log).trans
            (Nat.pow_log_le_self p (by omega))
        have hw_ge2 : 2 ≤ w := by
          calc 2 ≤ p := hp.out.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ t := Nat.pow_le_pow_right hp.out.pos ht_ge1
        by_cases hwd : w = d
        · -- `w = d = p ^ t`: `(L m).choose d` is not divisible by `p`, so `e_d^n` itself works!
          refine Or.inr ⟨m, ?_⟩
          have hndvd_pt : ¬ p ^ t ∣ L m := fun hpt ↦
            hndvd_p m ((pow_one p).symm ▸ (pow_dvd_pow p ht_ge1).trans hpt)
          have hrem_pos : 0 < L m % p ^ t := by
            rcases Nat.eq_zero_or_pos (L m % p ^ t) with h0 | hpos
            · exact (hndvd_pt (Nat.dvd_of_mod_eq_zero h0)).elim
            · exact hpos
          have hdiv_eq : (L m - 1) / p ^ t = L m / p ^ t := by
            have h1 := Nat.div_add_mod (L m) (p ^ t)
            have h2 : L m - 1 = p ^ t * (L m / p ^ t) + (L m % p ^ t - 1) := by omega
            have hlt : L m % p ^ t - 1 < p ^ t := by
              have := Nat.mod_lt (L m) (pow_pos hp.out.pos t); omega
            rw [h2, Nat.mul_add_div (pow_pos hp.out.pos t), Nat.div_eq_of_lt hlt, add_zero]
          have hdig_Lm : 1 ≤ L m / p ^ t % p := by rw [← hdiv_eq]; exact hdig_pos
          rw [← hwd]
          exact not_dvd_choose_pow_of_digit_pos hdig_Lm
        · -- `w ≤ d - 1`: set `j m = w` and fill remaining `d - 1 - w ≤ d - 3` using `1`s.
          have hw_le_d1 : w ≤ d - 1 := by omega
          have hrem_le : d - 1 - w ≤ (Finset.univ.erase m).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrem_le
          have hm_not_T : m ∉ T := fun h ↦ (Finset.notMem_erase m Finset.univ) (hT_sub h)
          let j : Fin (d - 1) → ℕ := fun r ↦ if r = m then w else if r ∈ T then 1 else 0
          refine Or.inl ⟨m, j, ?_, ?_, ?_⟩
          · have hsplit : ∑ r : Fin (d - 1), j r = j m + ∑ r ∈ Finset.univ.erase m, j r := by
              rw [← Finset.add_sum_erase Finset.univ j (Finset.mem_univ m)]
            have herase : ∑ r ∈ Finset.univ.erase m, j r = T.card := by
              rw [← Finset.sum_subset hT_sub]
              · have : ∑ r ∈ T, j r = ∑ _r ∈ T, 1 := Finset.sum_congr rfl fun r hrT ↦ by
                  have hne : r ≠ m := fun h ↦ hm_not_T (h ▸ hrT)
                  simp [j, hne, hrT]
                rw [this]; simp
              · intro r hr_erase hr_not
                have hne : r ≠ m := (Finset.mem_erase.mp hr_erase).1
                simp [j, hne, hr_not]
            rw [hsplit, herase, hT_card]
            simp only [j, ↓reduceIte]
            omega
          · simp only [j, ↓reduceIte]
            exact not_dvd_choose_pow_of_digit_pos hdig_pos
          · intro r hrm
            by_cases hrT : r ∈ T
            · simp only [j, hrm, hrT, ↓reduceIte, Nat.choose_one_right]
              exact hndvd_p r
            · simp only [j, hrm, hrT, ↓reduceIte, Nat.choose_zero_right]
              exact hp.out.not_dvd_one

end LucasDigits

/-! ### Block-Counting and Algebraic Closure Dimension Drop -/

section IntermediateDimDrop

/-- Exact cardinality of `s`-element subsets of `U = ⋃ r, B r` (for pairwise disjoint `B r`)
having block-profile `j : Fin k → ℕ` summing to `s`. -/
private theorem card_powersetCard_filter_blockIdx {n k s : ℕ}
    (U : Finset (Fin n)) (B : Fin k → Finset (Fin n))
    (hU : U = Finset.univ.biUnion B)
    (hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂))
    (blockIdx : Fin n → Fin k)
    (hmem : ∀ (r : Fin k) (i : Fin n), i ∈ B r → blockIdx i = r)
    (j : Fin k → ℕ) (hjsum : ∑ r : Fin k, j r = s) :
    (U.powersetCard s |>.filter fun t : Finset (Fin n) ↦
        (∑ i ∈ t, Finsupp.single (blockIdx i) 1) = ∑ r : Fin k, Finsupp.single r (j r)).card =
      ∏ r : Fin k, (B r).card.choose (j r) := by
  classical
  let mJ : Fin k →₀ ℕ := ∑ r : Fin k, Finsupp.single r (j r)
  let lhsSet : Finset (Finset (Fin n)) :=
    U.powersetCard s |>.filter fun t ↦ (∑ i ∈ t, Finsupp.single (blockIdx i) 1) = mJ
  let rhsSet : Finset (∀ r : Fin k, Finset (Fin n)) :=
    Fintype.piFinset fun r : Fin k ↦ (B r).powersetCard (j r)
  have hsum_apply : ∀ (t : Finset (Fin n)) (ht : t ⊆ U) (r : Fin k),
      (∑ i ∈ t, Finsupp.single (blockIdx i) 1) r = (t ∩ B r).card := by
    intro t ht r
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.single_apply]
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hit, hir⟩
      have hiU : i ∈ Finset.univ.biUnion B := hU ▸ ht hit
      obtain ⟨r', _, hir'⟩ := Finset.mem_biUnion.mp hiU
      have hr_eq : r' = r := by rw [← hmem r' i hir', hir]
      exact ⟨hit, hr_eq ▸ hir'⟩
    · rintro ⟨hit, hir⟩
      exact ⟨hit, hmem r i hir⟩
  have hmJ_apply : ∀ r : Fin k, mJ r = j r := fun r ↦ by
    simp [mJ, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hcard_eq : lhsSet.card = rhsSet.card := by
    refine Finset.card_bij (fun t _ r ↦ t ∩ B r) ?_ ?_ ?_
    · intro t ht
      have ht_mem := Finset.mem_filter.mp ht
      have ht_pc := Finset.mem_powersetCard.mp ht_mem.1
      refine Fintype.mem_piFinset.mpr fun r ↦
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
      have heq := congrArg (fun f : Fin k →₀ ℕ ↦ f r) ht_mem.2
      rw [hsum_apply t ht_pc.1 r, hmJ_apply r] at heq
      exact heq
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁_sub : t₁ ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₁).1).1
      have ht₂_sub : t₂ ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₂).1).1
      ext i
      constructor <;> intro hi
      · have hiU : i ∈ Finset.univ.biUnion B := hU ▸ ht₁_sub hi
        obtain ⟨r, _, hir⟩ := Finset.mem_biUnion.mp hiU
        have h1 : i ∈ t₁ ∩ B r := Finset.mem_inter.mpr ⟨hi, hir⟩
        have h2 : i ∈ t₂ ∩ B r := congrFun heq r ▸ h1
        exact (Finset.mem_inter.mp h2).1
      · have hiU : i ∈ Finset.univ.biUnion B := hU ▸ ht₂_sub hi
        obtain ⟨r, _, hir⟩ := Finset.mem_biUnion.mp hiU
        have h2 : i ∈ t₂ ∩ B r := Finset.mem_inter.mpr ⟨hi, hir⟩
        have h1 : i ∈ t₁ ∩ B r := (congrFun heq r).symm ▸ h2
        exact (Finset.mem_inter.mp h1).1
    · intro f hf
      have hf_mem := Fintype.mem_piFinset.mp hf
      let t : Finset (Fin n) := Finset.univ.biUnion f
      have ht_sub : t ⊆ U := by
        intro i hi
        obtain ⟨r, _, hir⟩ := Finset.mem_biUnion.mp hi
        rw [hU]
        exact Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_univ r, (Finset.mem_powersetCard.mp (hf_mem r)).1 hir⟩
      have hf_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint f := by
        intro r₁ _ r₂ _ hne
        exact (hdisj r₁ r₂ hne).mono
          (Finset.mem_powersetCard.mp (hf_mem r₁)).1
          (Finset.mem_powersetCard.mp (hf_mem r₂)).1
      have ht_card : t.card = s := by
        rw [Finset.card_biUnion hf_disj]
        calc ∑ r : Fin k, (f r).card = ∑ r : Fin k, j r :=
              Finset.sum_congr rfl fun r _ ↦ (Finset.mem_powersetCard.mp (hf_mem r)).2
          _ = s := hjsum
      have ht_inter : ∀ r : Fin k, t ∩ B r = f r := by
        intro r
        ext i
        simp only [t, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨r', hir'⟩, hirB⟩
          by_cases hrr' : r' = r
          · exact hrr' ▸ hir'
          · have hsub' : f r' ⊆ B r' := (Finset.mem_powersetCard.mp (hf_mem r')).1
            exact (Finset.disjoint_left.mp (hdisj r' r hrr') (hsub' hir') hirB).elim
        · intro hir
          exact ⟨⟨r, hir⟩, (Finset.mem_powersetCard.mp (hf_mem r)).1 hir⟩
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨ht_sub, ht_card⟩, ?_⟩, ?_⟩
      · ext r
        rw [hsum_apply t ht_sub r, ht_inter r, hmJ_apply r]
        exact (Finset.mem_powersetCard.mp (hf_mem r)).2
      · funext r
        exact ht_inter r
  rw [hcard_eq]
  simp only [rhsSet, Fintype.card_piFinset, Finset.card_powersetCard]

/-- Witness generator for the intermediate characteristic-`p` regime
`¬ p ^ (Nat.log p d + 1) ∣ (n - d + 1)`: for every `(d - 1)`-block partition `π` of `Fin n`,
there exists `g ∈ orderTwoIdeal (esymm (Fin n) K d)` whose block-collapsing rename is nonzero. -/
private theorem exists_orderTwoIdeal_rename_ne_zero_of_not_pow_dvd {K : Type*} [Field K]
    {p n d : ℕ} [hp : Fact p.Prime] [CharP K p] (hd : 2 ≤ d) (hdn : d ≤ n)
    (hndvd : ¬ p ^ (Nat.log p d + 1) ∣ (n - d + 1))
    (π : Finset (Finset (Fin n))) (hπ : IsPartitionOf (d - 1) π)
    (eBlock : Fin (d - 1) ≃ {S : Finset (Fin n) // S ∈ π})
    (blockIdx : Fin n → Fin (d - 1))
    (hmem_blockIdx : ∀ i : Fin n, i ∈ (eBlock (blockIdx i)).1)
    (hblockIdx_eq : ∀ (r : Fin (d - 1)) (i : Fin n), i ∈ (eBlock r).1 → blockIdx i = r) :
    ∃ g ∈ orderTwoIdeal (esymm (Fin n) K d), MvPolynomial.rename blockIdx g ≠ 0 := by
  classical
  obtain ⟨_, hne, hcov, hdisj⟩ := hπ
  let L : Fin (d - 1) → ℕ := fun r ↦ (eBlock r).1.card
  have hL_pos : ∀ r, 1 ≤ L r := fun r ↦
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne (h ▸ (eBlock r).2))
  have hL_sum : ∑ r : Fin (d - 1), L r = n := by
    have hbi := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_fin] at hbi
    rw [hbi]
    refine Finset.sum_bij (fun r _ ↦ (eBlock r).1) (fun r _ ↦ (eBlock r).2)
      (fun r₁ _ r₂ _ h ↦ eBlock.injective (Subtype.ext h))
      (fun S hS ↦ ⟨eBlock.symm ⟨S, hS⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  have hL_sub_sum : ∑ r : Fin (d - 1), (L r - 1) = n - d + 1 := by
    have hadd : ∑ r : Fin (d - 1), ((L r - 1) + 1) = ∑ r : Fin (d - 1), L r :=
      Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hL_pos r)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hL_sum] at hadd
    omega
  have hndvd_sum : ¬ p ^ (Nat.log p d + 1) ∣ ∑ r : Fin (d - 1), (L r - 1) := by
    rwa [hL_sub_sum]
  have hdisj_idx : ∀ r₁ r₂ : Fin (d - 1), r₁ ≠ r₂ → Disjoint (eBlock r₁).1 (eBlock r₂).1 :=
    fun r₁ r₂ hne' ↦
      hdisj (eBlock r₁).2 (eBlock r₂).2 fun h ↦ hne' (eBlock.injective (Subtype.ext h))
  have hcov_idx : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fun r ↦ (eBlock r).1 := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact ⟨blockIdx i, hmem_blockIdx i⟩
  rcases exists_choose_not_dvd_of_not_pow_dvd hd L hL_pos hndvd_sum with
    ⟨m, j, hjsum, hm_ndvd, hr_ndvd⟩ | ⟨m, hm_ndvd⟩
  · -- Case 1: nonzero partial derivative `∂_{i₀} e_d^n` for `i₀ ∈ (eBlock m).1`.
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hL_pos m)
    refine ⟨pderiv i₀ (esymm (Fin n) K d), pderiv_mem_orderTwoIdeal _ i₀, ?_⟩
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    intro h0
    let mJ : Fin (d' + 1 - 1) →₀ ℕ := ∑ r : Fin (d' + 1 - 1), Finsupp.single r (j r)
    have hcoeff := congrArg (fun q : MvPolynomial (Fin (d' + 1 - 1)) K ↦ q.coeff mJ) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hprod_X : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (X (blockIdx i) : MvPolynomial (Fin (d' + 1 - 1)) K)) =
          monomial (∑ i ∈ s, Finsupp.single (blockIdx i) 1) (1 : K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    have hrename_pderiv : MvPolynomial.rename blockIdx (pderiv i₀ (esymm (Fin n) K (d' + 1))) =
        ∑ t ∈ (Finset.univ.erase i₀).powersetCard d',
          monomial (∑ i ∈ t, Finsupp.single (blockIdx i) 1) (1 : K) := by
      rw [pderiv_esymm_eq_sum_erase, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_prod]
      simp_rw [rename_X]
      exact hprod_X t
    rw [hrename_pderiv, coeff_sum] at hcoeff
    simp_rw [coeff_monomial] at hcoeff
    have hsum_filter :
        (∑ t ∈ (Finset.univ.erase i₀).powersetCard d',
          if (∑ i ∈ t, Finsupp.single (blockIdx i) 1) = mJ then (1 : K) else 0) =
        (((Finset.univ.erase i₀).powersetCard d' |>.filter fun t ↦
          (∑ i ∈ t, Finsupp.single (blockIdx i) 1) = mJ).card : K) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_filter] at hcoeff
    let B' : Fin (d' + 1 - 1) → Finset (Fin n) := fun r ↦ (eBlock r).1.erase i₀
    have hU_erase : Finset.univ.erase i₀ = Finset.univ.biUnion B' := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, true_and, B']
      constructor
      · intro hne'
        exact ⟨blockIdx i, hne', hmem_blockIdx i⟩
      · rintro ⟨_, hne', _⟩
        exact hne'
    have hdisj' : ∀ r₁ r₂ : Fin (d' + 1 - 1), r₁ ≠ r₂ → Disjoint (B' r₁) (B' r₂) :=
      fun r₁ r₂ hne' ↦
        (hdisj_idx r₁ r₂ hne').mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hmem' : ∀ (r : Fin (d' + 1 - 1)) (i : Fin n), i ∈ B' r → blockIdx i = r :=
      fun r i hi ↦ hblockIdx_eq r i (Finset.mem_of_mem_erase hi)
    have hjsum' : ∑ r : Fin (d' + 1 - 1), j r = d' := by simpa using hjsum
    have hcard := card_powersetCard_filter_blockIdx (Finset.univ.erase i₀) B' hU_erase hdisj'
      blockIdx hmem' j hjsum'
    rw [hcard] at hcoeff
    have hB'_card : ∀ r : Fin (d' + 1 - 1), (B' r).card = if r = m then L m - 1 else L r := by
      intro r
      by_cases hrm : r = m
      · subst hrm; simp [B', L, Finset.card_erase_of_mem hi₀]
      · have hnot : i₀ ∉ (eBlock r).1 := fun hir ↦
          hrm (by rw [← hblockIdx_eq r i₀ hir, hblockIdx_eq m i₀ hi₀])
        simp [B', L, hrm, Finset.erase_eq_of_notMem hnot]
    have hprod_nat : (∏ r : Fin (d' + 1 - 1), (B' r).card.choose (j r)) =
        (L m - 1).choose (j m) * ∏ r ∈ Finset.univ.erase m, (L r).choose (j r) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ (B' r).card.choose (j r))
        (Finset.mem_univ m)]
      congr 1
      · simp [hB'_card m]
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
        simp [hB'_card r, hrm]
    rw [hprod_nat] at hcoeff
    have hdvd_nat : p ∣ (L m - 1).choose (j m) * ∏ r ∈ Finset.univ.erase m, (L r).choose (j r) :=
      (CharP.cast_eq_zero_iff K p _).mp hcoeff
    rcases hp.out.dvd_mul.mp hdvd_nat with hm_d | hprod_d
    · exact hm_ndvd hm_d
    · exact not_dvd_finset_prod hp.out (Finset.univ.erase m) (fun r ↦ (L r).choose (j r))
        (fun r hr ↦ hr_ndvd r (Finset.mem_erase.mp hr).1) hprod_d
  · -- Case 2: `e_d^n` itself has nonzero monomial `y_m ^ d` under `rename blockIdx`.
    refine ⟨esymm (Fin n) K d, self_mem_orderTwoIdeal _, ?_⟩
    intro h0
    let j : Fin (d - 1) → ℕ := Pi.single m d
    let mJ : Fin (d - 1) →₀ ℕ := ∑ r : Fin (d - 1), Finsupp.single r (j r)
    have hcoeff := congrArg (fun q : MvPolynomial (Fin (d - 1)) K ↦ q.coeff mJ) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hmapDom : ∀ s : Finset (Fin n),
        Finsupp.mapDomain blockIdx (∑ i ∈ s, Finsupp.single i 1) =
          ∑ i ∈ s, Finsupp.single (blockIdx i) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add,
          Finsupp.mapDomain_single, ih]
    have hrename_esymm : MvPolynomial.rename blockIdx (esymm (Fin n) K d) =
        ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          monomial (∑ i ∈ t, Finsupp.single (blockIdx i) 1) (1 : K) := by
      rw [esymm_eq_sum_monomial, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [rename_monomial, hmapDom t]
    rw [hrename_esymm, coeff_sum] at hcoeff
    simp_rw [coeff_monomial] at hcoeff
    have hsum_filter :
        (∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          if (∑ i ∈ t, Finsupp.single (blockIdx i) 1) = mJ then (1 : K) else 0) =
        (((Finset.univ : Finset (Fin n)).powersetCard d |>.filter fun t ↦
          (∑ i ∈ t, Finsupp.single (blockIdx i) 1) = mJ).card : K) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_filter] at hcoeff
    have hcard := card_powersetCard_filter_blockIdx (Finset.univ : Finset (Fin n))
      (fun r ↦ (eBlock r).1) hcov_idx hdisj_idx blockIdx hblockIdx_eq (s := d) j (by simp [j])
    rw [hcard] at hcoeff
    have hprod_nat : (∏ r : Fin (d - 1), (L r).choose (j r)) = (L m).choose d := by
      rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ (L r).choose (j r)) (Finset.mem_univ m)]
      have hother : ∏ r ∈ Finset.univ.erase m, (L r).choose (j r) = 1 :=
        Finset.prod_eq_one fun r hr ↦ by
          have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
          simp [j, Pi.single_eq_of_ne hrm]
      rw [hother, mul_one]
      simp [j]
    have hL_eq : ∀ r, (eBlock r).1.card = L r := fun _ ↦ rfl
    simp_rw [hL_eq, hprod_nat] at hcoeff
    exact hm_ndvd ((CharP.cast_eq_zero_iff K p _).mp hcoeff)

end IntermediateDimDrop

/-! ### Repaired Conjecture 2.11 and Complete Dichotomy -/

/-- In prime characteristic `p`, if `2 ≤ d ≤ n` and `¬ p ^ (Nat.log p d + 1) ∣ (n - d + 1)`, then
`orderTwoDim (esymm (Fin n) F d) = d - 2`. This resolves the intermediate branch
`p ∣ (n - d + 1)` and `p ^ (Nat.log p d + 1) ∤ (n - d + 1)` of **Conjecture 2.11**. -/
theorem orderTwoDim_esymm_eq_of_not_pow_dvd {F : Type*} [Field F] {p n d : ℕ}
    [hp : Fact p.Prime] [CharP F p] (hd : 2 ≤ d) (hdn : d ≤ n)
    (hndvd : ¬ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) :
    orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ) := by
  refine le_antisymm ?_ (orderTwoDim_esymm_ge_sub_two hd hdn)
  let K := AlgebraicClosure F
  have : CharP K p := ⟨fun k ↦ by
    rw [← CharP.cast_eq_zero_iff F p k]
    exact ⟨fun h ↦ (algebraMap F K).injective (by simpa using h),
      fun h ↦ by rw [← map_natCast (algebraMap F K), h, map_zero]⟩⟩
  rw [← orderTwoDim_map_eq (K := K), map_esymm, ← affineDim_orderTwoZeroSet_eq_orderTwoDim]
  classical
  let ι := {π : Finset (Finset (Fin n)) // IsPartitionOf (d - 1) π}
  have hcover : orderTwoZeroSet (esymm (Fin n) K d) =
      ⋃ π : ι, (orderTwoZeroSet (esymm (Fin n) K d) ∩ partitionSubspace (F := K) π.1) := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro ha
      have hdist := orderTwoZeroSet_esymm_subset_distinctCoordSet (by omega) hdn ha
      rw [mem_distinctCoordSet_iff] at hdist
      obtain ⟨π, hπ, haπ⟩ := hdist
      exact ⟨⟨π, hπ⟩, ha, haπ⟩
    · rintro ⟨_, ha, _⟩; exact ha
  rw [hcover]
  refine (affineDim_iUnion_le _).trans (iSup_le fun ⟨π, hπ⟩ ↦ ?_)
  exact affineDim_esymm_inter_partitionSubspace_le_of_exists hd π hπ
    fun eBlock blockIdx hmem hbeq ↦
      exists_orderTwoIdeal_rename_ne_zero_of_not_pow_dvd hd hdn hndvd π hπ eBlock blockIdx hmem
        hbeq

/-- **Proof of Repaired Conjecture 2.11** (`main.tex`, L610–618):
for every prime `p`, every `2 ≤ d ≤ n`, and every field `F` of characteristic `p`,
`orderTwoDim (esymm (Fin n) F d) = d - 1` if and only if
`2 * d - 1 ≤ n ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)`, and otherwise
`orderTwoDim (esymm (Fin n) F d) = d - 2`. -/
theorem orderTwoEsymmDimConjectureRepaired_holds : orderTwoEsymmDimConjectureRepaired := by
  refine orderTwoEsymmDimConjectureRepaired_of fun p n d hp hd hdn F _ _ ↦ ?_
  have hlt_eq : ((d - 2 : ℕ) : WithBot ℕ∞) ≠ ((d - 1 : ℕ) : WithBot ℕ∞) := by
    intro heq
    have hnat : d - 2 = d - 1 := Nat.cast_injective (WithBot.coe_injective heq)
    omega
  by_cases hcond : 2 * d - 1 ≤ n ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)
  · have hdim1 : orderTwoDim (esymm (Fin n) F d) = (d - 1 : ℕ) :=
      (order_two_esp hd hdn).2.1 p hcond.2 hcond.1
    exact ⟨⟨fun _ ↦ hcond, fun _ ↦ hdim1⟩, fun hn ↦ (hn hcond).elim⟩
  · have hdim2 : orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ) := by
      by_cases hlt : n < 2 * d - 1
      · exact orderTwoDim_esymm_eq_of_lt_two_mul hdn hlt
      · have hndvd : ¬ p ^ (Nat.log p d + 1) ∣ (n - d + 1) := fun hdvd ↦ hcond ⟨by omega, hdvd⟩
        exact orderTwoDim_esymm_eq_of_not_pow_dvd hd hdn hndvd
    refine ⟨⟨fun h1 ↦ (hlt_eq (hdim2 ▸ h1)).elim, fun hc ↦ (hcond hc).elim⟩, fun _ ↦ hdim2⟩

/-- **Complete Characterization of `dim V₂(e_d^n)`** (extending Lemma 1.7 and resolving
Conjecture 2.11 across all fields): for any field `F` and `2 ≤ d ≤ n`,
`orderTwoDim (esymm (Fin n) F d) = d - 1` iff `2 * d - 1 ≤ n` and `char F = p` is prime with
`p ^ (Nat.log p d + 1) ∣ (n - d + 1)`, and `orderTwoDim (esymm (Fin n) F d) = d - 2` otherwise. -/
theorem order_two_esp_iff {F : Type*} [Field F] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    (orderTwoDim (esymm (Fin n) F d) = (d - 1 : ℕ) ↔
      2 * d - 1 ≤ n ∧
        ∃ p : ℕ, Fact p.Prime ∧ CharP F p ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) ∧
    (¬ (2 * d - 1 ≤ n ∧
        ∃ p : ℕ, Fact p.Prime ∧ CharP F p ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) →
      orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ)) := by
  have hlt_eq : ((d - 2 : ℕ) : WithBot ℕ∞) ≠ ((d - 1 : ℕ) : WithBot ℕ∞) := by
    intro heq
    have hnat : d - 2 = d - 1 := Nat.cast_injective (WithBot.coe_injective heq)
    omega
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · have : Fact (ringChar F).Prime := ⟨hp⟩
    have : CharP F (ringChar F) := ringChar.charP F
    by_cases hcond : 2 * d - 1 ≤ n ∧ ringChar F ^ (Nat.log (ringChar F) d + 1) ∣ (n - d + 1)
    · have hdim1 : orderTwoDim (esymm (Fin n) F d) = (d - 1 : ℕ) :=
        (order_two_esp hd hdn).2.1 (ringChar F) hcond.2 hcond.1
      have hex : 2 * d - 1 ≤ n ∧
          ∃ p : ℕ, Fact p.Prime ∧ CharP F p ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1) :=
        ⟨hcond.1, ringChar F, ‹_›, ‹_›, hcond.2⟩
      exact ⟨⟨fun _ ↦ hex, fun _ ↦ hdim1⟩, fun hn ↦ (hn hex).elim⟩
    · have hdim2 : orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ) := by
        by_cases hlt : n < 2 * d - 1
        · exact orderTwoDim_esymm_eq_of_lt_two_mul hdn hlt
        · have hndvd : ¬ ringChar F ^ (Nat.log (ringChar F) d + 1) ∣ (n - d + 1) :=
            fun hdvd ↦ hcond ⟨by omega, hdvd⟩
          exact orderTwoDim_esymm_eq_of_not_pow_dvd hd hdn hndvd
      have hnhex : ¬ (2 * d - 1 ≤ n ∧
          ∃ p : ℕ, Fact p.Prime ∧ CharP F p ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) := by
        rintro ⟨hn, p, _, hp_char, hdvd⟩
        have hp_eq : p = ringChar F := CharP.eq F hp_char ‹CharP F (ringChar F)›
        exact hcond ⟨hn, hp_eq ▸ hdvd⟩
      exact ⟨⟨fun h1 ↦ (hlt_eq (hdim2 ▸ h1)).elim, fun h ↦ (hnhex h).elim⟩, fun _ ↦ hdim2⟩
  · have hdim2 : orderTwoDim (esymm (Fin n) F d) = (d - 2 : ℕ) :=
      (order_two_esp hd hdn).2.2 (Or.inl (Or.inl h0))
    have : CharP F 0 := ⟨by simpa [h0] using ringChar.spec F⟩
    have hnhex : ¬ (2 * d - 1 ≤ n ∧
        ∃ p : ℕ, Fact p.Prime ∧ CharP F p ∧ p ^ (Nat.log p d + 1) ∣ (n - d + 1)) := by
      rintro ⟨_, p, hp_prime, hp_char, _⟩
      have hp0 : p = 0 := CharP.eq F hp_char ‹CharP F 0›
      exact hp_prime.out.ne_zero hp0
    exact ⟨⟨fun h1 ↦ (hlt_eq (hdim2 ▸ h1)).elim, fun h ↦ (hnhex h).elim⟩, fun _ ↦ hdim2⟩

end Papers.arxiv_2509_05009
