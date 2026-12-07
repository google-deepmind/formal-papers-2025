module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Honghu Liu, Zi Wang, "Note on
   a theorem of Birch--Erdős and m-ary partitions", arXiv:2503.11676v3,
   https://arxiv.org/abs/2503.11676. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11676.ShiftDiff

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Interval Covering by Subset Sums of $p^a q^b$

This module proves the finite interval covering lemma underlying the Birch--Erdős completeness
theorem in Ding, Liu, and Wang, *Note on a theorem of Birch--Erdős and $m$-ary partitions*
(`arXiv:2503.11676v3`): for any coprime integers $p, q > 1$ and target width $W \in \mathbb{N}$,
there exist $B, k, M_0 \in \mathbb{N}$ such that every integer $n \in [M_0, M_0 + W]$ is a sum
of distinct elements of $\{p^a q^b : a < k,\, b \le B\}$.

## Main declarations

* `Papers.«arxiv-2503.11676».exists_interval_subsetSums_expPair`: every length-`W` interval is
  eventually realized by subset sums of a finite rectangle $\{p^a q^b : a < k, b \le B\}$.

## Source correspondence

* Finite interval covering step for the Birch--Erdős theorem (Section 1).
-/

public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Auxiliary Coprime Shift Construction -/

private lemma exists_coprime_q_pow_sum {p q m : ℕ} (hp : 1 < p) (hq : 1 < q) (hm : 1 ≤ m)
    (hcop_qmp : Nat.Coprime q (m * p)) :
    ∃ d : ℕ, 1 ≤ d ∧ Nat.Coprime m d ∧ Nat.Coprime d q ∧
      ∃ T : Finset ℕ, T ⊆ Finset.Iic ((p - 1) * Nat.totient (m * p)) ∧
        ∑ b ∈ T, q ^ b = p * d := by
  let φ := Nat.totient (m * p)
  have hmp_pos : 0 < m * p := Nat.mul_pos hm (by omega)
  have hφ : 1 ≤ φ := Nat.totient_pos.mpr hmp_pos
  have hq_φ : q ^ φ ≡ 1 [MOD m * p] := Nat.ModEq.pow_totient hcop_qmp
  let t : ℕ := ∑ j ∈ Finset.range p, q ^ (j * φ)
  have ht_mod : t ≡ p [MOD m * p] := by
    have hsum := modEq_sum_const (Finset.range p) (fun j ↦ q ^ (j * φ)) 1 (m * p)
      fun j _ ↦ modEq_pow_mul_one q j hq_φ
    simpa [t] using hsum
  have ht_ge : p ≤ t := by
    calc p = ∑ _j ∈ Finset.range p, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range p, q ^ (j * φ) :=
          Finset.sum_le_sum fun j _ ↦ Nat.one_le_pow _ _ (by omega)
  have hp_dvd_t : p ∣ t := by
    have h1 : m * p ∣ t - p := ht_mod.symm.dvd'
    have h2 : p ∣ m * p := dvd_mul_left p m
    exact (Nat.dvd_sub_iff_left ht_ge (dvd_refl p)).mp (h2.trans h1)
  let d : ℕ := t / p
  have hd_mul : p * d = t := Nat.mul_div_cancel' hp_dvd_t
  have hd_ge : 1 ≤ d := by nlinarith
  have hd_mod_m : d ≡ 1 [MOD m] := by
    have hmul : p * d ≡ p * 1 [MOD p * m] := by
      rw [hd_mul, mul_one, mul_comm p m]
      exact ht_mod
    exact hmul.mul_left_cancel' (by omega)
  have hcop_md : Nat.Coprime m d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd m d ∣ m := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd m d ∣ d := Nat.gcd_dvd_right _ _
    have hm1 := hd_mod_m.of_dvd h1
    have h0 := Nat.modEq_zero_iff_dvd.mpr h2
    exact Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp (h0.symm.trans hm1).symm)
  have ht_mod_q : t ≡ 1 [MOD q] := by
    have heq : t = 1 + ∑ j ∈ (Finset.range p).erase 0, q ^ (j * φ) := by
      have h1 := (Finset.add_sum_erase (Finset.range p) (fun j ↦ q ^ (j * φ))
        (Finset.mem_range.mpr (by omega : 0 < p))).symm
      change t = q ^ (0 * φ) + ∑ j ∈ (Finset.range p).erase 0, q ^ (j * φ) at h1
      simpa using h1
    have hdvd_rest : q ∣ ∑ j ∈ (Finset.range p).erase 0, q ^ (j * φ) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hpos : 0 < j * φ := Nat.mul_pos (Nat.pos_of_ne_zero hj0) hφ
      exact dvd_pow_self q hpos.ne'
    rcases hdvd_rest with ⟨r, hr⟩
    rw [heq, hr, add_comm]
    exact Nat.ModEq.modulus_mul_add
  have hcop_tq : Nat.Coprime t q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd t q ∣ q := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd t q ∣ t := Nat.gcd_dvd_left _ _
    have hm1 := ht_mod_q.of_dvd h1
    have h0 := Nat.modEq_zero_iff_dvd.mpr h2
    exact Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp (h0.symm.trans hm1).symm)
  have hcop_dq : Nat.Coprime d q := hcop_tq.of_dvd_left ⟨p, by rw [← hd_mul, mul_comm]⟩
  let f : ℕ → ℕ := fun j ↦ j * φ
  have hinj : Function.Injective f := fun a b h ↦ by
    dsimp only [f] at h
    exact Nat.eq_of_mul_eq_mul_right hφ h
  refine ⟨d, hd_ge, hcop_md, hcop_dq, (Finset.range p).image f, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Iic]
    exact Nat.mul_le_mul_right _ (by omega : j ≤ p - 1)
  · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    dsimp only [f]
    exact hd_mul.symm

private lemma exists_shift_step_config {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) :
    ∃ (B d₁ d₂ : ℕ) (s₀ : ℕ → ℕ),
      1 ≤ d₁ ∧ 1 ≤ d₂ ∧ Nat.Coprime d₁ d₂ ∧
      (∀ r, s₀ r ≡ r [MOD p]) ∧
      (∀ r < p, ∃ T : Finset ℕ, T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s₀ r) ∧
      (∀ r < p, ∃ T : Finset ℕ, T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s₀ r + p * d₁) ∧
      (∀ r < p, ∃ T : Finset ℕ, T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s₀ r + p * d₂) := by
  have hcop_qpp : Nat.Coprime q (p * p) := hcop.symm.mul_right hcop.symm
  obtain ⟨d₁, hd₁_ge, _, hcop_d₁q, T₁, hT₁_sub, hT₁_sum⟩ :=
    exists_coprime_q_pow_sum hp hq (by omega) hcop_qpp
  have hcop_qd₁p : Nat.Coprime q (d₁ * p) := hcop_d₁q.symm.mul_right hcop.symm
  obtain ⟨d₂, hd₂_ge, hcop_d₁d₂, _, T₂, hT₂_sub, hT₂_sum⟩ :=
    exists_coprime_q_pow_sum hp hq hd₁_ge hcop_qd₁p
  let φ_p := Nat.totient p
  have hφ_p : 1 ≤ φ_p := Nat.totient_pos.mpr (by omega)
  let B₁ : ℕ := max ((p - 1) * Nat.totient (p * p)) ((p - 1) * Nat.totient (d₁ * p))
  let B₂ : ℕ := (B₁ / φ_p + 1) * φ_p
  have hB₁_lt_B₂ : B₁ < B₂ := by
    have hdiv := Nat.div_add_mod B₁ φ_p
    have hmod := Nat.mod_lt B₁ hφ_p
    dsimp only [B₂]
    rw [Nat.add_mul, one_mul, mul_comm (B₁ / φ_p) φ_p]
    omega
  let B : ℕ := B₂ + (p - 1) * φ_p
  let s₀ : ℕ → ℕ := fun r ↦ ∑ j ∈ Finset.range r, q ^ (B₂ + j * φ_p)
  have hq_φp : q ^ φ_p ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop.symm
  have hs₀_mod : ∀ r, s₀ r ≡ r [MOD p] := by
    intro r
    have hterm : ∀ j ∈ Finset.range r, q ^ (B₂ + j * φ_p) ≡ 1 [MOD p] := by
      intro j _
      have heq : B₂ + j * φ_p = (B₁ / φ_p + 1 + j) * φ_p := by ring
      rw [heq]
      exact modEq_pow_mul_one q _ hq_φp
    have hsum := modEq_sum_const (Finset.range r) (fun j ↦ q ^ (B₂ + j * φ_p)) 1 p hterm
    simpa [s₀] using hsum
  have hs₀_exp_T : ∀ r < p, ∃ T₀ : Finset ℕ,
      T₀ ⊆ Finset.Icc B₂ B ∧ ∑ b ∈ T₀, q ^ b = s₀ r := by
    intro r hr
    let f : ℕ → ℕ := fun j ↦ B₂ + j * φ_p
    have hinj : Function.Injective f := fun a b h ↦ by
      dsimp only [f] at h
      exact Nat.eq_of_mul_eq_mul_right hφ_p (Nat.add_left_cancel h)
    refine ⟨(Finset.range r).image f, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) B₂⟩
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  refine ⟨B, d₁, d₂, s₀, hd₁_ge, hd₂_ge, hcop_d₁d₂, hs₀_mod, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨T₀, hT₀, hs⟩ := hs₀_exp_T r hr
    refine ⟨T₀, fun b hb ↦ Finset.mem_range.mpr ?_, hs⟩
    have := Finset.mem_Icc.mp (hT₀ hb)
    omega
  · intro r hr
    obtain ⟨T₀, hT₀, hs⟩ := hs₀_exp_T r hr
    have hT₁_B₁ : ∀ b ∈ T₁, b ≤ B₁ := fun b hb ↦
      (Finset.mem_Iic.mp (hT₁_sub hb)).trans (le_max_left _ _)
    have hdisj : Disjoint T₀ T₁ := by
      rw [Finset.disjoint_left]
      intro b hb0 hb1
      have h0 := (Finset.mem_Icc.mp (hT₀ hb0)).1
      have h1 := hT₁_B₁ b hb1
      omega
    refine ⟨T₀ ∪ T₁, fun b hb ↦ Finset.mem_range.mpr ?_, ?_⟩
    · rcases Finset.mem_union.mp hb with hb0 | hb1
      · have := (Finset.mem_Icc.mp (hT₀ hb0)).2; omega
      · have := hT₁_B₁ b hb1; omega
    · rw [Finset.sum_union hdisj, hs, hT₁_sum]
  · intro r hr
    obtain ⟨T₀, hT₀, hs⟩ := hs₀_exp_T r hr
    have hT₂_B₁ : ∀ b ∈ T₂, b ≤ B₁ := fun b hb ↦
      (Finset.mem_Iic.mp (hT₂_sub hb)).trans (le_max_right _ _)
    have hdisj : Disjoint T₀ T₂ := by
      rw [Finset.disjoint_left]
      intro b hb0 hb2
      have h0 := (Finset.mem_Icc.mp (hT₀ hb0)).1
      have h2 := hT₂_B₁ b hb2
      omega
    refine ⟨T₀ ∪ T₂, fun b hb ↦ Finset.mem_range.mpr ?_, ?_⟩
    · rcases Finset.mem_union.mp hb with hb0 | hb2
      · have := (Finset.mem_Icc.mp (hT₀ hb0)).2; omega
      · have := hT₂_B₁ b hb2; omega
    · rw [Finset.sum_union hdisj, hs, hT₂_sum]

/-! ### 2. Initial Residue-Class Coverage and Missing-Set Recurrence -/

private lemma exists_residue_rectSum {p q B : ℕ} (hp : 1 < p) {s₀ : ℕ → ℕ}
    (hs₀_mod : ∀ r, s₀ r ≡ r [MOD p])
    (hs₀_sub : ∀ r < p, ∃ T : Finset ℕ, T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s₀ r) :
    ∀ k : ℕ, ∀ r < p ^ k,
      ∃ x ≤ (∑ b ∈ Finset.range (B + 1), q ^ b) * (p ^ k - 1),
        x % p ^ k = r ∧ isRectSum p q B k x := by
  let M_S : ℕ := ∑ b ∈ Finset.range (B + 1), q ^ b
  have hs₀_le : ∀ r < p, s₀ r ≤ M_S := by
    intro r hr
    obtain ⟨T, hT, hsum⟩ := hs₀_sub r hr
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hT
  intro k
  induction k with
  | zero =>
    intro r hr
    simp only [pow_zero] at hr
    obtain rfl : r = 0 := by omega
    exact ⟨0, by simp, by simp, isRectSum_zero p q B 0⟩
  | succ k ih =>
    intro r hr
    let r₀ := r % p
    have hr₀ : r₀ < p := Nat.mod_lt r (by omega)
    have hs_eq : s₀ r₀ % p = r₀ := by
      have hm := hs₀_mod r₀
      change s₀ r₀ % p = r₀ % p at hm
      rw [Nat.mod_eq_of_lt hr₀] at hm
      exact hm
    let c := s₀ r₀ / p
    have hsc : s₀ r₀ = r₀ + p * c := by
      have := Nat.div_add_mod (s₀ r₀) p
      dsimp only [c]
      omega
    let r' := ((r / p + p ^ k) - c % p ^ k) % p ^ k
    have hp_k_pos : 0 < p ^ k := Nat.pow_pos (by omega)
    have hr' : r' < p ^ k := Nat.mod_lt _ hp_k_pos
    obtain ⟨x', hx'_le, hx'_mod, hx'_rect⟩ := ih r' hr'
    refine ⟨s₀ r₀ + p * x', ?_, ?_, isRectSum_add_step (hs₀_sub r₀ hr₀) hx'_rect⟩
    · have hs_le := hs₀_le r₀ hr₀
      have hmul : p * x' ≤ M_S * (p * (p ^ k - 1)) := by
        calc p * x' ≤ p * (M_S * (p ^ k - 1)) := Nat.mul_le_mul_left p hx'_le
          _ = M_S * (p * (p ^ k - 1)) := by ring
      have hdiff : M_S + M_S * (p * (p ^ k - 1)) ≤ M_S * (p ^ (k + 1) - 1) := by
        have hexp : 1 + p * (p ^ k - 1) ≤ p ^ (k + 1) - 1 := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
          have hle_p : p ≤ p ^ (k + 1) := by
            calc p = p * 1 := (mul_one p).symm
              _ ≤ p * p ^ k := Nat.mul_le_mul_left p hp_k_pos
              _ = p ^ (k + 1) := (pow_succ' p k).symm
          omega
        calc M_S + M_S * (p * (p ^ k - 1))
            = M_S * (1 + p * (p ^ k - 1)) := by ring
          _ ≤ M_S * (p ^ (k + 1) - 1) := Nat.mul_le_mul_left M_S hexp
      dsimp only [M_S] at hdiff hmul hs_le
      omega
    · have hr_eq : r = r₀ + p * (r / p) := by
        have := Nat.div_add_mod r p
        omega
      have hr_div_lt : r / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']
        exact hr
      have hmod1 : (s₀ r₀ + p * x') % p ^ (k + 1) =
          (r₀ + p * ((c + x') % p ^ k)) % p ^ (k + 1) := by
        rw [hsc, add_assoc, ← mul_add, pow_succ']
        have hrem : r₀ + p * ((c + x') % p ^ k) < p * p ^ k := by
          have := Nat.mod_lt (c + x') hp_k_pos
          nlinarith
        have heq1 : (r₀ + p * (c + x')) % (p * p ^ k) =
            r₀ + p * ((c + x') % p ^ k) := by
          have hdiv := Nat.div_add_mod (c + x') (p ^ k)
          have hexp : r₀ + p * (c + x') =
              (p * p ^ k) * ((c + x') / p ^ k) + (r₀ + p * ((c + x') % p ^ k)) := by
            calc r₀ + p * (c + x')
                = r₀ + p * (p ^ k * ((c + x') / p ^ k) + (c + x') % p ^ k) := by
                  rw [hdiv]
              _ = (p * p ^ k) * ((c + x') / p ^ k) + (r₀ + p * ((c + x') % p ^ k)) := by
                  ring
          rw [hexp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        rw [heq1, Nat.mod_eq_of_lt hrem]
      have hcx : (c + x') % p ^ k = r / p := by
        calc (c + x') % p ^ k
            = (c % p ^ k + x' % p ^ k) % p ^ k := Nat.add_mod _ _ _
          _ = (c % p ^ k + r') % p ^ k := by rw [hx'_mod]
          _ = (c % p ^ k + ((r / p + p ^ k) - c % p ^ k)) % p ^ k := by
                rw [Nat.add_mod_mod]
          _ = (r / p + p ^ k) % p ^ k := by
                have hle : c % p ^ k ≤ r / p + p ^ k :=
                  (Nat.mod_lt c hp_k_pos).le.trans (Nat.le_add_left _ _)
                rw [← Nat.add_sub_assoc hle, Nat.add_sub_cancel_left]
          _ = (r / p) % p ^ k := Nat.add_mod_right _ _
          _ = r / p := Nat.mod_eq_of_lt hr_div_lt
      rw [hmod1, hcx, ← hr_eq, Nat.mod_eq_of_lt hr]

private lemma missing_next_card_le {p q B d₁ d₂ M_S L U k : ℕ}
    [DecidablePred (isRectSum p q B k)] [DecidablePred (isRectSum p q B (k + 1))]
    (hp : 1 < p) {s₀ : ℕ → ℕ}
    (hs₀_mod : ∀ r, s₀ r ≡ r [MOD p])
    (hs₀_sub : ∀ r < p, ∃ T : Finset ℕ, T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s₀ r)
    (hs₀_d₁ : ∀ r < p, ∃ T : Finset ℕ,
      T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s₀ r + p * d₁)
    (hs₀_d₂ : ∀ r < p, ∃ T : Finset ℕ,
      T ⊆ Finset.range (B + 1) ∧ ∑ b ∈ T, q ^ b = s₀ r + p * d₂)
    (hM_S : M_S = ∑ b ∈ Finset.range (B + 1), q ^ b) :
    let I₀ := Finset.Icc L U
    let M₀ := I₀ \ I₀.filter (isRectSum p q B k)
    let I₁ := Finset.Icc (p * L + M_S) (p * U)
    let M₁ := I₁ \ I₁.filter (isRectSum p q B (k + 1))
    let M_int := M₀.image (Nat.cast : ℕ → ℤ)
    M₁.card ≤ p * (M_int ∩ M_int.image (· + (d₁ : ℤ)) ∩ M_int.image (· + (d₂ : ℤ))).card := by
  classical
  intro I₀ M₀ I₁ M₁ M_int
  let K_int : Finset ℤ := M_int ∩ M_int.image (· + (d₁ : ℤ)) ∩ M_int.image (· + (d₂ : ℤ))
  let zOf (n : ℕ) : ℕ := (n - s₀ (n % p)) / p
  have hzOf_prop : ∀ n ∈ M₁, (zOf n : ℤ) ∈ K_int ∧ n = s₀ (n % p) + p * zOf n := by
    intro n hn
    have hn' := Finset.mem_sdiff.mp hn
    have hnI := Finset.mem_Icc.mp hn'.1
    have hnNotR : ¬ isRectSum p q B (k + 1) n := fun hR ↦
      hn'.2 (Finset.mem_filter.mpr ⟨hn'.1, hR⟩)
    let r := n % p
    have hr : r < p := Nat.mod_lt n (by omega)
    have hs_le : s₀ r ≤ M_S := by
      obtain ⟨T, hT, hsum⟩ := hs₀_sub r hr
      rw [hM_S, ← hsum]
      exact Finset.sum_le_sum_of_subset hT
    have hst₁_le : s₀ r + p * d₁ ≤ M_S := by
      obtain ⟨T, hT, hsum⟩ := hs₀_d₁ r hr
      rw [hM_S, ← hsum]
      exact Finset.sum_le_sum_of_subset hT
    have hst₂_le : s₀ r + p * d₂ ≤ M_S := by
      obtain ⟨T, hT, hsum⟩ := hs₀_d₂ r hr
      rw [hM_S, ← hsum]
      exact Finset.sum_le_sum_of_subset hT
    have hp_dvd_sub : p ∣ n - s₀ r := by
      have hmod_ns : s₀ r ≡ n [MOD p] := (hs₀_mod r).trans (Nat.mod_modEq n p)
      exact (Nat.modEq_iff_dvd' (by omega : s₀ r ≤ n)).mp hmod_ns
    have hz_eq : n = s₀ r + p * zOf n := by
      have hmul := Nat.mul_div_cancel' hp_dvd_sub
      dsimp only [zOf, r] at hmul hs_le hnI ⊢
      omega
    have hz_ge_d₁ : L + d₁ ≤ zOf n := by
      have h1 : p * (L + d₁) ≤ p * zOf n := by rw [mul_add]; omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hz_ge_d₂ : L + d₂ ≤ zOf n := by
      have h1 : p * (L + d₂) ≤ p * zOf n := by rw [mul_add]; omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hz_le : zOf n ≤ U :=
      Nat.le_of_mul_le_mul_left (by omega : p * zOf n ≤ p * U) (by omega)
    have hz_notR : ¬ isRectSum p q B k (zOf n) := fun hRz ↦ by
      have hR' := isRectSum_add_step (hs₀_sub r hr) hRz
      rw [← hz_eq] at hR'
      exact hnNotR hR'
    have hzd₁_notR : ¬ isRectSum p q B k (zOf n - d₁) := fun hRz ↦ by
      have hR' := isRectSum_add_step (hs₀_d₁ r hr) hRz
      have heq : (s₀ r + p * d₁) + p * (zOf n - d₁) = n := by
        rw [Nat.mul_sub_left_distrib]
        have : p * d₁ ≤ p * zOf n := Nat.mul_le_mul_left p (by omega)
        omega
      rw [heq] at hR'
      exact hnNotR hR'
    have hzd₂_notR : ¬ isRectSum p q B k (zOf n - d₂) := fun hRz ↦ by
      have hR' := isRectSum_add_step (hs₀_d₂ r hr) hRz
      have heq : (s₀ r + p * d₂) + p * (zOf n - d₂) = n := by
        rw [Nat.mul_sub_left_distrib]
        have : p * d₂ ≤ p * zOf n := Nat.mul_le_mul_left p (by omega)
        omega
      rw [heq] at hR'
      exact hnNotR hR'
    have hz_M : zOf n ∈ M₀ := Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hz_le⟩, fun hR ↦ hz_notR (Finset.mem_filter.mp hR).2⟩
    have hzd₁_M : zOf n - d₁ ∈ M₀ := Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hR ↦ hzd₁_notR (Finset.mem_filter.mp hR).2⟩
    have hzd₂_M : zOf n - d₂ ∈ M₀ := Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hR ↦ hzd₂_notR (Finset.mem_filter.mp hR).2⟩
    refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩, hz_eq⟩
    · exact Finset.mem_image.mpr ⟨zOf n, hz_M, rfl⟩
    · refine Finset.mem_image.mpr
        ⟨((zOf n - d₁ : ℕ) : ℤ), Finset.mem_image.mpr ⟨zOf n - d₁, hzd₁_M, rfl⟩, ?_⟩
      rw [Int.ofNat_sub (by omega : d₁ ≤ zOf n)]; ring
    · refine Finset.mem_image.mpr
        ⟨((zOf n - d₂ : ℕ) : ℤ), Finset.mem_image.mpr ⟨zOf n - d₂, hzd₂_M, rfl⟩, ?_⟩
      rw [Int.ofNat_sub (by omega : d₂ ≤ zOf n)]; ring
  let φ : ℕ → ℤ × ℕ := fun n ↦ ((zOf n : ℤ), n % p)
  have hinj : Set.InjOn φ M₁ := by
    intro n₁ hn₁ n₂ hn₂ hEq
    have h1 := (hzOf_prop n₁ hn₁).2
    have h2 := (hzOf_prop n₂ hn₂).2
    have hzEq : zOf n₁ = zOf n₂ := Int.ofNat.inj (congrArg Prod.fst hEq)
    have hrEq : n₁ % p = n₂ % p := congrArg Prod.snd hEq
    rw [h1, h2, hzEq, hrEq]
  have himg_sub : M₁.image φ ⊆ K_int ×ˢ Finset.range p := by
    intro elt helt
    rcases Finset.mem_image.mp helt with ⟨n, hn, rfl⟩
    exact Finset.mem_product.mpr
      ⟨(hzOf_prop n hn).1, Finset.mem_range.mpr (Nat.mod_lt n (by omega))⟩
  calc
    M₁.card = (M₁.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (K_int ×ˢ Finset.range p).card := Finset.card_le_card himg_sub
    _ = K_int.card * p := by rw [Finset.card_product, Finset.card_range]
    _ = p * K_int.card := mul_comm _ _

/-! ### 3. Density Decay Iteration and the Finite Interval Theorem -/

private def lowerSeq (p M_S : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun _ l ↦ p * l + M_S)

private def upperSeq (p M_S k₀ : ℕ) : ℕ → ℕ :=
  Nat.rec (M_S * (p ^ k₀ - 1)) (fun _ u ↦ p * u)

private lemma interval_seq_step {p M_S D_den T₀ k₀ : ℕ} (hp : 1 < p) (hM_S_pos : 1 ≤ M_S)
    (hD_den_ge : 8 ≤ D_den) (hT₀_def : 8 * D_den * (M_S + p) ≤ T₀) (hk₀ : T₀ ≤ p ^ k₀) (j : ℕ) :
    let I_j := Finset.Icc (lowerSeq p M_S j) (upperSeq p M_S k₀ j)
    let I_succ := Finset.Icc (lowerSeq p M_S (j + 1)) (upperSeq p M_S k₀ (j + 1))
    T₀ ≤ I_j.card ∧ lowerSeq p M_S j ≤ upperSeq p M_S k₀ j ∧
      p * I_j.card - (M_S + p) ≤ I_succ.card ∧ I_succ.card ≤ p * I_j.card := by
  have hlen₀ : T₀ ≤ M_S * (p ^ k₀ - 1) + 1 := by
    have hsub : T₀ - 1 ≤ p ^ k₀ - 1 := Nat.sub_le_sub_right hk₀ 1
    have hmul : T₀ - 1 ≤ M_S * (p ^ k₀ - 1) :=
      hsub.trans (Nat.le_mul_of_pos_left _ hM_S_pos)
    omega
  have hTD : 8 * (D_den * (M_S + p)) ≤ T₀ := by linarith
  have hDM : M_S + p ≤ D_den * (M_S + p) := Nat.le_mul_of_pos_left _ (by omega)
  have hLU : ∀ m, M_S * (p ^ k₀ - 1) + 1 ≤ upperSeq p M_S k₀ m + 1 - lowerSeq p M_S m ∧
      lowerSeq p M_S m ≤ upperSeq p M_S k₀ m := by
    intro m
    induction m with
    | zero =>
      dsimp [lowerSeq, upperSeq]
      omega
    | succ m ih =>
      obtain ⟨ih_len, ih_le⟩ := ih
      have hL1 : lowerSeq p M_S (m + 1) = p * lowerSeq p M_S m + M_S := rfl
      have hU1 : upperSeq p M_S k₀ (m + 1) = p * upperSeq p M_S k₀ m := rfl
      have hmul2 : 2 * (upperSeq p M_S k₀ m - lowerSeq p M_S m) ≤
          p * (upperSeq p M_S k₀ m - lowerSeq p M_S m) := Nat.mul_le_mul_right _ hp
      have hdiff_ge : T₀ - 1 ≤ upperSeq p M_S k₀ m - lowerSeq p M_S m := by omega
      have hle1 : lowerSeq p M_S (m + 1) ≤ upperSeq p M_S k₀ (m + 1) := by
        rw [hL1, hU1]
        have hsub : M_S ≤ p * (upperSeq p M_S k₀ m - lowerSeq p M_S m) := by omega
        rw [Nat.mul_sub_left_distrib] at hsub
        have hpl : p * lowerSeq p M_S m ≤ p * upperSeq p M_S k₀ m := Nat.mul_le_mul_left p ih_le
        omega
      refine ⟨?_, hle1⟩
      rw [hL1, hU1]
      have hpl : p * lowerSeq p M_S m ≤ p * upperSeq p M_S k₀ m := Nat.mul_le_mul_left p ih_le
      have hexp : p * upperSeq p M_S k₀ m + 1 - (p * lowerSeq p M_S m + M_S) =
          (p * (upperSeq p M_S k₀ m - lowerSeq p M_S m) + 1) - M_S := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hexp]
      omega
  intro I_j I_succ
  obtain ⟨hlen, hle⟩ := hLU j
  have hT_le : T₀ ≤ I_j.card := by
    dsimp only [I_j]
    rw [Nat.card_Icc]
    omega
  refine ⟨hT_le, hle, ?_, ?_⟩
  · have hT_le' : T₀ ≤ upperSeq p M_S k₀ j + 1 - lowerSeq p M_S j := by omega
    dsimp only [I_j, I_succ]
    rw [Nat.card_Icc, Nat.card_Icc]
    have hL1 : lowerSeq p M_S (j + 1) = p * lowerSeq p M_S j + M_S := rfl
    have hU1 : upperSeq p M_S k₀ (j + 1) = p * upperSeq p M_S k₀ j := rfl
    rw [hL1, hU1]
    have hpl : p * lowerSeq p M_S j ≤ p * upperSeq p M_S k₀ j := Nat.mul_le_mul_left p hle
    have h1 : p * (upperSeq p M_S k₀ j + 1 - lowerSeq p M_S j) =
        p * upperSeq p M_S k₀ j - p * lowerSeq p M_S j + p := by
      rw [show upperSeq p M_S k₀ j + 1 - lowerSeq p M_S j =
        upperSeq p M_S k₀ j - lowerSeq p M_S j + 1 by omega,
        mul_add_one, Nat.mul_sub_left_distrib]
    have hmul : 2 * (upperSeq p M_S k₀ j + 1 - lowerSeq p M_S j) ≤
        p * (upperSeq p M_S k₀ j + 1 - lowerSeq p M_S j) := Nat.mul_le_mul_right _ hp
    omega
  · dsimp only [I_j, I_succ]
    rw [Nat.card_Icc, Nat.card_Icc]
    have hL1 : lowerSeq p M_S (j + 1) = p * lowerSeq p M_S j + M_S := rfl
    have hU1 : upperSeq p M_S k₀ (j + 1) = p * upperSeq p M_S k₀ j := rfl
    rw [hL1, hU1]
    have hpl : p * lowerSeq p M_S j ≤ p * upperSeq p M_S k₀ j := Nat.mul_le_mul_left p hle
    have h1 : p * (upperSeq p M_S k₀ j + 1 - lowerSeq p M_S j) =
        p * upperSeq p M_S k₀ j - p * lowerSeq p M_S j + p := by
      rw [show upperSeq p M_S k₀ j + 1 - lowerSeq p M_S j =
        upperSeq p M_S k₀ j - lowerSeq p M_S j + 1 by omega,
        mul_add_one, Nat.mul_sub_left_distrib]
    omega

private lemma exists_interval_of_large_triple_inter {L U W M_S C_uv D_den d₁ d₂ : ℕ}
    {R M : Finset ℕ}
    (hRsub : R ⊆ Finset.Icc L U) (hM : M = Finset.Icc L U \ R)
    (hC_uv : 1 ≤ C_uv) (hD_prod : D_den = 8 * (M_S + 1) * (W + 1) * C_uv)
    (hBez : ∃ u v : ℤ, u * (d₁ : ℤ) + v * (d₂ : ℤ) = 1 ∧ u.natAbs + v.natAbs ≤ C_uv)
    (hI_D : 2 * D_den < 3 * (Finset.Icc L U).card)
    (hR_lb : (Finset.Icc L U).card ≤ (M_S + 1) * R.card)
    (hbig : (D_den - 1) * M.card ≤
      D_den * ((M.image (Nat.cast : ℕ → ℤ)) ∩
        (M.image (Nat.cast : ℕ → ℤ)).image (· + (d₁ : ℤ)) ∩
        (M.image (Nat.cast : ℕ → ℤ)).image (· + (d₂ : ℤ))).card) :
    ∃ a : ℕ, Finset.Icc a (a + W) ⊆ R := by
  let M_int := M.image (Nat.cast : ℕ → ℤ)
  let K_int := M_int ∩ M_int.image (· + (d₁ : ℤ)) ∩ M_int.image (· + (d₂ : ℤ))
  have hD_pos : 0 < D_den := by rw [hD_prod]; positivity
  have hIR : (Finset.Icc L U).card = R.card + M.card := by
    have hsd := Finset.card_sdiff_add_card_inter (Finset.Icc L U) R
    rw [Finset.inter_eq_right.mpr hRsub, ← hM] at hsd
    omega
  have hM_int_card : M_int.card = M.card :=
    Finset.card_image_of_injective _ (fun a b h ↦ Int.ofNat.inj h)
  have hT : M_int.card - (M.card / D_den + 1) ≤ K_int.card := by
    have hmul : D_den * M.card ≤ D_den * K_int.card + M.card := by
      have h1 : (D_den - 1) * M.card + M.card = D_den * M.card := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ D_den)]
      dsimp only [K_int, M_int]
      linarith
    have hdiv : M.card ≤ D_den * (M.card / D_den + 1) := by
      have := Nat.div_add_mod M.card D_den
      have := Nat.mod_lt M.card hD_pos
      nlinarith
    have hK_ge' : M.card ≤ K_int.card + (M.card / D_den + 1) := by
      have h1 : D_den * M.card ≤ D_den * (K_int.card + (M.card / D_den + 1)) := by linarith
      exact Nat.le_of_mul_le_mul_left h1 hD_pos
    omega
  have hsd1 := shiftDiff_one_le_of_inter_triple hBez hT
  have hbnd := boundary_card_le_shiftDiff hRsub hM
  have hB_le : (R.filter (fun x ↦ x + 1 ∉ R)).card ≤ 2 * C_uv * (M.card / D_den + 1) + 1 := by
    dsimp only [M_int] at hsd1
    omega
  have hstep_b : W * (R.filter (fun x ↦ x + 1 ∉ R)).card < R.card := by
    have h1 : D_den * (M.card / D_den) ≤ M.card := Nat.mul_div_le _ _
    have hD_prod' : D_den = 4 * (M_S + 1) * (W + 1) * (2 * C_uv) := by rw [hD_prod]; ring
    have hB_mul : 4 * (M_S + 1) * (W + 1) * (R.filter (fun x ↦ x + 1 ∉ R)).card ≤
        D_den * (M.card / D_den) + 4 * (M_S + 1) * (W + 1) * (2 * C_uv + 1) := by
      calc 4 * (M_S + 1) * (W + 1) * (R.filter (fun x ↦ x + 1 ∉ R)).card
          ≤ 4 * (M_S + 1) * (W + 1) *
              (2 * C_uv * (M.card / D_den) + (2 * C_uv + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = D_den * (M.card / D_den) + 4 * (M_S + 1) * (W + 1) * (2 * C_uv + 1) := by
            rw [hD_prod']; ring
    have hC_rem : 4 * (M_S + 1) * (W + 1) * (2 * C_uv + 1) ≤ 2 * D_den := by
      have hC3 : 2 * C_uv + 1 ≤ 4 * C_uv := by omega
      calc 4 * (M_S + 1) * (W + 1) * (2 * C_uv + 1)
          ≤ 4 * (M_S + 1) * (W + 1) * (4 * C_uv) := Nat.mul_le_mul_left _ hC3
        _ = 2 * D_den := by rw [hD_prod']; ring
    have h4W : 4 * (M_S + 1) * (W + 1) * (R.filter (fun x ↦ x + 1 ∉ R)).card <
        4 * (M_S + 1) * R.card := by linarith
    nlinarith
  exact exists_interval_of_few_boundary hstep_b

private lemma exists_pow_decay_step (W D_den : ℕ) (hD_den_ge : 8 ≤ D_den) :
    ∃ K : ℕ, 2 * (W + 1) * (2 * D_den - 1) ^ K < (2 * D_den) ^ K := by
  have hratio_lt : ((2 * D_den - 1 : ℝ) / (2 * D_den : ℝ)) < 1 := by
    have hpos : (0 : ℝ) < 2 * D_den := by positivity
    rw [div_lt_one hpos]
    linarith
  have hratio_nn : (0 : ℝ) ≤ (2 * D_den - 1 : ℝ) / (2 * D_den : ℝ) := by
    have h1 : (8 : ℝ) ≤ D_den := by exact_mod_cast hD_den_ge
    exact div_nonneg (by linarith) (by positivity)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < 1 / (2 * ((W : ℝ) + 1))))).exists_forall_of_atTop
  refine ⟨K, ?_⟩
  have hK' := hK K le_rfl
  have hposD : (0 : ℝ) < ((2 * D_den : ℕ) : ℝ) := by positivity
  have hposW : (0 : ℝ) < 2 * ((W : ℝ) + 1) := by positivity
  rw [div_pow] at hK'
  have hsub_cast : ((2 * D_den - 1 : ℕ) : ℝ) = 2 * (D_den : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * D_den)]; push_cast; rfl
  have hden_cast : ((2 * D_den : ℕ) : ℝ) = 2 * (D_den : ℝ) := by push_cast; rfl
  rw [← hsub_cast, ← hden_cast] at hK'
  rw [div_lt_div_iff₀ (pow_pos hposD K) hposW, one_mul] at hK'
  have hcast : (((2 * (W + 1) * (2 * D_den - 1) ^ K : ℕ) : ℝ)) <
      (((2 * D_den) ^ K : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    linarith
  exact_mod_cast hcast

private lemma iter_missing_decay_or_interval {p W M_S C_uv D_den d₁ d₂ : ℕ}
    {L_seq U_seq : ℕ → ℕ} {R_fin M_fin : ℕ → Finset ℕ}
    (hp : 1 < p) (hC_uv : 1 ≤ C_uv) (hD_prod : D_den = 8 * (M_S + 1) * (W + 1) * C_uv)
    (hBez : ∃ u v : ℤ, u * (d₁ : ℤ) + v * (d₂ : ℤ) = 1 ∧ u.natAbs + v.natAbs ≤ C_uv)
    (hR_sub : ∀ j, R_fin j ⊆ Finset.Icc (L_seq j) (U_seq j))
    (hM_eq : ∀ j, M_fin j = Finset.Icc (L_seq j) (U_seq j) \ R_fin j)
    (hI_ge : ∀ j, 8 * D_den * (M_S + p) ≤ (Finset.Icc (L_seq j) (U_seq j)).card)
    (hI_lo : ∀ j, p * (Finset.Icc (L_seq j) (U_seq j)).card - (M_S + p) ≤
      (Finset.Icc (L_seq (j + 1)) (U_seq (j + 1))).card)
    (hR0_lb : (Finset.Icc (L_seq 0) (U_seq 0)).card ≤ (M_S + 1) * (R_fin 0).card)
    (hM_step : ∀ j, (M_fin (j + 1)).card ≤
      p * (((M_fin j).image (Nat.cast : ℕ → ℤ)) ∩
        ((M_fin j).image (Nat.cast : ℕ → ℤ)).image (· + (d₁ : ℤ)) ∩
        ((M_fin j).image (Nat.cast : ℕ → ℤ)).image (· + (d₂ : ℤ))).card)
    (m : ℕ) :
    (∃ j ≤ m, ∃ a : ℕ, Finset.Icc a (a + W) ⊆ R_fin j) ∨
      ((2 * D_den) ^ m * (M_fin m).card ≤
        (2 * D_den - 1) ^ m * (Finset.Icc (L_seq m) (U_seq m)).card ∧
        (Finset.Icc (L_seq m) (U_seq m)).card ≤ (M_S + 1) * (R_fin m).card) := by
  have hD_pos : 1 ≤ D_den := by
    have : 0 < D_den := by rw [hD_prod]; positivity
    omega
  have hIR_part : ∀ j,
      (Finset.Icc (L_seq j) (U_seq j)).card = (R_fin j).card + (M_fin j).card := fun j ↦ by
    have hsd := Finset.card_sdiff_add_card_inter (Finset.Icc (L_seq j) (U_seq j)) (R_fin j)
    rw [Finset.inter_eq_right.mpr (hR_sub j), ← hM_eq j] at hsd
    omega
  induction m with
  | zero =>
    right; simp only [pow_zero, one_mul]
    refine ⟨?_, hR0_lb⟩
    rw [hM_eq 0]; exact Finset.card_le_card Finset.sdiff_subset
  | succ m ih =>
    rcases ih with ⟨j, hj, a, ha⟩ | ⟨hM_m, hR_m⟩
    · left; exact ⟨j, by omega, a, ha⟩
    · let Im_card := (Finset.Icc (L_seq m) (U_seq m)).card
      let I1_card := (Finset.Icc (L_seq (m + 1)) (U_seq (m + 1))).card
      have hIm_ge : 8 * D_den * (M_S + p) ≤ Im_card := hI_ge m
      have hIm_lo : p * Im_card - (M_S + p) ≤ I1_card := hI_lo m
      let M_int := (M_fin m).image (Nat.cast : ℕ → ℤ)
      let K_int := M_int ∩ M_int.image (· + (d₁ : ℤ)) ∩ M_int.image (· + (d₂ : ℤ))
      by_cases hbig : (D_den - 1) * (M_fin m).card ≤ D_den * K_int.card
      · left
        refine ⟨m, Nat.le_succ m,
          exists_interval_of_large_triple_inter (hR_sub m) (hM_eq m) hC_uv hD_prod hBez ?_
            hR_m hbig⟩
        have : 8 * D_den ≤ 8 * D_den * (M_S + p) := Nat.le_mul_of_pos_right _ (by omega)
        change 2 * D_den < 3 * Im_card
        omega
      · right
        have hM1_le : D_den * (M_fin (m + 1)).card ≤ p * (D_den - 1) * (M_fin m).card := by
          have hmstep : (M_fin (m + 1)).card ≤ p * K_int.card := hM_step m
          calc D_den * (M_fin (m + 1)).card
              ≤ D_den * (p * K_int.card) := Nat.mul_le_mul_left D_den hmstep
            _ = p * (D_den * K_int.card) := by ring
            _ ≤ p * ((D_den - 1) * (M_fin m).card) := Nat.mul_le_mul_left p (by omega)
            _ = p * (D_den - 1) * (M_fin m).card := by ring
        have hI_gap : 2 * D_den * (M_S + p) ≤ p * Im_card := by nlinarith
        have hI_prod : 2 * p * (D_den - 1) * Im_card ≤ (2 * D_den - 1) * I1_card := by
          have hsub1 := Nat.mul_le_mul_left (2 * D_den - 1) hIm_lo
          rw [Nat.mul_sub_left_distrib] at hsub1
          have h2p : (2 * D_den - 1) * p = 2 * p * (D_den - 1) + p := by
            zify [hD_pos, show 1 ≤ 2 * D_den by omega]; ring
          have hle_diff : (2 * D_den - 1) * (M_S + p) ≤ p * Im_card := by
            have : 2 * D_den - 1 ≤ 2 * D_den := Nat.sub_le _ _
            nlinarith
          have hmul_sub : 2 * p * (D_den - 1) * Im_card + (2 * D_den - 1) * (M_S + p) ≤
              (2 * D_den - 1) * (p * Im_card) := by
            rw [← mul_assoc, h2p, add_mul]; omega
          omega
        have hM_succ : (2 * D_den) ^ (m + 1) * (M_fin (m + 1)).card ≤
            (2 * D_den - 1) ^ (m + 1) * I1_card := by
          calc (2 * D_den) ^ (m + 1) * (M_fin (m + 1)).card
              = (2 * D_den) ^ m * (2 * (D_den * (M_fin (m + 1)).card)) := by rw [pow_succ]; ring
            _ ≤ (2 * D_den) ^ m * (2 * (p * (D_den - 1) * (M_fin m).card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hM1_le)
            _ = 2 * p * (D_den - 1) * ((2 * D_den) ^ m * (M_fin m).card) := by ring
            _ ≤ 2 * p * (D_den - 1) * ((2 * D_den - 1) ^ m * Im_card) :=
                  Nat.mul_le_mul_left _ hM_m
            _ = (2 * D_den - 1) ^ m * (2 * p * (D_den - 1) * Im_card) := by ring
            _ ≤ (2 * D_den - 1) ^ m * ((2 * D_den - 1) * I1_card) :=
                  Nat.mul_le_mul_left _ hI_prod
            _ = (2 * D_den - 1) ^ (m + 1) * I1_card := by rw [pow_succ]; ring
        refine ⟨hM_succ, ?_⟩
        have hpart1 : I1_card = (R_fin (m + 1)).card + (M_fin (m + 1)).card := hIR_part (m + 1)
        have hpart0 : Im_card = (R_fin m).card + (M_fin m).card := hIR_part m
        have hM_m_le : (M_S + 1) * (M_fin m).card ≤ M_S * Im_card := by
          change Im_card ≤ (M_S + 1) * (R_fin m).card at hR_m
          rw [add_one_mul] at hR_m ⊢
          rw [hpart0, mul_add]
          omega
        have hDp : p * (D_den - 1) * Im_card ≤ D_den * I1_card := by
          have hsub1 := Nat.mul_le_mul_left D_den hIm_lo
          rw [Nat.mul_sub_left_distrib] at hsub1
          have h1 : D_den * p = p * (D_den - 1) + p := by zify [hD_pos]; ring
          have h2 : p * (D_den - 1) * Im_card + D_den * (M_S + p) ≤ D_den * (p * Im_card) := by
            rw [← mul_assoc, h1, add_mul]
            have : D_den * (M_S + p) ≤ p * Im_card := by rw [mul_assoc] at hI_gap; omega
            omega
          omega
        have hD_le : D_den * ((M_S + 1) * (M_fin (m + 1)).card) ≤ D_den * (M_S * I1_card) := by
          calc D_den * ((M_S + 1) * (M_fin (m + 1)).card)
              = (M_S + 1) * (D_den * (M_fin (m + 1)).card) := by ring
            _ ≤ (M_S + 1) * (p * (D_den - 1) * (M_fin m).card) := Nat.mul_le_mul_left _ hM1_le
            _ = p * (D_den - 1) * ((M_S + 1) * (M_fin m).card) := by ring
            _ ≤ p * (D_den - 1) * (M_S * Im_card) := Nat.mul_le_mul_left _ hM_m_le
            _ = M_S * (p * (D_den - 1) * Im_card) := by ring
            _ ≤ M_S * (D_den * I1_card) := Nat.mul_le_mul_left M_S hDp
            _ = D_den * (M_S * I1_card) := by ring
        have hMs_le := Nat.le_of_mul_le_mul_left hD_le hD_pos
        change I1_card ≤ (M_S + 1) * (R_fin (m + 1)).card
        rw [add_one_mul, hpart1, mul_add] at hMs_le
        rw [add_one_mul]
        omega

/-- Every length-`W` interval is eventually covered by subset sums of a finite rectangle
`{p ^ a * q ^ b : a < k, b ≤ B}` when `p, q > 1` are coprime. -/
theorem exists_interval_subsetSums_expPair {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) (W : ℕ) :
    ∃ B k M₀ : ℕ, ∀ n ∈ Finset.Icc M₀ (M₀ + W),
      ∃ F : Finset ℕ, F ∈ expRepSet p q n ∧
        F ⊆ (Finset.range k ×ˢ Finset.range (B + 1)).image (fun ab ↦ p ^ ab.1 * q ^ ab.2) := by
  classical
  obtain ⟨B, d₁, d₂, s₀, _, _, hcop_d₁d₂, hs₀_mod, hs₀_sub, hs₀_d₁, hs₀_d₂⟩ :=
    exists_shift_step_config hp hq hcop
  let M_S : ℕ := ∑ b ∈ Finset.range (B + 1), q ^ b
  have hM_S_pos : 1 ≤ M_S := by
    have h0 : 0 ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.succ_pos B)
    have hle := Finset.single_le_sum (f := fun b ↦ q ^ b) (fun _ _ ↦ Nat.zero_le _) h0
    simpa [M_S] using hle
  let u : ℤ := Nat.gcdA d₁ d₂
  let v : ℤ := Nat.gcdB d₁ d₂
  have huv : u * (d₁ : ℤ) + v * (d₂ : ℤ) = 1 := by
    have h := (Nat.gcd_eq_gcd_ab d₁ d₂).symm
    rw [hcop_d₁d₂.gcd_eq_one, Nat.cast_one, mul_comm (d₁ : ℤ) u, mul_comm (d₂ : ℤ) v] at h
    exact h
  let C_uv : ℕ := u.natAbs + v.natAbs
  have hC_uv : 1 ≤ C_uv := by
    by_contra h0
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    rw [hu0, hv0] at huv; simp at huv
  let D_den : ℕ := 8 * (M_S + 1) * (W + 1) * C_uv
  have hD_den_ge : 8 ≤ D_den := by
    have h1 : 8 ≤ 8 * (M_S + 1) * (W + 1) := by
      have : 1 ≤ M_S + 1 := by omega
      have : 1 ≤ W + 1 := by omega
      nlinarith
    dsimp only [D_den]; nlinarith
  obtain ⟨K, hK_pow⟩ := exists_pow_decay_step W D_den hD_den_ge
  let T₀ : ℕ := 8 * D_den * (M_S + p) + 8 * (M_S + 1) * (W + 1) + 8
  obtain ⟨k₀, hk₀_ex⟩ : ∃ k₀ : ℕ, T₀ ≤ p ^ k₀ := ⟨T₀, (Nat.lt_pow_self hp).le⟩
  let I_fin (j : ℕ) : Finset ℕ := Finset.Icc (lowerSeq p M_S j) (upperSeq p M_S k₀ j)
  let R_fin (j : ℕ) : Finset ℕ := (I_fin j).filter (isRectSum p q B (k₀ + j))
  let M_fin (j : ℕ) : Finset ℕ := I_fin j \ R_fin j
  have hR0_lb : (I_fin 0).card ≤ (M_S + 1) * (R_fin 0).card := by
    have hex_fin : ∀ r ∈ Finset.range (p ^ k₀), ∃ x ∈ R_fin 0, x % p ^ k₀ = r := by
      intro r hr
      obtain ⟨x, hx_le, hx_mod, hx_rect⟩ :=
        exists_residue_rectSum hp hs₀_mod hs₀_sub k₀ r (Finset.mem_range.mp hr)
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le x, hx_le⟩, hx_rect⟩, hx_mod⟩
    choose g hgR hgmod using fun r : {r // r ∈ Finset.range (p ^ k₀)} ↦ hex_fin r.1 r.2
    have hinj : Function.Injective g := by
      rintro ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ hEq
      have hm1 := hgmod ⟨r₁, h₁⟩
      have hm2 := hgmod ⟨r₂, h₂⟩
      dsimp only at hm1 hm2
      rw [hEq] at hm1
      exact Subtype.ext (hm1.symm.trans hm2)
    have hR0_card : p ^ k₀ ≤ (R_fin 0).card := by
      calc p ^ k₀ = Fintype.card {r // r ∈ Finset.range (p ^ k₀)} := by simp
        _ = (Finset.univ.image g).card :=
            (Finset.card_image_of_injective _ hinj).symm.trans (by simp)
        _ ≤ (R_fin 0).card := Finset.card_le_card fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hgR r
    have hI0 : (I_fin 0).card = M_S * (p ^ k₀ - 1) + 1 := by
      dsimp [I_fin, lowerSeq, upperSeq]; rw [Nat.card_Icc]; omega
    have h1 : 1 ≤ p ^ k₀ := Nat.one_le_pow _ _ (by omega)
    have h2 : M_S * (p ^ k₀ - 1) ≤ M_S * p ^ k₀ := Nat.mul_le_mul_left M_S (Nat.sub_le _ _)
    exact hI0.symm ▸ (by linarith : M_S * (p ^ k₀ - 1) + 1 ≤ (M_S + 1) * p ^ k₀).trans
      (Nat.mul_le_mul_left (M_S + 1) hR0_card)
  have hT_bound : 8 * D_den * (M_S + p) ≤ T₀ := by dsimp [T₀]; omega
  have hiter_K := iter_missing_decay_or_interval (L_seq := lowerSeq p M_S)
    (U_seq := upperSeq p M_S k₀) (R_fin := R_fin) (M_fin := M_fin) hp hC_uv rfl
    ⟨u, v, huv, le_rfl⟩ (fun _ ↦ Finset.filter_subset _ _) (fun _ ↦ rfl)
    (fun j ↦ hT_bound.trans (interval_seq_step hp hM_S_pos hD_den_ge hT_bound hk₀_ex j).1)
    (fun j ↦ (interval_seq_step hp hM_S_pos hD_den_ge hT_bound hk₀_ex j).2.2.1) hR0_lb
    (fun j ↦ missing_next_card_le (L := lowerSeq p M_S j) (U := upperSeq p M_S k₀ j)
      (k := k₀ + j) hp hs₀_mod hs₀_sub hs₀_d₁ hs₀_d₂ rfl) K
  rcases hiter_K with ⟨j, _, a, ha⟩ | ⟨hM_K, _⟩
  · refine ⟨B, k₀ + j, a, fun n hn ↦ ?_⟩
    exact isRectSum_subset_expRep hp hq hcop (Finset.mem_filter.mp (ha hn)).2
  · obtain ⟨hI_ge_T, _, _, _⟩ := interval_seq_step hp hM_S_pos hD_den_ge hT_bound hk₀_ex K
    let IK_card : ℕ := (I_fin K).card
    have hIK_ge_T : T₀ ≤ IK_card := hI_ge_T
    have hW_lt : 2 * (W + 1) ≤ IK_card := by
      have : 8 * (M_S + 1) * (W + 1) ≤ T₀ := by dsimp only [T₀]; omega
      have : 2 * (W + 1) ≤ 8 * (M_S + 1) * (W + 1) := by
        have : 1 ≤ M_S + 1 := by omega
        nlinarith
      omega
    have hgap : ((M_fin K).card + 1) * (W + 1) ≤
        upperSeq p M_S k₀ K + 1 - lowerSeq p M_S K := by
      rw [← Nat.card_Icc]
      change ((M_fin K).card + 1) * (W + 1) ≤ IK_card
      have hIpos : 0 < IK_card := by omega
      have h1 : (2 * D_den) ^ K * (2 * (W + 1) * (M_fin K).card) ≤
          (2 * (W + 1) * (2 * D_den - 1) ^ K) * IK_card := by
        calc (2 * D_den) ^ K * (2 * (W + 1) * (M_fin K).card)
            = 2 * (W + 1) * ((2 * D_den) ^ K * (M_fin K).card) := by ring
          _ ≤ 2 * (W + 1) * ((2 * D_den - 1) ^ K * IK_card) := Nat.mul_le_mul_left _ hM_K
          _ = (2 * (W + 1) * (2 * D_den - 1) ^ K) * IK_card := by ring
      have h2 := Nat.mul_lt_mul_of_pos_right hK_pow hIpos
      have h2W := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
      nlinarith
    obtain ⟨a, ha_sub, ha_disj⟩ := exists_interval_of_few_missing hgap
    refine ⟨B, k₀ + K, a, fun n hn ↦ isRectSum_subset_expRep hp hq hcop ?_⟩
    have hnI : n ∈ I_fin K := ha_sub hn
    have hnNotM : n ∉ M_fin K := Finset.disjoint_left.mp ha_disj hn
    by_contra hnNotR
    exact hnNotM (Finset.mem_sdiff.mpr ⟨hnI, fun hR ↦ hnNotR (Finset.mem_filter.mp hR).2⟩)

end Papers.arxiv_2503_11676
