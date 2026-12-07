module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Multivariable Formal Inverse Function Theorem

Constructive degree-by-degree proof of the multivariable formal inverse function theorem over
`MvPowerSeries τ R` for finite variable types `τ`, used to invert the formal Legendre map
`(J_φ, J_B, ρ, α) ↦ (∂_{J_φ} W'_B, ∂_{J_B} W'_B, ρ, α)`.
-/

public section
namespace Papers.arxiv_2501_17138
open Finset MvPowerSeries
open scoped BigOperators

section FormalInverse
variable {τ R : Type*} [CommRing R]

private def mvDeg (d : τ →₀ ℕ) : ℕ := d.sum (fun _ k ↦ k)

private lemma mvDeg_zero : mvDeg (0 : τ →₀ ℕ) = 0 := by simp [mvDeg]

private lemma mvDeg_add (d₁ d₂ : τ →₀ ℕ) : mvDeg (d₁ + d₂) = mvDeg d₁ + mvDeg d₂ := by
  classical
  simp [mvDeg, Finsupp.sum_add_index]

private lemma mvDeg_eq_zero_iff (d : τ →₀ ℕ) : mvDeg d = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext t
    have h0 := Finset.sum_eq_zero_iff.mp h
    by_cases ht : t ∈ d.support
    · exact h0 t ht
    · exact Finsupp.notMem_support_iff.mp ht
  · rintro rfl; exact mvDeg_zero

private lemma mvDeg_single (t : τ) (k : ℕ) : mvDeg (Finsupp.single t k) = k := by
  simp [mvDeg]

private lemma coeff_mul_eq_of_deg_lt {σ' : Type*} {u₁ u₂ v₁ v₂ : MvPowerSeries σ' R}
    (hu1 : constantCoeff u₁ = 0) (hu2 : constantCoeff u₂ = 0)
    (hv1 : constantCoeff v₁ = 0) (hv2 : constantCoeff v₂ = 0)
    (n : ℕ) (h1 : ∀ e : σ' →₀ ℕ, e.sum (fun _ k ↦ k) ≤ n → coeff e u₁ = coeff e u₂)
    (h2 : ∀ e : σ' →₀ ℕ, e.sum (fun _ k ↦ k) ≤ n → coeff e v₁ = coeff e v₂)
    (e : σ' →₀ ℕ) (he : e.sum (fun _ k ↦ k) ≤ n + 1) :
    coeff e (u₁ * v₁) = coeff e (u₂ * v₂) := by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadd : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
  have hdeg : p.1.sum (fun _ k ↦ k) + p.2.sum (fun _ k ↦ k) = e.sum (fun _ k ↦ k) := by
    rw [← hadd, Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)]
  by_cases hp1 : p.1 = 0
  · rw [hp1, coeff_zero_eq_constantCoeff, hu1, hu2]; simp
  · by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hv1, hv2]; simp
    · have hp1_pos : 0 < p.1.sum (fun _ k ↦ k) := by
        obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hp1
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨t, ht, Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp ht)⟩
      have hp2_pos : 0 < p.2.sum (fun _ k ↦ k) := by
        obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hp2
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨t, ht, Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp ht)⟩
      rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma coeff_prod_eq_of_deg_lt {σ' : Type*} {a b : τ → MvPowerSeries σ' R}
    (ha0 : ∀ t, constantCoeff (a t) = 0) (hb0 : ∀ t, constantCoeff (b t) = 0)
    (n : ℕ) (hab : ∀ t (e : σ' →₀ ℕ), e.sum (fun _ k ↦ k) ≤ n → coeff e (a t) = coeff e (b t))
    (d : τ →₀ ℕ) (hd : 2 ≤ mvDeg d) (e : σ' →₀ ℕ) (he : e.sum (fun _ k ↦ k) ≤ n + 1) :
    coeff e (d.prod fun t k ↦ a t ^ k) = coeff e (d.prod fun t k ↦ b t ^ k) := by
  classical
  have hpow : ∀ (t : τ) (k : ℕ), 1 ≤ k → (∀ e', e'.sum (fun _ c ↦ c) ≤ n →
      coeff e' (a t ^ k) = coeff e' (b t ^ k)) ∧ constantCoeff (a t ^ k) = 0 ∧
      constantCoeff (b t ^ k) = 0 := by
    intro t k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using ⟨fun e' he' ↦ hab t e' he', ha0 t, hb0 t⟩
      · obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.pos_of_ne_zero hk0)
        refine ⟨fun e' he' ↦ ?_, ?_, ?_⟩
        · simp only [pow_succ']
          exact coeff_mul_eq_of_deg_lt (ha0 t) (hb0 t) ih2 ih3 n (hab t) ih1 e' (by omega)
        · simp [pow_succ, ha0 t]
        · simp [pow_succ, hb0 t]
  have aux : ∀ (m : ℕ) (d : τ →₀ ℕ), mvDeg d = m → 1 ≤ m →
      (2 ≤ m → ∀ e, e.sum (fun _ k ↦ k) ≤ n + 1 →
        coeff e (d.prod fun t k ↦ a t ^ k) = coeff e (d.prod fun t k ↦ b t ^ k)) ∧
      (∀ e, e.sum (fun _ k ↦ k) ≤ n →
        coeff e (d.prod fun t k ↦ a t ^ k) = coeff e (d.prod fun t k ↦ b t ^ k)) ∧
      constantCoeff (d.prod fun t k ↦ a t ^ k) = 0 ∧
      constantCoeff (d.prod fun t k ↦ b t ^ k) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro d hdm hm1
      have hd0 : d ≠ 0 := fun h ↦ by simp [h, mvDeg_zero] at hdm; omega
      obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hd0
      have hdt : 1 ≤ d t := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
      let d' := d - Finsupp.single t (d t)
      have hsum_d : d = Finsupp.single t (d t) + d' := by
        ext s; by_cases hs : s = t <;> simp [d', hs]
      have hprod_a : (d.prod fun s k ↦ a s ^ k) = a t ^ d t * (d'.prod fun s k ↦ a s ^ k) := by
        conv_lhs => rw [hsum_d]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        congr 1; exact Finsupp.prod_single_index (pow_zero (a t))
      have hprod_b : (d.prod fun s k ↦ b s ^ k) = b t ^ d t * (d'.prod fun s k ↦ b s ^ k) := by
        conv_lhs => rw [hsum_d]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        congr 1; exact Finsupp.prod_single_index (pow_zero (b t))
      have hdeg_split : d t + mvDeg d' = m := by
        have := congrArg mvDeg hsum_d; rw [mvDeg_add, mvDeg_single] at this; linarith
      by_cases hd'0 : d' = 0
      · rw [hd'0] at hprod_a hprod_b
        simp only [Finsupp.prod_zero_index, mul_one] at hprod_a hprod_b
        rw [hd'0, mvDeg_zero, add_zero] at hdeg_split
        rw [hprod_a, hprod_b]
        refine ⟨fun hm2 e he ↦ ?_, (hpow t (d t) hdt).1, (hpow t (d t) hdt).2.1,
          (hpow t (d t) hdt).2.2⟩
        have hdt2 : 2 ≤ d t := by omega
        obtain ⟨k, hk⟩ : ∃ k, d t = k + 1 := ⟨d t - 1, by omega⟩
        rw [hk, pow_succ', pow_succ']
        exact coeff_mul_eq_of_deg_lt (ha0 t) (hb0 t)
          (hpow t k (by omega)).2.1 (hpow t k (by omega)).2.2 n (hab t)
          (hpow t k (by omega)).1 e he
      · have hd'_pos : 1 ≤ mvDeg d' := by
          by_contra h; have h0 : mvDeg d' = 0 := by omega
          exact hd'0 ((mvDeg_eq_zero_iff d').mp h0)
        obtain ⟨_, ih_le, ih_ca, ih_cb⟩ := ih (mvDeg d') (by omega) d' rfl hd'_pos
        have hpow_t := hpow t (d t) hdt
        rw [hprod_a, hprod_b]
        refine ⟨fun _ e he ↦ ?_, fun e he ↦ ?_, ?_, ?_⟩
        · exact coeff_mul_eq_of_deg_lt hpow_t.2.1 hpow_t.2.2 ih_ca ih_cb n hpow_t.1 ih_le e he
        · exact coeff_mul_eq_of_deg_lt hpow_t.2.1 hpow_t.2.2 ih_ca ih_cb n hpow_t.1 ih_le e
            (by omega)
        · simp [hpow_t.2.1]
        · simp [hpow_t.2.2]
  exact (aux (mvDeg d) d rfl (by omega)).1 hd e he

private lemma coeff_subst_higherOrder_eq {σ' : Type*} {a b : τ → MvPowerSeries σ' R}
    (ha : HasSubst a) (hb : HasSubst b)
    (ha0 : ∀ t, constantCoeff (a t) = 0) (hb0 : ∀ t, constantCoeff (b t) = 0)
    (n : ℕ) (hab : ∀ t (e : σ' →₀ ℕ), e.sum (fun _ k ↦ k) ≤ n → coeff e (a t) = coeff e (b t))
    {H : MvPowerSeries τ R} (hH0 : constantCoeff H = 0)
    (hH1 : ∀ t, coeff (Finsupp.single t 1) H = 0)
    (e : σ' →₀ ℕ) (he : e.sum (fun _ k ↦ k) ≤ n + 1) :
    coeff e (subst a H) = coeff e (subst b H) := by
  classical
  rw [coeff_subst ha, coeff_subst hb]
  refine finsum_congr fun d ↦ ?_
  by_cases hd : coeff d H = 0
  · simp [hd]
  · have hd_deg : 2 ≤ mvDeg d := by
      by_contra hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : mvDeg d < 2)) with h0 | h1
      · have hd0 := (mvDeg_eq_zero_iff d).mp (by omega)
        subst hd0; exact hd (by simpa using hH0)
      · have hd_supp : ∃ t, d = Finsupp.single t 1 := by
          have hd0 : d ≠ 0 := fun h ↦ by simp [h, mvDeg_zero] at h1
          obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hd0
          have hdt1 : d t ≥ 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
          have hle1 : d t ≤ mvDeg d := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht
          have hdt_eq : d t = 1 := by omega
          refine ⟨t, ?_⟩
          ext s
          by_cases hs : s = t
          · subst hs; simp [hdt_eq]
          · rw [Finsupp.single_eq_of_ne hs]
            by_contra hds
            have hs_mem : s ∈ d.support := Finsupp.mem_support_iff.mpr hds
            have hsum_ge : d t + d s ≤ mvDeg d := by
              rw [mvDeg, Finsupp.sum, ← Finset.add_sum_erase _ _ ht]
              exact Nat.add_le_add_left
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hs, hs_mem⟩)) _
            omega
        rcases hd_supp with ⟨t, rfl⟩
        exact hd (hH1 t)
    rw [coeff_prod_eq_of_deg_lt ha0 hb0 n hab d hd_deg e he]

private noncomputable def truncApprox [Fintype τ] (F : τ → MvPowerSeries τ R)
    (M_inv : Matrix τ τ R) : ℕ → τ → MvPowerSeries τ R
  | 0, _ => 0
  | n + 1, i => fun e ↦
    if mvDeg e = n + 1 then
      ∑ k : τ, M_inv i k * (coeff e (X k) -
        coeff e (subst (truncApprox F M_inv n)
          (F k - ∑ j : τ, MvPowerSeries.C (coeff (Finsupp.single j 1) (F k)) * X j)))
    else coeff e (truncApprox F M_inv n i)

private lemma coeff_truncApprox_succ [Fintype τ] (F : τ → MvPowerSeries τ R)
    (M_inv : Matrix τ τ R) (n : ℕ) (i : τ) (e : τ →₀ ℕ) :
    coeff e (truncApprox F M_inv (n + 1) i) =
      if mvDeg e = n + 1 then
        ∑ k : τ, M_inv i k * (coeff e (X k) -
          coeff e (subst (truncApprox F M_inv n)
            (F k - ∑ j : τ, MvPowerSeries.C (coeff (Finsupp.single j 1) (F k)) * X j)))
      else coeff e (truncApprox F M_inv n i) := rfl

private lemma constantCoeff_truncApprox [Fintype τ] (F : τ → MvPowerSeries τ R)
    (M_inv : Matrix τ τ R) (n : ℕ) (i : τ) :
    constantCoeff (truncApprox F M_inv n i) = 0 := by
  induction n with
  | zero => simp [truncApprox]
  | succ n ih =>
    rw [← coeff_zero_eq_constantCoeff, coeff_truncApprox_succ, mvDeg_zero]
    simp only [Nat.zero_ne_add_one, ite_false]
    rw [coeff_zero_eq_constantCoeff, ih]

private lemma coeff_truncApprox_of_le [Fintype τ] (F : τ → MvPowerSeries τ R) (M_inv : Matrix τ τ R)
    {n m : ℕ} (hnm : n ≤ m) (i : τ) (e : τ →₀ ℕ) (he : mvDeg e ≤ n) :
    coeff e (truncApprox F M_inv m i) = coeff e (truncApprox F M_inv n i) := by
  induction m with
  | zero => rcases Nat.eq_zero_of_le_zero hnm with rfl; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hne : mvDeg e ≠ m + 1 := by omega
      rw [coeff_truncApprox_succ]
      split_ifs with h
      · exact absurd h hne
      · exact ih (Nat.le_of_lt_succ hlt)

/-- **Multivariable Formal Inverse Function Theorem** for `MvPowerSeries`: any family
`F : τ → MvPowerSeries τ R` with `F(0) = 0` and invertible Jacobian matrix at `0` admits a
formal right inverse `G : τ → MvPowerSeries τ R` with `G(0) = 0` and `subst G (F k) = X k`. -/
theorem mvPowerSeries_inverse_exists [Fintype τ] [DecidableEq τ] (F : τ → MvPowerSeries τ R)
    (hF0 : ∀ i, constantCoeff (F i) = 0)
    (M_inv : Matrix τ τ R)
    (hM : Matrix.of (fun i j ↦ coeff (Finsupp.single j 1) (F i)) * M_inv = 1) :
    ∃ G : τ → MvPowerSeries τ R,
      (∀ i, constantCoeff (G i) = 0) ∧ (∀ k, subst G (F k) = X k) := by
  let M : Matrix τ τ R := Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (F i)
  let H : τ → MvPowerSeries τ R := fun k ↦ F k - ∑ j : τ, MvPowerSeries.C (M k j) * X j
  let G : τ → MvPowerSeries τ R := fun i e ↦ coeff e (truncApprox F M_inv (mvDeg e) i)
  have hG0 : ∀ i, constantCoeff (G i) = 0 := fun i ↦ by
    rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (truncApprox F M_inv (mvDeg (0 : τ →₀ ℕ)) i) = 0
    simp [mvDeg_zero, truncApprox]
  have hG_agree : ∀ n i e, mvDeg e ≤ n → coeff e (G i) = coeff e (truncApprox F M_inv n i) := by
    intro n i e he
    change coeff e (truncApprox F M_inv (mvDeg e) i) = _
    exact (coeff_truncApprox_of_le F M_inv he i e le_rfl).symm
  have haG : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have hH0 : ∀ k, constantCoeff (H k) = 0 := fun k ↦ by
    simp [H, hF0 k, map_sum, constantCoeff_X]
  have hH1 : ∀ k t, coeff (Finsupp.single t 1) (H k) = 0 := fun k t ↦ by
    simp only [H, map_sub, map_sum, coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single t]
    · simp [M]
    · intro j _ hj; simp [Finsupp.single_eq_single_iff, hj.symm]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  refine ⟨G, hG0, fun k ↦ ?_⟩
  ext e
  have hF_split : F k = ∑ j : τ, MvPowerSeries.C (M k j) * X j + H k := by simp [H]
  rw [hF_split, subst_add haG, map_add]
  have hlin : subst G (∑ j : τ, MvPowerSeries.C (M k j) * X j) =
      ∑ j : τ, MvPowerSeries.C (M k j) * G j := by
    rw [← substAlgHom_apply haG, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, substAlgHom_apply haG, substAlgHom_apply haG, subst_C, subst_X haG]
  rw [hlin]
  rcases eq_or_ne (mvDeg e) 0 with hdeg0 | hdeg_pos
  · have he0 : e = 0 := (mvDeg_eq_zero_iff e).mp hdeg0
    subst he0
    simp only [map_sum, coeff_zero_eq_constantCoeff, coeff_C_mul, hG0, mul_zero,
      Finset.sum_const_zero, zero_add, constantCoeff_subst_eq_zero haG hG0 (hH0 k), constantCoeff_X]
  · obtain ⟨n, hn⟩ : ∃ n, mvDeg e = n + 1 := ⟨mvDeg e - 1, by omega⟩
    have haN : HasSubst (truncApprox F M_inv n) :=
      hasSubst_of_constantCoeff_zero (constantCoeff_truncApprox F M_inv n)
    have hH_eq : coeff e (subst G (H k)) = coeff e (subst (truncApprox F M_inv n) (H k)) :=
      coeff_subst_higherOrder_eq haG haN hG0 (constantCoeff_truncApprox F M_inv n) n
        (fun t e' he' ↦ hG_agree n t e' he') (hH0 k) (hH1 k) e (by change mvDeg e ≤ n + 1; omega)
    have hG_step : ∀ j, coeff e (G j) =
        ∑ l : τ, M_inv j l * (coeff e (X l) - coeff e (subst (truncApprox F M_inv n) (H l))) :=
      fun j ↦ by
      rw [hG_agree (n + 1) j e (by omega)]
      change (if mvDeg e = n + 1 then _ else _) = _
      simp [hn, H, M]
    simp only [map_sum, coeff_C_mul, hG_step, hH_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmat : ∀ l : τ,
        (∑ j : τ, M k j * (M_inv j l * (coeff e (X l) -
          coeff e (subst (truncApprox F M_inv n) (H l))))) =
        (if k = l then 1 else 0) *
          (coeff e (X l) - coeff e (subst (truncApprox F M_inv n) (H l))) := fun l ↦ by
      have hkl := congrArg (fun A : Matrix τ τ R ↦ A k l) hM
      simp only [Matrix.mul_apply, Matrix.one_apply] at hkl
      calc ∑ j : τ, M k j * (M_inv j l * (coeff e (X l) -
              coeff e (subst (truncApprox F M_inv n) (H l))))
          = ∑ j : τ, (M k j * M_inv j l) * (coeff e (X l) -
              coeff e (subst (truncApprox F M_inv n) (H l))) :=
            Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
        _ = (∑ j : τ, M k j * M_inv j l) * (coeff e (X l) -
              coeff e (subst (truncApprox F M_inv n) (H l))) := (Finset.sum_mul ..).symm
        _ = (if k = l then 1 else 0) * _ := by rw [hkl]
    simp_rw [hmat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    simp

end FormalInverse
end Papers.arxiv_2501_17138
