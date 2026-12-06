module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00768.CartierCongruence
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Int.LeastGreatest

/-!
# Rational Cartier Congruences and Analytic-Element Cartier Ratios

Formalization of Lemma 5 (`lemm_ecuacion_nivel_1`), Corollary 2 (`prop_induction`), and
Proposition 2 (`prop_rational`) from Section 6 of `arXiv:2502.00768v3`.

## Main declarations

- `exists_K0Subalgebra_cartier_congr` (`lemm_ecuacion_nivel_1`): Lemma 5.3, approximating
  $f(z) / (\Lambda_p f)(z^p)$ modulo $\pi^m \mathcal{O}_K⟦z⟧$ by rational functions in $K_0(z)$ of
  Gauss norm $1$.
- `cartier_ratio_mem_E0K`, `iter_cartier_ratio_mem_E0K` (`prop_induction`): Corollary 5.4,
  analytic-element membership $f(z) / (\Lambda_{p^k} f)(z^{p^k}) \in E_{0, K}$.
- `exists_norm_coeff_eq_norm_amiceK`: discrete-valuation norm attainment on `AmiceK p K` for
  finite extensions $K / \mathbb{Q}_p$.
- `exists_K0Subalgebra_iter_cartier_div_congr` (`prop_rational`): Proposition 5.5, approximating
  $\Lambda_p^{k h}(f(z)) / f(z)$ modulo $\pi^{k h} \mathcal{O}_K⟦z⟧$ by $Q_k \in K_0(z)$ of Gauss
  norm $1$.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology IntermediateField Polynomial PowerSeries Matrix

/-- Ultrametric bound $\lVert x - y \rVert \le \max(\lVert x \rVert, \lVert y \rVert)$. -/
theorem norm_sub_le_max_ultrametric {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans_eq (by rw [norm_neg])

/-! ### 1. Lemma 5.3 (`lemm_ecuacion_nivel_1`) and Corollary 5.4 (`prop_induction`) -/

section CartierRatioE0K

private lemma minor_row_approx_mod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {Hm B₀ S : Matrix (Fin n) (Fin n) (E0K p K)} {m : ℕ} (hm : 1 ≤ m)
    (hrow_Hm : ∀ ν : Fin n, e0kToPS p K (Hm 0 ν) =
      ∑ μ : Fin n, PowerSeries.C ((p : K) ^ (μ : ℕ)) *
        e0kToPS p K (B₀ 0 μ) * e0kToPS p K (S μ ν))
    (hB₀_bd : ∀ (i j : Fin n) (k : ℕ), ‖(e0kToPS p K (B₀ i j)).coeff k‖ ≤ 1)
    (hS_entry : ∀ μ ν : Fin n, ∃ g : (intSubring K)⟦X⟧,
      e0kToPS p K (S μ ν) =
        PowerSeries.expand p (Fact.out : p.Prime).ne_zero
          (PowerSeries.map (intSubring K).subtype g))
    (hS00 : ∃ g₀ : (intSubring K)⟦X⟧, PowerSeries.constantCoeff g₀ = 1 ∧
      e0kToPS p K (S 0 0) =
        PowerSeries.expand p (Fact.out : p.Prime).ne_zero
          (PowerSeries.map (intSubring K).subtype g₀))
    (hS_minor : 2 ≤ m → ∀ {μ ν : Fin n}, 0 < (μ : ℕ) → 0 < (ν : ℕ) →
      ∃ Q : (intSubring K)⟦X⟧,
        e0kToPS p K (S μ 0 * S 0 ν - S 0 0 * S μ ν) =
          ((p : K) ^ (m - 1)) • PowerSeries.map (intSubring K).subtype Q) :
    ∃ gν : Fin n → K⟦X⟧,
      (∀ (ν : Fin n) (k : ℕ), ‖(gν ν).coeff k‖ ≤ 1) ∧
      ∀ ν : Fin n, psModNormLe (‖(p : K)‖ ^ m)
        (e0kToPS p K (Hm 0 0) *
          PowerSeries.expand p (Fact.out : p.Prime).ne_zero (gν ν))
        (e0kToPS p K (Hm 0 ν)) := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hp_norm_nonneg : 0 ≤ ‖(p : K)‖ ^ m := pow_nonneg (norm_nonneg _) m
  have hp_le1 : ‖(p : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K p
  obtain ⟨g₀, hg₀_cc, hg₀_eq⟩ := hS00
  let g₀K : K⟦X⟧ := PowerSeries.map (intSubring K).subtype g₀
  have hg₀K_cc : PowerSeries.constantCoeff g₀K = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg₀_cc, map_one]
  have hg₀K_int : InOneAddZInt K g₀K :=
    (inOneAddZInt_def K g₀K).mpr ⟨hg₀K_cc, fun k ↦ mem_intSubring_iff.mp (g₀.coeff k).2⟩
  let inv_g₀K : K⟦X⟧ := invOneAddZ hg₀K_int.inOneAddZ
  have hinv_g₀K_int : InOneAddZInt K inv_g₀K := inOneAddZInt_invOneAddZ hg₀K_int
  have hS00_inv : e0kToPS p K (S 0 0) * PowerSeries.expand p hp_ne inv_g₀K = 1 := by
    rw [hg₀_eq, ← map_mul (PowerSeries.expand p hp_ne), mul_invOneAddZ, map_one]
  choose gS hgS using fun ν : Fin n ↦ hS_entry 0 ν
  let gν : Fin n → K⟦X⟧ := fun ν ↦
    if (ν : ℕ) = 0 then 1 else PowerSeries.map (intSubring K).subtype (gS ν) * inv_g₀K
  have hgν_bd : ∀ (ν : Fin n) (k : ℕ), ‖(gν ν).coeff k‖ ≤ 1 := fun ν k ↦ by
    dsimp only [gν]; split_ifs
    · rw [PowerSeries.coeff_one]; split_ifs <;> simp
    · rw [PowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (mem_intSubring_iff.mp ((gS ν).coeff ij.1).2)
        (((inOneAddZInt_def K _).mp hinv_g₀K_int).2 ij.2)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hminor_coeff_bd : ∀ {μ ν : Fin n}, 0 < (μ : ℕ) → 0 < (ν : ℕ) → ∀ k : ℕ,
      ‖(e0kToPS p K (S μ 0 * S 0 ν - S 0 0 * S μ ν)).coeff k‖ ≤ ‖(p : K)‖ ^ (m - 1) := by
    intro μ ν hμ hν k
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [Nat.sub_self, pow_zero]
      have hS_bd : ∀ (r c : Fin n) (j : ℕ), ‖(e0kToPS p K (S r c)).coeff j‖ ≤ 1 :=
        fun r c j ↦ by
          obtain ⟨grc, hgrc⟩ := hS_entry r c
          rw [hgrc, PowerSeries.coeff_expand]
          split_ifs
          · exact mem_intSubring_iff.mp (grc.coeff _).2
          · simp
      have hmul_bd : ∀ (r₁ c₁ r₂ c₂ : Fin n) (j : ℕ),
          ‖(e0kToPS p K (S r₁ c₁ * S r₂ c₂)).coeff j‖ ≤ 1 := fun r₁ c₁ r₂ c₂ j ↦ by
        rw [map_mul, PowerSeries.coeff_mul]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab _ ↦ ?_
        rw [norm_mul]
        exact (mul_le_mul (hS_bd r₁ c₁ ab.1) (hS_bd r₂ c₂ ab.2)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [map_sub, map_sub]
      exact (norm_sub_le_max_ultrametric _ _).trans
        (max_le (hmul_bd μ 0 0 ν k) (hmul_bd 0 0 μ ν k))
    · obtain ⟨Q, hQ⟩ := hS_minor hm2 hμ hν
      rw [hQ, PowerSeries.coeff_smul, smul_eq_mul, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (mem_intSubring_iff.mp (Q.coeff k).2)
        (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_one _)
  refine ⟨gν, hgν_bd, fun ν ↦ ?_⟩
  by_cases hν0 : (ν : ℕ) = 0
  · obtain rfl : ν = 0 := Fin.ext hν0
    dsimp only [gν]; simp only [Fin.val_zero, ↓reduceIte, map_one, mul_one]
    exact psModNormLe_refl hp_norm_nonneg _
  · have hν_pos : 0 < (ν : ℕ) := Nat.pos_of_ne_zero hν0
    have hexp_gν : PowerSeries.expand p hp_ne (gν ν) =
        e0kToPS p K (S 0 ν) * PowerSeries.expand p hp_ne inv_g₀K := by
      dsimp only [gν]
      rw [ite_eq_right_iff.mpr fun h ↦ (hν0 h).elim, map_mul, ← hgS ν]
    rw [hexp_gν]
    have hdiff_id : e0kToPS p K (Hm 0 0) *
          (e0kToPS p K (S 0 ν) * PowerSeries.expand p hp_ne inv_g₀K) -
        e0kToPS p K (Hm 0 ν) =
        (∑ μ ∈ Finset.univ.erase (0 : Fin n),
          PowerSeries.C ((p : K) ^ (μ : ℕ)) * e0kToPS p K (B₀ 0 μ) *
            e0kToPS p K (S μ 0 * S 0 ν - S 0 0 * S μ ν)) *
          PowerSeries.expand p hp_ne inv_g₀K := by
      have h1 : e0kToPS p K (Hm 0 ν) =
          e0kToPS p K (Hm 0 ν) *
            (e0kToPS p K (S 0 0) * PowerSeries.expand p hp_ne inv_g₀K) := by
        rw [hS00_inv, mul_one]
      conv_lhs => rhs; rw [h1]
      rw [← mul_assoc (e0kToPS p K (Hm 0 0)), ← mul_assoc (e0kToPS p K (Hm 0 ν)), ← sub_mul]
      congr 1
      rw [hrow_Hm 0, hrow_Hm ν, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
      have h0_zero : PowerSeries.C ((p : K) ^ (0 : ℕ)) * e0kToPS p K (B₀ 0 0) *
            e0kToPS p K (S 0 0) * e0kToPS p K (S 0 ν) -
          PowerSeries.C ((p : K) ^ (0 : ℕ)) * e0kToPS p K (B₀ 0 0) *
            e0kToPS p K (S 0 ν) * e0kToPS p K (S 0 0) = 0 := by ring
      simp only [Fin.val_zero] at h0_zero ⊢
      rw [h0_zero, zero_add]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [map_sub, map_mul, map_mul]; ring
    refine (psModNormLe_iff _ _ _).mpr fun k ↦ ?_
    rw [hdiff_id, PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp_norm_nonneg fun ij _ ↦ ?_
    rw [norm_mul]
    have hinv_exp_bd : ‖(PowerSeries.expand p hp_ne inv_g₀K).coeff ij.2‖ ≤ 1 :=
      ((inOneAddZInt_def K _).mp (hinv_g₀K_int.expand p hp_ne)).2 ij.2
    have hsum_bd : ‖(∑ μ ∈ Finset.univ.erase (0 : Fin n),
        PowerSeries.C ((p : K) ^ (μ : ℕ)) * e0kToPS p K (B₀ 0 μ) *
          e0kToPS p K (S μ 0 * S 0 ν - S 0 0 * S μ ν)).coeff ij.1‖ ≤ ‖(p : K)‖ ^ m := by
      rw [map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp_norm_nonneg fun μ hμ ↦ ?_
      have hμ_pos : 0 < (μ : ℕ) :=
        Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase hμ) (Fin.ext h)
      rw [mul_assoc, PowerSeries.coeff_C_mul, norm_mul, norm_pow, PowerSeries.coeff_mul]
      have hBQ : ‖∑ ab ∈ Finset.antidiagonal ij.1, (e0kToPS p K (B₀ 0 μ)).coeff ab.1 *
          (e0kToPS p K (S μ 0 * S 0 ν - S 0 0 * S μ ν)).coeff ab.2‖ ≤
          ‖(p : K)‖ ^ (m - 1) := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (pow_nonneg (norm_nonneg _) _) fun ab _ ↦ ?_
        rw [norm_mul]
        exact (mul_le_mul (hB₀_bd 0 μ ab.1) (hminor_coeff_bd hμ_pos hν_pos ab.2)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hpμ_le : ‖(p : K)‖ ^ (μ : ℕ) ≤ ‖(p : K)‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg (p : K)) hp_le1 hμ_pos
      calc ‖(p : K)‖ ^ (μ : ℕ) * _
          ≤ ‖(p : K)‖ * ‖(p : K)‖ ^ (m - 1) :=
            mul_le_mul hpμ_le hBQ (norm_nonneg _) (norm_nonneg _)
        _ = ‖(p : K)‖ ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    exact (mul_le_mul hsum_bd hinv_exp_bd (norm_nonneg _) hp_norm_nonneg).trans_eq (mul_one _)

private lemma exists_series_d_cartier_mod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {Hm : Matrix (Fin n) (Fin n) (E0K p K)} {f : K⟦X⟧} (hf_int : InOneAddZInt K f)
    {m : ℕ} (hm : 1 ≤ m)
    (hf_eq : f = ∑ ν : Fin n, e0kToPS p K (Hm 0 ν) *
      PowerSeries.expand (p ^ m) (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
        ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f)))
    {gν : Fin n → K⟦X⟧}
    (hmod_ν : ∀ ν : Fin n, psModNormLe (‖(p : K)‖ ^ m)
      (e0kToPS p K (Hm 0 0) * PowerSeries.expand p (Fact.out : p.Prime).ne_zero (gν ν))
      (e0kToPS p K (Hm 0 ν))) :
    ∃ d : K⟦X⟧, psModNormLe (‖(p : K)‖ ^ m)
      (e0kToPS p K (Hm 0 0) * PowerSeries.expand p (Fact.out : p.Prime).ne_zero d) f := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpm : p ^ m ≠ 0 := pow_ne_zero m hp_ne
  have hp_norm_nonneg : 0 ≤ ‖(p : K)‖ ^ m := pow_nonneg (norm_nonneg _) m
  have hjet_bd : ∀ (ν : Fin n) (k : ℕ),
      ‖((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f)).coeff k‖ ≤ 1 :=
    fun ν k ↦ by
      have hc_int := hf_int.cartier (p ^ m)
      have hstep : ∀ (r : ℕ) (j : ℕ),
          ‖((psEulerDeriv K)^[r] (PowerSeries.cartier K (p ^ m) 0 f)).coeff j‖ ≤ 1 := by
        intro r; induction r with
        | zero => exact ((inOneAddZInt_def K _).mp hc_int).2
        | succ r ih =>
          intro j; rw [Function.iterate_succ_apply', coeff_psEulerDeriv, norm_mul]
          exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K j) (ih j)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact hstep (ν : ℕ) k
  have hpm_prev : p ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hp_ne
  let yν : Fin n → K⟦X⟧ := fun ν ↦
    PowerSeries.expand (p ^ (m - 1)) hpm_prev
      ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f))
  have hyν_exp : ∀ ν : Fin n, PowerSeries.expand p hp_ne (yν ν) =
      PowerSeries.expand (p ^ m) hpm
        ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f)) := fun ν ↦ by
    ext k; simp only [yν, PowerSeries.coeff_expand]
    have hm_eq : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    by_cases hpk : p ∣ k
    · obtain ⟨q₁, rfl⟩ := hpk
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₁, rfl⟩).elim, Nat.mul_div_cancel_left q₁ hp.pos]
      by_cases hqd : p ^ (m - 1) ∣ q₁
      · obtain ⟨q₂, rfl⟩ := hqd
        have hmd : p ^ m ∣ p * (p ^ (m - 1) * q₂) := ⟨q₂, by rw [hm_eq]; ring⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₂, rfl⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hmd).elim,
          Nat.mul_div_cancel_left q₂ (pow_pos hp.pos (m - 1)),
          show p * (p ^ (m - 1) * q₂) = p ^ m * q₂ by rw [hm_eq]; ring,
          Nat.mul_div_cancel_left q₂ (pow_pos hp.pos m)]
      · have hnmd : ¬ p ^ m ∣ p * q₁ := fun ⟨q₂, hq₂⟩ ↦
          hqd ⟨q₂, Nat.eq_of_mul_eq_mul_left hp.pos (hq₂.trans (by rw [hm_eq]; ring))⟩
        simp [hqd, hnmd]
    · have hnmd : ¬ p ^ m ∣ k := fun ⟨q, hq⟩ ↦
        hpk ⟨p ^ (m - 1) * q, hq.trans (by rw [hm_eq]; ring)⟩
      simp [hpk, hnmd]
  let d : K⟦X⟧ := ∑ ν : Fin n, gν ν * yν ν
  refine ⟨d, (psModNormLe_iff _ _ _).mpr fun k ↦ ?_⟩
  have hexp_d : e0kToPS p K (Hm 0 0) * PowerSeries.expand p hp_ne d =
      ∑ ν : Fin n, (e0kToPS p K (Hm 0 0) * PowerSeries.expand p hp_ne (gν ν)) *
        PowerSeries.expand (p ^ m) hpm
          ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f)) := by
    dsimp only [d]; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_mul, hyν_exp, mul_assoc]
  have hsub_eq : e0kToPS p K (Hm 0 0) * PowerSeries.expand p hp_ne d - f =
      ∑ ν : Fin n, ((e0kToPS p K (Hm 0 0) * PowerSeries.expand p hp_ne (gν ν)) *
          PowerSeries.expand (p ^ m) hpm
            ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f)) -
        e0kToPS p K (Hm 0 ν) *
          PowerSeries.expand (p ^ m) hpm
            ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f))) := by
    rw [Finset.sum_sub_distrib]; exact congrArg₂ (· - ·) hexp_d hf_eq
  rw [hsub_eq, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp_norm_nonneg fun ν _ ↦ ?_
  have hy_exp_bd : ∀ j : ℕ, ‖(PowerSeries.expand (p ^ m) hpm
      ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f))).coeff j‖ ≤ 1 :=
    fun j ↦ by rw [PowerSeries.coeff_expand]; split_ifs <;> [exact hjet_bd ν _; simp]
  exact (psModNormLe_iff _ _ _).mp (psModNormLe_mul_right hp_norm_nonneg (hmod_ν ν) hy_exp_bd) k

private lemma exists_E0K_cartier_mod_pow (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {f : K⟦X⟧}
    (hf0 : InOneAddZ K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ W : E0K p K, ‖(W : EK p K)‖ = 1 ∧
      psModNormLe (‖(p : K)‖ ^ m)
        (e0kToPS p K W *
          PowerSeries.expand p (Fact.out : p.Prime).ne_zero (PowerSeries.cartier K p 0 f)) f := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hp_norm_nonneg : 0 ≤ ‖(p : K)‖ ^ m := pow_nonneg (norm_nonneg _) m
  have hf_int : InOneAddZInt K f := inOneAddZInt_of_memMK p K ha_mom hA hf0 hf
  obtain ⟨Hm, hHm_def⟩ : ∃ Hm, Hm = compPassageE0K p a m := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀_def⟩ :
      ∃ B₀ : Matrix (Fin n) (Fin n) (E0K p K), B₀ = levelGaugeE0K p a 0 := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S, S = minorProdE0K p a m := ⟨_, rfl⟩
  obtain ⟨hHm_norm, hHm_eval, -, hf_sum⟩ := compPassageE0K_props p K ha_mom hA m
  rw [← hHm_def] at hHm_norm hHm_eval hf_sum
  have hB₀_norm : matNorm (B₀.map Subtype.val) = 1 := by
    rw [hB₀_def]; exact (levelGaugeE0K_props p K ha_mom hA 0).1
  have hB₀_bd : ∀ (i j : Fin n) (k : ℕ), ‖(e0kToPS p K (B₀ i j)).coeff k‖ ≤ 1 :=
    fun i j ↦ (norm_e0k_le_one_iff p K _).mp ((norm_entry_le_matNorm _ i j).trans hB₀_norm.le)
  have hS_props := minorProdE0K_props p K ha_mom hA m
  rw [← hS_def] at hS_props
  obtain ⟨-, -, -, hS_entry, hS00, hS_minor⟩ := hS_props
  have hHm_mat : Hm = B₀ * (powDiag (p : K) n).map (algebraMap K (E0K p K)) * S := by
    rw [hHm_def, hB₀_def, hS_def]; exact compPassageE0K_eq_mul_minorProdE0K p ha_mom hA hm
  have hrow_Hm : ∀ ν : Fin n, e0kToPS p K (Hm 0 ν) =
      ∑ μ : Fin n, PowerSeries.C ((p : K) ^ (μ : ℕ)) *
        e0kToPS p K (B₀ 0 μ) * e0kToPS p K (S μ ν) := fun ν ↦ by
    have heq := congr_fun (congr_fun hHm_mat 0) ν
    rw [heq, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hC : algebraMap K K⟦X⟧ ((p : K) ^ (μ : ℕ)) = PowerSeries.C ((p : K) ^ (μ : ℕ)) :=
      PowerSeries.ext fun k ↦ by rcases k with _ | k <;> simp
    rw [map_mul, mul_powDiag_map (algebraMap K (E0K p K)), map_mul, AlgHom.commutes, hC,
      mul_comm (e0kToPS p K (B₀ 0 μ))]
  obtain ⟨gν, -, hmod_ν⟩ := minor_row_approx_mod p K hm hrow_Hm hB₀_bd hS_entry hS00 hS_minor
  obtain ⟨d, hd_mod⟩ := exists_series_d_cartier_mod p K hf_int hm (hf_sum f hf0 hf) hmod_ν
  let h00 : E0K p K := Hm 0 0
  have hh00_cc : PowerSeries.constantCoeff (e0kToPS p K h00) = 1 := by
    have hc := congr_fun (congr_fun hHm_eval 0) 0
    rwa [matEvalZero_apply, Matrix.map_apply, powDiag_apply,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Fin.val_zero, pow_zero] at hc
  have hh00_le : ‖(h00 : EK p K)‖ ≤ 1 := (norm_entry_le_matNorm _ 0 0).trans hHm_norm
  have hh00_norm : ‖(h00 : EK p K)‖ = 1 :=
    (inv_mem_E0K_of_norm_constantCoeff_eq_one p hh00_le (by rw [hh00_cc, norm_one])).2.1
  let ech00 : E0K p K := e0kExpand p K p hp_ne (e0kCartier p h00)
  have hech00_le : ‖(ech00 : EK p K)‖ ≤ 1 := by
    dsimp only [ech00]; rw [coe_e0kExpand, AnalyticElement.norm_expand, norm_e0k_le_one_iff]
    intro k; rw [e0kToPS_e0kCartier, PowerSeries.coeff_cartier]
    exact (norm_e0k_le_one_iff p K h00).mp hh00_le _
  have hech00_cc : PowerSeries.constantCoeff (e0kToPS p K ech00) = 1 := by
    dsimp only [ech00]; rw [e0kToPS_e0kExpand, PowerSeries.constantCoeff_expand,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, e0kToPS_e0kCartier,
      PowerSeries.coeff_cartier, mul_zero, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hh00_cc]
  have hech00_inv_props := inv_mem_E0K_of_norm_constantCoeff_eq_one p hech00_le
    (by rw [hech00_cc, norm_one])
  let ech00_inv : E0K p K := ⟨(ech00 : EK p K)⁻¹, hech00_inv_props.2.2⟩
  have hech00_mul : ech00_inv * ech00 = 1 := Subtype.ext (inv_mul_cancel₀ hech00_inv_props.1)
  let W : E0K p K := h00 * ech00_inv
  have hW_norm : ‖(W : EK p K)‖ = 1 := by
    change ‖(h00 : EK p K) * (ech00 : EK p K)⁻¹‖ = 1
    rw [norm_mul, hh00_norm, norm_inv, hech00_inv_props.2.1, inv_one, mul_one]
  have hW_bd : ∀ k : ℕ, ‖(e0kToPS p K W).coeff k‖ ≤ 1 :=
    (norm_e0k_le_one_iff p K W).mp hW_norm.le
  have hcart_mod := psModNormLe_cartier p hd_mod
  rw [cartier_mul_expand hp_ne, ← e0kToPS_e0kCartier] at hcart_mod
  have hexp_mod := psModNormLe_expand p hp_ne hp_norm_nonneg hcart_mod
  rw [map_mul, ← e0kToPS_e0kExpand] at hexp_mod
  have hmul_W := psModNormLe_mul_left hp_norm_nonneg hW_bd hexp_mod
  have hW_cancel : e0kToPS p K W * (e0kToPS p K ech00 * PowerSeries.expand p hp_ne d) =
      e0kToPS p K h00 * PowerSeries.expand p hp_ne d := by
    dsimp only [W, ech00]
    rw [map_mul, mul_assoc (e0kToPS p K h00), ← mul_assoc (e0kToPS p K ech00_inv),
      ← map_mul, hech00_mul, map_one, one_mul]
  rw [hW_cancel] at hmul_W
  exact ⟨W, hW_norm, psModNormLe_trans (psModNormLe_symm hmul_W) hd_mod⟩

/-- **Lemma 5** (`lemm_ecuacion_nivel_1`, `arXiv:2502.00768v3`, lines 1227–1319):
for any uniformizer $\pi$ of $\mathcal{O}_K$, MOM tuple $a \in (E_{0, K})^n$ with
$\mathrm{eulerCompanion}(a) \in \mathcal{M}_K$, solution $f \in 1 + z K⟦z⟧$ of $a$, and integer
$m > 0$, there exists $D_m \in K_0(z)$ of Gauss norm $1$ such that
$D_m(z) (\Lambda_p f)(z^p) \equiv f(z) \pmod{\pi^m \mathcal{O}_K⟦z⟧}$. -/
theorem exists_K0Subalgebra_cartier_congr (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {π : K} (hπ : IsUniformizer π)
    {n : ℕ} [NeZero n] {a : Fin n → E0K p K}
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {f : K⟦X⟧}
    (hf0 : InOneAddZ K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0)
    {m : ℕ} (hm : 0 < m) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    ∃ (D : RatFunc K) (hD : D ∈ K0Subalgebra p K),
      ‖AnalyticElement.ofRatFunc D‖ = 1 ∧
      ∀ k : ℕ, ∃ c ∈ intSubring K,
        PowerSeries.coeff k
          (e0kToPS p K ⟨AnalyticElement.ofRatFunc D, ofRatFunc_mem_E0K p hD⟩ *
              PowerSeries.expand p hp_ne (PowerSeries.cartier K p 0 f) - f) =
          π ^ m * c := by
  dsimp only
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨W, hW_norm, hW_mod⟩ := exists_E0K_cartier_mod_pow p K ha_mom hA hf0 hf hm
  obtain ⟨D, hD, hD_norm, hD_congr⟩ := exists_K0Subalgebra_norm_one_congr p hπ hm hW_norm
  have hf_int : InOneAddZInt K f := inOneAddZInt_of_memMK p K ha_mom hA hf0 hf
  have hcf_bd : ∀ k : ℕ,
      ‖(PowerSeries.expand p hp_ne (PowerSeries.cartier K p 0 f)).coeff k‖ ≤ 1 :=
    ((inOneAddZInt_def K _).mp ((hf_int.cartier p).expand p hp_ne)).2
  have hDW_mod : psModNormLe (‖π‖ ^ m)
      (e0kToPS p K ⟨AnalyticElement.ofRatFunc D, ofRatFunc_mem_E0K p hD⟩) (e0kToPS p K W) :=
    psModNormLe_symm ((psModNormLe_iff _ _ _).mpr fun k ↦
      (hπ.exists_mem_intSubring_mul_iff m _).mp (hD_congr k))
  have hW_π : psModNormLe (‖π‖ ^ m)
      (e0kToPS p K W * PowerSeries.expand p hp_ne (PowerSeries.cartier K p 0 f)) f :=
    psModNormLe_mono (pow_le_pow_left₀ (norm_nonneg _) hπ.norm_natCast_prime_le m) hW_mod
  have htot := psModNormLe_trans
    (psModNormLe_mul_right (pow_nonneg hπ.norm_pos.le m) hDW_mod hcf_bd) hW_π
  exact ⟨D, hD, hD_norm,
    fun k ↦ (hπ.exists_mem_intSubring_mul_iff m _).mpr ((psModNormLe_iff _ _ _).mp htot k)⟩

/-- Level-$1$ analytic-element ratio: $f(z) / (\Lambda_p f)(z^p) \in E_{0, K}$. -/
theorem cartier_ratio_mem_E0K (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {f : K⟦X⟧}
    (hf0 : InOneAddZ K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    let g_exp := PowerSeries.expand p hp_ne (PowerSeries.cartier K p 0 f)
    have hg0 : InOneAddZ K g_exp := by
      rw [inOneAddZ_def, PowerSeries.constantCoeff_expand,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier, mul_zero,
        add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (inOneAddZ_def K f).mp hf0
    f * invOneAddZ hg0 ∈ Set.range (e0kToPS p K) := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hg0 : InOneAddZ K (PowerSeries.expand p hp_ne (PowerSeries.cartier K p 0 f)) := by
    rw [inOneAddZ_def, PowerSeries.constantCoeff_expand,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier, mul_zero,
      add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (inOneAddZ_def K f).mp hf0
  have hp_norm_lt : ‖(p : K)‖ < 1 := by
    have h1 : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap' K]; exact Padic.norm_p
    rw [h1]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hf_int : InOneAddZInt K f := inOneAddZInt_of_memMK p K ha_mom hA hf0 hf
  have hinv_bd : ∀ k : ℕ, ‖(invOneAddZ hg0).coeff k‖ ≤ 1 :=
    ((inOneAddZInt_def K _).mp (inOneAddZInt_invOneAddZ ((hf_int.cartier p).expand p hp_ne))).2
  choose W hW using fun m : {m : ℕ // 1 ≤ m} ↦
    exists_E0K_cartier_mod_pow p K ha_mom hA hf0 hf m.2
  let W_seq : ℕ → E0K p K := fun m ↦ if h : 1 ≤ m then W ⟨m, h⟩ else 1
  obtain ⟨R, hR, -⟩ := exists_E0K_of_forall_coeff_sub_le_pow K (norm_nonneg (p : K)) hp_norm_lt
    (W := W_seq) fun m hm ↦ by
      have hWm : W_seq m = W ⟨m, hm⟩ := by simp only [W_seq, hm, ↓reduceDIte]
      rw [hWm]
      have hmul := psModNormLe_mul_right (pow_nonneg (norm_nonneg (p : K)) m)
        (hW ⟨m, hm⟩).2 hinv_bd
      rwa [mul_assoc, mul_invOneAddZ hg0, mul_one] at hmul
  exact ⟨R, hR⟩

private lemma iter_cartier_ratio_step_ps {R : Type*} [CommRing R] {p m : ℕ} (hp : p.Prime)
    {f Rm_ps Sm_ps gm_exp gm1_in gm1_exp : R⟦X⟧}
    (hgm_def : gm_exp =
      PowerSeries.expand (p ^ m) (pow_ne_zero m hp.ne_zero) (PowerSeries.cartier R (p ^ m) 0 f))
    (hgm1_in_def : gm1_in = PowerSeries.expand p hp.ne_zero
      (PowerSeries.cartier R p 0 (PowerSeries.cartier R (p ^ m) 0 f)))
    (hgm1_def : gm1_exp = PowerSeries.expand (p ^ (m + 1)) (pow_ne_zero (m + 1) hp.ne_zero)
      (PowerSeries.cartier R (p ^ (m + 1)) 0 f))
    (hgm0 : InOneAddZ R gm_exp) (hgm1_in0 : InOneAddZ R gm1_in) (hgm1_0 : InOneAddZ R gm1_exp)
    (hRm : Rm_ps = f * invOneAddZ hgm0)
    (hSm : Sm_ps = PowerSeries.cartier R (p ^ m) 0 f * invOneAddZ hgm1_in0) :
    Rm_ps * PowerSeries.expand (p ^ m) (pow_ne_zero m hp.ne_zero) Sm_ps =
      f * invOneAddZ hgm1_0 := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hp_ne
  have hpm1_ne : p ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hp_ne
  have h1 : Rm_ps * gm_exp = f := by rw [hRm, mul_assoc, invOneAddZ_mul, mul_one]
  have h2 : Sm_ps * gm1_in = PowerSeries.cartier R (p ^ m) 0 f := by
    rw [hSm, mul_assoc, invOneAddZ_mul, mul_one]
  have hgm_eq : PowerSeries.expand (p ^ m) hpm_ne gm1_in = gm1_exp := by
    rw [hgm1_in_def, hgm1_def]
    have hcart_comp : PowerSeries.cartier R p 0 (PowerSeries.cartier R (p ^ m) 0 f) =
        PowerSeries.cartier R (p ^ (m + 1)) 0 f := by
      ext d; simp [PowerSeries.coeff_cartier, pow_succ, mul_assoc]
    rw [hcart_comp]
    ext d; simp only [PowerSeries.coeff_expand]
    by_cases hd1 : p ^ m ∣ d
    · obtain ⟨q₁, rfl⟩ := hd1
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₁, rfl⟩).elim,
        Nat.mul_div_cancel_left q₁ (pow_pos hp.pos m)]
      by_cases hd2 : p ∣ q₁
      · obtain ⟨q₂, rfl⟩ := hd2
        have h12 : p ^ (m + 1) ∣ p ^ m * (p * q₂) := ⟨q₂, by rw [pow_succ]; ring⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₂, rfl⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h12).elim, Nat.mul_div_cancel_left q₂ hp.pos,
          show p ^ m * (p * q₂) = p ^ (m + 1) * q₂ by rw [pow_succ]; ring,
          Nat.mul_div_cancel_left q₂ (pow_pos hp.pos (m + 1))]
      · have hn12 : ¬ p ^ (m + 1) ∣ p ^ m * q₁ := fun ⟨q₂, hq₂⟩ ↦
          hd2 ⟨q₂, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m)
            (hq₂.trans (by rw [pow_succ]; ring))⟩
        simp [hd2, hn12]
    · have hn12 : ¬ p ^ (m + 1) ∣ d := fun ⟨q, hq⟩ ↦
        hd1 ⟨p * q, hq.trans (by rw [pow_succ]; ring)⟩
      simp [hd1, hn12]
  have h3 : PowerSeries.expand (p ^ m) hpm_ne Sm_ps * gm1_exp = gm_exp := by
    have hexp := congrArg (PowerSeries.expand (p ^ m) hpm_ne) h2
    rwa [map_mul, hgm_eq, ← hgm_def] at hexp
  calc Rm_ps * PowerSeries.expand (p ^ m) hpm_ne Sm_ps
      = (Rm_ps * PowerSeries.expand (p ^ m) hpm_ne Sm_ps) *
          (gm1_exp * invOneAddZ hgm1_0) := by rw [mul_invOneAddZ, mul_one]
    _ = (Rm_ps * (PowerSeries.expand (p ^ m) hpm_ne Sm_ps * gm1_exp)) *
          invOneAddZ hgm1_0 := by ring
    _ = f * invOneAddZ hgm1_0 := by rw [h3, h1]

/-- **Corollary 2** (`prop_induction`, `arXiv:2502.00768v3`, lines 1321–1336):
for all $k \ge 1$, the ratio $f(z) / (\Lambda_{p^k} f)(z^{p^k})$ belongs to $E_{0, K}$. -/
theorem iter_cartier_ratio_mem_E0K (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {f : K⟦X⟧}
    (hf0 : InOneAddZ K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0)
    {k : ℕ} (_ : 1 ≤ k) :
    let hpk_ne : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
    let gk_exp := PowerSeries.expand (p ^ k) hpk_ne (PowerSeries.cartier K (p ^ k) 0 f)
    have hgk0 : InOneAddZ K gk_exp := by
      rw [inOneAddZ_def, PowerSeries.constantCoeff_expand,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier, mul_zero,
        add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (inOneAddZ_def K f).mp hf0
    f * invOneAddZ hgk0 ∈ Set.range (e0kToPS p K) := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  suffices hall : ∀ m : ℕ,
      let hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hp_ne
      let gm_exp := PowerSeries.expand (p ^ m) hpm_ne (PowerSeries.cartier K (p ^ m) 0 f)
      have hgm0 : InOneAddZ K gm_exp := by
        rw [inOneAddZ_def, PowerSeries.constantCoeff_expand,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier, mul_zero,
          add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact (inOneAddZ_def K f).mp hf0
      f * invOneAddZ hgm0 ∈ Set.range (e0kToPS p K) by exact hall k
  intro m
  induction m with
  | zero =>
    dsimp only
    refine ⟨1, ?_⟩
    have hg0_eq : PowerSeries.expand (p ^ 0) (pow_ne_zero 0 hp_ne)
        (PowerSeries.cartier K (p ^ 0) 0 f) = f := by
      have hexp1 : ∀ g : K⟦X⟧, PowerSeries.expand 1 one_ne_zero g = g := fun g ↦ by
        rw [PowerSeries.expand_one, AlgHom.id_apply]
      have hcart1 : PowerSeries.cartier K 1 0 f = f :=
        PowerSeries.ext fun d ↦ by rw [PowerSeries.coeff_cartier, one_mul, add_zero]
      simp only [pow_zero]; rw [hcart1, hexp1]
    conv_rhs => lhs; rw [← hg0_eq]
    rw [mul_invOneAddZ, map_one]
  | succ m ih =>
    dsimp only at ih ⊢; obtain ⟨Rm, hRm⟩ := ih
    let am := (frobAntecedentE0K p)^[m] a; let fm := PowerSeries.cartier K (p ^ m) 0 f
    have hfm0 : InOneAddZ K fm := by
      rw [inOneAddZ_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_cartier, mul_zero, add_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (inOneAddZ_def K f).mp hf0
    have step_m : IsMomAtZero (fun j ↦ e0kToPS p K (am j)) ∧
        MemMK p K ((eulerCompanion am).map Subtype.val) ∧
        eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (am j)) fm = 0 := by
      rcases m with _ | m'
      · have hcart1 : fm = f := PowerSeries.ext fun d ↦ by
          dsimp only [fm]; rw [pow_zero, PowerSeries.coeff_cartier, one_mul, add_zero]
        exact ⟨ha_mom, hA, hcart1 ▸ hf⟩
      · have hit := iterFrobAntecedent_props p K ha_mom hA (Nat.succ_le_succ (Nat.zero_le m'))
        exact ⟨hit.1, hit.2.2.2.1, hit.2.1 f hf0 hf⟩
    obtain ⟨S_m, hS_m⟩ := cartier_ratio_mem_E0K p K step_m.1 step_m.2.1 hfm0 step_m.2.2
    have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hp_ne
    refine ⟨Rm * e0kExpand p K (p ^ m) hpm_ne S_m, ?_⟩
    rw [map_mul, e0kToPS_e0kExpand]
    exact iter_cartier_ratio_step_ps hp rfl rfl rfl _ _ _ hRm hS_m

end CartierRatioE0K

/-! ### 2. Proposition 5.5 (`prop_rational`) -/

section RationalCartierCongruence

/-- Over a finite extension $K / \mathbb{Q}_p$, every nonzero element $g \in \mathcal{A}_K$ of the
Amice ring attains its Gauss norm at some integer index $m_0 \in \mathbb{Z}$. -/
theorem exists_norm_coeff_eq_norm_amiceK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K]
    {g : AmiceK p K} (hg : g ≠ 0) : ∃ m₀ : ℤ, ‖g.coeff m₀‖ = ‖g‖ := by
  classical
  obtain ⟨π, hπ⟩ := exists_isUniformizer p K
  have hπ_pos : 0 < ‖π‖ := hπ.norm_pos
  have hπ_lt : ‖π‖ < 1 := hπ.norm_lt_one
  have hex_zpow : ∀ {x : K}, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ‖π‖ ^ z := fun {x} hx ↦ by
    by_cases hx1 : ‖x‖ ≤ 1
    · obtain ⟨r, u, hu_norm, rfl⟩ := hπ.exists_eq_pow_mul_of_norm_le_one hx hx1
      exact ⟨r, by rw [norm_mul, norm_pow, hu_norm, mul_one, zpow_natCast]⟩
    · have hinv_le : ‖x⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp hx1).le
      obtain ⟨r, u, hu_norm, hxinv⟩ :=
        hπ.exists_eq_pow_mul_of_norm_le_one (inv_ne_zero hx) hinv_le
      refine ⟨-(r : ℤ), ?_⟩
      have h1 := congrArg norm hxinv
      rw [norm_inv, norm_mul, norm_pow, hu_norm, mul_one] at h1
      rw [zpow_neg, zpow_natCast, ← h1, inv_inv]
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℤ, g.coeff n ≠ 0 := by
    by_contra! hall; exact hg (AmiceRing.ext hall)
  obtain ⟨z₁, hz₁⟩ := hex_zpow hn₁
  have hbdd : ∃ B : ℤ, ∀ z : ℤ, (∃ n : ℤ, ‖g.coeff n‖ = ‖π‖ ^ z) → B ≤ z := by
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hg_pos) hπ_lt
    refine ⟨-(k : ℤ), fun z ⟨n, hn⟩ ↦ ?_⟩
    by_contra! hlt
    have hle_norm : ‖π‖ ^ z ≤ ‖g‖ := hn ▸ AmiceRing.norm_coeff_le_norm g n
    have hkz : k ≤ (-z).toNat := by omega
    have h1 : ‖π‖ ^ (-z).toNat ≤ ‖π‖ ^ k := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le hkz
    have h2 : ‖π‖ ^ (-z).toNat < ‖g‖⁻¹ := h1.trans_lt hk
    have h3 : ‖π‖ ^ (-z).toNat * ‖π‖ ^ z = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hπ_pos.ne',
        show ((-z).toNat : ℤ) + z = 0 by omega, zpow_zero]
    have h4 : ‖π‖ ^ (-z).toNat * ‖π‖ ^ z < 1 := calc
      ‖π‖ ^ (-z).toNat * ‖π‖ ^ z ≤ ‖π‖ ^ (-z).toNat * ‖g‖ :=
        mul_le_mul_of_nonneg_left hle_norm (pow_nonneg hπ_pos.le _)
      _ < ‖g‖⁻¹ * ‖g‖ := mul_lt_mul_of_pos_right h2 hg_pos
      _ = 1 := inv_mul_cancel₀ hg_pos.ne'
    exact lt_irrefl (1 : ℝ) (h3 ▸ h4)
  obtain ⟨z₀, ⟨m₀, hm₀⟩, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨z₁, n₁, hz₁⟩
  refine ⟨m₀, le_antisymm (AmiceRing.norm_coeff_le_norm g m₀) ?_⟩
  refine AmiceRing.norm_le_iff.mpr fun n ↦ ?_
  by_cases hcn : g.coeff n = 0
  · rw [hcn, norm_zero, hm₀]; exact zpow_nonneg hπ_pos.le z₀
  · obtain ⟨zn, hzn⟩ := hex_zpow hcn
    have hz_le : z₀ ≤ zn := hmin zn ⟨n, hzn⟩
    rw [hm₀, hzn]
    calc ‖π‖ ^ zn
        = ‖π‖ ^ z₀ * ‖π‖ ^ (zn - z₀).toNat := by
            rw [← zpow_natCast, show ((zn - z₀).toNat : ℤ) = zn - z₀ by omega,
              ← zpow_add₀ hπ_pos.ne', add_sub_cancel]
      _ ≤ ‖π‖ ^ z₀ * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ hπ_pos.le hπ_lt.le) (zpow_nonneg hπ_pos.le z₀)
      _ = ‖π‖ ^ z₀ := mul_one _

private lemma ep_inv_ode_and_genericDisc (p : ℕ) [Fact p.Prime] {n : ℕ}
    {A_Ep B_Ep : Matrix (Fin n) (Fin n) (Ep p)}
    {H : (Matrix (Fin n) (Fin n) (Ep p))ˣ}
    (hH_ode : (H : Matrix (Fin n) (Fin n) (Ep p)).map AnalyticElement.eulerDeriv =
      A_Ep * (H : Matrix (Fin n) (Fin n) (Ep p)) -
        (H : Matrix (Fin n) (Fin n) (Ep p)) * B_Ep)
    (hsolA : AnalyticElement.HasGenericDiscSolution A_Ep) :
    (↑H⁻¹ : Matrix (Fin n) (Fin n) (Ep p)).map AnalyticElement.eulerDeriv =
      B_Ep * (↑H⁻¹ : Matrix (Fin n) (Fin n) (Ep p)) -
        (↑H⁻¹ : Matrix (Fin n) (Fin n) (Ep p)) * A_Ep ∧
    AnalyticElement.HasGenericDiscSolution B_Ep := by
  let U : Matrix (Fin n) (Fin n) (Ep p) := H
  let V : Matrix (Fin n) (Fin n) (Ep p) := ↑H⁻¹
  have hUV : U * V = 1 := Units.mul_inv H
  have hVU : V * U = 1 := Units.inv_mul H
  have hHinv_ode : V.map AnalyticElement.eulerDeriv = B_Ep * V - V * A_Ep := by
    have hder_mul : (U * V).map AnalyticElement.eulerDeriv =
        U.map AnalyticElement.eulerDeriv * V + U * V.map AnalyticElement.eulerDeriv :=
      Matrix.ext fun i j ↦ by
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
          Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
        rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
    have hder_one : (1 : Matrix (Fin n) (Fin n) (Ep p)).map AnalyticElement.eulerDeriv = 0 :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]; split_ifs <;> simp
    have h1 : (U * V).map AnalyticElement.eulerDeriv = 0 := by rw [hUV, hder_one]
    rw [hder_mul, hH_ode] at h1
    have h2 : U * V.map AnalyticElement.eulerDeriv = (U * B_Ep - A_Ep * U) * V := by
      rw [eq_neg_of_add_eq_zero_right h1, ← neg_mul, neg_sub]
    calc V.map AnalyticElement.eulerDeriv
        = V * (U * V.map AnalyticElement.eulerDeriv) := by rw [← mul_assoc, hVU, one_mul]
      _ = V * ((U * B_Ep - A_Ep * U) * V) := by rw [h2]
      _ = (V * U) * B_Ep * V - V * A_Ep * (U * V) := by simp only [mul_sub, sub_mul, mul_assoc]
      _ = B_Ep * V - V * A_Ep := by rw [hVU, one_mul, hUV, mul_one]
  refine ⟨hHinv_ode, ?_⟩
  obtain ⟨UA, hUA⟩ := (AnalyticElement.hasGenericDiscSolution_iff _).mp hsolA
  let gHom := AnalyticElement.genericDiscHom (L := ℂ_[p])
  let H_disc : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (Ep p) 1))ˣ :=
    Units.map gHom.mapMatrix.toMonoidHom H⁻¹
  refine (AnalyticElement.hasGenericDiscSolution_iff _).mpr ⟨H_disc * UA, ?_⟩
  have hleib : ∀ M N : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (Ep p) 1),
      (M * N).map AnalyticElement.genericDiscEulerDeriv =
        M.map AnalyticElement.genericDiscEulerDeriv * N +
          M * N.map AnalyticElement.genericDiscEulerDeriv := fun M N ↦
    Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
        Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
      rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
  have hHinv_disc :
      (H_disc : Matrix (Fin n) (Fin n) _).map AnalyticElement.genericDiscEulerDeriv =
        B_Ep.map gHom * (H_disc : Matrix (Fin n) (Fin n) _) -
          (H_disc : Matrix (Fin n) (Fin n) _) * A_Ep.map gHom := by
    have hcomm : (V.map gHom).map AnalyticElement.genericDiscEulerDeriv =
        (V.map AnalyticElement.eulerDeriv).map gHom :=
      Matrix.ext fun i j ↦ AnalyticElement.genericDiscEulerDeriv_genericDiscHom _
    change (V.map gHom).map AnalyticElement.genericDiscEulerDeriv = _
    rw [hcomm, hHinv_ode, ← gHom.mapMatrix_apply, map_sub, map_mul, map_mul]; rfl
  rw [Units.val_mul, hleib, hHinv_disc, hUA, sub_mul, mul_assoc, mul_assoc, sub_add_cancel]

private lemma isUnit_det_coeff_zero_of_ep_unit_mem_E0p (p : ℕ) [Fact p.Prime] {n : ℕ}
    {H : (Matrix (Fin n) (Fin n) (Ep p))ˣ}
    (hH_mem : ∀ i j : Fin n, H.val i j ∈ E0p p)
    (hHinv_mem : ∀ i j : Fin n, (↑H⁻¹ : Matrix (Fin n) (Fin n) (Ep p)) i j ∈ E0p p) :
    IsUnit (Matrix.of fun i j ↦ (H.val i j).val.coeff 0).det := by
  have hcoeff0_mul : ∀ {f g : Ep p}, f ∈ E0p p → g ∈ E0p p →
      (f * g).val.coeff 0 = f.val.coeff 0 * g.val.coeff 0 := fun {f g} hf hg ↦ by
    change (f.val * g.val).coeff 0 = _
    rw [AmiceRing.coeff_mul, tsum_eq_single 0]
    · rw [sub_zero]
    · intro m hm0
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · rw [← AnalyticElement.toAmice_apply,
          (mem_discAnalyticElement_iff (fun _ ↦ rfl) f).mp hf m hlt, zero_mul]
      · exact (hm0 rfl).elim
      · rw [← AnalyticElement.toAmice_apply g,
          (mem_discAnalyticElement_iff (fun _ ↦ rfl) g).mp hg (0 - m) (by omega), mul_zero]
  have hcoeff0_sum : ∀ (v : Fin n → Ep p),
      (∑ k : Fin n, v k).val.coeff 0 = ∑ k : Fin n, (v k).val.coeff 0 := fun v ↦ by
    classical
    exact Finset.induction_on Finset.univ (by simp)
      (fun x s hx ih ↦ by rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl)
  refine Matrix.isUnit_det_of_right_inverse
    (B := Matrix.of fun i j ↦ ((↑H⁻¹ : Matrix (Fin n) (Fin n) (Ep p)) i j).val.coeff 0) ?_
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrArg (fun f : Ep p ↦ f.val.coeff 0) (congr_fun (congr_fun (Units.mul_inv H) i) j)
  rw [Matrix.mul_apply, hcoeff0_sum] at hij
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hij.trans ?_)
  · rw [Matrix.of_apply, Matrix.of_apply, ← hcoeff0_mul (hH_mem i k) (hHinv_mem k j)]
  · rw [Matrix.one_apply]; split_ifs <;> simp

private lemma exists_E0p_gauge_of_strongFrobeniusIdPeriod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    {n : ℕ} {a : Fin n → E0K p K} {h : ℕ} (hh : 0 < h)
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hstrong : IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
      ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero)))) :
    let hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
    let e0kToE0p : E0K p K → E0p p := fun g ↦
      ⟨ekToEp p K g.1, (ekToEp_mem_E0p_iff p K g.1).mpr g.2⟩
    let A_E0p : Matrix (Fin n) (Fin n) (E0p p) := (eulerCompanion a).map e0kToE0p
    let B_E0p : Matrix (Fin n) (Fin n) (E0p p) :=
      (((p : K) ^ h) • (eulerCompanion a).map (e0kExpand p K (p ^ h) hph_ne)).map e0kToE0p
    ∃ H : (Matrix (Fin n) (Fin n) (Ep p))ˣ,
      (H : Matrix (Fin n) (Fin n) (Ep p)).map AnalyticElement.eulerDeriv =
        A_E0p.map Subtype.val * (H : Matrix (Fin n) (Fin n) (Ep p)) -
          (H : Matrix (Fin n) (Fin n) (Ep p)) * B_E0p.map Subtype.val ∧
      (∀ i j : Fin n, H.val i j ∈ E0p p) ∧
      IsUnit (Matrix.of fun i j ↦ (H.val i j).val.coeff 0).det := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hph_ne : p ^ h ≠ 0 := pow_ne_zero h hp.ne_zero
  obtain ⟨H, hH⟩ := (isDifferentialEquiv_iff _ _ _).mp ((isEpEquivalent_iff p _ _).mp hstrong)
  obtain ⟨A_E0K, hA_def⟩ : ∃ A_E0K, A_E0K = eulerCompanion a := ⟨_, rfl⟩
  obtain ⟨B_E0K, hB_def⟩ :
      ∃ B_E0K, B_E0K = ((p : K) ^ h) • A_E0K.map (e0kExpand p K (p ^ h) hph_ne) := ⟨_, rfl⟩
  let e0kToE0p : E0K p K → E0p p := fun g ↦
    ⟨ekToEp p K g.1, (ekToEp_mem_E0p_iff p K g.1).mpr g.2⟩
  let A_E0p : Matrix (Fin n) (Fin n) (E0p p) := A_E0K.map e0kToE0p
  let B_E0p : Matrix (Fin n) (Fin n) (E0p p) := B_E0K.map e0kToE0p
  have hA_Cp : A_E0p.map Subtype.val =
      (eulerCompanion (fun j ↦ (a j : EK p K))).map (ekToEp p K) :=
    Matrix.ext fun i j ↦ by
      simp only [A_E0p, hA_def, e0kToE0p, Matrix.map_apply, eulerCompanion_apply]
      split_ifs <;> simp
  have hB_Cp : B_E0p.map Subtype.val =
      (((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) hph_ne))).map (ekToEp p K) :=
    Matrix.ext fun i j ↦ by
      simp only [B_E0p, hB_def, hA_def, e0kToE0p, Matrix.map_apply, Matrix.smul_apply,
        eulerCompanion_apply]
      change ekToEp p K (((p : K) ^ h) • _) = ekToEp p K ((p ^ h : EK p K) * _)
      rw [Algebra.smul_def, map_pow, map_natCast]
      congr 2; split_ifs <;> simp [coe_e0kExpand]
  have hH_ode : (H : Matrix (Fin n) (Fin n) (Ep p)).map AnalyticElement.eulerDeriv =
      A_E0p.map Subtype.val * (H : Matrix (Fin n) (Fin n) (Ep p)) -
        (H : Matrix (Fin n) (Fin n) (Ep p)) * B_E0p.map Subtype.val := by
    rwa [hA_Cp, hB_Cp]
  have hsolA : AnalyticElement.HasGenericDiscSolution (A_E0p.map Subtype.val) := by
    have hmemA := memMK_eulerCompanion_of_strongFrobeniusIdPeriod p K hh ha_mom hstrong
    have hsol0 := ((memMK_iff p K _).mp hmemA).2.2
    have hmapA : A_E0p.map Subtype.val =
        ((eulerCompanion a).map Subtype.val).map (analyticToPadicComplex K) :=
      Matrix.ext fun i j ↦ by
        simp only [A_E0p, hA_def, e0kToE0p, Matrix.map_apply]
        exact AnalyticElement.ext <| AmiceRing.ext fun m ↦ by
          rw [← AnalyticElement.toAmice_apply (analyticToPadicComplex K _),
            coeff_toAmice_analyticToPadicComplex, coeff_val_ekToEp, AnalyticElement.toAmice_apply]
          rfl
    rw [hmapA]
    exact (hasGenericDiscSolution_iff_horizon p _).mp hsol0
  obtain ⟨hHinv_ode, hsolB⟩ := ep_inv_ode_and_genericDisc p hH_ode hsolA
  have he0p_c0 : ∀ x : E0K p K,
      (ekToEp p K x.1).val.coeff 0 =
        algebraMap K ℂ_[p] (PowerSeries.constantCoeff (e0kToPS p K x)) := fun x ↦ by
    rw [coeff_val_ekToEp, ← constantCoeff_e0kToPS]; rfl
  have hnilA : (A_E0p.map (fun g ↦ (g : Ep p).val.coeff 0)) ^ n = 0 := by
    have hev : A_E0p.map (fun g ↦ (g : Ep p).val.coeff 0) =
        (matEvalZero (eulerCompanion fun j ↦ e0kToPS p K (a j))).map (algebraMap K ℂ_[p]) :=
      Matrix.ext fun i j ↦ by
        simp only [A_E0p, e0kToE0p, Matrix.map_apply, matEvalZero_apply]
        rw [he0p_c0, hA_def, eulerCompanion_apply, eulerCompanion_apply]
        split_ifs <;> simp
    rw [hev, ← (algebraMap K ℂ_[p]).mapMatrix_apply, ← map_pow,
      matEvalZero_eulerCompanion_pow_eq_zero ha_mom, map_zero]
  have hnilB : (B_E0p.map (fun g ↦ (g : Ep p).val.coeff 0)) ^ n = 0 := by
    have hev : B_E0p.map (fun g ↦ (g : Ep p).val.coeff 0) =
        ((p : ℂ_[p]) ^ h) • (A_E0p.map (fun g ↦ (g : Ep p).val.coeff 0)) :=
      Matrix.ext fun i j ↦ by
        dsimp only [B_E0p, A_E0p, e0kToE0p]
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply,
          Matrix.map_apply, he0p_c0, he0p_c0, hB_def, Matrix.smul_apply, Matrix.map_apply,
          map_smul, PowerSeries.constantCoeff_smul, e0kToPS_e0kExpand,
          PowerSeries.constantCoeff_expand, smul_eq_mul, map_mul, map_pow, map_natCast, smul_eq_mul]
    rw [hev, smul_pow, hnilA, smul_zero]
  have hH_mem := DiscAnalyticElement.mem_of_eulerDeriv_eq_mul_sub_mul_padicComplex p
    A_E0p B_E0p hnilA hnilB hsolA hsolB H.val hH_ode
  have hHinv_mem := DiscAnalyticElement.mem_of_eulerDeriv_eq_mul_sub_mul_padicComplex p
    B_E0p A_E0p hnilB hnilA hsolB hsolA (↑H⁻¹) hHinv_ode
  have hC_det := isUnit_det_coeff_zero_of_ep_unit_mem_E0p p hH_mem hHinv_mem
  dsimp only [A_E0p, B_E0p] at hH_ode
  rw [hA_def, hB_def, hA_def] at hH_ode
  exact ⟨H, hH_ode, hH_mem, hC_det⟩

private lemma descend_E0p_gauge_to_E0K (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] [CompleteSpace K]
    {n : ℕ} {a : Fin n → E0K p K} {h : ℕ}
    {H : (Matrix (Fin n) (Fin n) (Ep p))ˣ}
    (hH_ode : (H : Matrix (Fin n) (Fin n) (Ep p)).map AnalyticElement.eulerDeriv =
      ((eulerCompanion a).map (fun g ↦ (⟨ekToEp p K g.1,
        (ekToEp_mem_E0p_iff p K g.1).mpr g.2⟩ : E0p p))).map Subtype.val *
          (H : Matrix (Fin n) (Fin n) (Ep p)) -
        (H : Matrix (Fin n) (Fin n) (Ep p)) *
          ((((p : K) ^ h) • (eulerCompanion a).map
            (e0kExpand p K (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))).map
            (fun g ↦ (⟨ekToEp p K g.1, (ekToEp_mem_E0p_iff p K g.1).mpr g.2⟩ : E0p p))).map
            Subtype.val)
    (hH_mem : ∀ i j : Fin n, H.val i j ∈ E0p p)
    (hC_det : IsUnit (Matrix.of fun i j ↦ (H.val i j).val.coeff 0).det) :
    let hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
    ∃ H_K : Matrix (Fin n) (Fin n) (E0K p K),
      IsUnit (matEvalZero (H_K.map (e0kToPS p K))).det ∧
      H_K.map (e0kEulerDeriv p K) =
        eulerCompanion a * H_K -
          ((p : K) ^ h) • (H_K * (eulerCompanion a).map (e0kExpand p K (p ^ h) hph_ne)) := by
  dsimp only
  have hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
  let C_Cp : Matrix (Fin n) (Fin n) ℂ_[p] := Matrix.of fun i j ↦ (H.val i j).val.coeff 0
  obtain ⟨φ, -, hCK_det⟩ := exists_continuousLinearMap_isUnit_det_map p K C_Cp hC_det
  obtain ⟨H_K, hHK_entry⟩ : ∃ H_K : Matrix (Fin n) (Fin n) (E0K p K),
      ∀ i j : Fin n, (H_K i j).1 = analyticDescend p K φ (H.val i j) :=
    ⟨Matrix.of fun i j ↦
      ⟨analyticDescend p K φ (H.val i j), analyticDescend_mem_E0K p K φ (hH_mem i j)⟩,
      fun i j ↦ by rw [Matrix.of_apply]⟩
  have hHK_eval : matEvalZero (H_K.map (e0kToPS p K)) = C_Cp.map φ :=
    Matrix.ext fun i j ↦ by
      rw [matEvalZero_apply, Matrix.map_apply, constantCoeff_e0kToPS, hHK_entry,
        coeff_val_analyticDescend, Matrix.map_apply]
      dsimp only [C_Cp]; rw [Matrix.of_apply]
  have hcoe_sum : ∀ (g : Fin n → E0K p K),
      ((∑ k : Fin n, g k : E0K p K) : EK p K) = ∑ k : Fin n, (g k : EK p K) := fun g ↦ by
    classical
    exact Finset.induction_on Finset.univ (by simp)
      (fun x s hx ih ↦ by simp only [Finset.sum_insert hx, Subalgebra.coe_add, ih])
  refine ⟨H_K, hHK_eval ▸ hCK_det, Matrix.ext fun i j ↦ Subtype.ext ?_⟩
  obtain ⟨A_E0K, hA_def⟩ : ∃ A_E0K, A_E0K = eulerCompanion a := ⟨_, rfl⟩
  obtain ⟨B_E0K, hB_def⟩ :
      ∃ B_E0K, B_E0K = ((p : K) ^ h) • A_E0K.map (e0kExpand p K (p ^ h) hph_ne) := ⟨_, rfl⟩
  rw [← hA_def, ← hB_def] at hH_ode
  have hij := congrArg (analyticDescend p K φ) (congr_fun (congr_fun hH_ode i) j)
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum] at hij
  rw [analyticDescend_eulerDeriv] at hij
  have hl : ∑ k : Fin n, analyticDescend p K φ (ekToEp p K (A_E0K i k).1 * H.val k j) =
      ∑ k : Fin n, (A_E0K i k : EK p K) * (H_K k j : EK p K) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hHK_entry]; exact analyticDescend_ekToEp_mul p K φ (A_E0K i k).1 (H.val k j)
  have hr : ∑ k : Fin n, analyticDescend p K φ (H.val i k * ekToEp p K (B_E0K k j).1) =
      ∑ k : Fin n, (H_K i k : EK p K) * (B_E0K k j : EK p K) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hHK_entry]; exact analyticDescend_mul_ekToEp p K φ (H.val i k) (B_E0K k j).1
  rw [hl, hr] at hij
  rw [Matrix.map_apply, coe_e0kEulerDeriv, hHK_entry, hij, ← hA_def, Matrix.sub_apply,
    Subalgebra.coe_sub, Matrix.mul_apply, hcoe_sum, Matrix.smul_apply, Matrix.mul_apply,
    Subalgebra.coe_smul, hcoe_sum, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [hB_def, Matrix.smul_apply, Matrix.map_apply, Subalgebra.coe_mul,
      Subalgebra.coe_smul, mul_smul_comm]

private lemma exists_E0K_gauge_of_strongFrobeniusIdPeriod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] [CompleteSpace K]
    {n : ℕ} [NeZero n] {a : Fin n → E0K p K} {h : ℕ} (hh : 0 < h)
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hstrong : IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
      ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero)))) :
    let hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
    ∃ T : Matrix (Fin n) (Fin n) (E0K p K),
      matNorm (T.map Subtype.val) = 1 ∧
      IsUnit (matEvalZero (T.map (e0kToPS p K))).det ∧
      T.map (e0kEulerDeriv p K) =
        eulerCompanion a * T -
          ((p : K) ^ h) • (T * (eulerCompanion a).map (e0kExpand p K (p ^ h) hph_ne)) := by
  dsimp only
  have hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
  obtain ⟨H, hH_ode, hH_mem, hC_det⟩ :=
    exists_E0p_gauge_of_strongFrobeniusIdPeriod p K hh ha_mom hstrong
  obtain ⟨H_K, hHK_det, hHK_ode⟩ := descend_E0p_gauge_to_E0K p K hH_ode hH_mem hC_det
  have hHK_ne : ∃ i₀ j₀ : Fin n, (H_K i₀ j₀ : EK p K) ≠ 0 := by
    by_contra! hall
    have h0 : H_K.map (e0kToPS p K) = 0 := Matrix.ext fun i j ↦ by
      have hij : H_K i j = 0 := Subtype.ext (hall i j)
      simp [hij]
    rw [h0, matEvalZero_zero, Matrix.det_zero] at hHK_det
    exact not_isUnit_zero hHK_det
  obtain ⟨i₁, j₁, hne₁⟩ := hHK_ne
  obtain ⟨i₀, j₀, hij_max⟩ := exists_entry_norm_eq_matNorm (H_K.map Subtype.val)
  have hmax_pos : 0 < matNorm (H_K.map Subtype.val) :=
    (norm_pos_iff.mpr hne₁).trans_le (norm_entry_le_matNorm (H_K.map Subtype.val) i₁ j₁)
  have hi₀_ne : (H_K i₀ j₀).1.val ≠ 0 := fun h0 ↦
    hmax_pos.ne' (by
      rw [← hij_max, Matrix.map_apply]; exact norm_eq_zero.mpr (AnalyticElement.ext h0))
  obtain ⟨m₀, hm₀⟩ := exists_norm_coeff_eq_norm_amiceK p K hi₀_ne
  let d : K := (H_K i₀ j₀).1.val.coeff m₀
  have hd_norm : ‖d‖ = matNorm (H_K.map Subtype.val) := hm₀.trans hij_max
  have hd_ne : d ≠ 0 := norm_pos_iff.mp (hd_norm ▸ hmax_pos)
  let T : Matrix (Fin n) (Fin n) (E0K p K) := d⁻¹ • H_K
  refine ⟨T, ?_, ?_, ?_⟩
  · have hsub : T.map Subtype.val = d⁻¹ • H_K.map Subtype.val :=
      Matrix.ext fun i j ↦ by simp [T]
    rw [hsub, matNorm_smul, norm_inv, hd_norm, inv_mul_cancel₀ hmax_pos.ne']
  · have hmapT : T.map (e0kToPS p K) = d⁻¹ • H_K.map (e0kToPS p K) :=
      Matrix.ext fun i j ↦ by simp [T]
    rw [hmapT, matEvalZero_smul, Matrix.det_smul, Fintype.card_fin]
    exact IsUnit.mul (IsUnit.pow n (isUnit_iff_ne_zero.mpr (inv_ne_zero hd_ne))) hHK_det
  · have eq_of_ps : ∀ {X₁ X₂ : Matrix (Fin n) (Fin n) (E0K p K)},
        X₁.map (e0kToPS p K) = X₂.map (e0kToPS p K) → X₁ = X₂ := fun h ↦
      Matrix.ext fun i j ↦ e0kToPS_injective p K (by
        have hij := congr_fun (congr_fun h i) j
        rwa [Matrix.map_apply, Matrix.map_apply] at hij)
    apply eq_of_ps
    have hder_ps : ∀ M : Matrix (Fin n) (Fin n) (E0K p K),
        (M.map (e0kEulerDeriv p K)).map (e0kToPS p K) = matEulerDeriv (M.map (e0kToPS p K)) :=
      fun M ↦ Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.map_apply, matEulerDeriv_apply, Matrix.map_apply,
          e0kToPS_e0kEulerDeriv]
    have hsmul_ps : (d⁻¹ • H_K).map (e0kToPS p K) = d⁻¹ • H_K.map (e0kToPS p K) :=
      Matrix.ext fun i j ↦ by simp
    have hder_smul : matEulerDeriv (d⁻¹ • H_K.map (e0kToPS p K)) =
        d⁻¹ • matEulerDeriv (H_K.map (e0kToPS p K)) :=
      Matrix.ext fun i j ↦ by simp [matEulerDeriv_apply]
    dsimp only [T]
    rw [hder_ps, hsmul_ps, hder_smul, ← hder_ps, hHK_ode]
    exact Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        map_sub, map_smul, map_sum, map_mul, smul_sub, Finset.smul_sum, smul_mul_assoc,
        mul_smul_comm, smul_comm d⁻¹ ((p : K) ^ h)]

private lemma iter_gauge_step_ps {K : Type*} [CommRing K] {n p m h : ℕ} (hp : p.Prime)
    {A_ps Tm_ps T_ps : Matrix (Fin n) (Fin n) K⟦X⟧}
    (hm_ode : matEulerDeriv Tm_ps = A_ps * Tm_ps -
      ((p : K) ^ (m * h)) • (Tm_ps * A_ps.map
        (PowerSeries.expand (p ^ (m * h)) (pow_ne_zero (m * h) hp.ne_zero))))
    (hT_ode : matEulerDeriv T_ps = A_ps * T_ps -
      ((p : K) ^ h) • (T_ps * A_ps.map
        (PowerSeries.expand (p ^ h) (pow_ne_zero h hp.ne_zero)))) :
    matEulerDeriv
        (Tm_ps * T_ps.map (PowerSeries.expand (p ^ (m * h)) (pow_ne_zero (m * h) hp.ne_zero))) =
      A_ps *
          (Tm_ps * T_ps.map (PowerSeries.expand (p ^ (m * h)) (pow_ne_zero (m * h) hp.ne_zero))) -
        ((p : K) ^ ((m + 1) * h)) •
          ((Tm_ps * T_ps.map (PowerSeries.expand (p ^ (m * h)) (pow_ne_zero (m * h) hp.ne_zero))) *
            A_ps.map (PowerSeries.expand (p ^ ((m + 1) * h))
              (pow_ne_zero ((m + 1) * h) hp.ne_zero))) := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hph_ne : p ^ h ≠ 0 := pow_ne_zero h hp_ne
  have hpmh : p ^ (m * h) ≠ 0 := pow_ne_zero (m * h) hp_ne
  let E := PowerSeries.expand (R := K) (p ^ (m * h)) hpmh
  have hmap_sub : ∀ X Y : Matrix (Fin n) (Fin n) K⟦X⟧, (X - Y).map E = X.map E - Y.map E :=
    fun X Y ↦ Matrix.ext fun i j ↦ map_sub E (X i j) (Y i j)
  have hmap_mul : ∀ X Y : Matrix (Fin n) (Fin n) K⟦X⟧, (X * Y).map E = X.map E * Y.map E :=
    fun X Y ↦ Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum,
      map_mul]
  have hmap_smul : ∀ (c : K) (X : Matrix (Fin n) (Fin n) K⟦X⟧), (c • X).map E = c • X.map E :=
    fun c X ↦ Matrix.ext fun i j ↦ by
      simp only [E, Matrix.map_apply, Matrix.smul_apply, PowerSeries.smul_eq_C_mul, map_mul,
        PowerSeries.expand_C]
  have hmap_comp : (A_ps.map (PowerSeries.expand (p ^ h) hph_ne)).map E =
      A_ps.map (PowerSeries.expand (p ^ ((m + 1) * h)) (pow_ne_zero ((m + 1) * h) hp_ne)) :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
      ext d; simp only [E, PowerSeries.coeff_expand]
      have hmh : p ^ ((m + 1) * h) = p ^ (m * h) * p ^ h := by rw [add_mul, one_mul, pow_add]
      by_cases hd1 : p ^ (m * h) ∣ d
      · obtain ⟨q₁, rfl⟩ := hd1
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₁, rfl⟩).elim,
          Nat.mul_div_cancel_left q₁ (pow_pos hp.pos (m * h))]
        by_cases hd2 : p ^ h ∣ q₁
        · obtain ⟨q₂, rfl⟩ := hd2
          have hd12 : p ^ ((m + 1) * h) ∣ p ^ (m * h) * (p ^ h * q₂) := ⟨q₂, by rw [hmh]; ring⟩
          rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₂, rfl⟩).elim,
            ite_eq_left_iff.mpr fun hc ↦ (hc hd12).elim,
            Nat.mul_div_cancel_left q₂ (pow_pos hp.pos h),
            show p ^ (m * h) * (p ^ h * q₂) = p ^ ((m + 1) * h) * q₂ by rw [hmh]; ring,
            Nat.mul_div_cancel_left q₂ (pow_pos hp.pos ((m + 1) * h))]
        · have hnd12 : ¬ p ^ ((m + 1) * h) ∣ p ^ (m * h) * q₁ := fun ⟨q₂, hq₂⟩ ↦
            hd2 ⟨q₂, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (m * h))
              (hq₂.trans (by rw [hmh]; ring))⟩
          simp [hd2, hnd12]
      · have hnd12 : ¬ p ^ ((m + 1) * h) ∣ d := fun ⟨q, hq⟩ ↦
          hd1 ⟨p ^ h * q, hq.trans (by rw [hmh]; ring)⟩
        simp [hd1, hnd12]
  change matEulerDeriv (Tm_ps * T_ps.map E) = A_ps * (Tm_ps * T_ps.map E) -
    ((p : K) ^ ((m + 1) * h)) • ((Tm_ps * T_ps.map E) * _)
  rw [matEulerDeriv_mul, hm_ode, matEulerDeriv_map_expand, Nat.cast_pow, hT_ode,
    hmap_sub, hmap_mul, hmap_smul, hmap_mul, hmap_comp]
  change (A_ps * Tm_ps - ((p : K) ^ (m * h)) • (Tm_ps * A_ps.map E)) * T_ps.map E +
      Tm_ps * (((p : K) ^ (m * h)) • (A_ps.map E * T_ps.map E -
        ((p : K) ^ h) • (T_ps.map E * _))) = _
  rw [sub_mul, mul_assoc A_ps, smul_mul_assoc, mul_assoc Tm_ps (A_ps.map E),
    mul_smul_comm, mul_sub, mul_smul_comm, smul_sub, smul_smul,
    ← mul_assoc Tm_ps (T_ps.map E), ← pow_add, show m * h + h = (m + 1) * h by ring]
  abel

private lemma exists_iter_gauge_prod_of_strongFrobeniusIdPeriod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] [CompleteSpace K]
    {n : ℕ} [NeZero n] {a : Fin n → E0K p K} {h : ℕ} (hh : 0 < h)
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hstrong : IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
      ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))))
    (k : ℕ) :
    ∃ Tk : Matrix (Fin n) (Fin n) (E0K p K),
      matNorm (Tk.map Subtype.val) ≤ 1 ∧
      IsUnit (matEvalZero (Tk.map (e0kToPS p K))).det ∧
      Tk.map (e0kEulerDeriv p K) =
        eulerCompanion a * Tk -
          ((p : K) ^ (k * h)) • (Tk * (eulerCompanion a).map
            (e0kExpand p K (p ^ (k * h))
              (pow_ne_zero (k * h) (Fact.out : p.Prime).ne_zero))) := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  obtain ⟨T, hT_norm, hT_det, hT_ode⟩ :=
    exists_E0K_gauge_of_strongFrobeniusIdPeriod p K hh ha_mom hstrong
  have hder_ps : ∀ M : Matrix (Fin n) (Fin n) (E0K p K),
      (M.map (e0kEulerDeriv p K)).map (e0kToPS p K) = matEulerDeriv (M.map (e0kToPS p K)) :=
    fun M ↦ Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply, matEulerDeriv_apply, Matrix.map_apply,
        e0kToPS_e0kEulerDeriv]
  have hode_to_ps : ∀ {M : Matrix (Fin n) (Fin n) (E0K p K)} {q : ℕ} (hq : p ^ q ≠ 0),
      M.map (e0kEulerDeriv p K) = eulerCompanion a * M -
        ((p : K) ^ q) • (M * (eulerCompanion a).map (e0kExpand p K (p ^ q) hq)) ↔
      matEulerDeriv (M.map (e0kToPS p K)) =
        (eulerCompanion a).map (e0kToPS p K) * M.map (e0kToPS p K) -
          ((p : K) ^ q) • (M.map (e0kToPS p K) *
            ((eulerCompanion a).map (e0kToPS p K)).map (PowerSeries.expand (p ^ q) hq)) := by
    intro M q hq
    have hrhs_map : (eulerCompanion a * M -
          ((p : K) ^ q) • (M * (eulerCompanion a).map (e0kExpand p K (p ^ q) hq))).map
            (e0kToPS p K) =
        (eulerCompanion a).map (e0kToPS p K) * M.map (e0kToPS p K) -
          ((p : K) ^ q) • (M.map (e0kToPS p K) *
            ((eulerCompanion a).map (e0kToPS p K)).map (PowerSeries.expand (p ^ q) hq)) :=
      Matrix.ext fun i j ↦ by
        simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          map_sub, map_smul, map_sum, map_mul, e0kToPS_e0kExpand]
    rw [← hder_ps, ← hrhs_map]
    exact ⟨congrArg (fun X : Matrix (Fin n) (Fin n) (E0K p K) ↦ X.map (e0kToPS p K)), fun h ↦
      Matrix.ext fun i j ↦ e0kToPS_injective p K (by
        have hij := congr_fun (congr_fun h i) j
        rwa [Matrix.map_apply, Matrix.map_apply] at hij)⟩
  let Tk_seq : ℕ → Matrix (Fin n) (Fin n) (E0K p K) := fun m ↦
    Nat.rec 1 (fun l acc ↦ acc * T.map (e0kExpand p K (p ^ (l * h))
      (pow_ne_zero (l * h) hp_ne))) m
  have hTk_zero : Tk_seq 0 = 1 := rfl
  have hTk_props : ∀ m : ℕ,
      matNorm ((Tk_seq m).map Subtype.val) ≤ 1 ∧
      IsUnit (matEvalZero ((Tk_seq m).map (e0kToPS p K))).det ∧
      (Tk_seq m).map (e0kEulerDeriv p K) =
        eulerCompanion a * Tk_seq m -
          ((p : K) ^ (m * h)) • (Tk_seq m * (eulerCompanion a).map
            (e0kExpand p K (p ^ (m * h)) (pow_ne_zero (m * h) hp_ne))) := fun m ↦ by
    induction m with
    | zero =>
      have h1_sub : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val = 1 :=
        Matrix.ext fun i j ↦ by
          rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
      have h1_ps : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) = 1 :=
        Matrix.ext fun i j ↦ by
          rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
          split_ifs <;> [exact map_one _; exact map_zero _]
      have hexp1 : (eulerCompanion a).map (e0kExpand p K 1 one_ne_zero) = eulerCompanion a :=
        Matrix.ext fun i j ↦ e0kToPS_injective p K <| by
          rw [Matrix.map_apply, e0kToPS_e0kExpand, PowerSeries.expand_one, AlgHom.id_apply]
      have hder1 : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kEulerDeriv p K) = 0 :=
        Matrix.ext fun i j ↦ e0kToPS_injective p K <| by
          rw [Matrix.map_apply, Matrix.zero_apply, map_zero, e0kToPS_e0kEulerDeriv,
            Matrix.one_apply]
          split_ifs <;> [rw [map_one, Derivation.map_one_eq_zero]; rw [map_zero, map_zero]]
      refine ⟨?_, ?_, ?_⟩
      · rw [hTk_zero, h1_sub]
        refine (matNorm_le_iff zero_le_one).mpr fun i j ↦ ?_
        rw [Matrix.one_apply]; split_ifs <;> simp
      · rw [hTk_zero, h1_ps, matEvalZero_one, Matrix.det_one]; exact isUnit_one
      · rw [hTk_zero, hder1]
        simp only [Nat.zero_mul, pow_zero, hexp1, one_smul, one_mul, mul_one, sub_self]
    | succ m ih =>
      obtain ⟨hnorm_m, hdet_m, hode_m⟩ := ih
      have hpmh : p ^ (m * h) ≠ 0 := pow_ne_zero (m * h) hp_ne
      let T_exp := T.map (e0kExpand p K (p ^ (m * h)) hpmh)
      have hTk_succ : Tk_seq (m + 1) = Tk_seq m * T_exp := rfl
      have hTexp_norm : matNorm (T_exp.map Subtype.val) ≤ 1 := by
        refine (matNorm_le_iff zero_le_one).mpr fun i j ↦ ?_
        simp only [T_exp, Matrix.map_apply, coe_e0kExpand, AnalyticElement.norm_expand]
        exact (norm_entry_le_matNorm (T.map Subtype.val) i j).trans hT_norm.le
      have hmul_sub : (Tk_seq (m + 1)).map Subtype.val =
          (Tk_seq m).map Subtype.val * T_exp.map Subtype.val :=
        Matrix.ext fun i j ↦ by simp [hTk_succ, Matrix.mul_apply]
      have hmul_ps : (Tk_seq (m + 1)).map (e0kToPS p K) =
          (Tk_seq m).map (e0kToPS p K) *
            (T.map (e0kToPS p K)).map (PowerSeries.expand (p ^ (m * h)) hpmh) :=
        Matrix.ext fun i j ↦ by simp [hTk_succ, T_exp, Matrix.mul_apply, e0kToPS_e0kExpand]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmul_sub]
        exact (matNorm_mul_le _ _).trans
          ((mul_le_mul hnorm_m hTexp_norm (matNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      · rw [hmul_ps, matEvalZero_mul, matEvalZero_map_expand, Matrix.det_mul]
        exact hdet_m.mul hT_det
      · rw [hode_to_ps (pow_ne_zero ((m + 1) * h) hp_ne), hmul_ps]
        exact iter_gauge_step_ps hp ((hode_to_ps hpmh).mp hode_m)
          ((hode_to_ps (pow_ne_zero h hp_ne)).mp hT_ode)
  exact ⟨Tk_seq k, hTk_props k⟩

private lemma gauge_mulVec_sol (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} {f : K⟦X⟧}
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0)
    (m : ℕ) {Tk : Matrix (Fin n) (Fin n) (E0K p K)}
    (hTk_ode : Tk.map (e0kEulerDeriv p K) = eulerCompanion a * Tk -
      ((p : K) ^ m) • (Tk * (eulerCompanion a).map
        (e0kExpand p K (p ^ m) (pow_ne_zero m (Fact.out : p.Prime).ne_zero)))) :
    let hpm_ne : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
    let w_vec : Fin n → K⟦X⟧ := (Tk.map (e0kToPS p K)) *ᵥ
      fun i ↦ PowerSeries.expand (p ^ m) hpm_ne ((psEulerDeriv K)^[(i : ℕ)] f)
    (psEulerDeriv K) ∘ w_vec = eulerCompanion (fun j ↦ e0kToPS p K (a j)) *ᵥ w_vec := by
  dsimp only
  have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  let a_ps := fun j ↦ e0kToPS p K (a j)
  let y_vec : Fin n → K⟦X⟧ := fun i ↦
    PowerSeries.expand (p ^ m) hpm_ne ((psEulerDeriv K)^[(i : ℕ)] f)
  have hy_sol : vecEulerDeriv y_vec =
      (((p : K) ^ m) • (eulerCompanion a_ps).map
        (PowerSeries.expand (p ^ m) hpm_ne)) *ᵥ y_vec := by
    have hjet := (comp_jetVec_eq_eulerCompanion_mulVec_iff (psEulerDeriv K)
      (NeZero.pos n) a_ps f).mpr hf
    funext i; dsimp only [y_vec]; rw [vecEulerDeriv_apply, psEulerDeriv_expand, Nat.cast_pow]
    have hi := congrArg (PowerSeries.expand (p ^ m) hpm_ne) (congr_fun hjet i)
    simp only [Function.comp_apply, jetVec_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
      at hi ⊢
    rw [hi, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_mul_assoc]
  have hTk_ode_ps : matEulerDeriv (Tk.map (e0kToPS p K)) = eulerCompanion a_ps *
      Tk.map (e0kToPS p K) - ((p : K) ^ m) • (Tk.map (e0kToPS p K) *
        (eulerCompanion a_ps).map (PowerSeries.expand (p ^ m) hpm_ne)) := by
    have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) (E0K p K) ↦ M.map (e0kToPS p K)) hTk_ode
    have hl : (Tk.map (e0kEulerDeriv p K)).map (e0kToPS p K) =
        matEulerDeriv (Tk.map (e0kToPS p K)) := Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply, matEulerDeriv_apply, Matrix.map_apply,
        e0kToPS_e0kEulerDeriv]
    rw [hl] at hmap; refine hmap.trans (Matrix.ext fun i j ↦ ?_)
    simp only [a_ps, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      map_sub, map_smul, map_sum, map_mul, e0kToPS_e0kExpand, eulerCompanion_apply]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; split_ifs <;> simp
    · congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; split_ifs <;> simp
  rw [show (psEulerDeriv K) ∘ (Tk.map (e0kToPS p K) *ᵥ y_vec) =
      vecEulerDeriv (Tk.map (e0kToPS p K) *ᵥ y_vec) from
    funext fun i ↦ (vecEulerDeriv_apply _ i).symm]
  rw [vecEulerDeriv_mulVec, hTk_ode_ps, hy_sol, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, mul_smul_comm, Matrix.smul_mulVec, sub_add_cancel]

private lemma exists_cartier_linear_comb_of_gauge (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {π : K} (hπ : IsUniformizer π)
    {n : ℕ} [NeZero n] {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    {f : K⟦X⟧} (hf0 : InOneAddZ K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0)
    (m : ℕ) {Tk : Matrix (Fin n) (Fin n) (E0K p K)}
    (hTk_norm : matNorm (Tk.map Subtype.val) ≤ 1)
    (hTk_det : IsUnit (matEvalZero (Tk.map (e0kToPS p K))).det)
    (hTk_ode : Tk.map (e0kEulerDeriv p K) = eulerCompanion a * Tk -
      ((p : K) ^ m) • (Tk * (eulerCompanion a).map
        (e0kExpand p K (p ^ m) (pow_ne_zero m (Fact.out : p.Prime).ne_zero)))) :
    ∃ (r : ℕ) (u : K), ‖u‖ = 1 ∧
      (∀ g : E0K p K, e0kToPS p K ((e0kCartier p)^[m] g) =
        PowerSeries.cartier K (p ^ m) 0 (e0kToPS p K g)) ∧
      (∑ i : Fin n, e0kToPS p K ((e0kCartier p)^[m] (Tk 0 i)) *
        (psEulerDeriv K)^[(i : ℕ)] f) =
        (π ^ r * u) • PowerSeries.cartier K (p ^ m) 0 f := by
  have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  let a_ps := fun j ↦ e0kToPS p K (a j)
  let y_vec : Fin n → K⟦X⟧ := fun i ↦
    PowerSeries.expand (p ^ m) hpm_ne ((psEulerDeriv K)^[(i : ℕ)] f)
  let w_vec : Fin n → K⟦X⟧ := (Tk.map (e0kToPS p K)) *ᵥ y_vec
  have hw_sol : (psEulerDeriv K) ∘ w_vec = eulerCompanion a_ps *ᵥ w_vec :=
    gauge_mulVec_sol p K hf m hTk_ode
  have hw0_sol : eulerDiffEval (psEulerDeriv K) a_ps (w_vec 0) = 0 :=
    eulerDiffEval_eq_zero_of_comp_eq_eulerCompanion_mulVec (psEulerDeriv K) hw_sol
  let c : K := PowerSeries.constantCoeff (w_vec 0)
  have hw0_eq : w_vec 0 = c • f := by
    have h1 := exists_eq_smul_of_mom_solution ha_mom hw0_sol
    have hf_Y : f = uniformPart (eulerCompanion a_ps) 0 0 := by
      simpa [(inOneAddZ_def K f).mp hf0] using exists_eq_smul_of_mom_solution ha_mom hf
    rwa [← hf_Y] at h1
  have hc_eq_t00 : c = PowerSeries.constantCoeff (e0kToPS p K (Tk 0 0)) := by
    dsimp only [c, w_vec]; rw [Matrix.mulVec, dotProduct, map_sum, Finset.sum_eq_single 0]
    · simp [y_vec, (inOneAddZ_def K f).mp hf0]
    · intro j _ hj0
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)).ne'
      simp [y_vec, hd, Function.iterate_succ_apply', constantCoeff_psEulerDeriv]
    · simp
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hw_zero : w_vec = 0 := by
      rw [eq_jetVec_of_comp_eq_eulerCompanion_mulVec (psEulerDeriv K) hw_sol,
        show w_vec 0 = 0 by rw [hw0_eq, hc0, zero_smul]]
      funext i; simp [jetVec_apply]
    obtain ⟨U_Tk, hU_Tk⟩ :=
      isUnit_of_isUnit_matEvalZero ((Matrix.isUnit_iff_isUnit_det _).mpr hTk_det)
    have hy_zero : y_vec = 0 := by
      have hmul := congrArg (fun v ↦ (↑U_Tk⁻¹ : Matrix (Fin n) (Fin n) K⟦X⟧) *ᵥ v) hw_zero
      dsimp only [w_vec] at hmul
      rwa [← hU_Tk, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
    have hy0 := congrArg PowerSeries.constantCoeff (congr_fun hy_zero 0)
    simp [y_vec, (inOneAddZ_def K f).mp hf0] at hy0
  have hc_le1 : ‖c‖ ≤ 1 := by
    rw [hc_eq_t00, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (norm_e0k_le_one_iff p K (Tk 0 0)).mp
      ((norm_entry_le_matNorm _ 0 0).trans hTk_norm) 0
  obtain ⟨r, u, hu_norm, hc_split⟩ := hπ.exists_eq_pow_mul_of_norm_le_one hc_ne hc_le1
  have hcart_all : ∀ (q : ℕ) (g : E0K p K), e0kToPS p K ((e0kCartier p)^[q] g) =
      PowerSeries.cartier K (p ^ q) 0 (e0kToPS p K g) := fun q ↦ by
    induction q with
    | zero =>
      intro g; ext d
      rw [pow_zero, Function.iterate_zero_apply, PowerSeries.coeff_cartier, one_mul, add_zero]
    | succ l ih =>
      intro g; rw [Function.iterate_succ_apply', e0kToPS_e0kCartier, ih]
      ext d; simp [PowerSeries.coeff_cartier, pow_succ, mul_assoc]
  refine ⟨r, u, hu_norm, hcart_all m, ?_⟩
  have hc_app := congrArg (PowerSeries.cartier K (p ^ m) 0) hw0_eq
  rw [LinearMap.map_smul, hc_split] at hc_app; rw [← hc_app]
  dsimp only [w_vec, y_vec]; rw [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.map_apply, cartier_mul_expand hpm_ne, hcart_all m]

private lemma jet_mod_of_ratio (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {π : K} (hπ : IsUniformizer π)
    {f : K⟦X⟧} (hf_int : InOneAddZInt K f) {M : ℕ} {RM : E0K p K}
    (hRM_int : InOneAddZInt K (e0kToPS p K RM))
    (hRM_mul : e0kToPS p K RM *
      PowerSeries.expand (p ^ M) (pow_ne_zero M (Fact.out : p.Prime).ne_zero)
        (PowerSeries.cartier K (p ^ M) 0 f) = f) :
    ∀ i : ℕ, psModNormLe (‖π‖ ^ M)
      (e0kToPS p K ((e0kEulerDeriv p K)^[i] RM) *
        PowerSeries.expand (p ^ M) (pow_ne_zero M (Fact.out : p.Prime).ne_zero)
          (PowerSeries.cartier K (p ^ M) 0 f)) ((psEulerDeriv K)^[i] f) := by
  have hpM_ne : p ^ M ≠ 0 := pow_ne_zero M (Fact.out : p.Prime).ne_zero
  let gM_exp := PowerSeries.expand (p ^ M) hpM_ne (PowerSeries.cartier K (p ^ M) 0 f)
  have hder_iter : ∀ (i : ℕ) (g : E0K p K),
      e0kToPS p K ((e0kEulerDeriv p K)^[i] g) = (psEulerDeriv K)^[i] (e0kToPS p K g) :=
    fun i g ↦ by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e0kToPS_e0kEulerDeriv, ih]
  intro i; rw [hder_iter]
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply]; rw [hRM_mul]
    exact psModNormLe_refl (pow_nonneg hπ.norm_pos.le M) f
  | succ i ih =>
    have hd_step := psModNormLe_iterate_psEulerDeriv 1 (pow_nonneg hπ.norm_pos.le M) ih
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hd_step ⊢
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd_step
    refine psModNormLe_trans ((psModNormLe_iff _ _ _).mpr fun d ↦ ?_) hd_step
    have hsub : (psEulerDeriv K ((psEulerDeriv K)^[i] (e0kToPS p K RM)) * gM_exp -
        (((psEulerDeriv K)^[i] (e0kToPS p K RM)) * psEulerDeriv K gM_exp +
          gM_exp * psEulerDeriv K ((psEulerDeriv K)^[i] (e0kToPS p K RM)))) =
        -(((psEulerDeriv K)^[i] (e0kToPS p K RM)) * psEulerDeriv K gM_exp) := by ring
    rw [hsub, map_neg, norm_neg, PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (pow_nonneg hπ.norm_pos.le M) fun ab _ ↦ ?_
    rw [norm_mul]
    have h1_bd : ‖((psEulerDeriv K)^[i] (e0kToPS p K RM)).coeff ab.1‖ ≤ 1 := by
      have hiter_bd : ∀ j l : ℕ, ‖((psEulerDeriv K)^[j] (e0kToPS p K RM)).coeff l‖ ≤ 1 := by
        intro j; induction j with
        | zero => exact ((inOneAddZInt_def K _).mp hRM_int).2
        | succ j ihj =>
          intro l; rw [Function.iterate_succ_apply', coeff_psEulerDeriv, norm_mul]
          exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K l) (ihj l)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact hiter_bd i ab.1
    have h2_bd : ‖(psEulerDeriv K gM_exp).coeff ab.2‖ ≤ ‖π‖ ^ M := by
      dsimp only [gM_exp]
      rw [psEulerDeriv_expand, Nat.cast_pow, PowerSeries.coeff_smul, smul_eq_mul, norm_mul,
        norm_pow]
      have hg_bd : ‖(PowerSeries.expand (p ^ M) hpM_ne
          (psEulerDeriv K (PowerSeries.cartier K (p ^ M) 0 f))).coeff ab.2‖ ≤ 1 := by
        rw [PowerSeries.coeff_expand]; split_ifs
        · rw [coeff_psEulerDeriv, norm_mul]
          exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K _)
            (((inOneAddZInt_def K _).mp (hf_int.cartier (p ^ M))).2 _)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        · simp
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hπ.norm_natCast_prime_le M) hg_bd
        (norm_nonneg _) (pow_nonneg hπ.norm_pos.le M)).trans_eq (mul_one _)
    exact (mul_le_mul h1_bd h2_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma norm_e0k_eq_one_of_mod_inOneAddZInt (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {W : E0K p K} {G : K⟦X⟧}
    (hG : InOneAddZInt K G) {ρ : ℝ} (hρ_lt : ρ < 1)
    (hmod : psModNormLe ρ (e0kToPS p K W) G) : ‖(W : EK p K)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [norm_e0k_le_one_iff]; intro d
    rw [show (e0kToPS p K W).coeff d = (e0kToPS p K W - G).coeff d + G.coeff d by
      rw [← map_add]; congr 1; abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (((psModNormLe_iff _ _ _).mp hmod d).trans hρ_lt.le)
        (((inOneAddZInt_def K _).mp hG).2 d))
  · have hc0_diff := (psModNormLe_iff _ _ _).mp hmod 0
    have hc0_G : G.coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact ((inOneAddZInt_def K _).mp hG).1
    have hc0_norm : ‖(e0kToPS p K W).coeff 0‖ = 1 := by
      have heq : (1 : K) = (e0kToPS p K W).coeff 0 - (e0kToPS p K W - G).coeff 0 := by
        rw [map_sub, hc0_G]; ring
      have h1 := (norm_one (α := K)).symm.trans_le <| (congrArg norm heq).trans_le <|
        (norm_sub_le_max_ultrametric _ _).trans (max_le_max le_rfl hc0_diff)
      have hle1 : ‖(e0kToPS p K W).coeff 0‖ ≤ 1 := by
        rw [show (e0kToPS p K W).coeff 0 = (e0kToPS p K W - G).coeff 0 + 1 by
          rw [map_sub, hc0_G]; ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hc0_diff.trans hρ_lt.le) (by simp))
      exact le_antisymm hle1 ((le_max_iff.mp h1).resolve_right hρ_lt.not_ge)
    rw [← hc0_norm, coeff_e0kToPS]
    exact AmiceRing.norm_coeff_le_norm W.1.val 0

private lemma exists_E0K_iter_cartier_div_mod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {π : K} (hπ : IsUniformizer π)
    {n : ℕ} [NeZero n] {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA_mem : MemMK p K ((eulerCompanion a).map Subtype.val))
    {f : K⟦X⟧} (hf0 : InOneAddZ K f) (hf_int : InOneAddZInt K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0)
    {m : ℕ} (hm_pos : 0 < m) {Tk : Matrix (Fin n) (Fin n) (E0K p K)}
    (hTk_norm : matNorm (Tk.map Subtype.val) ≤ 1) {r : ℕ} {u : K} (hu_norm : ‖u‖ = 1)
    (hcart_iter : ∀ g : E0K p K, e0kToPS p K ((e0kCartier p)^[m] g) =
      PowerSeries.cartier K (p ^ m) 0 (e0kToPS p K g))
    (hlambda_eq : (∑ i : Fin n, e0kToPS p K ((e0kCartier p)^[m] (Tk 0 i)) *
      (psEulerDeriv K)^[(i : ℕ)] f) =
      (π ^ r * u) • PowerSeries.cartier K (p ^ m) 0 f) :
    ∃ Wk : E0K p K, ‖(Wk : EK p K)‖ = 1 ∧
      psModNormLe (‖π‖ ^ m)
        (e0kToPS p K Wk) (PowerSeries.cartier K (p ^ m) 0 f * invOneAddZ hf0) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinvf_int : InOneAddZInt K (invOneAddZ hf0) := inOneAddZInt_invOneAddZ hf_int
  let M := r + m
  have hM_ge : 1 ≤ M := by omega
  have hpM_ne : p ^ M ≠ 0 := pow_ne_zero M hp_ne
  obtain ⟨RM, hRM⟩ := iter_cartier_ratio_mem_E0K p K ha_mom hA_mem hf0 hf hM_ge
  let gM_exp := PowerSeries.expand (p ^ M) hpM_ne (PowerSeries.cartier K (p ^ M) 0 f)
  have hgM0 : InOneAddZ K gM_exp := by
    rw [inOneAddZ_def, PowerSeries.constantCoeff_expand,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier, mul_zero,
      add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (inOneAddZ_def K f).mp hf0
  have hgM_int : InOneAddZInt K gM_exp := (hf_int.cartier (p ^ M)).expand (p ^ M) hpM_ne
  have hRM_mul : e0kToPS p K RM * gM_exp = f := by
    rw [hRM, mul_assoc, invOneAddZ_mul hgM0, mul_one]
  have hRM_int : InOneAddZInt K (e0kToPS p K RM) := by
    rw [hRM]; exact hf_int.mul (inOneAddZInt_invOneAddZ hgM_int)
  have hRM_le : ‖(RM : EK p K)‖ ≤ 1 :=
    (norm_e0k_le_one_iff p K RM).mpr ((inOneAddZInt_def K _).mp hRM_int).2
  have hRM_cc : PowerSeries.constantCoeff (e0kToPS p K RM) = 1 :=
    ((inOneAddZInt_def K _).mp hRM_int).1
  have hRM_inv_props := inv_mem_E0K_of_norm_constantCoeff_eq_one p hRM_le
    (by rw [hRM_cc, norm_one])
  let RM_inv : E0K p K := ⟨(RM : EK p K)⁻¹, hRM_inv_props.2.2⟩
  have hRM_inv_ps : e0kToPS p K RM_inv * f = gM_exp := by
    have hmul1 : RM_inv * RM = 1 := Subtype.ext (inv_mul_cancel₀ hRM_inv_props.1)
    rw [← hRM_mul, ← mul_assoc, ← map_mul, hmul1, map_one, one_mul]
  have hjet_mod := jet_mod_of_ratio p K hπ hf_int hRM_int hRM_mul
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu_norm ▸ zero_lt_one)
  have hπru_ne : π ^ r * u ≠ 0 := mul_ne_zero (pow_ne_zero r hπ.ne_zero) hu_ne
  obtain ⟨Wk, hWk_def⟩ : ∃ Wk : E0K p K, Wk = (π ^ r * u)⁻¹ • (RM_inv *
      ∑ i : Fin n, (e0kCartier p)^[m] (Tk 0 i) * (e0kEulerDeriv p K)^[(i : ℕ)] RM) := ⟨_, rfl⟩
  have hWk_f_mod : psModNormLe (‖π‖ ^ m)
      (e0kToPS p K Wk * f) (PowerSeries.cartier K (p ^ m) 0 f) := by
    have hWk_f : e0kToPS p K Wk * f - PowerSeries.cartier K (p ^ m) 0 f =
        (π ^ r * u)⁻¹ • ∑ i : Fin n, e0kToPS p K ((e0kCartier p)^[m] (Tk 0 i)) *
          (e0kToPS p K ((e0kEulerDeriv p K)^[(i : ℕ)] RM) * gM_exp -
            (psEulerDeriv K)^[(i : ℕ)] f) := by
      rw [hWk_def, map_smul, map_mul, map_sum, smul_mul_assoc,
        mul_comm (e0kToPS p K RM_inv), mul_assoc _ (e0kToPS p K RM_inv) f, hRM_inv_ps,
        Finset.sum_mul]
      have hlam2 : PowerSeries.cartier K (p ^ m) 0 f =
          (π ^ r * u)⁻¹ • (∑ i : Fin n, e0kToPS p K ((e0kCartier p)^[m] (Tk 0 i)) *
            (psEulerDeriv K)^[(i : ℕ)] f) := by
        rw [hlambda_eq, inv_smul_smul₀ hπru_ne]
      conv_lhs => rhs; rw [hlam2]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_assoc, mul_sub]
    refine (psModNormLe_iff _ _ _).mpr fun d ↦ ?_
    rw [hWk_f, PowerSeries.coeff_smul, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_pow,
      hu_norm, mul_one, map_sum]
    have hsum_le : ‖∑ i : Fin n, (e0kToPS p K ((e0kCartier p)^[m] (Tk 0 i)) *
        (e0kToPS p K ((e0kEulerDeriv p K)^[(i : ℕ)] RM) * gM_exp -
          (psEulerDeriv K)^[(i : ℕ)] f)).coeff d‖ ≤ ‖π‖ ^ M := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg hπ.norm_pos.le M) fun i _ ↦ ?_
      have hcart_bd : ∀ l : ℕ,
          ‖(e0kToPS p K ((e0kCartier p)^[m] (Tk 0 i))).coeff l‖ ≤ 1 := fun l ↦ by
        rw [hcart_iter, PowerSeries.coeff_cartier]
        exact (norm_e0k_le_one_iff p K _).mp ((norm_entry_le_matNorm _ 0 i).trans hTk_norm) _
      rw [mul_sub]
      exact (psModNormLe_iff _ _ _).mp
        (psModNormLe_mul_left (pow_nonneg hπ.norm_pos.le M) hcart_bd (hjet_mod (i : ℕ))) d
    calc (‖π‖ ^ r)⁻¹ * _
        ≤ (‖π‖ ^ r)⁻¹ * ‖π‖ ^ M :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (pow_nonneg hπ.norm_pos.le r))
      _ = ‖π‖ ^ m := by
          dsimp only [M]; rw [pow_add, inv_mul_cancel_left₀ (pow_ne_zero r hπ.norm_pos.ne')]
  have hWk_mod : psModNormLe (‖π‖ ^ m)
      (e0kToPS p K Wk) (PowerSeries.cartier K (p ^ m) 0 f * invOneAddZ hf0) := by
    have hm := psModNormLe_mul_right (pow_nonneg hπ.norm_pos.le m) hWk_f_mod
      ((inOneAddZInt_def K _).mp hinvf_int).2
    rwa [mul_assoc, mul_invOneAddZ hf0, mul_one] at hm
  exact ⟨Wk, norm_e0k_eq_one_of_mod_inOneAddZInt p K
    ((hf_int.cartier (p ^ m)).mul hinvf_int)
    (pow_lt_one₀ hπ.norm_pos.le hπ.norm_lt_one hm_pos.ne') hWk_mod, hWk_mod⟩

/-- **Proposition 2** (`prop_rational`, `arXiv:2502.00768v3`, lines 1339–1431):
let $K$ be a Frobenius field with uniformizer $\pi$ of $\mathcal{O}_K$, let $a \in (E_{0, K})^n$
be MOM at zero with $\lVert a_j \rVert \le 1$ and strong Frobenius structure of period $h > 0$,
and let $f \in 1 + z K⟦z⟧$ solve $a$. Then for every integer $k \ge 0$, there exists
$Q_k \in K_0(z)$ of Gauss norm $1$ such that
$Q_k(z) \equiv \Lambda_p^{k h}(f(z)) / f(z) \pmod{\pi^{k h} \mathcal{O}_K⟦z⟧}$. -/
theorem exists_K0Subalgebra_iter_cartier_div_congr (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (hK : IsFrobeniusField p K)
    {π : K} (hπ : IsUniformizer π) {n : ℕ} [NeZero n] {a : Fin n → E0K p K}
    {h : ℕ} (hh : 0 < h) (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (ha_norm : ∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1)
    (hstrong : IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
      ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))))
    {f : K⟦X⟧} (hf0 : InOneAddZ K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0) (k : ℕ) :
    ∃ (Q : RatFunc K) (hQ : Q ∈ K0Subalgebra p K),
      ‖AnalyticElement.ofRatFunc Q‖ = 1 ∧
      ∀ d : ℕ, ∃ c ∈ intSubring K,
        PowerSeries.coeff d
          (e0kToPS p K ⟨AnalyticElement.ofRatFunc Q, ofRatFunc_mem_E0K p hQ⟩ -
            PowerSeries.cartier K (p ^ (k * h)) 0 f * invOneAddZ hf0) =
          π ^ (k * h) * c := by
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  have hf_memMF : MemMF p K f :=
    (memMF_iff p K f).mpr ⟨hf0, n, inferInstance, a, h, hh, ha_mom, hstrong, ha_norm, hf⟩
  have hf_int : InOneAddZInt K f := inOneAddZInt_of_memMF p K hf_memMF
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · have h1_mem : (1 : RatFunc K) ∈ K0Subalgebra p K := (K0Subalgebra p K).one_mem
    refine ⟨1, h1_mem, by simp, fun d ↦ ?_⟩
    have hcart1 : PowerSeries.cartier K 1 0 f = f :=
      PowerSeries.ext fun m ↦ by rw [PowerSeries.coeff_cartier, one_mul, add_zero]
    simp only [Nat.zero_mul, pow_zero, hcart1, mul_invOneAddZ hf0, one_mul]
    have h1_ps : e0kToPS p K ⟨AnalyticElement.ofRatFunc 1, ofRatFunc_mem_E0K p h1_mem⟩ = 1 := by
      rw [show (⟨AnalyticElement.ofRatFunc 1, ofRatFunc_mem_E0K p h1_mem⟩ : E0K p K) = 1 from
        Subtype.ext (map_one AnalyticElement.ofRatFunc), map_one]
    rw [h1_ps, sub_self, map_zero]
    exact ⟨0, (intSubring K).zero_mem, rfl⟩
  · have hkh_pos : 0 < k * h := mul_pos hk_pos hh
    obtain ⟨Tk, hTk_norm, hTk_det, hTk_ode⟩ :=
      exists_iter_gauge_prod_of_strongFrobeniusIdPeriod p K hh ha_mom hstrong k
    obtain ⟨r, u, hu_norm, hcart_iter, hlambda_eq⟩ :=
      exists_cartier_linear_comb_of_gauge p K hπ ha_mom hf0 hf (k * h) hTk_norm hTk_det hTk_ode
    have hA_mem : MemMK p K ((eulerCompanion a).map Subtype.val) :=
      memMK_eulerCompanion_of_strongFrobeniusIdPeriod p K hh ha_mom hstrong
    obtain ⟨Wk, hWk_norm, hWk_mod⟩ := exists_E0K_iter_cartier_div_mod p K hπ ha_mom hA_mem
      hf0 hf_int hf hkh_pos hTk_norm hu_norm hcart_iter hlambda_eq
    obtain ⟨Q, hQ, hQ_norm, hQ_congr⟩ :=
      exists_K0Subalgebra_norm_one_congr p hπ hkh_pos hWk_norm
    have hQW_mod : psModNormLe (‖π‖ ^ (k * h))
        (e0kToPS p K ⟨AnalyticElement.ofRatFunc Q, ofRatFunc_mem_E0K p hQ⟩) (e0kToPS p K Wk) :=
      psModNormLe_symm ((psModNormLe_iff _ _ _).mpr fun d ↦
        (hπ.exists_mem_intSubring_mul_iff (k * h) _).mp (hQ_congr d))
    have htot := psModNormLe_trans hQW_mod hWk_mod
    exact ⟨Q, hQ, hQ_norm, fun d ↦
      (hπ.exists_mem_intSubring_mul_iff (k * h) _).mpr ((psModNormLe_iff _ _ _).mp htot d)⟩

end RationalCartierCongruence

end Papers.arxiv_2502_00768
