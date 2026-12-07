module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.CoherenceBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Perron–Frobenius Energy Analysis for the Bukh–Cox Coherence Bound

This module formalizes the second-order tensor Gram inequality, quartic polynomial optimization,
and Perron–Frobenius eigenvector energy bound underlying the Bukh–Cox coherence lower bound
(`arXiv:2504.21084v2` / `main_v2.tex`, Section 2.2.5, Eq. (12), `eq:bukh`), proved under standard
Lean axioms.

## Main declarations

- `bukh_cox_subcase2b`: the spectral/Perron–Frobenius inequality for the Naimark complement `ψ`
  when `k^2 < n` (`k = n - d ≥ 2`) and `S_2 = ∑ ‖ψ_i‖^4` lies below the Cauchy–Schwarz threshold.
-/

public section

namespace Papers.arxiv_2504_21084

open scoped BigOperators InnerProductSpace RealInnerProductSpace ComplexOrder

private lemma card_upper_tri_two_mul (k : ℕ) :
    2 * Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} = k * (k + 1) := by
  let S1 : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≤ p.2
  let S2 : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.2 ≤ p.1
  have hunion : S1 ∪ S2 = Finset.univ := by ext p; simp [S1, S2, le_total]
  have hinter : S1 ∩ S2 = Finset.univ.filter fun p : Fin k × Fin k => p.1 = p.2 := by
    ext p; simp only [S1, S2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
  have hcard_swap : S2.card = S1.card :=
    Finset.card_bij (fun p _ => (p.2, p.1)) (fun _ hp => by simpa [S1, S2] using hp)
      (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => ⟨(q.2, q.1), by simpa [S1, S2] using hq, rfl⟩)
  have hcard_diag : (S1 ∩ S2).card = k := by
    rw [hinter]
    simpa using Finset.card_bij (s := Finset.univ.filter fun p : Fin k × Fin k => p.1 = p.2)
      (t := (Finset.univ : Finset (Fin k))) (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun p1 hp1 p2 hp2 h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h (hp1.symm.trans (h.trans hp2)))
      (fun a _ => ⟨(a, a), by simp, rfl⟩)
  have hci := Finset.card_union_add_card_inter S1 S2
  rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcard_swap, hcard_diag] at hci
  rw [Fintype.card_subtype]; change 2 * S1.card = k * (k + 1); linarith

private lemma sum_sq_eq_upper_tri (k : ℕ) (z : Fin k → ℂ) :
    (∑ a : Fin k, z a) ^ 2 =
      ∑ p : {p : Fin k × Fin k // p.1 ≤ p.2},
        (if p.1.1 = p.1.2 then (1 : ℂ) else 2) * (z p.1.1 * z p.1.2) := by
  rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type (f := fun p : Fin k × Fin k => z p.1 * z p.2)]
  let S1 : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≤ p.2
  let D : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 = p.2
  let U : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  let L : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.2 < p.1
  have hDU_disj : Disjoint D U := Finset.disjoint_filter.mpr fun p _ h1 h2 => (ne_of_lt h2) h1
  have hS1_eq : S1 = D ∪ U := by ext p; simp [S1, D, U, le_iff_eq_or_lt]
  have hS1L_disj : Disjoint S1 L := Finset.disjoint_filter.mpr fun p _ h1 h2 => not_le_of_gt h2 h1
  have huniv_eq : Finset.univ = S1 ∪ L := by ext p; simp [S1, L, le_or_gt]
  have hL_eq_U : ∑ p ∈ L, z p.1 * z p.2 = ∑ p ∈ U, z p.1 * z p.2 :=
    Finset.sum_nbij (fun p => (p.2, p.1)) (fun _ hp => by simpa [L, U] using hp)
      (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => ⟨(q.2, q.1), by simpa [L, U] using hq, rfl⟩)
      (fun p _ => mul_comm (z p.1) (z p.2))
  rw [huniv_eq, Finset.sum_union hS1L_disj, hL_eq_U, hS1_eq, Finset.sum_union hDU_disj]
  have hD_sum : ∑ p ∈ D, z p.1 * z p.2 =
      ∑ p ∈ D, (if p.1 = p.2 then (1 : ℂ) else 2) * (z p.1 * z p.2) :=
    Finset.sum_congr rfl fun p hp => by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
  have hU_sum : ∑ p ∈ U, z p.1 * z p.2 + ∑ p ∈ U, z p.1 * z p.2 =
      ∑ p ∈ U, (if p.1 = p.2 then (1 : ℂ) else 2) * (z p.1 * z p.2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [ne_of_lt hp, ↓reduceIte]; ring
  rw [add_assoc, hD_sum, hU_sum, ← Finset.sum_union hDU_disj, ← hS1_eq,
    Finset.sum_subtype S1 (p := fun p : Fin k × Fin k => p.1 ≤ p.2)
      (fun p => by simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and])]

private lemma sum_swap_four {N n : ℕ} (a b : Fin n → Fin n → Fin N → ℂ) :
    (∑ r : Fin N, ∑ s : Fin N, ∑ i : Fin n, ∑ j : Fin n, a i j r * b i j s) =
      ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin N, a i j r) * (∑ s : Fin N, b i j s) := by
  have h1 : ∀ r : Fin N,
      (∑ s : Fin N, ∑ i : Fin n, ∑ j : Fin n, a i j r * b i j s) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin N, a i j r * b i j s := fun r => by
    rw [Finset.sum_comm (f := fun s i => ∑ j : Fin n, a i j r * b i j s)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm (f := fun s j => a i j r * b i j s)
  simp_rw [h1]
  rw [Finset.sum_comm (f := fun r i => ∑ j : Fin n, ∑ s : Fin N, a i j r * b i j s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun r j => ∑ s : Fin N, a i j r * b i j s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm

private lemma sum_weighted_T_pow4_ge {k n : ℕ} (hk : 2 ≤ k) {h : Fin n → ℝ}
    (hh_nn : ∀ i, 0 ≤ h i) (hh_sum : ∑ i : Fin n, h i = (k : ℝ))
    {u : Fin n → ComplexSpace k} (hu_unit : ∀ i, 0 < h i → ‖u i‖ = 1)
    {T : Fin n → Fin n → ℝ} (hT_ge : ∀ i j, ‖⟪u i, u j⟫_ℂ‖ ^ 4 ≤ T i j ^ 4) :
    2 * (k : ℝ) / ((k : ℝ) + 1) ≤ ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 4 := by
  let SymIdx := {p : Fin k × Fin k // p.1 ≤ p.2}
  let N : ℕ := Fintype.card SymIdx
  let eN : Fin N ≃ SymIdx := (Fintype.equivFin SymIdx).symm
  let w : SymIdx → ℂ := fun p => if p.1.1 = p.1.2 then 1 else ((Real.sqrt 2 : ℝ) : ℂ)
  have hw_sq : ∀ p : SymIdx,
      w p * star (w p) = if p.1.1 = p.1.2 then (1 : ℂ) else 2 := fun p => by
    by_cases hp : p.1.1 = p.1.2
    · simp [w, hp]
    · simp only [w, hp, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  let v : Fin n → SymIdx → ℂ := fun i p =>
    ((Real.sqrt (h i) : ℝ) : ℂ) * w p * (u i p.1.1 * u i p.1.2)
  have hv_inner : ∀ i j : Fin n,
      ∑ p : SymIdx, v i p * star (v j p) =
        ((Real.sqrt (h i) * Real.sqrt (h j) : ℝ) : ℂ) * (star ⟪u i, u j⟫_ℂ) ^ 2 := fun i j => by
    have h1 : (∑ p : SymIdx, v i p * star (v j p)) =
        ((Real.sqrt (h i) * Real.sqrt (h j) : ℝ) : ℂ) *
          ∑ p : SymIdx, (if p.1.1 = p.1.2 then (1 : ℂ) else 2) *
            ((u i p.1.1 * star (u j p.1.1)) * (u i p.1.2 * star (u j p.1.2))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by
        dsimp [v]; simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        have hw := hw_sq p; simp only [Complex.star_def] at hw
        linear_combination ((Real.sqrt (h i) : ℂ) * (Real.sqrt (h j) : ℂ) * (u i p.1.1 *
          u i p.1.2 * (starRingEnd ℂ (u j p.1.1) * starRingEnd ℂ (u j p.1.2)))) * hw
    rw [h1, ← sum_sq_eq_upper_tri k (fun a => u i a * star (u j a))]
    congr 2; rw [PiLp.inner_apply, star_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [RCLike.inner_apply, starRingEnd_apply, star_mul', star_star, mul_comm]
  let X : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun r i => v i (eN r)
  let M : Matrix (Fin N) (Fin N) ℂ := X * X.conjTranspose
  have hM_psd : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have hM_rank : M.rank ≤ N := by
    rw [Matrix.rank_self_mul_conjTranspose]; exact Matrix.rank_le_height X
  have hM_tr : (M.trace).re = (k : ℝ) := by
    have htr : M.trace = ∑ i : Fin n, ((h i : ℝ) : ℂ) := by
      simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, X,
        Matrix.of_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [eN.sum_comp (fun p : SymIdx => v i p * star (v i p)), hv_inner i i]
      rcases eq_or_lt_of_le (hh_nn i) with hi0 | hipos
      · simp [← hi0]
      · have hui : ⟪u i, u i⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hu_unit i hipos]; norm_num
        rw [hui, star_one, one_pow, mul_one, Real.mul_self_sqrt (hh_nn i)]
    rw [htr, Complex.re_sum]; simp only [Complex.ofReal_re]; exact hh_sum
  have hM_sq_tr : ((M * M).trace).re ≤ ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 4 := by
    have htr2 : (M * M).trace =
        ∑ i : Fin n, ∑ j : Fin n, (((h i * h j * ‖⟪u i, u j⟫_ℂ‖ ^ 4 : ℝ) : ℂ)) := by
      simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, X,
        Matrix.of_apply]
      calc
        (∑ r : Fin N, ∑ s : Fin N,
            (∑ i : Fin n, v i (eN r) * star (v i (eN s))) *
            (∑ j : Fin n, v j (eN s) * star (v j (eN r))))
          = ∑ r : Fin N, ∑ s : Fin N, ∑ i : Fin n, ∑ j : Fin n,
              (v i (eN r) * star (v j (eN r))) * (v j (eN s) * star (v i (eN s))) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (∑ r : Fin N, v i (eN r) * star (v j (eN r))) *
              (∑ s : Fin N, v j (eN s) * star (v i (eN s))) :=
            sum_swap_four (fun i j r => v i (eN r) * star (v j (eN r)))
              (fun i j s => v j (eN s) * star (v i (eN s)))
        _ = ∑ i : Fin n, ∑ j : Fin n, (((h i * h j * ‖⟪u i, u j⟫_ℂ‖ ^ 4 : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [eN.sum_comp (fun p : SymIdx => v i p * star (v j p)),
              eN.sum_comp (fun p : SymIdx => v j p * star (v i p)),
              hv_inner i j, hv_inner j i]
            simp only [Complex.star_def]; rw [inner_conj_symm (u i) (u j)]
            have hnorm_sq : starRingEnd ℂ ⟪u i, u j⟫_ℂ * ⟪u i, u j⟫_ℂ =
                ((‖⟪u i, u j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
            have hsq1 : (Real.sqrt (h i) : ℂ) * (Real.sqrt (h i) : ℂ) = (h i : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hh_nn i)]
            have hsq2 : (Real.sqrt (h j) : ℂ) * (Real.sqrt (h j) : ℂ) = (h j : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hh_nn j)]
            simp only [Complex.ofReal_mul]
            rw [show ((Real.sqrt (h i) : ℂ) * (Real.sqrt (h j) : ℂ) *
                  (starRingEnd ℂ ⟪u i, u j⟫_ℂ) ^ 2) *
                  ((Real.sqrt (h j) : ℂ) * (Real.sqrt (h i) : ℂ) * ⟪u i, u j⟫_ℂ ^ 2) =
                ((Real.sqrt (h i) : ℂ) * (Real.sqrt (h i) : ℂ)) *
                  ((Real.sqrt (h j) : ℂ) * (Real.sqrt (h j) : ℂ)) *
                  (starRingEnd ℂ ⟪u i, u j⟫_ℂ * ⟪u i, u j⟫_ℂ) ^ 2 by ring,
              hsq1, hsq2, hnorm_sq]
            push_cast; ring
    rw [htr2, Complex.re_sum]; simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hT_ge i j) (mul_nonneg (hh_nn i) (hh_nn j))
  have hcs := sq_trace_le_rank_mul_trace_sq hM_psd; rw [hM_tr] at hcs
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have htr_nn : 0 ≤ ((M * M).trace).re := by
    nlinarith [show (0 : ℝ) ≤ M.rank from Nat.cast_nonneg _]
  have hstep1 : (k : ℝ) ^ 2 ≤ (N : ℝ) * ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 4 :=
    hcs.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hM_rank) htr_nn).trans
      (mul_le_mul_of_nonneg_left hM_sq_tr (Nat.cast_nonneg _)))
  have hN_card : 2 * (N : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast card_upper_tri_two_mul k
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have h2 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 2)
  have hmul2 : (k : ℝ) * (2 * (k : ℝ)) ≤
      (k : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 4) * ((k : ℝ) + 1)) := by
    set W := ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 4
    calc (k : ℝ) * (2 * (k : ℝ)) = 2 * (k : ℝ) ^ 2 := by ring
      _ ≤ 2 * ((N : ℝ) * W) := h2
      _ = (2 * (N : ℝ)) * W := by ring
      _ = (k : ℝ) * (W * ((k : ℝ) + 1)) := by rw [hN_card]; ring
  exact le_of_mul_le_mul_left hmul2 hk_pos

private lemma quartic_poly_bound {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let s := Real.sqrt ((k : ℝ) + 1); let u0 := 1 / s
    t ^ 4 + 2 * u0 * (1 + 2 * u0 + u0 ^ 2) * t -
      (u0 ^ 2 * (1 + 2 * u0) + (1 + 2 * u0 + 3 * u0 ^ 2) * t ^ 2) ≤ 0 := by
  intro s u0
  have hu0_pos : 0 < u0 := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have _ := hk
  have hprod_nn : 0 ≤ (1 - t) * (t - u0) ^ 2 * (t + 1 + 2 * u0) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg _)) (by linarith)
  linarith [show t ^ 4 + 2 * u0 * (1 + 2 * u0 + u0 ^ 2) * t -
      (u0 ^ 2 * (1 + 2 * u0) + (1 + 2 * u0 + 3 * u0 ^ 2) * t ^ 2) =
      -((1 - t) * (t - u0) ^ 2 * (t + 1 + 2 * u0)) by ring]

private lemma weighted_T_le_bukh_cox_C {k n : ℕ} (hk : 2 ≤ k) {h : Fin n → ℝ}
    (hh_nn : ∀ i, 0 ≤ h i) (hh_sum : ∑ i : Fin n, h i = (k : ℝ))
    {u : Fin n → ComplexSpace k} (hu_unit : ∀ i, 0 < h i → ‖u i‖ = 1)
    {T : Fin n → Fin n → ℝ} (hT_nn : ∀ i j, 0 ≤ T i j) (hT_le : ∀ i j, T i j ≤ 1)
    (hT_ge : ∀ i j, ‖⟪u i, u j⟫_ℂ‖ ^ 4 ≤ T i j ^ 4)
    (hW2_eq : ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 2 = (k : ℝ)) :
    ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ≤
      1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set s : ℝ := Real.sqrt ((k : ℝ) + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hk1_pos
  have hs_sq : s ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_pos.le
  set u0 : ℝ := 1 / s
  set W4 : ℝ := ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 4
  set W1 : ℝ := ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j
  have hW4_lb : 2 * (k : ℝ) / ((k : ℝ) + 1) ≤ W4 :=
    sum_weighted_T_pow4_ge hk hh_nn hh_sum hu_unit hT_ge
  let A0 : ℝ := u0 ^ 2 * (1 + 2 * u0)
  let B0 : ℝ := 2 * u0 * (1 + 2 * u0 + u0 ^ 2)
  let C0 : ℝ := 1 + 2 * u0 + 3 * u0 ^ 2
  have hpoly_sum : W4 + B0 * W1 ≤ A0 * (k : ℝ) ^ 2 + C0 * (k : ℝ) := by
    have hpt : ∀ i j,
        h i * h j * T i j ^ 4 + B0 * (h i * h j * T i j) ≤
          A0 * (h i * h j) + C0 * (h i * h j * T i j ^ 2) := fun i j => by
      have hq := quartic_poly_bound hk (hT_nn i j) (hT_le i j); dsimp only at hq
      have hm := mul_le_mul_of_nonneg_left hq (mul_nonneg (hh_nn i) (hh_nn j))
      linarith [show h i * h j * (T i j ^ 4 + B0 * T i j - (A0 + C0 * T i j ^ 2)) =
        (h i * h j * T i j ^ 4 + B0 * (h i * h j * T i j)) -
          (A0 * (h i * h j) + C0 * (h i * h j * T i j ^ 2)) by ring]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hW2_eq] at hsum
    dsimp [W4, W1]
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hh_sum, ← sq] at hsum ⊢
    exact hsum
  have hB0_pos : 0 < B0 := by dsimp [B0, u0]; positivity
  have halg : A0 * (k : ℝ) ^ 2 + C0 * (k : ℝ) - 2 * (k : ℝ) / ((k : ℝ) + 1) =
      B0 * (1 + ((k : ℝ) - 1) * s) := by
    have hk_eq : (k : ℝ) = s ^ 2 - 1 := by linarith [hs_sq]
    rw [hk_eq]; dsimp [A0, B0, C0, u0]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs2_ne : s ^ 2 - 1 + 1 ≠ 0 := by linarith [hs_sq, hk1_pos]
    field_simp; ring
  exact le_of_mul_le_mul_left (by linarith : B0 * W1 ≤ B0 * (1 + ((k : ℝ) - 1) * s)) hB0_pos

private lemma perron_delta_term_bound {hi row avg sqn sqk : ℝ}
    (hhi_nn : 0 ≤ hi) (hhi_ub : hi < (5 / 4) * avg) (havg_pos : 0 < avg)
    (hrow_nn : 0 ≤ row) (hrow_le : row ≤ sqn) (hsqk_nn : 0 ≤ sqk)
    (havg_mul : Real.sqrt avg * sqn = sqk) :
    (Real.sqrt hi * row) * (Real.sqrt hi - Real.sqrt avg) ^ 2 ≤
      (4 / 9) * (sqk / avg) * (hi - avg) ^ 2 := by
  have hsq1 : Real.sqrt hi ^ 2 = hi := Real.sq_sqrt hhi_nn
  have hsq2 : Real.sqrt avg ^ 2 = avg := Real.sq_sqrt havg_pos.le
  have hdiff_fac : hi - avg = (Real.sqrt hi - Real.sqrt avg) * (Real.sqrt hi + Real.sqrt avg) := by
    calc hi - avg = Real.sqrt hi ^ 2 - Real.sqrt avg ^ 2 := by rw [hsq1, hsq2]
      _ = _ := by ring
  have hw_of : ∀ c : ℝ, 0 ≤ c → Real.sqrt hi ≤ c * Real.sqrt avg →
      Real.sqrt hi * row ≤ c * sqk := fun c hc hhi_c =>
    (mul_le_mul hhi_c hrow_le hrow_nn (by positivity)).trans_eq (by rw [mul_assoc, havg_mul])
  have hδ_of : ∀ c : ℝ, 0 < c → c * Real.sqrt avg ≤ Real.sqrt hi + Real.sqrt avg →
      (Real.sqrt hi - Real.sqrt avg) ^ 2 ≤ (1 / c ^ 2) * ((hi - avg) ^ 2 / avg) := by
    intro c hc hsum_lb
    have hsq_lb := pow_le_pow_left₀ (by positivity) hsum_lb 2
    rw [mul_pow, hsq2] at hsq_lb
    have hmul := mul_le_mul_of_nonneg_left hsq_lb (sq_nonneg (Real.sqrt hi - Real.sqrt avg))
    have hsq_eq : (Real.sqrt hi - Real.sqrt avg) ^ 2 * (Real.sqrt hi + Real.sqrt avg) ^ 2 =
        (hi - avg) ^ 2 := by rw [hdiff_fac]; ring
    rw [show (1 / c ^ 2) * ((hi - avg) ^ 2 / avg) = (hi - avg) ^ 2 / (c ^ 2 * avg) by ring,
      le_div_iff₀ (mul_pos (sq_pos_of_pos hc) havg_pos)]
    exact hmul.trans_eq hsq_eq
  have hmul_c : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → Real.sqrt hi * row ≤ c₁ * sqk →
      (Real.sqrt hi - Real.sqrt avg) ^ 2 ≤ c₂ * ((hi - avg) ^ 2 / avg) → c₁ * c₂ ≤ 4 / 9 →
      (Real.sqrt hi * row) * (Real.sqrt hi - Real.sqrt avg) ^ 2 ≤
        (4 / 9) * (sqk / avg) * (hi - avg) ^ 2 := by
    intro c₁ c₂ hc₁ hw_le hδ_le hc_le
    have h1 := mul_le_mul hw_le hδ_le (sq_nonneg _) (by positivity)
    rw [show (c₁ * sqk) * (c₂ * ((hi - avg) ^ 2 / avg)) =
      (c₁ * c₂) * ((sqk / avg) * (hi - avg) ^ 2) by ring] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_eq (by ring))
  by_cases h1 : hi < (1 / 16) * avg
  · have hhi : Real.sqrt hi ≤ (1 / 4) * Real.sqrt avg :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hδ_le : (Real.sqrt hi - Real.sqrt avg) ^ 2 ≤ avg := by
      nlinarith [Real.sqrt_le_sqrt (by linarith : hi ≤ avg), Real.sqrt_nonneg hi, hsq2]
    have havg_le : avg ≤ (16 / 9) * ((hi - avg) ^ 2 / avg) := by
      rw [mul_div_assoc', le_div_iff₀ havg_pos]; nlinarith
    exact hmul_c (1 / 4) (16 / 9) (by norm_num)
      (hw_of (1 / 4) (by norm_num) hhi) (hδ_le.trans havg_le) (by norm_num)
  · push Not at h1
    by_cases h2 : hi < (1 / 4) * avg
    · have hhi_ub' : Real.sqrt hi ≤ (1 / 2) * Real.sqrt avg :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hhi_lb : (1 / 4) * Real.sqrt avg ≤ Real.sqrt hi :=
        (Real.le_sqrt (by positivity) hhi_nn).mpr (by nlinarith)
      exact hmul_c (1 / 2) (1 / (5 / 4) ^ 2) (by norm_num)
        (hw_of (1 / 2) (by norm_num) hhi_ub') (hδ_of (5 / 4) (by norm_num) (by linarith))
        (by norm_num)
    · push Not at h2
      by_cases h3 : hi ≤ avg
      · have hhi_ub' : Real.sqrt hi ≤ 1 * Real.sqrt avg := by simpa using Real.sqrt_le_sqrt h3
        have hhi_lb : (1 / 2) * Real.sqrt avg ≤ Real.sqrt hi :=
          (Real.le_sqrt (by positivity) hhi_nn).mpr (by nlinarith)
        exact hmul_c 1 (1 / (3 / 2) ^ 2) zero_le_one
          (hw_of 1 zero_le_one hhi_ub') (hδ_of (3 / 2) (by norm_num) (by linarith)) (by norm_num)
      · push Not at h3
        have hhi_ub' : Real.sqrt hi ≤ (9 / 8) * Real.sqrt avg :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        have hhi_lb : Real.sqrt avg ≤ Real.sqrt hi := Real.sqrt_le_sqrt h3.le
        exact hmul_c (9 / 8) (1 / 2 ^ 2) (by norm_num)
          (hw_of (9 / 8) (by norm_num) hhi_ub') (hδ_of 2 (by norm_num) (by linarith)) (by norm_num)

private lemma perron_energy_bound {k n : ℕ} (hk2 : 2 ≤ k) (hnk : k ^ 2 < n) {μ : ℝ}
    (hμ_pos : 0 < μ) {h : Fin n → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_sum : ∑ i : Fin n, h i = (k : ℝ))
    {T : Fin n → Fin n → ℝ} (hT_nn : ∀ i j, 0 ≤ T i j) (hT_le : ∀ i j, T i j ≤ 1)
    (hT_symm : ∀ i j, T i j = T j i) (hT_diag : ∀ i, T i i = 1)
    (hoff_T_sq : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, h j * T i j ^ 2 ≤ 1)
    (hW_le_C : ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ≤
      1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1))
    (hrow_T : ∀ i : Fin n,
      (1 + 1 / μ) * Real.sqrt (h i) ≤ ∑ j : Fin n, T i j * Real.sqrt (h j)) :
    (k : ℝ) ^ 2 ≤
      μ * ((n : ℝ) * (1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) - (k : ℝ) ^ 2) := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn_gt_k2 : (k : ℝ) ^ 2 < n := by exact_mod_cast hnk
  have hn_pos : (0 : ℝ) < n := by nlinarith
  let S2 : ℝ := ∑ i : Fin n, h i ^ 2
  have hS2_lb : (k : ℝ) ^ 2 ≤ (n : ℝ) * S2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := h)
    simp only [Finset.card_univ, Fintype.card_fin, hh_sum] at hcs; exact hcs
  let C : ℝ := 1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)
  have hquad_id :
      (∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j) =
        (∑ i : Fin n, (∑ j : Fin n, T i j * Real.sqrt (h i) * Real.sqrt (h j)) * h i) -
          (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
            T i j * Real.sqrt (h i) * Real.sqrt (h j) *
              (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2 := by
    have hsym_sum :
        (∑ i : Fin n, ∑ j : Fin n, T i j * Real.sqrt (h j) * Real.sqrt (h i) ^ 3) =
          ∑ i : Fin n, ∑ j : Fin n, T i j * Real.sqrt (h i) * Real.sqrt (h j) ^ 3 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hT_symm j i]
    have hexp1 :
        (∑ i : Fin n, (∑ j : Fin n, T i j * Real.sqrt (h i) * Real.sqrt (h j)) * h i) =
          ∑ i : Fin n, ∑ j : Fin n, T i j * Real.sqrt (h j) * Real.sqrt (h i) ^ 3 :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination T i j * Real.sqrt (h i) * Real.sqrt (h j) *
          (Real.sq_sqrt (hh_nn i)).symm
    have hexp2 :
        (∑ i : Fin n, ∑ j : Fin n,
            T i j * Real.sqrt (h i) * Real.sqrt (h j) *
              (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, (T i j * Real.sqrt (h j) * Real.sqrt (h i) ^ 3 +
            T i j * Real.sqrt (h i) * Real.sqrt (h j) ^ 3 - 2 * (h i * h j * T i j)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        linear_combination 2 * T i j * (h j * (Real.sq_sqrt (hh_nn i)).symm +
          Real.sqrt (h i) ^ 2 * (Real.sq_sqrt (hh_nn j)).symm)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hexp2
    linarith [hexp1, hexp2, hsym_sum]
  have hS2_quad :
      (1 + 1 / μ) * S2 ≤
        C + (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
          T i j * Real.sqrt (h i) * Real.sqrt (h j) * (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2 := by
    have h1 : (1 + 1 / μ) * S2 ≤
        ∑ i : Fin n, (∑ j : Fin n, T i j * Real.sqrt (h i) * Real.sqrt (h j)) * h i := by
      dsimp [S2]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have hr := mul_le_mul_of_nonneg_left (hrow_T i) (Real.sqrt_nonneg (h i))
      rw [← mul_assoc, mul_comm (Real.sqrt (h i)) (1 + 1 / μ), mul_assoc,
        Real.mul_self_sqrt (hh_nn i), Finset.mul_sum] at hr
      have hr' : (1 + 1 / μ) * h i ≤ ∑ j : Fin n, T i j * Real.sqrt (h i) * Real.sqrt (h j) :=
        hr.trans_eq (Finset.sum_congr rfl fun j _ => by ring)
      exact (by ring : (1 + 1 / μ) * h i ^ 2 = ((1 + 1 / μ) * h i) * h i).trans_le
        (mul_le_mul_of_nonneg_right hr' (hh_nn i))
    change ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ≤ C at hW_le_C
    linarith [h1, hquad_id, hW_le_C]
  have hlam_bound : (1 + 1 / μ) * (k : ℝ) ^ 2 ≤ (n : ℝ) * C := by
    by_cases hk15 : k ≤ 15
    · have hdiff_le :
          (1 / 2) * (∑ i : Fin n, ∑ j : Fin n,
              T i j * Real.sqrt (h i) * Real.sqrt (h j) *
                (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2) ≤
            (1 / 4) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) := by
        have hpt : ∀ i j : Fin n,
            T i j * Real.sqrt (h i) * Real.sqrt (h j) *
              (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2 ≤ (1 / 4) * (h i - h j) ^ 2 := fun i j => by
          set a := Real.sqrt (h i); set b := Real.sqrt (h j)
          have h_id : (h i - h j) ^ 2 - 4 * (a * b * (a - b) ^ 2) = (a - b) ^ 4 := by
            rw [← Real.sq_sqrt (hh_nn i), ← Real.sq_sqrt (hh_nn j)]; ring
          have hinner : a * b * (a - b) ^ 2 ≤ (1 / 4) * (h i - h j) ^ 2 := by
            linarith [sq_nonneg ((a - b) ^ 2)]
          have hmul1 := mul_le_mul_of_nonneg_left hinner (hT_nn i j)
          nlinarith [hT_le i j, sq_nonneg (h i - h j)]
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt i j
        have hsum_sq : (∑ i : Fin n, ∑ j : Fin n, (h i - h j) ^ 2) =
            2 * ((n : ℝ) * S2 - (k : ℝ) ^ 2) := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
            hh_sum]
          dsimp [S2]; ring
        simp only [← Finset.mul_sum, hsum_sq] at hsum; linarith
      have h4C_ge : (k : ℝ) ^ 2 ≤ 4 * C := by
        dsimp [C]; have hk_le15 : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
        have hs_ge : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
          (Real.le_sqrt zero_le_one hk1_pos.le).mpr (by linarith)
        nlinarith [Real.sq_sqrt hk1_pos.le]
      have hS2_le : (1 + 1 / μ) * S2 ≤ C + (1 / 4) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) := by
        linarith [hS2_quad, hdiff_le]
      have hmul_n : (1 + 1 / μ) * ((n : ℝ) * S2) ≤
          (n : ℝ) * C + ((n : ℝ) / 4) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) :=
        (by ring : (1 + 1 / μ) * ((n : ℝ) * S2) = (n : ℝ) * ((1 + 1 / μ) * S2)).trans_le
          ((mul_le_mul_of_nonneg_left hS2_le hn_pos.le).trans_eq (by ring))
      by_contra hlt; push Not at hlt
      have h4_le : (n : ℝ) / 4 ≤ 1 + 1 / μ := by
        have hnk4 : (n : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) * (4 * C) :=
          mul_le_mul_of_nonneg_left h4C_ge hn_pos.le
        have hlt' : ((n : ℝ) / 4) * (k : ℝ) ^ 2 < (1 + 1 / μ) * (k : ℝ) ^ 2 := by
          linarith [hnk4, hlt]
        exact (lt_of_mul_lt_mul_right hlt' (sq_nonneg (k : ℝ))).le
      have h2 : ((n : ℝ) / 4) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) ≤
          (1 + 1 / μ) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h4_le (sub_nonneg.mpr hS2_lb)
      have hdiff_id : (1 + 1 / μ) * ((n : ℝ) * S2) -
          (1 + 1 / μ) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) = (1 + 1 / μ) * (k : ℝ) ^ 2 := by ring
      linarith [hmul_n, h2, hdiff_id, hlt]
    · have hk16 : 16 ≤ k := by omega
      have hk_ge16 : (16 : ℝ) ≤ k := by exact_mod_cast hk16
      let avg : ℝ := (k : ℝ) / (n : ℝ)
      have havg_pos : 0 < avg := div_pos hk_pos hn_pos
      have hrow_sqrt : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, T i j * Real.sqrt (h j) ≤ Real.sqrt (n : ℝ) := fun i => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i)
          (fun j => T i j * Real.sqrt (h j)) (fun _ => (1 : ℝ))
        simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
        have hsq1 : (∑ j ∈ Finset.univ.erase i, (T i j * Real.sqrt (h j)) ^ 2) ≤ 1 :=
          (Finset.sum_congr rfl fun j _ => by
            rw [mul_pow, Real.sq_sqrt (hh_nn j)]; ring).trans_le (hoff_T_sq i)
        have hcard : (((Finset.univ.erase i).card : ℝ)) ≤ (n : ℝ) := by
          rw [card_erase_real (by omega : 1 ≤ n)]; linarith
        have hsq_le : (∑ j ∈ Finset.univ.erase i, T i j * Real.sqrt (h j)) ^ 2 ≤
            Real.sqrt (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]
          exact hcs.trans ((mul_le_mul hsq1 hcard (Nat.cast_nonneg _) zero_le_one).trans_eq
            (one_mul _))
        exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg _)
      by_cases hex_large : ∃ i0 : Fin n, (5 / 4) * avg ≤ h i0
      · obtain ⟨i0, hi0_ge⟩ := hex_large
        have hsqrt_i0 : (10 / 9) * Real.sqrt avg ≤ Real.sqrt (h i0) :=
          (Real.le_sqrt (by positivity) (hh_nn i0)).mpr (by nlinarith [Real.sq_sqrt havg_pos.le])
        have hrow0 := hrow_T i0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hT_diag i0, one_mul] at hrow0
        have hinv_sqrt : (1 / μ) * ((10 / 9) * Real.sqrt avg) ≤ Real.sqrt (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hsqrt_i0 (by positivity)).trans
            (by linarith [hrow0, hrow_sqrt i0])
        have hinv_le : 1 / μ ≤ (9 / 10) * ((n : ℝ) / Real.sqrt (k : ℝ)) := by
          have hsq_le : (1 / μ) ^ 2 ≤ ((9 / 10) * ((n : ℝ) / Real.sqrt (k : ℝ))) ^ 2 := by
            have hsq1 := pow_le_pow_left₀ (by positivity) hinv_sqrt 2
            rw [mul_pow, mul_pow, Real.sq_sqrt havg_pos.le, Real.sq_sqrt hn_pos.le] at hsq1
            rw [div_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hk_pos.le]
            have hne_n := hn_pos.ne'; have hne_k := hk_pos.ne'
            have hmul := mul_le_mul_of_nonneg_left hsq1
              (by positivity : (0 : ℝ) ≤ (81 / 100) * ((n : ℝ) / (k : ℝ)))
            dsimp [avg] at hmul; field_simp at hmul ⊢; linarith
          exact le_of_sq_le_sq hsq_le (by positivity)
        have hterm : (9 / 10) * ((n : ℝ) / Real.sqrt (k : ℝ)) * (k : ℝ) ^ 2 ≤
            (n : ℝ) * (((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) := by
          rw [show (9 / 10) * ((n : ℝ) / Real.sqrt (k : ℝ)) * (k : ℝ) ^ 2 =
                (n : ℝ) * (((9 / 10) * (k : ℝ)) * Real.sqrt (k : ℝ)) by
              have hne := (Real.sqrt_pos.mpr hk_pos).ne'
              field_simp; rw [Real.sq_sqrt hk_pos.le]]
          have h910 : (9 / 10) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
          have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
          have hs_le := Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
          gcongr
        calc (1 + 1 / μ) * (k : ℝ) ^ 2
            ≤ (1 + (9 / 10) * ((n : ℝ) / Real.sqrt (k : ℝ))) * (k : ℝ) ^ 2 := by gcongr
          _ = (k : ℝ) ^ 2 + (9 / 10) * ((n : ℝ) / Real.sqrt (k : ℝ)) * (k : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) * 1 + (n : ℝ) * (((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) := by
                linarith [hn_gt_k2]
          _ = (n : ℝ) * C := by dsimp [C]; ring
      · push Not at hex_large
        let δ : Fin n → ℝ := fun i => Real.sqrt (h i) - Real.sqrt avg
        have hsqrt_avg_mul : Real.sqrt avg * Real.sqrt (n : ℝ) = Real.sqrt (k : ℝ) := by
          rw [← Real.sqrt_mul havg_pos.le]; congr 1; dsimp [avg]
          have hne := hn_pos.ne'; field_simp
        have hvar_eq : (∑ i : Fin n, (h i - avg) ^ 2) =
            ((n : ℝ) * S2 - (k : ℝ) ^ 2) / (n : ℝ) := by
          have hexp : ∀ i : Fin n, (h i - avg) ^ 2 = h i ^ 2 - 2 * avg * h i + avg ^ 2 :=
            fun _ => by ring
          simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hh_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [avg, S2]; have hne := hn_pos.ne'; field_simp; ring
        have herr_sqrt :
            (1 / 2) * (∑ i : Fin n, ∑ j : Fin n,
                T i j * Real.sqrt (h i) * Real.sqrt (h j) *
                  (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2) ≤
              ((8 / 9) / Real.sqrt (k : ℝ)) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) := by
          let w : Fin n → Fin n → ℝ := fun i j =>
            if i = j then 0 else T i j * Real.sqrt (h i) * Real.sqrt (h j)
          have hw_symm : ∀ i j, w i j = w j i := fun i j => by
            dsimp [w]; by_cases hij : i = j
            · subst hij; simp
            · simp only [hij, Ne.symm hij, ↓reduceIte, hT_symm i j]; ring
          have hpt : ∀ i j : Fin n,
              T i j * Real.sqrt (h i) * Real.sqrt (h j) *
                (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2 ≤
                2 * (w i j * δ i ^ 2 + w i j * δ j ^ 2) := fun i j => by
            dsimp [w]; by_cases hij : i = j
            · subst hij; simp
            · simp only [hij, ↓reduceIte]
              have hsq : (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2 ≤ 2 * (δ i ^ 2 + δ j ^ 2) := by
                dsimp [δ]; nlinarith [sq_nonneg ((Real.sqrt (h i) - Real.sqrt avg) +
                  (Real.sqrt (h j) - Real.sqrt avg))]
              have := mul_le_mul_of_nonneg_left hsq (mul_nonneg
                (mul_nonneg (hT_nn i j) (Real.sqrt_nonneg (h i))) (Real.sqrt_nonneg (h j)))
              linarith
          have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
            Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt i j
          have hsym2 : (∑ i : Fin n, ∑ j : Fin n, w i j * δ j ^ 2) =
              ∑ i : Fin n, ∑ j : Fin n, w i j * δ i ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by rw [hw_symm j i]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsym2] at hsum
          have hrow_w : ∀ i : Fin n, (∑ j : Fin n, w i j * δ i ^ 2) =
              (Real.sqrt (h i) * ∑ j ∈ Finset.univ.erase i, T i j * Real.sqrt (h j)) * δ i ^ 2 :=
            fun i => by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              simp only [w, ↓reduceIte, zero_mul, zero_add, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j hj => by
                rw [ite_eq_right_iff.mpr fun h => False.elim ((Finset.ne_of_mem_erase hj).symm h)]
                ring
          simp only [hrow_w] at hsum
          have hsum_i := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
            perron_delta_term_bound (hh_nn i) (hex_large i) havg_pos
              (Finset.sum_nonneg fun j _ => mul_nonneg (hT_nn i j) (Real.sqrt_nonneg _))
              (hrow_sqrt i) (Real.sqrt_nonneg _) hsqrt_avg_mul
          rw [← Finset.mul_sum, hvar_eq] at hsum_i
          have hrhs_eq : 2 * ((4 / 9) * (Real.sqrt (k : ℝ) / avg) *
              (((n : ℝ) * S2 - (k : ℝ) ^ 2) / (n : ℝ))) =
              ((8 / 9) / Real.sqrt (k : ℝ)) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) := by
            dsimp [avg]; have hne_n := hn_pos.ne'; have hne_k := hk_pos.ne'
            have hne_sk := (Real.sqrt_pos.mpr hk_pos).ne'
            have hsqk := Real.sq_sqrt hk_pos.le; field_simp; rw [hsqk]; ring
          linarith
        have h89_le_C : (8 / 9) / Real.sqrt (k : ℝ) ≤ C / (k : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hk_pos),
            show ((8 / 9) / Real.sqrt (k : ℝ)) * (k : ℝ) ^ 2 =
                ((8 / 9) * (k : ℝ)) * Real.sqrt (k : ℝ) by
              have hne := (Real.sqrt_pos.mpr hk_pos).ne'
              field_simp; rw [Real.sq_sqrt hk_pos.le]]
          have h89 : (8 / 9) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
          have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
          have hs_le := Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
          have hmul : ((8 / 9) * (k : ℝ)) * Real.sqrt (k : ℝ) ≤
              ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1) := by gcongr
          dsimp [C]; linarith
        have herr_final :
            (1 / 2) * (∑ i : Fin n, ∑ j : Fin n,
                T i j * Real.sqrt (h i) * Real.sqrt (h j) *
                  (Real.sqrt (h i) - Real.sqrt (h j)) ^ 2) ≤
              (C / (k : ℝ) ^ 2) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) :=
          herr_sqrt.trans (mul_le_mul_of_nonneg_right h89_le_C (by linarith))
        have hS2_le : (1 + 1 / μ) * S2 ≤ C + (C / (k : ℝ) ^ 2) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) := by
          linarith [hS2_quad, herr_final]
        have hmul_n : (1 + 1 / μ) * ((n : ℝ) * S2) ≤
            (n : ℝ) * C + ((n : ℝ) * C / (k : ℝ) ^ 2) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) :=
          (by ring : (1 + 1 / μ) * ((n : ℝ) * S2) = (n : ℝ) * ((1 + 1 / μ) * S2)).trans_le
            ((mul_le_mul_of_nonneg_left hS2_le hn_pos.le).trans_eq (by ring))
        by_contra hlt; push Not at hlt
        have h1 : (n : ℝ) * C / (k : ℝ) ^ 2 < 1 + 1 / μ :=
          (div_lt_iff₀ (sq_pos_of_pos hk_pos)).mpr hlt
        have h2 : ((n : ℝ) * C / (k : ℝ) ^ 2) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) ≤
            (1 + 1 / μ) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h1.le (by linarith)
        have hdiff_id : (1 + 1 / μ) * ((n : ℝ) * S2) -
            (1 + 1 / μ) * ((n : ℝ) * S2 - (k : ℝ) ^ 2) = (1 + 1 / μ) * (k : ℝ) ^ 2 := by ring
        linarith [hmul_n, h2, hdiff_id, hlt]
  have hmul_μ := mul_le_mul_of_nonneg_left hlam_bound hμ_pos.le
  have hcancel : μ * ((1 + 1 / μ) * (k : ℝ) ^ 2) = μ * (k : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
    have hne := hμ_pos.ne'; field_simp
  linarith

/-- Perron–Frobenius subcase reduction for the Bukh–Cox bound: given a Naimark-complement family
`ψ : Fin n → ℂ^k` (`2 ≤ k`, `k^2 < n`) with trace `k`, Parseval/Bessel identity, row off-diagonal
`ℓ²` identity, and coherence row bound `‖ψ i‖^2 ≤ μ ∑_{j ≠ i} |⟪ψ i, ψ j⟫|`, we obtain
`k^2 ≤ μ (n (1 + (k - 1) √(k + 1)) - k^2)`. -/
theorem bukh_cox_subcase2b {k n : ℕ} (hk2 : 2 ≤ k) (hnk : k ^ 2 < n) {μ : ℝ} (hμ_nn : 0 ≤ μ)
    (ψ : Fin n → ComplexSpace k)
    (hψ_trace : ∑ i : Fin n, ‖ψ i‖ ^ 2 = (k : ℝ))
    (hψ_bessel : ∀ w : ComplexSpace k, ∑ j : Fin n, ‖⟪w, ψ j⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2)
    (hoff_sq_sum : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ ^ 2 = ‖ψ i‖ ^ 2 * (1 - ‖ψ i‖ ^ 2))
    (hrow_eq : ∀ i : Fin n,
      ‖ψ i‖ ^ 2 ≤ μ * ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖) :
    (k : ℝ) ^ 2 ≤
      μ * ((n : ℝ) * (1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) - (k : ℝ) ^ 2) := by
  let h : Fin n → ℝ := fun i => ‖ψ i‖ ^ 2
  have hh_nn : ∀ i, 0 ≤ h i := fun i => sq_nonneg _
  have hex_pos : ∃ i0 : Fin n, 0 < h i0 := by
    by_contra hnot; push Not at hnot
    have hsum_le : ∑ i : Fin n, ‖ψ i‖ ^ 2 ≤ 0 := Finset.sum_nonpos fun i _ => hnot i
    rw [hψ_trace] at hsum_le
    exact absurd hsum_le (not_le_of_gt (by exact_mod_cast (by omega : 0 < k)))
  obtain ⟨i0, hi0_pos⟩ := hex_pos
  have hμ_pos : 0 < μ := by
    have hr := hrow_eq i0
    by_contra hnot; rw [le_antisymm (not_lt.mp hnot) hμ_nn, zero_mul] at hr; linarith [hi0_pos]
  let e0 : ComplexSpace k :=
    WithLp.toLp 2 fun s : Fin k => if s = ⟨0, by omega⟩ then (1 : ℂ) else 0
  have he0_norm : ‖e0‖ = 1 := by
    have hnsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [e0]
      · intro s _ hs; simp [e0, hs]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    nlinarith [norm_nonneg e0]
  let u : Fin n → ComplexSpace k := fun i => if ψ i = 0 then e0 else ((‖ψ i‖⁻¹ : ℝ) : ℂ) • ψ i
  have hu_norm1 : ∀ i : Fin n, ‖u i‖ = 1 := fun i => by
    dsimp [u]; split_ifs with hψ0
    · exact he0_norm
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hψ0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ0)]
  have hu_in_le : ∀ i j, ‖⟪u i, u j⟫_ℂ‖ ≤ 1 := fun i j =>
    (norm_inner_le_norm _ _).trans_eq (by rw [hu_norm1 i, hu_norm1 j, mul_one])
  let T : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else ‖⟪u i, u j⟫_ℂ‖
  have hT_nn : ∀ i j, 0 ≤ T i j := fun i j => by dsimp [T]; split_ifs <;> positivity
  have hT_le_one : ∀ i j, T i j ≤ 1 := fun i j => by
    dsimp [T]; split_ifs; exacts [le_rfl, hu_in_le i j]
  have hT_symm : ∀ i j, T i j = T j i := fun i j => by
    dsimp [T]; by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, norm_inner_symm]
  have hT_diag : ∀ i, T i i = 1 := fun i => ite_eq_left_iff.mpr fun h => False.elim (h rfl)
  have hT4_ge : ∀ i j, ‖⟪u i, u j⟫_ℂ‖ ^ 4 ≤ T i j ^ 4 := fun i j =>
    pow_le_pow_left₀ (norm_nonneg _) (by dsimp [T]; split_ifs; exacts [hu_in_le i j, le_rfl]) 4
  have hsqrt_h : ∀ i : Fin n, Real.sqrt (h i) = ‖ψ i‖ := fun i => Real.sqrt_sq (norm_nonneg _)
  have hinner_scale : ∀ i j : Fin n, i ≠ j →
      ‖⟪ψ i, ψ j⟫_ℂ‖ = Real.sqrt (h i) * Real.sqrt (h j) * T i j := fun i j hij => by
    dsimp only [T]; rw [ite_eq_right_iff.mpr fun h => False.elim (hij h)]
    by_cases hψi0 : ψ i = 0
    · simp [hψi0, hsqrt_h i]
    · by_cases hψj0 : ψ j = 0
      · simp [hψj0, hsqrt_h j]
      · simp only [u, hψi0, hψj0, ↓reduceIte, inner_smul_left, inner_smul_right, norm_mul,
          RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hψi0)),
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hψj0)), hsqrt_h i, hsqrt_h j]
        have hni := norm_ne_zero_iff.mpr hψi0; have hnj := norm_ne_zero_iff.mpr hψj0; field_simp
  have hoff_T_sq : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, h j * T i j ^ 2 ≤ 1 := fun i => by
    by_cases hψi0 : ψ i = 0
    · have hb := hψ_bessel (u i); rw [hu_norm1 i, one_pow] at hb
      have hterm_eq : ∀ j ∈ Finset.univ.erase i, h j * T i j ^ 2 = ‖⟪u i, ψ j⟫_ℂ‖ ^ 2 := by
        intro j hj; dsimp only [T]
        rw [ite_eq_right_iff.mpr fun h => False.elim ((Finset.ne_of_mem_erase hj).symm h)]
        by_cases hψj0 : ψ j = 0
        · simp [h, hψj0]
        · have hj_eq : ψ j = ((‖ψ j‖ : ℝ) : ℂ) • u j := by
            simp only [u, hψj0, ↓reduceIte, smul_smul, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr hψj0), Complex.ofReal_one, one_smul]
          conv_rhs => rw [hj_eq]
          simp only [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), mul_pow]; dsimp [h]
      rw [Finset.sum_congr rfl hterm_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)).trans hb.le
    · have hipos : 0 < h i := sq_pos_of_pos (norm_pos_iff.mpr hψi0)
      have ho := hoff_sq_sum i
      have hrew : ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ ^ 2 =
          h i * ∑ j ∈ Finset.univ.erase i, h j * T i j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        rw [hinner_scale i j (Finset.ne_of_mem_erase hj).symm, mul_pow, mul_pow,
          Real.sq_sqrt (hh_nn i), Real.sq_sqrt (hh_nn j)]; dsimp [h]; ring
      rw [hrew] at ho
      exact le_of_mul_le_mul_left (by dsimp [h] at ho ⊢; nlinarith [hh_nn i]) hipos
  have hW2_eq : ∑ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 2 = (k : ℝ) := by
    have hrow_i : ∀ i : Fin n, ∑ j : Fin n, h i * h j * T i j ^ 2 = h i := fun i => by
      rcases eq_or_lt_of_le (hh_nn i) with hi0 | _
      · simp [← hi0]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hT_diag i, one_pow, mul_one]
        have ho := hoff_sq_sum i
        have hrew : ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ ^ 2 =
            ∑ j ∈ Finset.univ.erase i, h i * h j * T i j ^ 2 :=
          Finset.sum_congr rfl fun j hj => by
            rw [hinner_scale i j (Finset.ne_of_mem_erase hj).symm, mul_pow, mul_pow,
              Real.sq_sqrt (hh_nn i), Real.sq_sqrt (hh_nn j)]
        rw [hrew] at ho; dsimp [h] at ho ⊢; linarith
    simp only [hrow_i]; exact hψ_trace
  have hrow_T : ∀ i : Fin n,
      (1 + 1 / μ) * Real.sqrt (h i) ≤ ∑ j : Fin n, T i j * Real.sqrt (h j) := fun i => by
    rcases eq_or_lt_of_le (hh_nn i) with hi0 | hipos
    · simp only [← hi0, Real.sqrt_zero, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hT_nn i j) (Real.sqrt_nonneg _)
    · have hr := hrow_eq i
      have hrew : ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ =
          Real.sqrt (h i) * ∑ j ∈ Finset.univ.erase i, T i j * Real.sqrt (h j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        rw [hinner_scale i j (Finset.ne_of_mem_erase hj).symm]; ring
      rw [hrew] at hr
      have hr' : Real.sqrt (h i) * Real.sqrt (h i) ≤
          μ * (Real.sqrt (h i) * ∑ j ∈ Finset.univ.erase i, T i j * Real.sqrt (h j)) := by
        rwa [Real.mul_self_sqrt (hh_nn i)]
      have hmul_inv := mul_le_mul_of_nonneg_left hr' (inv_nonneg.mpr hμ_pos.le)
      rw [inv_mul_cancel_left₀ hμ_pos.ne', show μ⁻¹ * (Real.sqrt (h i) * Real.sqrt (h i)) =
        Real.sqrt (h i) * ((1 / μ) * Real.sqrt (h i)) by ring] at hmul_inv
      have hdiv_μ := le_of_mul_le_mul_left hmul_inv (Real.sqrt_pos.mpr hipos)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hT_diag i, one_mul]; linarith
  exact perron_energy_bound hk2 hnk hμ_pos hh_nn hψ_trace hT_nn hT_le_one hT_symm hT_diag
    hoff_T_sq (weighted_T_le_bukh_cox_C hk2 hh_nn hψ_trace (fun i _ => hu_norm1 i)
      hT_nn hT_le_one hT4_ge hW2_eq) hrow_T

end Papers.arxiv_2504_21084
