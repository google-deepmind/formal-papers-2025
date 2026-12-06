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

public import Papers.arxiv_2502_00768.GenericDisc

import Mathlib.RingTheory.Localization.FractionRing

/-!
# Dwork–Frobenius Companion Matrix Norm Bound

Robba Wronskian factorization over non-Archimedean valued differential fields and the
Dwork–Frobenius Gauss-norm bound $\lVert a_j \rVert \le 1$ on the coefficients of any monic Euler
differential operator whose companion system admits an invertible generic-disc solution on
$D(t, 1^-)$.

## Source correspondence

`arXiv:2502.00768v3`, Proposition 1(c) (`lemm_paso_base`, citing Christol
[gillesff, Proposition 8.1]).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology PowerSeries Matrix NNReal nonZeroDivisors

section DworkFrobeniusCompanionBound

private lemma mat_map_one {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ} (f : R₁ →+* R₂) :
    (1 : Matrix (Fin n) (Fin n) R₁).map f = 1 := f.mapMatrix.map_one

private lemma mat_map_mul {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ} (f : R₁ →+* R₂)
    (A B : Matrix (Fin n) (Fin n) R₁) : A.map f * B.map f = (A * B).map f :=
  (f.mapMatrix.map_mul A B).symm

private lemma robba_wronskian_bound {F : Type*} [Field F] (D : F →+ F)
    (hD_leib : ∀ x y : F, D (x * y) = D x * y + x * D y) (v : Valuation F ℝ≥0) {C : ℝ≥0}
    (hD_val : ∀ x : F, v (D x) ≤ C * v x) :
    ∀ {m : ℕ} (_ : 0 < m) (b u : Fin m → F),
      (∀ k : Fin m, eulerDiffEval D b (u k) = 0) →
      (Matrix.of fun i k : Fin m ↦ (D^[i.val]) (u k)).det ≠ 0 →
      ∀ j : Fin m, v (b j) ≤ C ^ (m - j.val) := by
  have hD1 : D 1 = 0 := by
    have h := hD_leib 1 1; rw [mul_one, mul_one, one_mul] at h; linear_combination -h
  have hD_nat : ∀ k : ℕ, D (k : F) = 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, map_add, ih, hD1, add_zero]
  have hv_nat : ∀ k : ℕ, v (k : F) ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))
  have hD_iter_zero : ∀ k : ℕ, (D^[k]) 0 = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hD_iter_val : ∀ (k : ℕ) (x : F), v ((D^[k]) x) ≤ C ^ k * v x := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hD_val _).trans (mul_le_mul' le_rfl ih)
  have hD_iter_mul : ∀ (s : ℕ) (x y : F),
      (D^[s]) (x * y) =
        ∑ r ∈ Finset.range (s + 1), (s.choose r : F) * (D^[s - r]) x * (D^[r]) y := fun s x y ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      have hterm : ∀ r ∈ Finset.range (s + 1),
          D ((s.choose r : F) * (D^[s - r]) x * (D^[r]) y) =
            (s.choose r : F) * (D^[s + 1 - r]) x * (D^[r]) y +
            (s.choose r : F) * (D^[s - r]) x * (D^[r + 1]) y := fun r hr ↦ by
        have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [mul_assoc, hD_leib, hD_nat, zero_mul, zero_add, hD_leib]
        simp only [← Function.iterate_succ_apply', Nat.succ_eq_add_one]
        rw [show s - r + 1 = s + 1 - r by omega]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      conv_lhs => rw [Finset.sum_range_succ' _ s, Finset.sum_range_succ _ s]
      conv_rhs => rw [Finset.sum_range_succ' _ (s + 1), Finset.sum_range_succ _ s]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.sub_self, Function.iterate_zero_apply]
      have hmid : (∑ k ∈ Finset.range s,
          (s.choose (k + 1) : F) * (D^[s + 1 - (k + 1)]) x * (D^[k + 1]) y) +
          (∑ x_1 ∈ Finset.range s, (s.choose x_1 : F) * (D^[s - x_1]) x * (D^[x_1 + 1]) y) =
          ∑ k ∈ Finset.range s,
            ((s + 1).choose (k + 1) : F) * (D^[s + 1 - (k + 1)]) x * (D^[k + 1]) y := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [← hmid]; ring
  have hdet_lower : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin q) F),
      (∀ i j : Fin q, i < j → M i j = 0) → M.det = ∏ i : Fin q, M i i := by
    intro q; induction q with
    | zero => intro _ _; simp
    | succ q ih =>
      intro M hM
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0 (fun j _ hj ↦ by
        rw [hM 0 j (Fin.pos_iff_ne_zero.mpr hj), mul_zero, zero_mul]) (by simp),
        Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.prod_univ_succ,
        ih (M.submatrix Fin.succ Fin.succ) (fun i j hij ↦
          hM i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))]
      rfl
  intro m hm; obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction m' with
  | zero =>
    intro b u hsol hdet j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hdet (Matrix.det_eq_zero_of_row_eq_zero 0 fun k ↦ by
      rw [Subsingleton.elim k 0]; simp [h0])
    have heq := hsol 0
    rw [eulerDiffEval_def, Fin.sum_univ_one] at heq
    have hb0 : b 0 = -(D (u 0)) * (u 0)⁻¹ := by
      apply mul_right_cancel₀ hu0
      rw [inv_mul_cancel_right₀ hu0]; exact eq_neg_of_add_eq_zero_right heq
    have hv0_ne : v (u 0) ≠ 0 := (Valuation.ne_zero_iff v).mpr hu0
    rw [hb0, map_mul, Valuation.map_neg, map_inv₀, Fin.val_zero, Nat.sub_zero, pow_one]
    exact (mul_le_mul' (hD_val (u 0)) le_rfl).trans_eq (mul_inv_cancel_right₀ hv0_ne C)
  | succ d ih =>
    intro b u hsol hdet
    have hex : ∃ k₀ : Fin (d + 2), u k₀ ≠ 0 := by
      by_contra hall
      exact hdet (Matrix.det_eq_zero_of_row_eq_zero 0 fun k ↦ by
        rw [Matrix.of_apply, Fin.val_zero, Function.iterate_zero_apply]
        exact not_not.mp (not_exists.mp hall k))
    obtain ⟨k₀, hu₀⟩ := hex
    set u₀ := u k₀
    have hv₀_ne : v u₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hu₀
    let z : Fin (d + 2) → F := fun k ↦ u₀⁻¹ * u k
    let w : Fin (d + 1) → F := fun s ↦ D (z (k₀.succAbove s))
    let L_u : Matrix (Fin (d + 2)) (Fin (d + 2)) F :=
      Matrix.of fun i r ↦ (i.val.choose r.val : F) * (D^[i.val - r.val]) u₀
    let W_z : Matrix (Fin (d + 2)) (Fin (d + 2)) F :=
      Matrix.of fun r k ↦ (D^[r.val]) (z k)
    have hWu_eq : (Matrix.of fun i k : Fin (d + 2) ↦ (D^[i.val]) (u k)) = L_u * W_z :=
      Matrix.ext fun i k ↦ by
        have hmul_z : u k = u₀ * z k := by dsimp [z]; rw [mul_inv_cancel_left₀ hu₀]
        simp only [L_u, W_z, Matrix.mul_apply, Matrix.of_apply]
        rw [hmul_z, hD_iter_mul i.val u₀ (z k),
          Fin.sum_univ_eq_sum_range (fun r ↦ (i.val.choose r : F) * (D^[i.val - r]) u₀ *
            (D^[r]) (z k)) (d + 2)]
        exact Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ by
          have := mt Finset.mem_range.mpr hr
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hLu_det : L_u.det = u₀ ^ (d + 2) := by
      rw [hdet_lower L_u fun i r hir ↦ by
        dsimp only [L_u]; rw [Matrix.of_apply, Nat.choose_eq_zero_of_lt hir, Nat.cast_zero,
          zero_mul]]
      simp [L_u]
    have hWz_det : W_z.det ≠ 0 := fun h0 ↦ hdet (by rw [hWu_eq, Matrix.det_mul, h0, mul_zero])
    have hzk0 : z k₀ = 1 := inv_mul_cancel₀ hu₀
    have hWw_det : (Matrix.of fun r s : Fin (d + 1) ↦ (D^[r.val]) (w s)).det ≠ 0 := by
      rw [Matrix.det_succ_column W_z k₀, Fin.sum_univ_succ] at hWz_det
      have htail : (∑ x : Fin (d + 1), (-1 : F) ^ (x.succ.val + k₀.val) * W_z x.succ k₀ *
          (W_z.submatrix x.succ.succAbove k₀.succAbove).det) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hzx : W_z x.succ k₀ = 0 := by
            simp only [W_z, Matrix.of_apply, Fin.val_succ, hzk0, Function.iterate_succ_apply,
              hD1, hD_iter_zero]
          rw [hzx, mul_zero, zero_mul]
      have hsub : W_z.submatrix (0 : Fin (d + 2)).succAbove k₀.succAbove =
          Matrix.of fun r s : Fin (d + 1) ↦ (D^[r.val]) (w s) :=
        Matrix.ext fun r s ↦ by
          simp [W_z, w, Fin.succAbove_zero, Function.iterate_succ_apply]
      rw [htail, add_zero, hsub] at hWz_det
      exact right_ne_zero_of_mul hWz_det
    let c_coeff : ℕ → F := fun r ↦
      ((d + 2).choose r : F) * (u₀⁻¹ * (D^[d + 2 - r]) u₀) +
        ∑ j : Fin (d + 2), (j.val.choose r : F) * b j * (u₀⁻¹ * (D^[j.val - r]) u₀)
    have hc0 : c_coeff 0 = 0 := by
      have h0 := congrArg (u₀⁻¹ * ·) (hsol k₀)
      rw [mul_zero, eulerDiffEval_def, mul_add, Finset.mul_sum] at h0
      simpa only [c_coeff, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        mul_left_comm u₀⁻¹] using h0
    have hred_id : ∀ y : F, u₀⁻¹ * eulerDiffEval D b (u₀ * y) =
        c_coeff 0 * y + eulerDiffEval D (fun i : Fin (d + 1) ↦ c_coeff (i.val + 1)) (D y) := by
      intro y
      have hexp : ∀ s : ℕ, s ≤ d + 2 → (D^[s]) (u₀ * y) =
          ∑ r ∈ Finset.range (d + 3), (s.choose r : F) * (D^[s - r]) u₀ * (D^[r]) y :=
        fun s hs ↦ (hD_iter_mul s u₀ y).trans <| Finset.sum_subset (Finset.range_mono (by omega))
          fun r _ hr ↦ by
            have := mt Finset.mem_range.mpr hr
            rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [eulerDiffEval_def, hexp (d + 2) le_rfl]
      have hsum_j : (∑ j : Fin (d + 2), b j * (D^[j.val]) (u₀ * y)) =
          ∑ r ∈ Finset.range (d + 3),
            (∑ j : Fin (d + 2), b j * ((j.val.choose r : F) * (D^[j.val - r]) u₀)) * (D^[r]) y := by
        calc (∑ j : Fin (d + 2), b j * (D^[j.val]) (u₀ * y))
            = ∑ j : Fin (d + 2), ∑ r ∈ Finset.range (d + 3),
                (b j * ((j.val.choose r : F) * (D^[j.val - r]) u₀)) * (D^[r]) y :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [hexp j.val (by omega), Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = _ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hsum_j, ← Finset.sum_add_distrib, Finset.mul_sum]
      have hcongr : ∑ r ∈ Finset.range (d + 3),
          u₀⁻¹ * ((((d + 2).choose r : F) * (D^[d + 2 - r]) u₀ * (D^[r]) y) +
            (∑ j : Fin (d + 2), b j * ((j.val.choose r : F) * (D^[j.val - r]) u₀)) * (D^[r]) y) =
          ∑ r ∈ Finset.range (d + 3), c_coeff r * (D^[r]) y :=
        Finset.sum_congr rfl fun r _ ↦ by
          dsimp [c_coeff]; rw [mul_add, add_mul, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · ring
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcongr, Finset.sum_range_succ _ (d + 2), Finset.sum_range_succ' _ (d + 1)]
      have htop : c_coeff (d + 2) = 1 := by
        dsimp [c_coeff]
        rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Function.iterate_zero_apply,
          inv_mul_cancel₀ hu₀, Finset.sum_eq_zero fun j _ ↦ by
            rw [Nat.choose_eq_zero_of_lt j.isLt]; simp, add_zero]
      rw [htop, one_mul, Function.iterate_zero_apply, eulerDiffEval_def,
        Fin.sum_univ_eq_sum_range (fun i ↦ c_coeff (i + 1) * (D^[i]) (D y)) (d + 1)]
      simp only [Function.iterate_succ_apply]; ring
    have hw_sol : ∀ s : Fin (d + 1),
        eulerDiffEval D (fun i : Fin (d + 1) ↦ c_coeff (i.val + 1)) (w s) = 0 := fun s ↦ by
      have h1 := hred_id (z (k₀.succAbove s))
      have hmul_s : u₀ * z (k₀.succAbove s) = u (k₀.succAbove s) := by
        dsimp [z]; exact mul_inv_cancel_left₀ hu₀ _
      rw [hmul_s, hsol (k₀.succAbove s), mul_zero, hc0, zero_mul, zero_add] at h1
      exact h1.symm
    have hc_bd := ih (Nat.succ_pos d) (fun i ↦ c_coeff (i.val + 1)) w hw_sol hWw_det
    have hc_all : ∀ r : ℕ, r ≤ d + 1 → v (c_coeff r) ≤ C ^ (d + 2 - r) := fun r hr ↦ by
      rcases r with _ | r
      · simp [hc0]
      · simpa [Nat.succ_sub_succ_eq_sub] using hc_bd ⟨r, by omega⟩
    have hv_ratio : ∀ t : ℕ, v (u₀⁻¹ * (D^[t]) u₀) ≤ C ^ t := fun t ↦ by
      rw [map_mul, map_inv₀]
      exact (mul_le_mul' le_rfl (hD_iter_val t u₀)).trans_eq (by
        rw [mul_comm (C ^ t), inv_mul_cancel_left₀ hv₀_ne])
    have hdown : ∀ t : ℕ, ∀ j : Fin (d + 2), d + 1 - j.val = t →
        v (b j) ≤ C ^ (d + 2 - j.val) := by
      intro t; induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro j htj
        have hc_eq : c_coeff j.val =
            ((d + 2).choose j.val : F) * (u₀⁻¹ * (D^[d + 2 - j.val]) u₀) +
              (b j + ∑ l ∈ Finset.univ.erase j,
                (l.val.choose j.val : F) * b l * (u₀⁻¹ * (D^[l.val - j.val]) u₀)) := by
          dsimp [c_coeff]; congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Nat.choose_self, Nat.cast_one,
            one_mul, Nat.sub_self, Function.iterate_zero_apply, inv_mul_cancel₀ hu₀, mul_one]
        have hbj_eq : b j = c_coeff j.val -
            ((d + 2).choose j.val : F) * (u₀⁻¹ * (D^[d + 2 - j.val]) u₀) -
            ∑ l ∈ Finset.univ.erase j,
              (l.val.choose j.val : F) * b l * (u₀⁻¹ * (D^[l.val - j.val]) u₀) := by
          linear_combination -hc_eq
        have hlead : v (((d + 2).choose j.val : F) * (u₀⁻¹ * (D^[d + 2 - j.val]) u₀)) ≤
            C ^ (d + 2 - j.val) := by
          rw [map_mul]; exact (mul_le_mul' (hv_nat _) (hv_ratio _)).trans_eq (one_mul _)
        have herase : v (∑ l ∈ Finset.univ.erase j,
            (l.val.choose j.val : F) * b l * (u₀⁻¹ * (D^[l.val - j.val]) u₀)) ≤
            C ^ (d + 2 - j.val) := by
          refine Valuation.map_sum_le v fun l hl ↦ ?_
          have hne : l ≠ j := Finset.ne_of_mem_erase hl
          by_cases hlt : l.val < j.val
          · simp [Nat.choose_eq_zero_of_lt hlt]
          · have hgt : j.val < l.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm
            have hbl : v (b l) ≤ C ^ (d + 2 - l.val) :=
              iht (d + 1 - l.val) (by omega) l rfl
            rw [map_mul, map_mul]
            exact (mul_le_mul' (mul_le_mul' (hv_nat _) hbl) (hv_ratio _)).trans_eq (by
              rw [one_mul, ← pow_add,
                show d + 2 - l.val + (l.val - j.val) = d + 2 - j.val by omega])
        rw [hbj_eq]
        exact (v.map_sub _ _).trans (max_le
          ((v.map_sub _ _).trans (max_le (hc_all j.val (by omega)) hlead)) herase)
    exact fun j ↦ hdown (d + 1 - j.val) j rfl

private lemma fracValuation_wellDef {R : Type*} [CommRing R] [IsDomain R]
    (v₀ : Valuation R ℝ≥0) (hv₀ : ∀ x : R, v₀ x = 0 ↔ x = 0)
    {x₁ x₂ : R} {s₁ s₂ : R⁰} (h : Localization.r R⁰ (x₁, s₁) (x₂, s₂)) :
    v₀ x₁ / v₀ s₁.1 = v₀ x₂ / v₀ s₂.1 := by
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
  have hc0 : c.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  have hs1 : v₀ s₁.1 ≠ 0 := mt (hv₀ s₁.1).mp (mem_nonZeroDivisors_iff_ne_zero.mp s₁.2)
  have hs2 : v₀ s₂.1 ≠ 0 := mt (hv₀ s₂.1).mp (mem_nonZeroDivisors_iff_ne_zero.mp s₂.2)
  have heq : x₁ * s₂.1 = x₂ * s₁.1 := by
    have := mul_left_cancel₀ hc0 hc; linear_combination this
  rw [div_eq_div_iff hs1 hs2, ← map_mul, ← map_mul, heq]

private noncomputable def fracValuation {R : Type*} [CommRing R] [IsDomain R]
    (v₀ : Valuation R ℝ≥0) (hv₀ : ∀ x : R, v₀ x = 0 ↔ x = 0) :
    Valuation (FractionRing R) ℝ≥0 where
  toFun q := Localization.liftOn q (fun x s ↦ v₀ x / v₀ s.1) (fracValuation_wellDef v₀ hv₀)
  map_zero' := by rw [← Localization.mk_zero 1, Localization.liftOn_mk, map_zero, zero_div]
  map_one' := by
    rw [← Localization.mk_one, Localization.liftOn_mk, Submonoid.coe_one, map_one, div_one]
  map_mul' q₁ q₂ := Localization.induction_on₂ q₁ q₂ fun ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ↦ by
    rw [Localization.mk_mul, Localization.liftOn_mk, Localization.liftOn_mk,
      Localization.liftOn_mk, Submonoid.coe_mul, map_mul, map_mul, mul_div_mul_comm]
  map_add_le_max' q₁ q₂ := Localization.induction_on₂ q₁ q₂ fun ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ↦ by
    have hs1 : v₀ s₁.1 ≠ 0 := mt (hv₀ s₁.1).mp (mem_nonZeroDivisors_iff_ne_zero.mp s₁.2)
    have hs2 : v₀ s₂.1 ≠ 0 := mt (hv₀ s₂.1).mp (mem_nonZeroDivisors_iff_ne_zero.mp s₂.2)
    rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk,
      Localization.liftOn_mk, Submonoid.coe_mul, map_mul]
    rcases le_total (v₀ (s₁.1 * x₂)) (v₀ (s₂.1 * x₁)) with h | h
    · refine (div_le_div_of_nonneg_right ((v₀.map_add _ _).trans_eq (max_eq_right h))
        zero_le).trans ?_
      rw [map_mul, mul_comm (v₀ s₂.1), mul_div_mul_right _ _ hs2]
      exact le_max_left _ _
    · refine (div_le_div_of_nonneg_right ((v₀.map_add _ _).trans_eq (max_eq_left h))
        zero_le).trans ?_
      rw [map_mul, mul_div_mul_left _ _ hs1]
      exact le_max_right _ _

@[simp] private lemma fracValuation_mk {R : Type*} [CommRing R] [IsDomain R]
    (v₀ : Valuation R ℝ≥0) (hv₀ : ∀ x : R, v₀ x = 0 ↔ x = 0) (x : R) (s : R⁰) :
    fracValuation v₀ hv₀ (Localization.mk x s) = v₀ x / v₀ s.1 := rfl

private lemma fracDeriv_wellDef {R : Type*} [CommRing R] [IsDomain R] (δ : R →+ R)
    (hδ : ∀ x y : R, δ (x * y) = δ x * y + x * δ y)
    {x₁ x₂ : R} {s₁ s₂ : R⁰} (h : Localization.r R⁰ (x₁, s₁) (x₂, s₂)) :
    (Localization.mk (δ x₁ * s₁.1 - x₁ * δ s₁.1) (s₁ * s₁) : FractionRing R) =
      Localization.mk (δ x₂ * s₂.1 - x₂ * δ s₂.1) (s₂ * s₂) := by
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
  have heq : s₂.1 * x₁ = s₁.1 * x₂ := mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp c.2) hc
  have hd := congrArg δ heq
  rw [hδ, hδ] at hd
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul]
  linear_combination (s₁.1 * s₂.1) * hd - (s₂.1 * δ s₁.1 + s₁.1 * δ s₂.1) * heq

private noncomputable def fracDeriv {R : Type*} [CommRing R] [IsDomain R]
    (δ : R →+ R) (hδ : ∀ x y : R, δ (x * y) = δ x * y + x * δ y) :
    FractionRing R →+ FractionRing R where
  toFun q := Localization.liftOn q
    (fun x s ↦ Localization.mk (δ x * s.1 - x * δ s.1) (s * s)) (fracDeriv_wellDef δ hδ)
  map_zero' := by
    conv_lhs => rw [← Localization.mk_zero 1]
    rw [Localization.liftOn_mk, map_zero, zero_mul, zero_mul, sub_zero, Localization.mk_zero]
  map_add' q₁ q₂ := Localization.induction_on₂ q₁ q₂ fun ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ↦ by
    rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk,
      Localization.liftOn_mk, Localization.add_mk, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, map_add, hδ]; ring

@[simp] private lemma fracDeriv_mk {R : Type*} [CommRing R] [IsDomain R]
    (δ : R →+ R) (hδ : ∀ x y : R, δ (x * y) = δ x * y + x * δ y) (x : R) (s : R⁰) :
    fracDeriv δ hδ (Localization.mk x s) = Localization.mk (δ x * s.1 - x * δ s.1) (s * s) := rfl

private lemma fracDeriv_mul {R : Type*} [CommRing R] [IsDomain R] (δ : R →+ R)
    (hδ : ∀ x y : R, δ (x * y) = δ x * y + x * δ y) (q₁ q₂ : FractionRing R) :
    fracDeriv δ hδ (q₁ * q₂) = fracDeriv δ hδ q₁ * q₂ + q₁ * fracDeriv δ hδ q₂ :=
  Localization.induction_on₂ q₁ q₂ fun ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ↦ by
    rw [Localization.mk_mul, fracDeriv_mk, fracDeriv_mk, fracDeriv_mk, Localization.mk_mul,
      Localization.mk_mul, Localization.add_mk, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, hδ]; ring

/-- **Dwork–Frobenius companion norm bound** (`lemm_paso_base`(c), line 622): if $n > 0$ and the
companion system $\delta Y = A Y$ of $L = \delta^n + \sum_{j=0}^{n-1} a_j \delta^j$
($a_j \in E_{\mathbb{C}_p}$) admits an invertible generic-disc solution on $D(t, 1^-)$, then
$\lVert a_j \rVert \le 1$ for every $0 \le j < n$. -/
theorem norm_eulerCompanion_le_one_of_hasGenericDiscSolution {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n) {a : Fin n → AnalyticElement ℂ_[p]}
    (hsol : HasGenericDiscSolution p (eulerCompanion a)) :
    ∀ j : Fin n, ‖a j‖ ≤ 1 := by
  have hbound_r : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ j : Fin n, ‖a j‖ ≤ (r⁻¹) ^ (n - j.val) := by
    intro r hr0 hr1
    let R_r := PowerSeries.IsRestricted.subring (R := AnalyticElement ℂ_[p]) r
    let K_r := FractionRing R_r
    let v₀ := TauCeti.PowerSeries.gaussValuation (R := AnalyticElement ℂ_[p]) hr0
    have hv₀_zero : ∀ x : R_r, v₀ x = 0 ↔ x = 0 := fun x ↦ ⟨fun h ↦ Subtype.ext <|
      PowerSeries.ext fun k ↦ by
        rw [Subring.coe_zero, map_zero]
        have hle : ‖(x : (AnalyticElement ℂ_[p])⟦X⟧).coeff k‖ * r ^ k ≤ 0 :=
          (PowerSeries.le_gaussNorm norm r _ (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted x.2)
            k).trans_eq (by simpa [v₀] using congrArg NNReal.toReal h)
        have h0 : ‖(x : (AnalyticElement ℂ_[p])⟦X⟧).coeff k‖ = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_left hle (pow_pos hr0 k)) (norm_nonneg _)
        exact norm_eq_zero.mp h0, fun h ↦ by rw [h, map_zero]⟩
    have hps_bd : ∀ f : (AnalyticElement ℂ_[p])⟦X⟧, ∀ k : ℕ,
        ‖(psShiftedEulerDeriv (AnalyticElement ℂ_[p]) f).coeff k‖ * r ^ k ≤
          max (r⁻¹ * (‖f.coeff (k + 1)‖ * r ^ (k + 1))) (‖f.coeff k‖ * r ^ k) := fun f k ↦ by
      rw [coeff_psShiftedEulerDeriv]
      refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
        (pow_nonneg hr0.le k)).trans ?_
      rw [max_mul_of_nonneg _ _ (pow_nonneg hr0.le k)]
      refine max_le_max ?_ ?_
      · rw [norm_mul]
        have h1 : ‖((k + 1 : ℕ) : AnalyticElement ℂ_[p])‖ * ‖f.coeff (k + 1)‖ * r ^ k ≤
            ‖f.coeff (k + 1)‖ * r ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
            (pow_nonneg hr0.le k)
        exact h1.trans_eq (by rw [pow_succ]; field_simp)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
          (pow_nonneg hr0.le k)
    have hps_rest : ∀ f : R_r, (psShiftedEulerDeriv (AnalyticElement ℂ_[p]) f.1).IsRestricted r :=
      fun f ↦ by
        have hf_t := (PowerSeries.isRestricted_iff' r f.1).mp f.2
        have hf_s : Tendsto (fun k ↦ r⁻¹ * (‖f.1.coeff (k + 1)‖ * r ^ (k + 1))) atTop (𝓝 0) := by
          simpa using (hf_t.comp (tendsto_add_atTop_nat 1)).const_mul r⁻¹
        rw [PowerSeries.isRestricted_iff']
        exact squeeze_zero (fun _ ↦ by positivity) (hps_bd f.1) (by simpa using hf_s.max hf_t)
    let δ_r : R_r →+ R_r :=
      { toFun := fun f ↦ ⟨psShiftedEulerDeriv (AnalyticElement ℂ_[p]) f.1, hps_rest f⟩
        map_zero' := Subtype.ext <| map_zero (psShiftedEulerDeriv _)
        map_add' := fun f g ↦ Subtype.ext <| map_add (psShiftedEulerDeriv _) f.1 g.1 }
    have hδ_leib : ∀ f g : R_r, δ_r (f * g) = δ_r f * g + f * δ_r g := fun f g ↦ Subtype.ext <| by
      simp only [δ_r, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Subring.coe_add, Subring.coe_mul,
        Derivation.leibniz, smul_eq_mul]
      ring
    have hδ_one : δ_r 1 = 0 := Subtype.ext <| (psShiftedEulerDeriv _).map_one_eq_zero
    let C : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr0.le⟩
    have hδ_val : ∀ f : R_r, v₀ (δ_r f) ≤ C * v₀ f := fun f ↦ by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, TauCeti.PowerSeries.coe_gaussValuation,
        TauCeti.PowerSeries.coe_gaussValuation]
      change (psShiftedEulerDeriv _ f.1).gaussNorm norm r ≤ r⁻¹ * f.1.gaussNorm norm r
      have hf_gn := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted f.2
      rw [PowerSeries.gaussNorm_eq]; refine ciSup_le fun k ↦ (hps_bd f.1 k).trans (max_le ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (PowerSeries.le_gaussNorm norm r f.1 hf_gn (k + 1))
          (inv_nonneg.mpr hr0.le)
      · exact (PowerSeries.le_gaussNorm norm r f.1 hf_gn k).trans
          (le_mul_of_one_le_left (PowerSeries.gaussNorm_nonneg norm r f.1 norm_nonneg)
            (one_le_inv₀ hr0 |>.mpr hr1.le))
    let v_r : Valuation K_r ℝ≥0 := fracValuation v₀ hv₀_zero
    let D_r : K_r →+ K_r := fracDeriv δ_r hδ_leib
    have hD_val : ∀ q : K_r, v_r (D_r q) ≤ C * v_r q := fun q ↦
      Localization.induction_on q fun ⟨x, s⟩ ↦ by
        have hs_ne : v₀ s.1 ≠ 0 := mt (hv₀_zero s.1).mp (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
        rw [fracDeriv_mk, fracValuation_mk, fracValuation_mk, Submonoid.coe_mul, map_mul]
        have hnum : v₀ (δ_r x * s.1 - x * δ_r s.1) ≤ C * v₀ x * v₀ s.1 :=
          (v₀.map_sub _ _).trans (max_le
            (by rw [map_mul]; exact mul_le_mul' (hδ_val x) le_rfl)
            (by rw [map_mul]; exact (mul_le_mul' le_rfl (hδ_val s.1)).trans_eq (by ring)))
        calc v₀ (δ_r x * s.1 - x * δ_r s.1) / (v₀ s.1 * v₀ s.1)
            ≤ (C * v₀ x * v₀ s.1) / (v₀ s.1 * v₀ s.1) :=
              div_le_div_of_nonneg_right hnum zero_le
          _ = C * (v₀ x / v₀ s.1) := by rw [mul_div_mul_right _ _ hs_ne, mul_div_assoc]
    let ι_r : R_r →+* K_r := algebraMap R_r K_r
    have hv_ι : ∀ x : R_r, v_r (ι_r x) = v₀ x := fun x ↦ by
      dsimp only [v_r, ι_r]
      rw [← Localization.mk_one_eq_algebraMap, fracValuation_mk, Submonoid.coe_one, map_one,
        div_one]
    have hD_ι : ∀ x : R_r, D_r (ι_r x) = ι_r (δ_r x) := fun x ↦ by
      dsimp only [D_r, ι_r]
      rw [← Localization.mk_one_eq_algebraMap, fracDeriv_mk, Submonoid.coe_one, hδ_one, mul_one,
        mul_zero, sub_zero, one_mul, Localization.mk_one_eq_algebraMap]
    obtain ⟨hU1, hV1⟩ := (hasGenericDiscSolution_iff_formalGenericSol p (eulerCompanion a)).mp hsol
    have hU_mem : ∀ i k, formalGenericSol (eulerCompanion a) i k ∈ R_r := fun i k ↦
      PowerSeries.onOpenDisc_iff.mp (hU1 i k) r hr0 hr1
    have hV_mem : ∀ i k, ((formalGenericSolUnit (eulerCompanion a))⁻¹).val i k ∈ R_r :=
      fun i k ↦ PowerSeries.onOpenDisc_iff.mp (hV1 i k) r hr0 hr1
    let U_R : Matrix (Fin n) (Fin n) R_r := Matrix.of fun i k ↦ ⟨_, hU_mem i k⟩
    let V_R : Matrix (Fin n) (Fin n) R_r := Matrix.of fun i k ↦ ⟨_, hV_mem i k⟩
    have hinj_R : Function.Injective (R_r.subtype.mapMatrix (m := Fin n)) := fun X Y h ↦
      Matrix.ext fun i k ↦ Subtype.ext (congr_fun (congr_fun h i) k)
    have hUV_R : U_R * V_R = 1 := hinj_R <| Matrix.ext fun i k ↦ by
      have h := congr_fun (congr_fun (Units.mul_inv (formalGenericSolUnit (eulerCompanion a))) i) k
      rw [coe_formalGenericSolUnit] at h
      by_cases hik : i = k <;> simpa [U_R, V_R, Matrix.mul_apply, Matrix.one_apply, hik] using h
    let U_K : Matrix (Fin n) (Fin n) K_r := U_R.map ι_r
    have hdet_UK : U_K.det ≠ 0 := by
      have h1 : (U_K * V_R.map ι_r).det = 1 := by
        rw [mat_map_mul ι_r, hUV_R, mat_map_one ι_r, Matrix.det_one]
      rw [Matrix.det_mul] at h1; exact left_ne_zero_of_mul_eq_one h1
    have hgd_mem : ∀ g : AnalyticElement ℂ_[p], (genericDiscHom g).val ∈ R_r := fun g ↦
      PowerSeries.onOpenDisc_iff.mp (PowerSeries.OnOpenDisc.mem_subring.mp (genericDiscHom g).2)
        r hr0 hr1
    let gd_K : AnalyticElement ℂ_[p] →+* K_r :=
      { toFun := fun g ↦ ι_r ⟨(genericDiscHom g).val, hgd_mem g⟩
        map_one' := by rw [← map_one ι_r]; exact congrArg ι_r (Subtype.ext (by simp))
        map_zero' := by rw [← map_zero ι_r]; exact congrArg ι_r (Subtype.ext (by simp))
        map_add' := fun f g ↦ by rw [← map_add ι_r]; exact congrArg ι_r (Subtype.ext (by simp))
        map_mul' := fun f g ↦ by rw [← map_mul ι_r]; exact congrArg ι_r (Subtype.ext (by simp)) }
    let b : Fin n → K_r := fun j ↦ gd_K (a j)
    have hA_comp : (eulerCompanion a).map gd_K = eulerCompanion b := Matrix.ext fun i k ↦ by
      simp only [Matrix.map_apply, eulerCompanion_apply]
      split_ifs <;> simp [b]
    have hode_R : U_R.map δ_r =
        (eulerCompanion a).map (fun g ↦ (⟨(genericDiscHom g).val, hgd_mem g⟩ : R_r)) * U_R :=
      hinj_R <| Matrix.ext fun i k ↦ by
        have h := congr_fun (congr_fun (matShiftedEulerDeriv_formalGenericSol (eulerCompanion a))
          i) k
        rw [matShiftedEulerDeriv_apply] at h
        simpa [U_R, δ_r, Matrix.mul_apply] using h
    have hode_K : U_K.map D_r = eulerCompanion b * U_K := by
      have h1 := congrArg (Matrix.map · ι_r) hode_R
      have hA_map :
          ((eulerCompanion a).map fun g ↦ (⟨(genericDiscHom g).val, hgd_mem g⟩ : R_r)).map ι_r =
            eulerCompanion b := by
        rw [Matrix.map_map]; exact hA_comp
      rw [← mat_map_mul ι_r, hA_map] at h1
      exact (Matrix.ext fun i k ↦ hD_ι (U_R i k)).trans h1
    have : NeZero n := ⟨hn.ne'⟩
    have hcol : ∀ k : Fin n, D_r ∘ (fun i ↦ U_K i k) = eulerCompanion b *ᵥ (fun i ↦ U_K i k) :=
      fun k ↦ funext fun i ↦ by
        have h := congr_fun (congr_fun hode_K i) k
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
    have hjet : ∀ k : Fin n, (fun i ↦ U_K i k) = jetVec D_r n (U_K 0 k) :=
      fun k ↦ eq_jetVec_of_comp_eq_eulerCompanion_mulVec D_r (hcol k)
    have hUK_eq : U_K = Matrix.of fun i k : Fin n ↦ (D_r^[i.val]) (U_K 0 k) :=
      Matrix.ext fun i k ↦ by simpa [jetVec_apply] using congr_fun (hjet k) i
    have hu_sol : ∀ k : Fin n, eulerDiffEval D_r b (U_K 0 k) = 0 :=
      fun k ↦ eulerDiffEval_eq_zero_of_comp_eq_eulerCompanion_mulVec D_r (hcol k)
    have hres := robba_wronskian_bound D_r (fracDeriv_mul δ_r hδ_leib) v_r hD_val hn b
      (fun k ↦ U_K 0 k) hu_sol (hUK_eq ▸ hdet_UK)
    intro j
    have hv_bj : (v_r (b j) : ℝ) = ‖a j‖ := by
      dsimp [b, gd_K]
      rw [hv_ι, TauCeti.PowerSeries.coe_gaussValuation, gaussNorm_genericDiscHom hr0.le hr1.le]
    exact hv_bj ▸ (by exact_mod_cast hres j)
  intro j
  let rseq : ℕ → ℝ := fun m ↦ ((m + 1 : ℝ)) / ((m + 2 : ℝ))
  have hr_pos : ∀ m, 0 < rseq m := fun m ↦ by dsimp [rseq]; positivity
  have hr_lt1 : ∀ m, rseq m < 1 := fun m ↦ by
    dsimp [rseq]; rw [div_lt_one (by positivity)]; linarith
  have hinv_eq : ∀ m : ℕ, (rseq m)⁻¹ = 1 + 1 / ((m + 1 : ℝ)) := fun m ↦ by
    dsimp [rseq]; rw [inv_div]; field_simp; ring
  have htend : Tendsto (fun m : ℕ ↦ ((rseq m)⁻¹) ^ (n - j.val)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (rseq m)⁻¹) atTop (𝓝 1) := by
      simp_rw [hinv_eq]
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h1.pow (n - j.val)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun m ↦ hbound_r (hr_pos m) (hr_lt1 m) j)

end DworkFrobeniusCompanionBound

end Papers.arxiv_2502_00768
