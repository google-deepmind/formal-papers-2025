module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated $p$-Adic Logarithm Congruence Infrastructure

Computable modular Horner evaluation and homomorphism theorems for the truncated $p$-adic
logarithm over $\mathbb{Z} / p^m \mathbb{Z}$, proved under standard Lean axioms for Sections 3–4
of Adédji, Bliznac Trebješanin, and Pleština, *Thabit and Williams Numbers Base $b$ as a Sum or
Difference of Two $g$-Repdigits* (`arXiv:2507.12906`).

## Main declarations

- **Evaluators & verifiers**: `stripPrimePow`, `checkLogCoeffsAux`, `checkLogCoeffs`,
  `hornerLogMod`.
- **Basic properties**: `hornerLogMod_one`, `hornerLogMod_lt`, `hornerLogMod_congr_nat_modEq`,
  `hornerLogMod_congr_modEq`.
- **Homomorphism & pin-down**: `hornerLogMod_mul_modEq`, `hornerLogMod_pow_modEq`,
  `hornerLogMod_pow_mul_modEq`, `l_modEq_of_pow_mul_modEq_general`, `l_modEq_of_pow_mul_modEq`.
- **Euler/Fermat lifts & check**: `nine_dvd_pow_six_sub_one_of_not_three_dvd`,
  `seven_dvd_pow_six_sub_one_of_not_seven_dvd`, `eleven_dvd_pow_ten_sub_one_of_not_eleven_dvd`,
  `l_modEq_three_example`.

## Source correspondence

- Supporting $p$-adic congruence machinery for Sections 3–4 of
  `main.tex` (`arXiv:2507.12906v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Computable $p$-adic logarithm evaluators and coefficient verification -/

/-- Strip up to `fuel` factors of `p` from `n`, returning `(v, n')` with `p ^ v * n' = n`. -/
@[expose] def stripPrimePow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p = 0 then let r := stripPrimePow p fuel (n / p); (r.1 + 1, r.2) else (0, n)

/-- Verify `cs = [c_k, ..., c_1]` as scaled $p$-adic log coefficients mod `M` (`v_p ≤ vMax`). -/
@[expose] def checkLogCoeffsAux (p vMax M : ℕ) : ℕ → List ℕ → Bool
  | 0, [] => true
  | k + 1, c :: cs =>
    let r := stripPrimePow p vMax (k + 1); let pPow := p ^ (vMax - r.1)
    let ok := if (k + 1) % 2 = 1 then (r.2 * c) % M == pPow % M else (r.2 * c + pPow) % M == 0
    (r.2 % p != 0) && ok && checkLogCoeffsAux p vMax M k cs
  | _, _ => false

/-- Verify `revCoeffs = [c_K, ..., c_1]` as scaled $p$-adic log coefficients mod `M`. -/
@[expose] def checkLogCoeffs (p vMax M : ℕ) (revCoeffs : List ℕ) : Bool :=
  checkLogCoeffsAux p vMax M revCoeffs.length revCoeffs

/-- Fast modular Horner evaluation of `∑_{k=1}^K c_k (x - 1)^k (mod M)` for `[c_K, ..., c_1]`. -/
@[expose] def hornerLogMod (M : ℕ) (revCoeffs : List ℕ) (x : ℕ) : ℕ :=
  let y := (x + M - 1) % M
  (revCoeffs.foldl (fun acc c ↦ (acc * y + c) % M) 0 * y) % M

/-! ### Private algebraic core over $\mathbb{Q}[X]$ -/

section FormalPoly
open Polynomial

private noncomputable def truncLogPoly (K : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * X ^ k
private noncomputable def linPoly (a : ℤ) : Polynomial ℚ := C (a : ℚ) + C (1 + (a : ℚ)) * X
private noncomputable def logDefectPoly (a : ℤ) (K : ℕ) : Polynomial ℚ :=
  (truncLogPoly K).comp (linPoly a) - C ((truncLogPoly K).eval (a : ℚ)) - truncLogPoly K
private def exactScaledLog (D K : ℕ) (x : ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ (k - 1) * ((D / k : ℕ) : ℤ) * x ^ k

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simp

private lemma exists_int_sum_mul {ι : Type*} {s : Finset ι} {f : ι → ℚ} {c : ℤ}
    (h : ∀ i ∈ s, ∃ w : ℤ, f i = ((c * w : ℤ) : ℚ)) :
    ∃ W : ℤ, ∑ i ∈ s, f i = ((c * W : ℤ) : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t hat ih =>
    obtain ⟨w₁, hw₁⟩ := h a (Finset.mem_insert_self a t)
    obtain ⟨w₂, hw₂⟩ := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    exact ⟨w₁ + w₂, by rw [Finset.sum_insert hat, hw₁, hw₂]; push_cast; ring⟩

private lemma one_add_X_mul_derivative_truncLogPoly (K : ℕ) :
    (1 + X) * derivative (truncLogPoly K) = 1 - (-X) ^ K := by
  have hderiv : derivative (truncLogPoly K) = ∑ j ∈ Finset.range K, (-X) ^ j := by
    rw [truncLogPoly, map_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 K,
        derivative (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * X ^ k) = (-X) ^ (k - 1) := fun k hk ↦ by
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hk0,
        show (-X : Polynomial ℚ) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_nbij' (· - 1) (· + 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  rw [hderiv]; clear hderiv
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma coeff_neg_linPoly_pow (a : ℤ) (K m : ℕ) (hm : m ≤ K) :
    ((-linPoly a) ^ K).coeff m =
      (((-1 : ℤ) ^ K * (1 + a) ^ m * (K.choose m : ℤ) : ℤ) : ℚ) * (a : ℚ) ^ (K - m) := by
  rw [show (-linPoly a) ^ K = C ((-1 : ℚ) ^ K) * (linPoly a) ^ K by
    rw [show -linPoly a = C (-1 : ℚ) * linPoly a by simp, mul_pow, ← map_pow], coeff_C_mul,
    show linPoly a = C (1 + (a : ℚ)) * X + C (a : ℚ) by rw [linPoly, add_comm], add_pow,
    coeff_finset_sum, Finset.sum_congr rfl fun j _ ↦ by
      rw [show (C (1 + (a : ℚ)) * X) ^ j * C (a : ℚ) ^ (K - j) * (K.choose j : Polynomial ℚ) =
          C ((1 + (a : ℚ)) ^ j * (a : ℚ) ^ (K - j) * (K.choose j : ℚ)) * X ^ j by
        rw [mul_pow, ← map_pow, ← map_pow, map_mul, map_mul, C_eq_natCast]; ring,
        coeff_C_mul_X_pow], Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_of_le hm, ite_true]; push_cast; ring

private lemma exists_int_mul_coeff_logDefectPoly (a : ℤ) (K : ℕ) :
    ∀ m ≤ K, ∃ z : ℤ,
      (m : ℚ) * (logDefectPoly a K).coeff m = (z : ℚ) * (a : ℚ) ^ (K + 1 - m) := by
  set P := logDefectPoly a K
  have hdeq : (1 + X) * derivative P = (-X) ^ K - (-linPoly a) ^ K := by
    have hcomp : (1 + X).comp (linPoly a) = (1 + X) * C (1 + (a : ℚ)) := by
      simp only [add_comp, one_comp, X_comp, linPoly, map_add, map_one]; ring
    have hderiv : derivative P = C (1 + (a : ℚ)) * (derivative (truncLogPoly K)).comp (linPoly a) -
        derivative (truncLogPoly K) := by
      simp [P, logDefectPoly, derivative_comp, show derivative (linPoly a) = C (1 + (a : ℚ)) by
        simp [linPoly]]
    rw [hderiv, mul_sub, ← mul_assoc, ← hcomp, ← mul_comp, one_add_X_mul_derivative_truncLogPoly]
    simp only [sub_comp, one_comp, pow_comp, neg_comp, X_comp]; ring
  intro m; induction m with
  | zero => exact fun _ ↦ ⟨0, by simp⟩
  | succ m ih =>
    intro hm; have hmlt : m < K := Nat.lt_of_succ_le hm
    obtain ⟨z₁, hz₁⟩ := ih (Nat.le_of_lt hmlt)
    have hcoeff := congrArg (fun q : Polynomial ℚ ↦ q.coeff m) hdeq
    have hlhs : ((1 + X) * derivative P).coeff m =
        (m + 1 : ℚ) * P.coeff (m + 1) + m * P.coeff m := by
      rw [add_mul, one_mul, coeff_add, coeff_derivative]
      cases m with | zero => simp | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
    have hX : ((-X : Polynomial ℚ) ^ K).coeff m = 0 := by
      rw [show (-X : Polynomial ℚ) ^ K = C ((-1 : ℚ) ^ K) * X ^ K by
        rw [show (-X : Polynomial ℚ) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow],
        coeff_C_mul_X_pow]; simp [Nat.ne_of_lt hmlt]
    rw [hlhs, coeff_sub, hX, zero_sub, coeff_neg_linPoly_pow a K m (Nat.le_of_lt hmlt)] at hcoeff
    refine ⟨-z₁ * a - (-1 : ℤ) ^ K * (1 + a) ^ m * (K.choose m : ℤ), ?_⟩
    have hstep : ((m + 1 : ℕ) : ℚ) * P.coeff (m + 1) = -((m : ℚ) * P.coeff m) -
        (((-1 : ℤ) ^ K * (1 + a) ^ m * (K.choose m : ℤ) : ℤ) : ℚ) * (a : ℚ) ^ (K - m) := by
      push_cast at hcoeff ⊢; linarith
    rw [show K + 1 - (m + 1) = K - m by omega, hstep, hz₁,
      show (a : ℚ) ^ (K + 1 - m) = (a : ℚ) * (a : ℚ) ^ (K - m) by
        rw [show K + 1 - m = (K - m) + 1 by omega, pow_succ']]; push_cast; ring

private lemma exactScaledLog_ratCast (D K : ℕ) (hD : ∀ k ∈ Finset.Icc 1 K, k ∣ D) (x : ℤ) :
    (exactScaledLog D K x : ℚ) = (D : ℚ) * (truncLogPoly K).eval (x : ℚ) := by
  rw [exactScaledLog, truncLogPoly, show eval (x : ℚ) _ = _ by
    simpa only [coe_evalRingHom] using map_sum (evalRingHom (x : ℚ)) _ _, Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hdiv : ((D / k : ℕ) : ℚ) = (D : ℚ) / (k : ℚ) := by
    rw [eq_div_iff hk0]; exact_mod_cast Nat.div_mul_cancel (hD k hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]; rw [hdiv]; ring

private lemma exactScaledLog_mul_dvd {B : ℤ} {D K s : ℕ}
    (hD : ∀ k ∈ Finset.Icc 1 K, k ∣ D) {a b : ℤ} (ha : B ^ s ∣ a) (hb : B ^ s ∣ b) :
    B ^ ((K + 1) * s) ∣
      exactScaledLog D K (a + b + a * b) - exactScaledLog D K a - exactScaledLog D K b := by
  obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb; set P := logDefectPoly (B ^ s * a') K
  have hdeg : P.natDegree ≤ K := by
    have hlog : (truncLogPoly K).natDegree ≤ K := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [truncLogPoly, coeff_finset_sum]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).2; rw [coeff_C_mul_X_pow]; simp [show m ≠ k by omega]
    have hlin : (linPoly (B ^ s * a')).natDegree ≤ 1 := by
      rw [linPoly]; exact (natDegree_add_le _ _).trans
        (max_le (by simp only [natDegree_C, Nat.zero_le])
          (by simpa using natDegree_C_mul_X_pow_le (1 + ((B ^ s * a' : ℤ) : ℚ)) 1))
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_comp_le.trans (by nlinarith)) (by simp))) hlog)
  have h0 : P.coeff 0 = 0 := by
    have h0t : (truncLogPoly K).eval 0 = 0 := by
      rw [truncLogPoly, show eval (0 : ℚ) _ = _ by
        simpa only [coe_evalRingHom] using map_sum (evalRingHom 0) _ _]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).1; simp [zero_pow (by omega : k ≠ 0)]
    rw [coeff_zero_eq_eval_zero]; simp [P, logDefectPoly, eval_comp, linPoly, h0t]
  obtain ⟨W, hW⟩ : ∃ W : ℤ, (D : ℚ) * P.eval ((B ^ s * b' : ℤ) : ℚ) =
      ((B ^ ((K + 1) * s) * W : ℤ) : ℚ) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      show Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), h0, zero_mul, zero_add, Finset.mul_sum]
    refine exists_int_sum_mul fun m hm ↦ ?_
    obtain ⟨z, hz⟩ := exists_int_mul_coeff_logDefectPoly (B ^ s * a') K m (Finset.mem_Icc.mp hm).2
    set q : ℕ := D / m
    have hDm : (D : ℚ) = (q : ℚ) * m := by exact_mod_cast (Nat.div_mul_cancel (hD m hm)).symm
    have hpow : ((B : ℚ) ^ s) ^ (K + 1 - m) * ((B : ℚ) ^ s) ^ m = (B : ℚ) ^ ((K + 1) * s) := by
      have := (Finset.mem_Icc.mp hm).2
      rw [← pow_add, show K + 1 - m + m = K + 1 by omega, ← pow_mul, mul_comm]
    refine ⟨(q : ℤ) * z * a' ^ (K + 1 - m) * b' ^ m, ?_⟩
    calc (D : ℚ) * (P.coeff m * ((B ^ s * b' : ℤ) : ℚ) ^ m)
        = (q : ℚ) * ((m : ℚ) * P.coeff m) * ((B ^ s * b' : ℤ) : ℚ) ^ m := by rw [hDm]; ring
      _ = (((B : ℚ) ^ s) ^ (K + 1 - m) * ((B : ℚ) ^ s) ^ m) *
            ((q : ℚ) * z * (a' : ℚ) ^ (K + 1 - m) * (b' : ℚ) ^ m) := by
          rw [hz]; push_cast; rw [mul_pow, mul_pow]; ring
      _ = ((B ^ ((K + 1) * s) * ((q : ℤ) * z * a' ^ (K + 1 - m) * b' ^ m) : ℤ) : ℚ) := by
          rw [hpow]; push_cast; ring
  have hcomp : (linPoly (B ^ s * a')).eval ((B ^ s * b' : ℤ) : ℚ) =
      ((B ^ s * a' + B ^ s * b' + (B ^ s * a') * (B ^ s * b') : ℤ) : ℚ) := by
    simp only [linPoly, eval_add, eval_mul, eval_C, eval_X]; push_cast; ring
  have hlhs : (D : ℚ) * P.eval ((B ^ s * b' : ℤ) : ℚ) =
      ((exactScaledLog D K (B ^ s * a' + B ^ s * b' + (B ^ s * a') * (B ^ s * b')) -
        exactScaledLog D K (B ^ s * a') - exactScaledLog D K (B ^ s * b') : ℤ) : ℚ) := by
    simp only [P, logDefectPoly, eval_sub, eval_comp, eval_C, hcomp, Int.cast_sub,
      exactScaledLog_ratCast D K hD]; ring
  rw [hlhs] at hW; exact ⟨W, Int.cast_injective hW⟩

end FormalPoly

/-! ### Private modular bridge helpers -/

private lemma int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma int_emod_toNat_modEq {M : ℕ} (hM : 1 ≤ M) (x : ℤ) :
    (((x.emod (M : ℤ)).toNat : ℕ) : ℤ) ≡ x [ZMOD (M : ℤ)] := by
  change ((x % (M : ℤ)).toNat : ℤ) ≡ x [ZMOD (M : ℤ)]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))]; exact Int.mod_modEq x M

private lemma pow_sub_one_dvd {d g : ℤ} (h : d ∣ g - 1) (l : ℕ) : d ∣ g ^ l - 1 :=
  Int.modEq_iff_dvd.mp (by simpa using (Int.modEq_iff_dvd.mpr h).pow l)

private lemma stripPrimePow_spec (p fuel n : ℕ) :
    (stripPrimePow p fuel n).1 ≤ fuel ∧
      p ^ (stripPrimePow p fuel n).1 * (stripPrimePow p fuel n).2 = n := by
  induction fuel generalizing n with
  | zero => simp [stripPrimePow]
  | succ fuel ih =>
    simp only [stripPrimePow]; split_ifs with h
    · refine ⟨Nat.succ_le_succ (ih (n / p)).1, ?_⟩
      rw [pow_succ', mul_assoc, (ih (n / p)).2]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
    · simp

private lemma checkLogCoeffsAux_spec {p vMax M : ℕ} :
    ∀ (cs : List ℕ), checkLogCoeffsAux p vMax M cs.length cs = true →
      ∀ k ∈ Finset.Icc 1 cs.length,
        let r := stripPrimePow p vMax k; let c := cs[cs.length - k]?.getD 0
        r.2 % p ≠ 0 ∧
        (r.2 : ℤ) * (c : ℤ) ≡ (-1 : ℤ) ^ (k - 1) * ((p ^ (vMax - r.1) : ℕ) : ℤ) [ZMOD (M : ℤ)]
  | [], _, k, hk => by simp at hk
  | c₀ :: cs, hcheck, k, hk => by
    simp only [List.length_cons, checkLogCoeffsAux, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcheck
    obtain ⟨⟨hmod, hok⟩, htail⟩ := hcheck
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkL : k ≤ cs.length + 1 := (Finset.mem_Icc.mp hk).2
    by_cases htop : k = cs.length + 1
    · subst htop; dsimp only
      simp only [List.length_cons, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      refine ⟨hmod, ?_⟩; set r := stripPrimePow p vMax (cs.length + 1)
      split_ifs at hok with hodd <;> simp only [beq_iff_eq] at hok
      · rw [(show Even (cs.length + 1 - 1) from ⟨cs.length / 2, by omega⟩).neg_one_pow, one_mul]
        exact Int.natCast_modEq_iff.mpr hok
      · rw [(show Odd (cs.length + 1 - 1) from ⟨cs.length / 2, by omega⟩).neg_one_pow, neg_one_mul]
        obtain ⟨t, ht⟩ : (M : ℤ) ∣ (r.2 : ℤ) * (c₀ : ℤ) + ((p ^ (vMax - r.1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.dvd_of_mod_eq_zero hok
        exact Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩
    · dsimp only
      simp only [List.length_cons, show cs.length + 1 - k = (cs.length - k) + 1 by omega,
        List.getElem?_cons_succ]
      exact checkLogCoeffsAux_spec cs htail k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)

private lemma hornerLogMod_nat_modEq_sum (M : ℕ) (hM : 1 ≤ M) (revCoeffs : List ℕ) (x : ℕ) :
    (hornerLogMod M revCoeffs x : ℤ) ≡
      ∑ k ∈ Finset.Icc 1 revCoeffs.length,
        ((revCoeffs[revCoeffs.length - k]?.getD 0 : ℕ) : ℤ) * ((x : ℤ) - 1) ^ k [ZMOD (M : ℤ)] := by
  have hfold : ∀ (y : ℕ) (cs : List ℕ) (init : ℕ),
      ((cs.foldl (fun acc c ↦ (acc * y + c) % M) init : ℕ) : ℤ) ≡
        (init : ℤ) * (y : ℤ) ^ cs.length + ∑ k ∈ Finset.Icc 1 cs.length,
          ((cs[cs.length - k]?.getD 0 : ℕ) : ℤ) * (y : ℤ) ^ (k - 1) [ZMOD (M : ℤ)] := by
    intro y cs; induction cs with
    | nil => intro _; simp [Int.ModEq.refl]
    | cons c₀ cs ih =>
      intro init; simp only [List.foldl_cons, List.length_cons]
      refine (ih ((init * y + c₀) % M)).trans ?_
      have hstep : (((init * y + c₀) % M : ℕ) : ℤ) ≡ (init : ℤ) * y + c₀ [ZMOD (M : ℤ)] := by
        exact_mod_cast Nat.mod_modEq (init * y + c₀) M
      set S := ∑ k ∈ Finset.Icc 1 cs.length,
        ((cs[cs.length - k]?.getD 0 : ℕ) : ℤ) * (y : ℤ) ^ (k - 1)
      have hsum : ∑ k ∈ Finset.Icc 1 (cs.length + 1),
          (((c₀ :: cs)[cs.length + 1 - k]?.getD 0 : ℕ) : ℤ) * (y : ℤ) ^ (k - 1) =
          (c₀ : ℤ) * (y : ℤ) ^ cs.length + S := by
        rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le _))]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
          Nat.add_sub_cancel, add_comm]
        congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).2
          simp [show cs.length + 1 - k = (cs.length - k) + 1 by omega]
      rw [hsum]; convert (hstep.mul_right ((y : ℤ) ^ cs.length)).add_right S using 1; ring
  unfold hornerLogMod; set y := (x + M - 1) % M
  have h1 : (((revCoeffs.foldl (fun acc c ↦ (acc * y + c) % M) 0 * y) % M : ℕ) : ℤ) ≡
      ((revCoeffs.foldl (fun acc c ↦ (acc * y + c) % M) 0 : ℕ) : ℤ) * y [ZMOD (M : ℤ)] := by
    exact_mod_cast Nat.mod_modEq _ M
  have h2 := (hfold y revCoeffs 0).mul_right (y : ℤ)
  simp only [Nat.cast_zero, zero_mul, zero_add] at h2
  have h3 : (y : ℤ) ≡ (x : ℤ) - 1 [ZMOD (M : ℤ)] := by
    refine (show (y : ℤ) ≡ ((x + M - 1 : ℕ) : ℤ) [ZMOD (M : ℤ)] by
      exact_mod_cast Nat.mod_modEq (x + M - 1) M).trans ?_
    rw [show ((x + M - 1 : ℕ) : ℤ) = (x : ℤ) - 1 + M by omega]
    exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  refine (h1.trans h2).trans ?_; rw [Finset.sum_mul]
  exact int_modEq_sum fun k hk ↦ by
    have := (Finset.mem_Icc.mp hk).1
    rw [mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega]; exact (h3.pow k).mul_left _

private lemma hornerLogMod_int_modEq_sum (M : ℕ) (hM : 1 ≤ M) (revCoeffs : List ℕ) (x : ℤ) :
    (hornerLogMod M revCoeffs (x.emod (M : ℤ)).toNat : ℤ) ≡
      ∑ k ∈ Finset.Icc 1 revCoeffs.length,
        ((revCoeffs[revCoeffs.length - k]?.getD 0 : ℕ) : ℤ) * (x - 1) ^ k [ZMOD (M : ℤ)] :=
  (hornerLogMod_nat_modEq_sum M hM revCoeffs (x.emod (M : ℤ)).toNat).trans
    (int_modEq_sum fun k _ ↦ (((int_emod_toNat_modEq hM x).sub_right 1).pow k).mul_left _)

/-! ### Basic properties of `hornerLogMod` -/

/-- The modular truncated logarithm vanishes at `1`. -/
@[simp] theorem hornerLogMod_one (M : ℕ) (revCoeffs : List ℕ) :
    hornerLogMod M revCoeffs 1 = 0 := by cases M <;> simp [hornerLogMod]

/-- For `0 < M`, `hornerLogMod M revCoeffs x` is strictly less than `M`. -/
theorem hornerLogMod_lt {M : ℕ} (hM : 0 < M) (revCoeffs : List ℕ) (x : ℕ) :
    hornerLogMod M revCoeffs x < M := Nat.mod_lt _ hM

/-- `hornerLogMod M` preserves congruence modulo any divisor `d` of `M` on natural inputs. -/
theorem hornerLogMod_congr_nat_modEq {M d : ℕ} (hM : 1 ≤ M) (hd : d ∣ M) (revCoeffs : List ℕ)
    {u v : ℕ} (huv : (u : ℤ) ≡ (v : ℤ) [ZMOD (d : ℤ)]) :
    (hornerLogMod M revCoeffs u : ℤ) ≡ (hornerLogMod M revCoeffs v : ℤ) [ZMOD (d : ℤ)] := by
  have hdZ : (d : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr hd
  exact ((hornerLogMod_nat_modEq_sum M hM revCoeffs u).of_dvd hdZ).trans
    ((int_modEq_sum fun k _ ↦ ((huv.sub_right 1).pow k).mul_left _).trans
      ((hornerLogMod_nat_modEq_sum M hM revCoeffs v).of_dvd hdZ).symm)

/-- `hornerLogMod M` preserves congruence modulo any divisor `d` of `M` on integer inputs. -/
theorem hornerLogMod_congr_modEq {M d : ℕ} (hM : 1 ≤ M) (hd : d ∣ M) (revCoeffs : List ℕ)
    {x y : ℤ} (hxy : x ≡ y [ZMOD (d : ℤ)]) :
    (hornerLogMod M revCoeffs (x.emod (M : ℤ)).toNat : ℤ) ≡
      (hornerLogMod M revCoeffs (y.emod (M : ℤ)).toNat : ℤ) [ZMOD (d : ℤ)] :=
  hornerLogMod_congr_nat_modEq hM hd revCoeffs
    (((int_emod_toNat_modEq hM x).of_dvd (Int.ofNat_dvd.mpr hd)).trans
      (hxy.trans ((int_emod_toNat_modEq hM y).of_dvd (Int.ofNat_dvd.mpr hd)).symm))

/-! ### Truncated $p$-adic logarithm homomorphism and exponent determination -/

section Homomorphism
variable {p s vMax mExp : ℕ} {revCoeffs : List ℕ}
  (hp : p.Prime) (hm : mExp ≤ (revCoeffs.length + 1) * s)
  (hcheck : checkLogCoeffs p vMax (p ^ mExp) revCoeffs = true)
include hp hm hcheck

/-- **Truncated $p$-adic logarithm homomorphism**: on `x, y ≡ 1 (mod p ^ s)` with verified
coefficients `revCoeffs` and `mExp ≤ (K + 1) * s`, `hornerLogMod` maps `x * y` to the sum modulo
`p ^ mExp`. -/
theorem hornerLogMod_mul_modEq {x y : ℤ} (hx : (p : ℤ) ^ s ∣ x - 1) (hy : (p : ℤ) ^ s ∣ y - 1) :
    (hornerLogMod (p ^ mExp) revCoeffs ((x * y).emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ) ≡
      (hornerLogMod (p ^ mExp) revCoeffs (x.emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ) +
        (hornerLogMod (p ^ mExp) revCoeffs (y.emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ)
      [ZMOD ((p ^ mExp : ℕ) : ℤ)] := by
  set K := revCoeffs.length; set M := p ^ mExp
  set L : ℤ → ℤ := fun z ↦ (hornerLogMod M revCoeffs (z.emod (M : ℤ)).toNat : ℤ)
  have hM : 1 ≤ M := Nat.one_le_pow mExp p hp.pos
  have hspec := checkLogCoeffsAux_spec revCoeffs hcheck
  set Q : ℕ := ∏ k ∈ Finset.Icc 1 K, (stripPrimePow p vMax k).2; set D : ℕ := p ^ vMax * Q
  have hQ_cop : Nat.Coprime Q M := (Nat.Coprime.prod_right fun k hk ↦ hp.coprime_iff_not_dvd.mpr
    fun hd ↦ (hspec k hk).1 (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right mExp
  have hD : ∀ k ∈ Finset.Icc 1 K, k ∣ D := fun k hk ↦ by
    rw [← (stripPrimePow_spec p vMax k).2]
    exact mul_dvd_mul (Nat.pow_dvd_pow p (stripPrimePow_spec p vMax k).1)
      (Finset.dvd_prod_of_mem _ hk)
  have hQ_sc : ∀ z : ℤ, (Q : ℤ) * L z ≡ exactScaledLog D K (z - 1) [ZMOD (M : ℤ)] := fun z ↦ by
    refine ((hornerLogMod_int_modEq_sum M hM revCoeffs z).mul_left (Q : ℤ)).trans ?_
    rw [Finset.mul_sum, exactScaledLog]; refine int_modEq_sum fun k hk ↦ ?_
    set r := stripPrimePow p vMax k; have hk1 := (Finset.mem_Icc.mp hk).1
    have hsp := stripPrimePow_spec p vMax k
    have hQ_eq : Q = (Q / r.2) * r.2 := (Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hk)).symm
    have hD_div : D / k = p ^ (vMax - r.1) * (Q / r.2) := by
      have hD_eq : D = k * (p ^ (vMax - r.1) * (Q / r.2)) := calc
        D = (p ^ r.1 * p ^ (vMax - r.1)) * ((Q / r.2) * r.2) := by
            rw [← pow_add, Nat.add_sub_of_le hsp.1, ← hQ_eq]
        _ = k * (p ^ (vMax - r.1) * (Q / r.2)) := by rw [← hsp.2]; ring
      rw [hD_eq, Nat.mul_div_right _ (by omega)]
    have hQ_c : (Q : ℤ) = ((Q / r.2 : ℕ) : ℤ) * r.2 := by exact_mod_cast hQ_eq
    have hD_c : ((D / k : ℕ) : ℤ) = ((p ^ (vMax - r.1) : ℕ) : ℤ) * (Q / r.2 : ℕ) := by
      exact_mod_cast hD_div
    convert ((hspec k hk).2.mul_left ((Q / r.2 : ℕ) : ℤ)).mul_right ((z - 1) ^ k) using 1 <;>
      [rw [hQ_c]; rw [hD_c]] <;> ring
  have hmain : exactScaledLog D K (x * y - 1) ≡
      exactScaledLog D K (x - 1) + exactScaledLog D K (y - 1) [ZMOD (M : ℤ)] := by
    have hdvd := exactScaledLog_mul_dvd (B := (p : ℤ)) hD hx hy
    rw [show (x - 1) + (y - 1) + (x - 1) * (y - 1) = x * y - 1 by ring] at hdvd
    obtain ⟨t, ht⟩ := (show (M : ℤ) ∣ (p : ℤ) ^ ((K + 1) * s) by
      exact_mod_cast Nat.pow_dvd_pow p hm).trans hdvd
    exact Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩
  have hQ_cong : (Q : ℤ) * L (x * y) ≡ (Q : ℤ) * (L x + L y) [ZMOD (M : ℤ)] := by
    rw [mul_add]; exact (hQ_sc (x * y)).trans (hmain.trans ((hQ_sc x).add (hQ_sc y)).symm)
  exact Int.modEq_iff_dvd.mpr ((Nat.isCoprime_iff_coprime.mpr hQ_cop.symm).dvd_of_dvd_mul_left
    (by simpa [mul_sub] using Int.modEq_iff_dvd.mp hQ_cong))

/-- Power rule for the modular truncated $p$-adic logarithm on `g ≡ 1 (mod p ^ s)`. -/
theorem hornerLogMod_pow_modEq {g : ℤ} (hg : (p : ℤ) ^ s ∣ g - 1) (l : ℕ) :
    (hornerLogMod (p ^ mExp) revCoeffs ((g ^ l).emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ) ≡
      (l : ℤ) * (hornerLogMod (p ^ mExp) revCoeffs (g.emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ)
      [ZMOD ((p ^ mExp : ℕ) : ℤ)] := by
  have hM := Nat.one_le_pow mExp p hp.pos
  induction l with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    refine (hornerLogMod_int_modEq_sum (p ^ mExp) hM revCoeffs 1).trans ?_
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).1; simp [zero_pow (by omega : k ≠ 0)]]
  | succ l ih =>
    rw [pow_succ]; refine (hornerLogMod_mul_modEq hp hm hcheck (pow_sub_one_dvd hg l) hg).trans ?_
    convert ih.add_right _ using 1; push_cast; ring

/-- Linearization of `g ^ l * u ≡ v (mod p ^ r)` (`r ≤ mExp`, `g, u ≡ 1 (mod p ^ s)`). -/
theorem hornerLogMod_pow_mul_modEq {r l : ℕ} (hr : r ≤ mExp)
    {g u v : ℤ} (hg : (p : ℤ) ^ s ∣ g - 1) (hu : (p : ℤ) ^ s ∣ u - 1)
    (hcong : g ^ l * u ≡ v [ZMOD ((p ^ r : ℕ) : ℤ)]) :
    (l : ℤ) * (hornerLogMod (p ^ mExp) revCoeffs (g.emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ) +
      (hornerLogMod (p ^ mExp) revCoeffs (u.emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ) ≡
      (hornerLogMod (p ^ mExp) revCoeffs (v.emod ((p ^ mExp : ℕ) : ℤ)).toNat : ℤ)
      [ZMOD ((p ^ r : ℕ) : ℤ)] := by
  have hdvd := Nat.pow_dvd_pow p hr
  have hdvdZ : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ mExp : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvd
  exact (((hornerLogMod_pow_modEq hp hm hcheck hg l).of_dvd hdvdZ).symm.add_right _).trans
    ((((hornerLogMod_mul_modEq hp hm hcheck (pow_sub_one_dvd hg l) hu).of_dvd hdvdZ).symm).trans
      (hornerLogMod_congr_modEq (Nat.one_le_pow mExp p hp.pos) hdvd revCoeffs hcong))

/-- General exponent pin-down from `g ^ l * u ≡ v (mod p ^ r)`: yields `p ^ v0 ∣ dL` and
`l % p ^ (r - v0) = ((dL / p ^ v0) * invLg) % p ^ (r - v0)` for `dL = (Lv + M - Lu) % M`. -/
theorem l_modEq_of_pow_mul_modEq_general {r v0 invLg l : ℕ} (hv : v0 < r) (hr : r ≤ mExp)
    {g u v : ℤ} (hg : (p : ℤ) ^ s ∣ g - 1) (hu : (p : ℤ) ^ s ∣ u - 1) {uMod vMod : ℕ}
    (huMod : (uMod : ℤ) ≡ u [ZMOD ((p ^ r : ℕ) : ℤ)])
    (hvMod : (vMod : ℤ) ≡ v [ZMOD ((p ^ r : ℕ) : ℤ)])
    (hdiv : p ^ v0 ∣ hornerLogMod (p ^ mExp) revCoeffs (g.emod ((p ^ mExp : ℕ) : ℤ)).toNat)
    (hinv : ((hornerLogMod (p ^ mExp) revCoeffs (g.emod ((p ^ mExp : ℕ) : ℤ)).toNat / p ^ v0) *
        invLg) % (p ^ (r - v0)) = 1)
    (hcong : g ^ l * u ≡ v [ZMOD ((p ^ r : ℕ) : ℤ)]) :
    let M := p ^ mExp
    let dL := (hornerLogMod M revCoeffs vMod + M - hornerLogMod M revCoeffs uMod) % M
    p ^ v0 ∣ dL ∧ l % (p ^ (r - v0)) = ((dL / p ^ v0) * invLg) % (p ^ (r - v0)) := by
  set M := p ^ mExp; set Lg := hornerLogMod M revCoeffs (g.emod (M : ℤ)).toNat
  set Lu := hornerLogMod M revCoeffs uMod; set Lv := hornerLogMod M revCoeffs vMod
  set dL := (Lv + M - Lu) % M
  have hMpos : 0 < M := pow_pos hp.pos mExp; have hdvd := Nat.pow_dvd_pow p hr
  have hdvdZ : ((p ^ r : ℕ) : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr hdvd
  have hbr : ∀ (wM : ℕ) (w : ℤ), (wM : ℤ) ≡ w [ZMOD ((p ^ r : ℕ) : ℤ)] →
      (hornerLogMod M revCoeffs wM : ℤ) ≡
        (hornerLogMod M revCoeffs (w.emod (M : ℤ)).toNat : ℤ) [ZMOD ((p ^ r : ℕ) : ℤ)] :=
    fun wM w hw ↦ hornerLogMod_congr_nat_modEq hMpos hdvd revCoeffs
      (hw.trans ((int_emod_toNat_modEq hMpos w).of_dvd hdvdZ).symm)
  have hlin : (l : ℤ) * (Lg : ℤ) + (Lu : ℤ) ≡ (Lv : ℤ) [ZMOD ((p ^ r : ℕ) : ℤ)] :=
    ((hbr uMod u huMod).add_left _).trans
      ((hornerLogMod_pow_mul_modEq hp hm hcheck hr hg hu hcong).trans (hbr vMod v hvMod).symm)
  have hdL : (dL : ℤ) ≡ (Lv : ℤ) - Lu [ZMOD ((p ^ r : ℕ) : ℤ)] := by
    have := hornerLogMod_lt hMpos revCoeffs uMod
    refine ((by exact_mod_cast Nat.mod_modEq (Lv + M - Lu) M :
      (dL : ℤ) ≡ ((Lv + M - Lu : ℕ) : ℤ) [ZMOD (M : ℤ)]).of_dvd hdvdZ).trans ?_
    rw [show ((Lv + M - Lu : ℕ) : ℤ) = (Lv : ℤ) - Lu + M by omega]
    exact (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩).of_dvd hdvdZ
  have hlLg : l * Lg ≡ dL [MOD p ^ r] := Int.natCast_modEq_iff.mp
    (by simpa using (hlin.sub_right (Lu : ℤ)).trans hdL.symm)
  have hdvd_dL : p ^ v0 ∣ dL := ((hlLg.of_dvd (Nat.pow_dvd_pow p (Nat.le_of_lt hv))).dvd_iff
    dvd_rfl).mp (dvd_mul_of_dvd_right hdiv l)
  refine ⟨hdvd_dL, ?_⟩
  have hcancel : l * (Lg / p ^ v0) ≡ dL / p ^ v0 [MOD p ^ (r - v0)] := by
    rw [show l * Lg = p ^ v0 * (l * (Lg / p ^ v0)) by rw [mul_left_comm, Nat.mul_div_cancel' hdiv],
      show dL = p ^ v0 * (dL / p ^ v0) from (Nat.mul_div_cancel' hdvd_dL).symm,
      show p ^ r = p ^ v0 * p ^ (r - v0) by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hv)]]
      at hlLg
    exact Nat.ModEq.mul_left_cancel' (pow_ne_zero v0 hp.ne_zero) hlLg
  have hinvM : (Lg / p ^ v0) * invLg ≡ 1 [MOD p ^ (r - v0)] := by
    rw [Nat.ModEq, hinv, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega))]
  exact (show l ≡ (dL / p ^ v0) * invLg [MOD p ^ (r - v0)] from calc
    l = l * 1 := (mul_one l).symm
    _ ≡ l * ((Lg / p ^ v0) * invLg) [MOD p ^ (r - v0)] := hinvM.symm.mul_left l
    _ = l * (Lg / p ^ v0) * invLg := (mul_assoc _ _ _).symm
    _ ≡ (dL / p ^ v0) * invLg [MOD p ^ (r - v0)] := hcancel.mul_right invLg)

/-- Base-10 exponent pin-down from `(10 : ℤ) ^ l * A ≡ C [ZMOD p ^ r]`: yields `p ^ v10 ∣ dL` and
`l % p ^ (r - v10) = ((dL / p ^ v10) * invL10) % p ^ (r - v10)`. -/
theorem l_modEq_of_pow_mul_modEq {e r v10 invL10 l : ℕ} (hv : v10 < r) (hr : r ≤ mExp)
    {A C : ℤ} (h10 : (p : ℤ) ^ s ∣ (10 : ℤ) ^ e - 1) (hA : (p : ℤ) ^ s ∣ A ^ e - 1)
    (hdiv : p ^ v10 ∣ hornerLogMod (p ^ mExp) revCoeffs ((10 ^ e) % (p ^ mExp)))
    (hinv : ((hornerLogMod (p ^ mExp) revCoeffs ((10 ^ e) % (p ^ mExp)) / p ^ v10) * invL10) %
        (p ^ (r - v10)) = 1)
    (hcong : (10 : ℤ) ^ l * A ≡ C [ZMOD ((p ^ r : ℕ) : ℤ)]) :
    let M := p ^ mExp
    let LA := hornerLogMod M revCoeffs (((A ^ e).emod (M : ℤ)).toNat)
    let LC := hornerLogMod M revCoeffs (((C ^ e).emod (M : ℤ)).toNat)
    let dL := (LC + M - LA) % M
    p ^ v10 ∣ dL ∧ l % (p ^ (r - v10)) = ((dL / p ^ v10) * invL10) % (p ^ (r - v10)) := by
  have hM := Nat.one_le_pow mExp p hp.pos
  have hdvdZ : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ mExp : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hr)
  have hcong_e : ((10 : ℤ) ^ e) ^ l * A ^ e ≡ C ^ e [ZMOD ((p ^ r : ℕ) : ℤ)] := by
    have hpow := hcong.pow e; rwa [mul_pow, ← pow_mul, mul_comm l e, pow_mul] at hpow
  have h10m : (((10 : ℤ) ^ e).emod ((p ^ mExp : ℕ) : ℤ)).toNat = 10 ^ e % p ^ mExp := by
    change ((((10 ^ e : ℕ) : ℤ) % ((p ^ mExp : ℕ) : ℤ))).toNat = 10 ^ e % p ^ mExp
    rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [← h10m] at hdiv hinv
  exact l_modEq_of_pow_mul_modEq_general hp hm hcheck hv hr h10 hA
    ((int_emod_toNat_modEq hM (A ^ e)).of_dvd hdvdZ)
    ((int_emod_toNat_modEq hM (C ^ e)).of_dvd hdvdZ) hdiv hinv hcong_e

end Homomorphism

/-! ### Small prime-power Euler/Fermat lift lemmas and sanity check -/

/-- Any integer not divisible by `3` satisfies `9 ∣ x ^ 6 - 1`. -/
theorem nine_dvd_pow_six_sub_one_of_not_three_dvd {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    (9 : ℤ) ∣ x ^ 6 - 1 := by
  have hx3 : x % 3 ≠ 0 := fun h ↦ hx (Int.dvd_of_emod_eq_zero h)
  exact (((Int.mod_modEq x 9).symm.pow 6).trans (by
    rcases (by omega : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 7 ∨ x % 9 = 8) with h | h | h | h | h | h <;> rw [h] <;> decide)).symm.dvd

/-- Any integer not divisible by `7` satisfies `7 ∣ x ^ 6 - 1`. -/
theorem seven_dvd_pow_six_sub_one_of_not_seven_dvd {x : ℤ} (hx : ¬ (7 : ℤ) ∣ x) :
    (7 : ℤ) ∣ x ^ 6 - 1 := by
  have hx7 : x % 7 ≠ 0 := fun h ↦ hx (Int.dvd_of_emod_eq_zero h)
  exact (((Int.mod_modEq x 7).symm.pow 6).trans (by
    rcases (by omega : x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
      x % 7 = 5 ∨ x % 7 = 6) with h | h | h | h | h | h <;> rw [h] <;> decide)).symm.dvd

/-- Any integer not divisible by `11` satisfies `11 ∣ x ^ 10 - 1`. -/
theorem eleven_dvd_pow_ten_sub_one_of_not_eleven_dvd {x : ℤ} (hx : ¬ (11 : ℤ) ∣ x) :
    (11 : ℤ) ∣ x ^ 10 - 1 := by
  have hx11 : x % 11 ≠ 0 := fun h ↦ hx (Int.dvd_of_emod_eq_zero h)
  exact (((Int.mod_modEq x 11).symm.pow 10).trans (by
    rcases (by omega : x % 11 = 1 ∨ x % 11 = 2 ∨ x % 11 = 3 ∨ x % 11 = 4 ∨ x % 11 = 5 ∨
      x % 11 = 6 ∨ x % 11 = 7 ∨ x % 11 = 8 ∨ x % 11 = 9 ∨ x % 11 = 10) with
      h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)).symm.dvd

/-- Concrete verification recovering `l % 9 = 5` from `10 ^ 5 * 2 ≡ 200000 (mod 3 ^ 6)`. -/
theorem l_modEq_three_example :
    ∀ l : ℕ, (10 : ℤ) ^ l * 2 ≡ 200000 [ZMOD ((3 ^ 6 : ℕ) : ℤ)] → l % 9 = 5 := by
  intro l hcong
  exact (l_modEq_of_pow_mul_modEq (p := 3) (s := 2) (e := 6) (vMax := 1) (mExp := 6) (r := 6)
    (v10 := 4) (invL10 := 5) (revCoeffs := [1, 363, 3])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hcong).2

end Papers.arxiv_2507_12906
