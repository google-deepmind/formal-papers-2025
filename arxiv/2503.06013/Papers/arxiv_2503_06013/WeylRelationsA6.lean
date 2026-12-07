module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06013.BirationalMap
public import Papers.arxiv_2503_06013.WeylGroupA6
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fundamental Relations and Translations of $\widetilde{W}((A_1+A_1')^{(1)})$

This module formalizes the fundamental Coxeter and diagram relations (Equations (3.4a)–(3.4b))
and the commuting translations $T_1 = w_0 w_1$ and $T_2 = \pi s_1 w_0$ (Equations (3.5)–(3.6b)) of
the extended affine Weyl group $\widetilde{W}((A_1+A_1')^{(1)})$ from Section 3.1 of Nobutaka
Nakazono's paper (`arXiv:2503.06013v4`). All results
are proved unconditionally under standard Lean axioms.

## Main declarations

- `s₀A6_sq`, `s₁A6_sq`, `w₀A6_sq`, `w₁A6_sq`, `πA6_sq`: involution relations of the generators.
- `s₀A6_s₁A6_zpow_ne_refl`: infinite-order relation $(s_0 s_1)^n \neq 1$ for $n \neq 0$.
- `πA6_comp_s₀A6`, `πA6_comp_w₀A6`: diagram automorphism conjugation relations
  $\pi s_0 = s_1 \pi$ and $\pi w_0 = w_1 \pi$.
- `s₀A6_comm_w₀A6`, `s₀A6_comm_w₁A6`, `s₁A6_comm_w₀A6`, `s₁A6_comm_w₁A6`: mutual commutativity
  between $W(A_1^{(1)}) = \langle s_0, s_1 \rangle$ and $W(A_1'^{(1)}) = \langle w_0, w_1 \rangle$.
- `T₁A6`, `T₁A6_def`, `T₂A6`, `T₂A6_def`, `T₁A6_comm_T₂A6`: commuting translations $T_1 = w_0 w_1$
  and $T_2 = \pi s_1 w_0$, together with parameter actions (`T₁A6_a₀`, `T₁A6_a₁`, `T₁A6_b`,
  `T₁A6_q`, `T₂A6_a₀`, `T₂A6_a₁`, `T₂A6_b`, `T₂A6_q`) and infinite-order relation
  `T₁A6_zpow_ne_refl` ($(w_0 w_1)^n \neq 1$ for $n \neq 0$).

## Source correspondence

- `\label{subsection:proof_A6}` (Equations (3.4a)–(3.6b)): `s₀A6_sq`, `s₁A6_sq`,
  `s₀A6_s₁A6_zpow_ne_refl`, `w₀A6_sq`, `w₁A6_sq`, `πA6_sq`, `πA6_comp_s₀A6`, `πA6_comp_w₀A6`,
  `s₀A6_comm_w₀A6`, `s₀A6_comm_w₁A6`, `s₁A6_comm_w₀A6`, `s₁A6_comm_w₁A6`, `T₁A6`, `T₁A6_def`,
  `T₂A6`, `T₂A6_def`, `T₁A6_zpow_ne_refl`, `T₁A6_comm_T₂A6`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section RelationsA6

private def mk5 {α : Type*} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e

@[simp] private lemma mk5_0 {α : Type*} (a b c d e : α) : mk5 a b c d e 0 = a := rfl
@[simp] private lemma mk5_1 {α : Type*} (a b c d e : α) : mk5 a b c d e 1 = b := rfl
@[simp] private lemma mk5_2 {α : Type*} (a b c d e : α) : mk5 a b c d e 2 = c := rfl
@[simp] private lemma mk5_3 {α : Type*} (a b c d e : α) : mk5 a b c d e 3 = d := rfl
@[simp] private lemma mk5_4 {α : Type*} (a b c d e : α) : mk5 a b c d e 4 = e := rfl

private def poly5 (P : PolyRing 5) : RatFuncA6 := algebraMap (PolyRing 5) RatFuncA6 P

@[simp] private lemma poly5_X (i : Fin 5) : poly5 (MvPolynomial.X i) = gen i := by
  rw [poly5, gen_def]
@[simp] private lemma poly5_one : poly5 1 = 1 := map_one _
@[simp] private lemma poly5_add (P Q : PolyRing 5) :
    poly5 (P + Q) = poly5 P + poly5 Q := map_add _ P Q
@[simp] private lemma poly5_mul (P Q : PolyRing 5) :
    poly5 (P * Q) = poly5 P * poly5 Q := map_mul _ P Q
@[simp] private lemma poly5_pow (P : PolyRing 5) (n : ℕ) :
    poly5 (P ^ n) = poly5 P ^ n := map_pow _ P n

private lemma rat5_ne_zero_of_eval {P : PolyRing 5} (v : Fin 5 → ℂ)
    (hv : MvPolynomial.eval v P ≠ 0) : poly5 P ≠ 0 :=
  rat_ne_zero_of_eval v hv

private lemma gen0_A6 : (gen 0 : RatFuncA6) = a₀A6 := a₀A6_def.symm
private lemma gen1_A6 : (gen 1 : RatFuncA6) = a₁A6 := a₁A6_def.symm
private lemma gen2_A6 : (gen 2 : RatFuncA6) = bA6 := bA6_def.symm
private lemma gen3_A6 : (gen 3 : RatFuncA6) = f₀A6 := f₀A6_def.symm
private lemma gen4_A6 : (gen 4 : RatFuncA6) = f₁A6 := f₁A6_def.symm

private lemma f₀_add_f₁_add_one_ne_zero : f₀A6 + f₁A6 + 1 ≠ 0 := by
  have h := rat5_ne_zero_of_eval (P := MvPolynomial.X 3 + MvPolynomial.X 4 + 1)
    (mk5 0 0 0 0 0) (by simp)
  simpa [gen3_A6, gen4_A6] using h

private lemma f₀_add_one_ne_zero : f₀A6 + 1 ≠ 0 := by
  have h := rat5_ne_zero_of_eval (P := MvPolynomial.X 3 + 1) (mk5 0 0 0 0 0) (by simp)
  simpa [gen3_A6] using h

private lemma b_f₀_f₁_add_a₀_ne_zero : bA6 * f₀A6 * f₁A6 + a₀A6 ≠ 0 := by
  have h := rat5_ne_zero_of_eval
    (P := MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 0)
    (mk5 1 0 0 0 0) (by simp)
  simpa [gen0_A6, gen2_A6, gen3_A6, gen4_A6] using h

private lemma b_f₀_f₁_add_a₀_a₁_ne_zero : bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6 ≠ 0 := by
  have h := rat5_ne_zero_of_eval
    (P := MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 1) (mk5 1 1 0 0 0) (by simp)
  simpa [gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6] using h

private lemma a₀_f₀_add_f₁_add_a₀_ne_zero : a₀A6 * f₀A6 + f₁A6 + a₀A6 ≠ 0 := by
  have h := rat5_ne_zero_of_eval
    (P := MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 4 + MvPolynomial.X 0)
    (mk5 1 0 0 0 0) (by simp)
  simpa [gen0_A6, gen3_A6, gen4_A6] using h

private lemma a₀_f₀_add_f₁_add_one_ne_zero : a₀A6 * f₀A6 + f₁A6 + 1 ≠ 0 := by
  have h := rat5_ne_zero_of_eval
    (P := MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 4 + 1)
    (mk5 0 0 0 0 0) (by simp)
  simpa [gen0_A6, gen3_A6, gen4_A6] using h

private lemma b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero :
    bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6 ≠ 0 := by
  have h := rat5_ne_zero_of_eval
    (P := MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 0) (mk5 1 0 0 0 0) (by simp)
  simpa [gen0_A6, gen2_A6, gen3_A6, gen4_A6] using h

private lemma qA6_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : qA6 ^ n ≠ 1 := by
  have hpos : ∀ m : ℕ, 0 < m → qA6 ^ m ≠ 1 := by
    intro m hm h1
    have hpoly : poly5 ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ m - 1) = 0 := by
      dsimp only [poly5]
      rw [map_sub, map_pow, map_mul, map_one, ← gen_def, ← gen_def, ← a₀A6_def, ← a₁A6_def,
        ← qA6_def]
      exact sub_eq_zero.mpr h1
    have h0 := IsFractionRing.injective (PolyRing 5) RatFuncA6 (hpoly.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval (mk5 0 0 0 0 0)) h0
    simp only [map_sub, map_pow, map_mul, map_one, map_zero, MvPolynomial.eval_X, mk5_0, mk5_1,
      mul_zero, zero_pow (Nat.ne_of_gt hm), zero_sub, neg_eq_zero, one_ne_zero] at hev
  intro hq_pow
  cases n with
  | ofNat m =>
      change qA6 ^ (m : ℤ) = 1 at hq_pow
      rw [zpow_natCast] at hq_pow
      exact hpos m (Nat.pos_of_ne_zero (fun h ↦ hn (congrArg Int.ofNat h))) hq_pow
  | negSucc m =>
      rw [zpow_negSucc, inv_eq_one] at hq_pow
      exact hpos (m + 1) (Nat.succ_pos m) hq_pow

/-- Equation (3.4a): $s_0^2 = 1$. -/
theorem s₀A6_sq : compAut s₀A6 s₀A6 = RingEquiv.refl _ := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₀A6 fixesC_s₀A6) (fixesC_refl 5) ?_
  have ha₀ := a₀A6_ne_zero; have hd1 := f₀_add_f₁_add_one_ne_zero
  have hd2 := a₀_f₀_add_f₁_add_a₀_ne_zero; have hd3 := a₀_f₀_add_f₁_add_one_ne_zero
  have hd2' : f₀A6 * a₀A6 + f₁A6 + a₀A6 ≠ 0 := by convert hd2 using 1; ring
  have hd3' : f₀A6 * a₀A6 + f₁A6 + 1 ≠ 0 := by convert hd3 using 1; ring
  have hs₀_sum : s₀A6 f₀A6 + s₀A6 f₁A6 + 1 =
      (a₀A6 * f₀A6 + f₁A6 + a₀A6) * (a₀A6 * f₀A6 + f₁A6 + 1) / (a₀A6 * (f₀A6 + f₁A6 + 1)) := by
    simp only [s₀A6_f₀, s₀A6_f₁]; field_simp [ha₀, hd1]; ring
  have hs₀_num1 : 1 / a₀A6 * s₀A6 f₀A6 + s₀A6 f₁A6 + 1 / a₀A6 =
      (a₀A6 * f₀A6 + f₁A6 + 1) / a₀A6 := by
    simp only [s₀A6_f₀, s₀A6_f₁]; field_simp [ha₀, hd1]; ring
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A6]
  · simp [compAut_apply, gen1_A6]; field_simp [ha₀]
  · simp [compAut_apply, gen2_A6]; field_simp [ha₀]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨3, by decide⟩ : RatFuncA6) = f₀A6 from gen3_A6, s₀A6_f₀]
    simp only [map_div₀, map_mul, map_add, map_one, s₀A6_a₀]
    rw [hs₀_sum, hs₀_num1, s₀A6_f₀]
    field_simp [ha₀, hd1, hd2, hd3, hd2', hd3']
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA6) = f₁A6 from gen4_A6, s₀A6_f₁]
    simp only [map_div₀, map_mul, map_add, map_one, s₀A6_a₀]
    rw [hs₀_sum]
    simp only [s₀A6_f₀, s₀A6_f₁]
    field_simp [ha₀, hd1, hd2, hd3]; ring

/-- Equation (3.4a): $s_1^2 = 1$. -/
theorem s₁A6_sq : compAut s₁A6 s₁A6 = RingEquiv.refl _ := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₁A6 fixesC_s₁A6) (fixesC_refl 5) ?_
  have ha₁ := a₁A6_ne_zero; have hd1 := b_f₀_f₁_add_a₀_ne_zero
  have hd2 := b_f₀_f₁_add_a₀_a₁_ne_zero
  have hd2' : bA6 * f₀A6 * f₁A6 + a₁A6 * a₀A6 ≠ 0 := by convert hd2 using 1; ring
  have hd1a : f₀A6 * bA6 * f₁A6 + a₀A6 ≠ 0 := by convert hd1 using 1; ring
  have hd1b : f₁A6 * bA6 * f₀A6 + a₀A6 ≠ 0 := by convert hd1 using 1; ring
  have hd2a : f₀A6 * bA6 * f₁A6 + a₀A6 * a₁A6 ≠ 0 := by convert hd2 using 1; ring
  have hd2b : f₁A6 * bA6 * f₀A6 + a₁A6 * a₀A6 ≠ 0 := by convert hd2 using 1; ring
  have hs₁_prod : s₁A6 bA6 * s₁A6 f₀A6 * s₁A6 f₁A6 = a₁A6 * bA6 * f₀A6 * f₁A6 := by
    simp only [s₁A6_b, s₁A6_f₀, s₁A6_f₁]; field_simp [ha₁, hd1, hd2, hd2']
  have hs₁_d1 : s₁A6 bA6 * s₁A6 f₀A6 * s₁A6 f₁A6 + s₁A6 a₀A6 =
      a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6) := by rw [hs₁_prod, s₁A6_a₀]; ring
  have hs₁_d2 : s₁A6 bA6 * s₁A6 f₀A6 * s₁A6 f₁A6 + s₁A6 a₀A6 * s₁A6 a₁A6 =
      a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6) := by
    rw [hs₁_prod, s₁A6_a₀, s₁A6_a₁]; field_simp [ha₁]
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A6]; field_simp [ha₁]
  · simp [compAut_apply, gen1_A6]
  · simp [compAut_apply, gen2_A6]; field_simp [ha₁]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨3, by decide⟩ : RatFuncA6) = f₀A6 from gen3_A6, s₁A6_f₀]
    simp only [map_div₀, map_mul, map_add]
    rw [hs₁_d1, hs₁_d2]
    simp only [s₁A6_a₁, s₁A6_f₀]
    field_simp [ha₁, hd1, hd2, hd2', hd1a, hd2a]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA6) = f₁A6 from gen4_A6, s₁A6_f₁]
    simp only [map_div₀, map_mul, map_add]
    rw [hs₁_d1, hs₁_d2]
    simp only [s₁A6_a₁, s₁A6_f₁]
    field_simp [ha₁, hd1, hd2, hd2', hd1b, hd2b]

/-- Infinite-order relation $(s_0 s_1)^n \neq 1$ for $n \neq 0$ (Equation (3.4a)). -/
theorem s₀A6_s₁A6_zpow_ne_refl {n : ℤ} (hn : n ≠ 0) :
    zpowAut (compAut s₀A6 s₁A6) n ≠ RingEquiv.refl _ := by
  have hq : compAut s₀A6 s₁A6 qA6 = qA6 := by
    simp only [compAut_apply, s₁A6_q, s₀A6_q]
  have hb : compAut s₀A6 s₁A6 bA6 = qA6 * bA6 := by
    simp only [compAut_apply, s₁A6_b, map_mul, s₀A6_a₁, s₀A6_b, qA6_def]
    field_simp [a₀A6_ne_zero]
  intro heq
  have hb_eq := DFunLike.congr_fun heq bA6
  rw [zpowAut_linear_step qA6_ne_zero hq hb n] at hb_eq
  exact qA6_zpow_ne_one hn (mul_right_cancel₀ bA6_ne_zero (hb_eq.trans (one_mul bA6).symm))

/-- Equation (3.4a): $w_0^2 = 1$. -/
theorem w₀A6_sq : compAut w₀A6 w₀A6 = RingEquiv.refl _ := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_w₀A6 fixesC_w₀A6) (fixesC_refl 5) ?_
  have ha₀ := a₀A6_ne_zero; have hb := bA6_ne_zero
  have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
  have hd := b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero
  have hd' : f₀A6 * (bA6 * f₁A6 + a₀A6) + a₀A6 ≠ 0 := by convert hd using 1; ring
  have hw₀_prod : w₀A6 bA6 * w₀A6 f₀A6 * w₀A6 f₁A6 =
      (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (a₀A6 * bA6 * f₀A6 ^ 2 * f₁A6) := by
    simp only [w₀A6_b, w₀A6_f₀, w₀A6_f₁]; field_simp [ha₀, hb, hf₀, hf₁, hf₀1]
  have hw₀_f₀1 : w₀A6 f₀A6 + 1 =
      (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (bA6 * f₀A6 * f₁A6) := by
    simp only [w₀A6_f₀]; field_simp [hb, hf₀, hf₁]; ring
  have hw₀_num : w₀A6 bA6 * w₀A6 f₀A6 * w₀A6 f₁A6 + w₀A6 a₀A6 * w₀A6 f₀A6 + w₀A6 a₀A6 =
      (f₀A6 + 1) * (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) /
        (a₀A6 * bA6 * f₀A6 ^ 2 * f₁A6) := by
    have hfac : 1 / a₀A6 * w₀A6 f₀A6 + 1 / a₀A6 = 1 / a₀A6 * (w₀A6 f₀A6 + 1) := by ring
    rw [hw₀_prod, w₀A6_a₀, add_assoc, hfac, hw₀_f₀1]
    field_simp [ha₀, hb, hf₀, hf₁]; ring
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A6]
  · simp [compAut_apply, gen1_A6]
  · simp [compAut_apply, gen2_A6]; field_simp [ha₀]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨3, by decide⟩ : RatFuncA6) = f₀A6 from gen3_A6, w₀A6_f₀]
    simp only [map_div₀, map_mul, map_add, map_one, w₀A6_a₀]
    rw [hw₀_f₀1, hw₀_prod]; field_simp [ha₀, hb, hf₀, hf₁, hf₀1, hd, hd']
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA6) = f₁A6 from gen4_A6, w₀A6_f₁]
    simp only [map_div₀, map_mul, map_add, map_one]
    rw [hw₀_num, hw₀_f₀1]
    simp only [w₀A6_a₀, w₀A6_b, w₀A6_f₀]
    field_simp [ha₀, hb, hf₀, hf₁, hf₀1, hd, hd']

/-- Equation (3.4a): $w_1^2 = 1$. -/
theorem w₁A6_sq : compAut w₁A6 w₁A6 = RingEquiv.refl _ := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_w₁A6 fixesC_w₁A6) (fixesC_refl 5) ?_
  intro i
  fin_cases i <;>
    simp [compAut_apply, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6]
  field_simp [a₀A6_ne_zero, a₁A6_ne_zero]

/-- Equation (3.4b): $\pi^2 = 1$. -/
theorem πA6_sq : compAut πA6 πA6 = RingEquiv.refl _ := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_πA6 fixesC_πA6) (fixesC_refl 5) ?_
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero; have hb := bA6_ne_zero
  have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6]
  · field_simp [ha₀, ha₁]
  · field_simp [ha₀, hb, hf₀, hf₁, hf₀1]

/-- Equation (3.4b): $\pi s_0 = s_1 \pi$. -/
theorem πA6_comp_s₀A6 : compAut πA6 s₀A6 = compAut s₁A6 πA6 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_πA6 fixesC_s₀A6) (fixesC_comp fixesC_s₁A6 fixesC_πA6) ?_
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero; have hb := bA6_ne_zero
  have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
  have hd2 := b_f₀_f₁_add_a₀_ne_zero; have hd3 := b_f₀_f₁_add_a₀_a₁_ne_zero
  have hd2' : f₀A6 * bA6 * f₁A6 + a₀A6 ≠ 0 := by convert hd2 using 1; ring
  have hd3' : bA6 * f₀A6 * f₁A6 + a₁A6 * a₀A6 ≠ 0 := by convert hd3 using 1; ring
  have hπ_sum : πA6 f₀A6 + πA6 f₁A6 + 1 =
      (f₀A6 + 1) * (bA6 * f₀A6 * f₁A6 + a₀A6) / (bA6 * f₀A6 * f₁A6) := by
    simp only [πA6_f₀, πA6_f₁]; field_simp [hb, hf₀, hf₁]; ring
  have hs₁_prod : s₁A6 bA6 * s₁A6 f₀A6 * s₁A6 f₁A6 = a₁A6 * bA6 * f₀A6 * f₁A6 := by
    simp only [s₁A6_b, s₁A6_f₀, s₁A6_f₁]; field_simp [ha₁, hd2, hd3, hd3']
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A6]
  · simp [compAut_apply, gen1_A6]
  · simp [compAut_apply, gen2_A6]; field_simp [ha₀, ha₁]
  · simp only [compAut_apply]
    rw [show (gen ⟨3, by decide⟩ : RatFuncA6) = f₀A6 from gen3_A6, s₀A6_f₀, πA6_f₀]
    simp only [map_div₀, map_mul, map_add, map_one]
    rw [hπ_sum]
    simp only [πA6_a₀, πA6_f₀, πA6_f₁, s₁A6_f₀]
    field_simp [ha₀, ha₁, hb, hf₀, hf₁, hf₀1, hd2, hd3, hd3']
    ring
  · simp only [compAut_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA6) = f₁A6 from gen4_A6, s₀A6_f₁, πA6_f₁]
    simp only [map_div₀, map_mul, map_add, map_one]
    rw [hπ_sum, hs₁_prod]
    simp only [πA6_a₀, πA6_f₀, πA6_f₁, s₁A6_a₀, s₁A6_f₀]
    field_simp [ha₀, ha₁, hb, hf₀, hf₁, hf₀1, hd2, hd2', hd3, hd3']
    ring

/-- Equation (3.4b): $\pi w_0 = w_1 \pi$. -/
theorem πA6_comp_w₀A6 : compAut πA6 w₀A6 = compAut w₁A6 πA6 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_πA6 fixesC_w₀A6) (fixesC_comp fixesC_w₁A6 fixesC_πA6) ?_
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero; have hb := bA6_ne_zero
  have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
  intro i
  fin_cases i <;>
    simp [compAut_apply, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6] <;>
    field_simp [ha₀, ha₁, hb, hf₀, hf₁, hf₀1]; ring

/-- Commutativity of $W(A_1^{(1)})$ and $W(A_1'^{(1)})$: $s_0 w_0 = w_0 s_0$. -/
theorem s₀A6_comm_w₀A6 : compAut s₀A6 w₀A6 = compAut w₀A6 s₀A6 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₀A6 fixesC_w₀A6) (fixesC_comp fixesC_w₀A6 fixesC_s₀A6) ?_
  have ha₀ := a₀A6_ne_zero; have hb := bA6_ne_zero
  have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
  have hd1 := f₀_add_f₁_add_one_ne_zero; have hd2 := a₀_f₀_add_f₁_add_a₀_ne_zero
  have hd3 := a₀_f₀_add_f₁_add_one_ne_zero; have hd4 := b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero
  have hd4' : f₀A6 * f₁A6 * bA6 + f₀A6 * a₀A6 + a₀A6 ≠ 0 := by convert hd4 using 1; ring
  have hfac1 : a₀A6 * (f₀A6 + 1) + f₁A6 ≠ 0 := by
    have h := rat5_ne_zero_of_eval
      (P := MvPolynomial.X 0 * (MvPolynomial.X 3 + 1) + MvPolynomial.X 4)
      (mk5 1 0 0 0 0) (by simp)
    simpa [gen0_A6, gen3_A6, gen4_A6] using h
  have hfac2 : a₀A6 * (f₀A6 + 1) + bA6 * f₀A6 * f₁A6 ≠ 0 := by
    have h := rat5_ne_zero_of_eval
      (P := MvPolynomial.X 0 * (MvPolynomial.X 3 + 1) +
        MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4) (mk5 1 0 0 0 0) (by simp)
    simpa [gen0_A6, gen2_A6, gen3_A6, gen4_A6] using h
  have hfac2' : a₀A6 * (f₀A6 + 1) + f₀A6 * f₁A6 * bA6 ≠ 0 := by convert hfac2 using 1; ring
  have hs₀_f₀1 : s₀A6 f₀A6 + 1 =
      (f₀A6 + 1) * (a₀A6 * f₀A6 + f₁A6 + 1) / (f₀A6 + f₁A6 + 1) := by
    simp only [s₀A6_f₀]; field_simp [hd1]; ring
  have hw₀_sum : w₀A6 f₀A6 + w₀A6 f₁A6 + 1 =
      (a₀A6 * (f₀A6 + 1) + f₁A6) * (a₀A6 * (f₀A6 + 1) + bA6 * f₀A6 * f₁A6) /
        (a₀A6 * bA6 * f₀A6 * f₁A6 * (f₀A6 + 1)) := by
    simp only [w₀A6_f₀, w₀A6_f₁]; field_simp [ha₀, hb, hf₀, hf₁, hf₀1]; ring
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A6]
  · simp [compAut_apply, gen1_A6]; ring
  · simp [compAut_apply, gen2_A6]
  · simp only [compAut_apply]
    rw [show (gen ⟨3, by decide⟩ : RatFuncA6) = f₀A6 from gen3_A6, w₀A6_f₀, s₀A6_f₀]
    simp only [map_div₀, map_mul, map_add, map_one]
    rw [hw₀_sum, hs₀_f₀1]
    simp only [s₀A6_a₀, s₀A6_b, w₀A6_a₀, s₀A6_f₀, s₀A6_f₁, w₀A6_f₀, w₀A6_f₁]
    field_simp [ha₀, hb, hf₀, hf₁, hf₀1, hd1, hd2, hd3, hd4, hd4', hfac1, hfac2, hfac2']
    ring
  · simp only [compAut_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA6) = f₁A6 from gen4_A6, w₀A6_f₁, s₀A6_f₁]
    simp only [map_div₀, map_mul, map_add, map_one]
    rw [hw₀_sum, hs₀_f₀1]
    simp only [s₀A6_a₀, s₀A6_b, w₀A6_a₀, s₀A6_f₀, s₀A6_f₁, w₀A6_f₀, w₀A6_f₁]
    field_simp [ha₀, hb, hf₀, hf₁, hf₀1, hd1, hd2, hd3, hd4, hd4', hfac1, hfac2]
    ring

/-- Commutativity of $W(A_1^{(1)})$ and $W(A_1'^{(1)})$: $s_0 w_1 = w_1 s_0$. -/
theorem s₀A6_comm_w₁A6 : compAut s₀A6 w₁A6 = compAut w₁A6 s₀A6 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₀A6 fixesC_w₁A6) (fixesC_comp fixesC_w₁A6 fixesC_s₀A6) ?_
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero; have hd1 := f₀_add_f₁_add_one_ne_zero
  have hd1' : f₁A6 + f₀A6 + 1 ≠ 0 := by convert hd1 using 1; ring
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6]
  · field_simp [ha₀, ha₁]
  · field_simp [ha₀, ha₁]
  · field_simp [ha₀, hd1, hd1']; ring
  · field_simp [ha₀, hd1, hd1']; ring

/-- Commutativity of $W(A_1^{(1)})$ and $W(A_1'^{(1)})$: $s_1 w_0 = w_0 s_1$. -/
theorem s₁A6_comm_w₀A6 : compAut s₁A6 w₀A6 = compAut w₀A6 s₁A6 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₁A6 fixesC_w₀A6) (fixesC_comp fixesC_w₀A6 fixesC_s₁A6) ?_
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero; have hb := bA6_ne_zero
  have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
  have hd1 := b_f₀_f₁_add_a₀_ne_zero; have hd2 := b_f₀_f₁_add_a₀_a₁_ne_zero
  have hd1' : f₀A6 * bA6 * f₁A6 + a₀A6 ≠ 0 := by convert hd1 using 1; ring
  have hd2' : bA6 * f₀A6 * f₁A6 + a₁A6 * a₀A6 ≠ 0 := by convert hd2 using 1; ring
  have hd3 := b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero
  have hfac : bA6 * f₀A6 ^ 2 * f₁A6 + a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) ≠ 0 := by
    have h := rat5_ne_zero_of_eval
      (P := MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 +
        MvPolynomial.X 1 * (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
          MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 0))
      (mk5 1 1 0 0 0) (by simp)
    simpa [gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6] using h
  have hw₀_prod : w₀A6 bA6 * w₀A6 f₀A6 * w₀A6 f₁A6 =
      (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (a₀A6 * bA6 * f₀A6 ^ 2 * f₁A6) := by
    simp only [w₀A6_b, w₀A6_f₀, w₀A6_f₁]; field_simp [ha₀, hb, hf₀, hf₁, hf₀1]
  have hw₀_d1 : w₀A6 bA6 * w₀A6 f₀A6 * w₀A6 f₁A6 + w₀A6 a₀A6 =
      (f₀A6 + 1) * (bA6 * f₀A6 * f₁A6 + a₀A6) / (a₀A6 * bA6 * f₀A6 ^ 2 * f₁A6) := by
    rw [hw₀_prod, w₀A6_a₀]; field_simp [ha₀, hb, hf₀, hf₁]; ring
  have hw₀_d2 : w₀A6 bA6 * w₀A6 f₀A6 * w₀A6 f₁A6 + w₀A6 a₀A6 * w₀A6 a₁A6 =
      (bA6 * f₀A6 ^ 2 * f₁A6 + a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6)) /
        (a₀A6 * a₁A6 * bA6 * f₀A6 ^ 2 * f₁A6) := by
    rw [hw₀_prod, w₀A6_a₀, w₀A6_a₁]; field_simp [ha₀, ha₁, hb, hf₀, hf₁]; ring
  have hs₁_f₀1 : s₁A6 f₀A6 + 1 =
      (bA6 * f₀A6 ^ 2 * f₁A6 + a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6)) /
        (a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6)) := by
    simp only [s₁A6_f₀]; field_simp [ha₁, hd1, hd1']; ring
  have hs₁_prod : s₁A6 bA6 * s₁A6 f₀A6 * s₁A6 f₁A6 = a₁A6 * bA6 * f₀A6 * f₁A6 := by
    simp only [s₁A6_b, s₁A6_f₀, s₁A6_f₁]; field_simp [ha₁, hd1, hd2, hd2']
  have hs₁_num : s₁A6 bA6 * s₁A6 f₀A6 * s₁A6 f₁A6 + s₁A6 a₀A6 * s₁A6 f₀A6 + s₁A6 a₀A6 =
      a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6) * (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) /
        (bA6 * f₀A6 * f₁A6 + a₀A6) := by
    rw [hs₁_prod]; simp only [s₁A6_a₀, s₁A6_f₀]
    field_simp [ha₁, hd1, hd1']; ring
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A6]; ring
  · simp [compAut_apply, gen1_A6]
  · simp [compAut_apply, gen2_A6]; field_simp [ha₀, ha₁]
  · simp only [compAut_apply]
    rw [show (gen ⟨3, by decide⟩ : RatFuncA6) = f₀A6 from gen3_A6, w₀A6_f₀, s₁A6_f₀]
    simp only [map_div₀, map_mul, map_add, map_one]
    rw [hw₀_d1, hw₀_d2, hs₁_f₀1, hs₁_prod]
    simp only [s₁A6_a₀, w₀A6_a₁, w₀A6_f₀]
    field_simp [ha₀, ha₁, hb, hf₀, hf₁, hf₀1, hd1, hd2, hd2', hfac]
  · simp only [compAut_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA6) = f₁A6 from gen4_A6, w₀A6_f₁, s₁A6_f₁]
    simp only [map_div₀, map_mul, map_add, map_one]
    rw [hw₀_d1, hw₀_d2, hs₁_f₀1, hs₁_num]
    simp only [s₁A6_a₀, s₁A6_b, w₀A6_a₁, s₁A6_f₀, w₀A6_f₁]
    field_simp [ha₀, ha₁, hb, hf₀, hf₁, hf₀1, hd1, hd2, hd2', hd3, hfac]

/-- Commutativity of $W(A_1^{(1)})$ and $W(A_1'^{(1)})$: $s_1 w_1 = w_1 s_1$. -/
theorem s₁A6_comm_w₁A6 : compAut s₁A6 w₁A6 = compAut w₁A6 s₁A6 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₁A6 fixesC_w₁A6) (fixesC_comp fixesC_w₁A6 fixesC_s₁A6) ?_
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero
  have hd1 := b_f₀_f₁_add_a₀_ne_zero; have hd2 := b_f₀_f₁_add_a₀_a₁_ne_zero
  have hd1w : bA6 / (a₀A6 ^ 2 * a₁A6) * f₁A6 * f₀A6 + a₀A6⁻¹ ≠ 0 := by
    intro hz; apply hd2
    have hmul : (bA6 / (a₀A6 ^ 2 * a₁A6) * f₁A6 * f₀A6 + a₀A6⁻¹) * (a₀A6 ^ 2 * a₁A6) = 0 := by
      rw [hz, zero_mul]
    have hmul' : (bA6 / (a₀A6 ^ 2 * a₁A6) * f₁A6 * f₀A6 + a₀A6⁻¹) * (a₀A6 ^ 2 * a₁A6) =
        bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6 := by field_simp [ha₀, ha₁]
    exact hmul'.symm.trans hmul
  have hd2w : bA6 / (a₀A6 ^ 2 * a₁A6) * f₁A6 * f₀A6 + a₀A6⁻¹ * a₁A6⁻¹ ≠ 0 := by
    intro hz; apply hd1
    have hmul : (bA6 / (a₀A6 ^ 2 * a₁A6) * f₁A6 * f₀A6 + a₀A6⁻¹ * a₁A6⁻¹) *
        (a₀A6 ^ 2 * a₁A6) = 0 := by rw [hz, zero_mul]
    have hmul' : (bA6 / (a₀A6 ^ 2 * a₁A6) * f₁A6 * f₀A6 + a₀A6⁻¹ * a₁A6⁻¹) *
        (a₀A6 ^ 2 * a₁A6) = bA6 * f₀A6 * f₁A6 + a₀A6 := by field_simp [ha₀, ha₁]
    exact hmul'.symm.trans hmul
  have hd1w' := mul_ne_zero (inv_ne_zero ha₁) hd1w
  intro i
  fin_cases i <;>
    simp [compAut_apply, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6] <;>
    field_simp [ha₀, ha₁, hd1, hd2, hd1w, hd1w', hd2w]

section Translations

/-- Translation $T_1 = w_0 w_1$ (Equation (3.5)). -/
def T₁A6 : RatFuncA6 ≃+* RatFuncA6 := compAut w₀A6 w₁A6

/-- Unfolding lemma for `T₁A6`. -/
theorem T₁A6_def : T₁A6 = compAut w₀A6 w₁A6 := by rfl

/-- Translation $T_2 = \pi s_1 w_0$ (Equation (3.5)). -/
def T₂A6 : RatFuncA6 ≃+* RatFuncA6 := compAut (compAut πA6 s₁A6) w₀A6

/-- Unfolding lemma for `T₂A6`. -/
theorem T₂A6_def : T₂A6 = compAut (compAut πA6 s₁A6) w₀A6 := by rfl

theorem fixesC_T₁A6 : FixesC T₁A6 := fixesC_comp fixesC_w₀A6 fixesC_w₁A6
theorem fixesC_T₂A6 : FixesC T₂A6 :=
  fixesC_comp (fixesC_comp fixesC_πA6 fixesC_s₁A6) fixesC_w₀A6

@[simp] theorem T₁A6_const (z : ℂ) : T₁A6 (const 5 z) = const 5 z := fixesC_T₁A6.apply z
@[simp] theorem T₂A6_const (z : ℂ) : T₂A6 (const 5 z) = const 5 z := fixesC_T₂A6.apply z

/-- Equation (3.6a): $T_1$ fixes $a_0$. -/
@[simp] theorem T₁A6_a₀ : T₁A6 a₀A6 = a₀A6 := by
  have ha₀ := a₀A6_ne_zero
  simp only [T₁A6, compAut_apply, w₁A6_a₀, map_div₀, map_one, w₀A6_a₀]; field_simp [ha₀]

/-- Equation (3.6a): $T_1$ fixes $a_1$. -/
@[simp] theorem T₁A6_a₁ : T₁A6 a₁A6 = a₁A6 := by
  have ha₁ := a₁A6_ne_zero
  simp only [T₁A6, compAut_apply, w₁A6_a₁, map_div₀, map_one, w₀A6_a₁]; field_simp [ha₁]

/-- Equation (3.6a): $T_1(b) = q b$. -/
@[simp] theorem T₁A6_b : T₁A6 bA6 = qA6 * bA6 := by
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero
  simp only [T₁A6, compAut_apply, w₁A6_b, map_div₀, map_mul, map_pow, w₀A6_b, w₀A6_a₀, w₀A6_a₁,
    qA6_def]
  field_simp [ha₀, ha₁]

/-- Equation (3.6a): $T_1$ fixes $q$. -/
@[simp] theorem T₁A6_q : T₁A6 qA6 = qA6 := by
  simp only [qA6_def, map_mul, T₁A6_a₀, T₁A6_a₁]

/-- Equation (3.6b): $T_2(a_0) = q a_0$. -/
@[simp] theorem T₂A6_a₀ : T₂A6 a₀A6 = qA6 * a₀A6 := by
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero
  simp only [T₂A6, compAut_apply, w₀A6_a₀, map_div₀, map_one, s₁A6_a₀, map_mul, map_pow,
    πA6_a₀, πA6_a₁, qA6_def]
  field_simp [ha₀, ha₁]

/-- Equation (3.6b): $T_2(a_1) = q^{-1} a_1$. -/
@[simp] theorem T₂A6_a₁ : T₂A6 a₁A6 = qA6⁻¹ * a₁A6 := by
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero
  simp only [T₂A6, compAut_apply, w₀A6_a₁, map_div₀, map_one, s₁A6_a₁, πA6_a₁, qA6_def]
  field_simp [ha₀, ha₁]

/-- Equation (3.6b): $T_2$ fixes $b$. -/
@[simp] theorem T₂A6_b : T₂A6 bA6 = bA6 := by
  simp [T₂A6]; field_simp [a₀A6_ne_zero, a₁A6_ne_zero]

/-- Equation (3.6b): $T_2$ fixes $q$. -/
@[simp] theorem T₂A6_q : T₂A6 qA6 = qA6 := by
  have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero
  simp only [qA6_def, map_mul, T₂A6_a₀, T₂A6_a₁]; field_simp [ha₀, ha₁]

/-- Infinite-order relation $(w_0 w_1)^n \neq 1$ for $n \neq 0$ (Equation (3.4a)). -/
theorem T₁A6_zpow_ne_refl {n : ℤ} (hn : n ≠ 0) : zpowAut T₁A6 n ≠ RingEquiv.refl _ := by
  intro heq
  have hb := DFunLike.congr_fun heq bA6
  rw [zpowAut_linear_step qA6_ne_zero T₁A6_q T₁A6_b n] at hb
  exact qA6_zpow_ne_one hn (mul_right_cancel₀ bA6_ne_zero (hb.trans (one_mul bA6).symm))

/-- Commutativity of the translations $T_1$ and $T_2$: $T_1 T_2 = T_2 T_1$. -/
theorem T₁A6_comm_T₂A6 : compAut T₁A6 T₂A6 = compAut T₂A6 T₁A6 := by
  have hπ_sq : ∀ x, πA6 (πA6 x) = x := fun x ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun πA6_sq x
  have hw₀_sq : ∀ x, w₀A6 (w₀A6 x) = x := fun x ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun w₀A6_sq x
  have hπ_w₁ : ∀ x, πA6 (w₁A6 x) = w₀A6 (πA6 x) := by
    intro x
    have h1 := DFunLike.congr_fun πA6_comp_w₀A6 (πA6 x)
    simp only [compAut_apply, hπ_sq] at h1
    have h3 := congrArg πA6 h1
    rw [hπ_sq] at h3; exact h3.symm
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_T₁A6 fixesC_T₂A6) (fixesC_comp fixesC_T₂A6 fixesC_T₁A6) ?_
  intro i
  have hw₀_s₁ := DFunLike.congr_fun s₁A6_comm_w₀A6
  have hw₁_s₁ := DFunLike.congr_fun s₁A6_comm_w₁A6
  have hπ_w₀ := DFunLike.congr_fun πA6_comp_w₀A6
  simp only [T₁A6, T₂A6, compAut_apply] at hw₀_s₁ hw₁_s₁ hπ_w₀ ⊢
  calc w₀A6 (w₁A6 (πA6 (s₁A6 (w₀A6 (gen i)))))
        = w₀A6 (πA6 (w₀A6 (s₁A6 (w₀A6 (gen i))))) := by rw [← hπ_w₀]
    _ = πA6 (w₁A6 (w₀A6 (s₁A6 (w₀A6 (gen i))))) := by rw [← hπ_w₁]
    _ = πA6 (w₁A6 (s₁A6 (w₀A6 (w₀A6 (gen i))))) := by rw [← hw₀_s₁]
    _ = πA6 (s₁A6 (w₁A6 (gen i))) := by rw [hw₀_sq, ← hw₁_s₁]
    _ = πA6 (s₁A6 (w₀A6 (w₀A6 (w₁A6 (gen i))))) := by rw [hw₀_sq]

end Translations

end RelationsA6

end Papers.arxiv_2503_06013
