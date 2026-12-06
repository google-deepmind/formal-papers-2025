module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Rodríguez, Piergiulio Tempesta,
   "A new discretization of the Euler equation via the finite operator theory", arXiv:2507.05040
   (v1), https://arxiv.org/abs/2507.05040. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.UmbralAlgebra
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Operator Calculus on Real Polynomials and Rota Algebras (Section 2)

This module formalizes Section 2 (`\label{sec2}`) of Rodríguez and Tempesta (`arXiv:2507.05040v1`)
by instantiating Rota's finite operator calculus on `ℝ[X]`, establishing Definition 1
(`\label{deltaop}`), Corollary 1 (`\label{cor1}`), Definition 2 (`\label{def2}`), existence and
uniqueness of basic polynomial sequences, the Pincherle derivative (`\label{PD}`), the
Heisenberg-Weyl commutation relation, the Rota `*`-product and Leibniz rule (`\label{starproduct}`,
`\label{der}`), Remark 1, and explicit counterexamples and sharp repairs for the operator-definition
and sign discrepancies in Section 2.1.

## Main declarations

- `section2_isDeltaOperator_iff`, `section2_deltaOperator_apply_C`: Definition 1 (`\label{deltaop}`)
  and Corollary 1 (`\label{cor1}`).
- `fwdDiffOp_one_eq`, `bwdDiffOp_one_eq`, `symDiffOp_one_eq`: unit-step (`h = 1`)
  characterizations of the forward, backward, and symmetric difference operators.
- `section2_basicPoly_exists_unique`: existence and uniqueness of basic polynomial sequences
  (Definition 2, `\label{def2}`).
- `section2_heisenbergWeyl`, `section2_betaOp_examples`, `section2_basicPoly_pow_mulX_betaOp`:
  Heisenberg-Weyl algebra and `(x β)^n · 1`.
- `section2_apply_rotaMul_leibniz`, `section2_remark1_truncUmbral_correspondence`:
  Rota algebra `*`-product Leibniz rule (`\label{der}`) and formal power series correspondence.
- `erratum_literal_bwdOp_fails_heisenbergWeyl`, `erratum_eq37_swapped_signs`,
  `erratum_eq37_sharp_repair`: counterexamples and sharp repairs for Section 2.1 (`\label{3.7}`).

## Source correspondence

- Section 2 (`\label{sec2}`), Definition 1 (`\label{deltaop}`), Corollary 1 (`\label{cor1}`),
  Definition 2 (`\label{def2}`), eqs. `\label{3.7}`, `\label{PD}`, (3)–(4), `\label{starproduct}`,
  `\label{der}`, and Remark 1 in `OCNMP_RT_finale_submitted_21_jan_2024.tex` (`arXiv:2507.05040v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05040

open Polynomial Polynomial.Rota

section DeltaAndBasic

/-- Evaluation of the real polynomial shift operator `T_h` at `x : ℝ`: `(T_h p)(x) = p(x + h)`. -/
theorem section2_shiftOp_eval (h : ℝ) (p : ℝ[X]) (x : ℝ) :
    (shiftOp h p).eval x = p.eval (x + h) :=
  shiftOp_eval h p x

/-- Definition 1 (`\label{deltaop}`): over `ℝ[X]`, `Q` is a delta operator with step `h` iff `Q`
commutes with `shiftOp h` and `Q X` is a nonzero constant. -/
theorem section2_isDeltaOperator_iff (h : ℝ) (Q : Module.End ℝ ℝ[X]) :
    IsDeltaOperator h Q ↔ IsShiftInvariant h Q ∧ ∃ c : ℝ, c ≠ 0 ∧ Q X = C c :=
  isDeltaOperator_iff h Q

/-- Corollary 1 (`\label{cor1}`): every delta operator `Q` annihilates all real constants `c`. -/
theorem section2_deltaOperator_apply_C {h : ℝ} (hh : 0 < h) {Q : Module.End ℝ ℝ[X]}
    (hQ : IsDeltaOperator h Q) (c : ℝ) : Q (C c) = 0 :=
  hQ.apply_C (IsRegular.of_ne_zero hh.ne') c

/-- The standard derivative `D` is a delta operator on `ℝ[X]` for any shift step `h`. -/
theorem section2_isDeltaOperator_derivative (h : ℝ) :
    IsDeltaOperator h (Polynomial.derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) :=
  isDeltaOperator_derivative h

/-- The forward discrete derivative `fwdDiffOp h` is a delta operator for `h > 0`. -/
theorem section2_isDeltaOperator_fwdDiffOp {h : ℝ} (hh : 0 < h) :
    IsDeltaOperator h (fwdDiffOp h) :=
  isDeltaOperator_fwdDiffOp hh.ne'

/-- The repaired backward discrete derivative `bwdDiffOp h` is a delta operator for `h > 0`. -/
theorem section2_isDeltaOperator_bwdDiffOp {h : ℝ} (hh : 0 < h) :
    IsDeltaOperator h (bwdDiffOp h) :=
  isDeltaOperator_bwdDiffOp hh.ne'

/-- The symmetric discrete derivative `symDiffOp h` is a delta operator for `h > 0`. -/
theorem section2_isDeltaOperator_symDiffOp {h : ℝ} (hh : 0 < h) :
    IsDeltaOperator h (symDiffOp h) :=
  isDeltaOperator_symDiffOp hh.ne'

/-- At unit step `h = 1`, `fwdDiffOp 1` equals `T_1 - 1`. -/
theorem fwdDiffOp_one_eq :
    fwdDiffOp (1 : ℝ) = (shiftOp (1 : ℝ)).toLinearMap - LinearMap.id := by
  simp [fwdDiffOp_def]

/-- At unit step `h = 1`, `bwdDiffOp 1` equals `1 - T_1⁻¹` (`1 - T_{-1}`). -/
theorem bwdDiffOp_one_eq :
    bwdDiffOp (1 : ℝ) = LinearMap.id - (shiftOp (-1 : ℝ)).toLinearMap := by
  simp [bwdDiffOp_def]

/-- At unit step `h = 1`, `symDiffOp 1` equals `(T_1 - T_{-1}) / 2`. -/
theorem symDiffOp_one_eq :
    symDiffOp (1 : ℝ) =
      ((2 : ℝ)⁻¹) • ((shiftOp (1 : ℝ)).toLinearMap - (shiftOp (-1 : ℝ)).toLinearMap) := by
  simp [symDiffOp_def]

/-- Existence and uniqueness of basic polynomial sequences (Definition 2, `\label{def2}`): every
delta operator `Q` on `ℝ[X]` with step `h ≠ 0` admits a unique basic polynomial sequence. -/
theorem section2_basicPoly_exists_unique {h : ℝ} (hh : h ≠ 0) {Q : Module.End ℝ ℝ[X]}
    (hQ : IsDeltaOperator h Q) : ∃! p : ℕ → ℝ[X], IsBasicPolySeq Q p :=
  ⟨basicPoly hh hQ, isBasicPolySeq_basicPoly hh hQ,
    fun _ hq ↦ funext fun n ↦ eq_basicPoly_of_isBasicPolySeq hh hQ hq n⟩

/-- The basic polynomials for `D` on `ℝ[X]` are `X ^ n`. -/
theorem section2_basicPoly_derivative {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    basicPoly hh (isDeltaOperator_derivative h) n = X ^ n :=
  basicPoly_derivative hh n

/-- The basic polynomials for `fwdDiffOp h` on `ℝ[X]` are the falling factorial polynomials
`\prod_{j=0}^{n-1} (X - j h)`. -/
theorem section2_basicPoly_fwdDiffOp {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    basicPoly hh (isDeltaOperator_fwdDiffOp hh) n = fallingStepPoly h n :=
  basicPoly_fwdDiffOp hh n

/-- The basic polynomials for `bwdDiffOp h` on `ℝ[X]` are the rising factorial polynomials
`\prod_{j=0}^{n-1} (X + j h)`. -/
theorem section2_basicPoly_bwdDiffOp {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    basicPoly hh (isDeltaOperator_bwdDiffOp hh) n = risingStepPoly h n :=
  basicPoly_bwdDiffOp hh n

/-- Evaluation of the unit-step falling basic polynomial `p_n(x) = x(x-1)...(x-n+1)`. -/
theorem fallingStepPoly_one_eval (n : ℕ) (x : ℝ) :
    (fallingStepPoly (1 : ℝ) n).eval x = ∏ j ∈ Finset.range n, (x - (j : ℝ)) := by
  rw [fallingStepPoly_def]
  simp [Polynomial.eval_prod]

/-- Evaluation of the unit-step rising basic polynomial `p_n(x) = x(x+1)...(x+n-1)`. -/
theorem risingStepPoly_one_eval (n : ℕ) (x : ℝ) :
    (risingStepPoly (1 : ℝ) n).eval x = ∏ j ∈ Finset.range n, (x + (j : ℝ)) := by
  rw [risingStepPoly_def]
  simp [Polynomial.eval_prod]

end DeltaAndBasic

section HeisenbergWeylAndRota

/-- Pincherle derivative (`\label{PD}`): `U' = [U, X]`. -/
theorem section2_pincherleDeriv_apply (U : Module.End ℝ ℝ[X]) (p : ℝ[X]) :
    pincherleDeriv U p = U (X * p) - X * U p :=
  pincherleDeriv_apply U p

/-- Heisenberg-Weyl algebra relation (eq. (3)): `[Q, X β] = 1` for `β = (Q')⁻¹`. -/
theorem section2_heisenbergWeyl {h : ℝ} (hh : h ≠ 0) {Q : Module.End ℝ ℝ[X]}
    (hQ : IsDeltaOperator h Q) :
    Q ∘ₗ (mulX ℝ ∘ₗ betaOp hh hQ) - (mulX ℝ ∘ₗ betaOp hh hQ) ∘ₗ Q = LinearMap.id :=
  heisenbergWeyl_commutator hh hQ

/-- Conjugate operators `β = (Q')⁻¹` for the three canonical delta operators `D`, `Δ_h^+`, and
`∇_h^-`. -/
theorem section2_betaOp_examples {h : ℝ} (hh : h ≠ 0) :
    betaOp hh (isDeltaOperator_derivative h) = LinearMap.id ∧
      betaOp hh (isDeltaOperator_fwdDiffOp hh) = (shiftOp (-h)).toLinearMap ∧
      betaOp hh (isDeltaOperator_bwdDiffOp hh) = (shiftOp h).toLinearMap :=
  ⟨betaOp_derivative_eq_id hh, betaOp_fwdDiffOp_eq_shiftOp_neg hh, betaOp_bwdDiffOp_eq_shiftOp hh⟩

/-- Operator formula (eq. (4)): `p_n(x) = (x β)^n · 1`. -/
theorem section2_basicPoly_pow_mulX_betaOp {h : ℝ} (hh : h ≠ 0) {Q : Module.End ℝ ℝ[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) :
    basicPoly hh hQ n = ((mulX ℝ ∘ₗ betaOp hh hQ) ^ n) 1 :=
  basicPoly_def hh hQ n

/-- Rota `*`-product of basic polynomials (`\label{starproduct}`): `p_m *_Q p_n = p_{m+n}`. -/
theorem section2_basicPoly_rotaMul {h : ℝ} (hh : h ≠ 0) {Q : Module.End ℝ ℝ[X]}
    (hQ : IsDeltaOperator h Q) (m n : ℕ) :
    rotaMul hh hQ (basicPoly hh hQ m) (basicPoly hh hQ n) = basicPoly hh hQ (m + n) :=
  basicPoly_rotaMul hh hQ m n

/-- Algebraic properties of the Rota product on `ℝ[X]`: commutativity, associativity, and unit `1`.
-/
theorem section2_rotaMul_alg_laws {h : ℝ} (hh : h ≠ 0) {Q : Module.End ℝ ℝ[X]}
    (hQ : IsDeltaOperator h Q) (f g k : ℝ[X]) :
    rotaMul hh hQ f g = rotaMul hh hQ g f ∧
      rotaMul hh hQ (rotaMul hh hQ f g) k = rotaMul hh hQ f (rotaMul hh hQ g k) ∧
      rotaMul hh hQ 1 f = f ∧ rotaMul hh hQ f 1 = f :=
  ⟨rotaMul_comm hh hQ f g, rotaMul_assoc hh hQ f g k, one_rotaMul hh hQ f, rotaMul_one hh hQ f⟩

/-- Restored Leibniz rule in Rota's algebra (`\label{der}`):
`Q (f *_Q g) = (Q f) *_Q g + f *_Q (Q g)`. -/
theorem section2_apply_rotaMul_leibniz {h : ℝ} (hh : h ≠ 0) {Q : Module.End ℝ ℝ[X]}
    (hQ : IsDeltaOperator h Q) (f g : ℝ[X]) :
    Q (rotaMul hh hQ f g) = rotaMul hh hQ (Q f) g + rotaMul hh hQ f (Q g) :=
  apply_rotaMul_leibniz hh hQ f g

/-- Restored Leibniz rule specialized to the forward discrete derivative `Δ_h^+`. -/
theorem section2_fwdDiffOp_rotaMul_leibniz {h : ℝ} (hh : 0 < h) (f g : ℝ[X]) :
    fwdDiffOp h (rotaMul hh.ne' (isDeltaOperator_fwdDiffOp hh.ne') f g) =
      rotaMul hh.ne' (isDeltaOperator_fwdDiffOp hh.ne') (fwdDiffOp h f) g +
        rotaMul hh.ne' (isDeltaOperator_fwdDiffOp hh.ne') f (fwdDiffOp h g) :=
  apply_rotaMul_leibniz hh.ne' (isDeltaOperator_fwdDiffOp hh.ne') f g

/-- Remark 1 correspondence: if a continuous formal power series `f : PowerSeries ℝ` is mapped
umbrally by replacing `X^k` with `p_k(X)` via `truncUmbral`, then applying `Q` acts on the
coefficients identically to formal differentiation `PowerSeries.derivative f`. -/
theorem section2_remark1_truncUmbral_correspondence {h : ℝ} (hh : h ≠ 0)
    {Q : Module.End ℝ ℝ[X]} (hQ : IsDeltaOperator h Q) (n : ℕ) (f : PowerSeries ℝ) :
    Q (truncUmbral hh hQ (n + 1) f) = truncUmbral hh hQ n (PowerSeries.derivative f) :=
  truncUmbral_derivative hh hQ n f

end HeisenbergWeylAndRota

section Section2Discrepancies

/-- Counterexample for Section 2.1 (`OCNMP_RT_finale_submitted_21_jan_2024.tex:249`, `:277`):
taking the
literally printed operator `Q_lit = 1 - T_1` and `β_lit = T_1` fails the Heisenberg-Weyl relation
`[Q_lit, X β_lit] = 1` (yielding `-1` on `1`) and fails condition 3 of Definition 2 on
`(X β_lit)^2 · 1`. -/
theorem erratum_literal_bwdOp_fails_heisenbergWeyl :
    let Q_lit : Module.End ℝ ℝ[X] := LinearMap.id - (shiftOp (1 : ℝ)).toLinearMap
    let beta_lit : Module.End ℝ ℝ[X] := (shiftOp (1 : ℝ)).toLinearMap
    (Q_lit ∘ₗ (mulX ℝ ∘ₗ beta_lit) - (mulX ℝ ∘ₗ beta_lit) ∘ₗ Q_lit) 1 = (-1 : ℝ[X]) ∧
      Q_lit (((mulX ℝ ∘ₗ beta_lit) ^ 2) 1) ≠ (2 : ℝ) • (((mulX ℝ ∘ₗ beta_lit) ^ 1) 1) := by
  intro Q_lit beta_lit
  have hhw : (Q_lit ∘ₗ (mulX ℝ ∘ₗ beta_lit) - (mulX ℝ ∘ₗ beta_lit) ∘ₗ Q_lit) 1 = -1 := by
    simp only [Q_lit, beta_lit, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, mulX_apply, map_one, mul_one, map_sub, shiftOp_X]
    ring
  refine ⟨hhw, ?_⟩
  have h1 : (((mulX ℝ ∘ₗ beta_lit) ^ 1) 1 : ℝ[X]) = X := by
    simp [beta_lit]
  have h2 : (((mulX ℝ ∘ₗ beta_lit) ^ 2) 1 : ℝ[X]) = X * (X + 1) := by
    simp [beta_lit, pow_two]
  have hq : Q_lit (X * (X + 1)) = -2 * X - 2 := by
    simp only [Q_lit, LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      map_mul, map_add, shiftOp_X, map_one]
    ring
  rw [h1, h2, hq]
  intro heq
  have h0 := congrArg (fun p : ℝ[X] ↦ p.eval 0) heq
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
    Polynomial.eval_X, mul_zero, zero_sub, Polynomial.eval_smul, smul_eq_mul] at h0
  norm_num at h0

/-- Pincherle derivative of literal `Q_lit = 1 - T_1` is `-T_1`, whose true inverse is `-T_{-1}`,
whereas the repaired backward difference `∇_1^- = 1 - T_{-1}` has `β = T_1`. -/
theorem erratum_literal_bwdOp_pincherle :
    let Q_lit : Module.End ℝ ℝ[X] := LinearMap.id - (shiftOp (1 : ℝ)).toLinearMap
    pincherleDeriv Q_lit = -(shiftOp (1 : ℝ)).toLinearMap ∧
      betaOp (one_ne_zero : (1 : ℝ) ≠ 0) (isDeltaOperator_bwdDiffOp one_ne_zero) =
        (shiftOp (1 : ℝ)).toLinearMap := by
  refine ⟨?_, betaOp_bwdDiffOp_eq_shiftOp one_ne_zero⟩
  refine LinearMap.ext fun p ↦ ?_
  simp only [pincherleDeriv_apply, LinearMap.sub_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, LinearMap.neg_apply, map_mul, shiftOp_X, C_1]
  ring

/-- Counterexample for eq. `\label{3.7}` (`OCNMP_RT_finale_submitted_21_jan_2024.tex:264`):
the literally paired sequences `p_n^+` with `Δ^+` and `p_n^-` with `∇^-` both fail Definition 2
condition 3 at `n = 2`. -/
theorem erratum_eq37_swapped_signs :
    ¬ IsBasicPolySeq (fwdDiffOp (1 : ℝ)) (risingStepPoly (1 : ℝ)) ∧
      ¬ IsBasicPolySeq (bwdDiffOp (1 : ℝ)) (fallingStepPoly (1 : ℝ)) := by
  constructor
  · intro hseq
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) (((isBasicPolySeq_iff).mp hseq).2.2 2)
    simp only [fwdDiffOp_apply, risingStepPoly_def, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, Nat.cast_zero, zero_mul, map_zero, add_zero, Nat.cast_one, map_mul, map_add,
      shiftOp_X, map_one, inv_one, one_smul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul,
      smul_eq_mul] at hev
    norm_num at hev
  · intro hseq
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) (((isBasicPolySeq_iff).mp hseq).2.2 2)
    simp only [bwdDiffOp_apply, fallingStepPoly_def, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, Nat.cast_zero, zero_mul, map_zero, sub_zero, Nat.cast_one, map_mul, map_sub,
      shiftOp_X, map_one, C_neg, inv_one, one_smul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul] at hev
    norm_num at hev

/-- Sharp repair of Section 2.1 (`\label{3.7}`): for any `h ≠ 0`, `fallingStepPoly h` is the
basic sequence for `fwdDiffOp h` (with `β = T_{-h}`), and `risingStepPoly h` is the basic sequence
for `bwdDiffOp h` (with `β = T_h`). -/
theorem erratum_eq37_sharp_repair {h : ℝ} (hh : h ≠ 0) :
    IsBasicPolySeq (fwdDiffOp h) (fallingStepPoly h) ∧
      IsBasicPolySeq (bwdDiffOp h) (risingStepPoly h) := by
  have hf : basicPoly hh (isDeltaOperator_fwdDiffOp hh) = fallingStepPoly h :=
    funext (basicPoly_fwdDiffOp hh)
  have hb : basicPoly hh (isDeltaOperator_bwdDiffOp hh) = risingStepPoly h :=
    funext (basicPoly_bwdDiffOp hh)
  refine ⟨?_, ?_⟩
  · rw [← hf]
    exact isBasicPolySeq_basicPoly hh (isDeltaOperator_fwdDiffOp hh)
  · rw [← hb]
    exact isBasicPolySeq_basicPoly hh (isDeltaOperator_bwdDiffOp hh)

/-- Sharp witness for Section 2.1 / Section 3 (`\label{FPE}`): the formal series
`\sum_k a_k p_k(x)` with `a_k = 1` and `p_k = (X)_k` diverges at `x = -1`, since
`|(X)_k(-1)| = k!` grows without bound. -/
theorem erratum_formal_series_divergence :
    ∀ B : ℝ, ∃ k : ℕ, B < |(1 : ℝ) * (fallingStepPoly (1 : ℝ) k).eval (-1)| := by
  have hval : ∀ k : ℕ,
      (fallingStepPoly (1 : ℝ) k).eval (-1) = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [fallingStepPoly_succ, Polynomial.eval_mul, ih]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨k, ?_⟩
  rw [one_mul, hval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  exact lt_of_lt_of_le hk (by exact_mod_cast Nat.self_le_factorial k)

end Section2Discrepancies

end Papers.arxiv_2507_05040

end
