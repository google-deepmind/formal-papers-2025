module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis, "Stability of Transformers
   under Layer Normalization", arXiv:2510.09904 (v2), https://arxiv.org/abs/2510.09904. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09904.Architecture
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Extrema

/-!
# Stability of Transformers under Layer Normalization: Mean-Field Control and HJB Analysis

Discrete-time mean-field control (MFC) formulation, pointwise reduction, Bellman dynamic
programming, and Hamilton-Jacobi-Bellman (HJB) optimality from `arXiv:2510.09904v2` (Kan et al.).

## Main declarations

- `mfcStateFrom`, `mfcState`, `interleaveSublayers`, `mfcState_two_mul_eq_preLNRolloutScaled`,
  `mfcState_two_mul_eq_periLNRolloutScaled`, `tailCost`, `trajCost`, `optTrajCost`, `valueFun`.
- `pointwise_reduction_lintegral`, `pointwise_reduction_lintegral_all`,
  `pointwise_reduction_bochner`.
- `IsMFCAdmissible`, `exists_mul_norm_le_of_coercive`, `exists_norm_le_of_coercive`,
  `prop_bellman`, `valueFun_ge_neg`, `valueFun_ne_bot`, `valueFun_ne_top`, `valueFun_bellman_eq`,
  `valueFun_bellman_exists_min`, `exists_optimal_policy`, `exists_optimal_policy_pointwise`.
- `frobeniusInnerLM`, `frobeniusInnerCLM`, `mfcHamiltonian`, `hamiltonian_hjb_of_isMinOn`,
  `valueFun_hamiltonian_hjb`, `valueFun_hamiltonian_hjb_visc_le`,
  `valueFun_hamiltonian_hjb_visc_ge`, `valueFun_hamiltonian_hjb_visc_touch_above`.

## Source correspondence

- Section 3.1 / Appendix E.1 (`\label{prop:pointwise}`): `mfcState`, `trajCost`, `optTrajCost`,
  `pointwise_reduction_lintegral`, `pointwise_reduction_bochner`.
- Appendix E.2--E.3 (`\label{assump:one}`--`\label{assump:four}`, `\label{prop:Bellman}`):
  `IsMFCAdmissible`, `valueFun`, `prop_bellman`, `valueFun_bellman_eq`,
  `valueFun_bellman_exists_min`, `exists_optimal_policy`.
- Appendix E.4 (`\label{eq:generic_Hamiltonian_appendix}`--`\label{eq:HJB_generic_appendix}`,
  `\label{rem:visc_nonsmooth}`): `mfcHamiltonian`, `hamiltonian_hjb_of_isMinOn`,
  `valueFun_hamiltonian_hjb`, `valueFun_hamiltonian_hjb_visc_le`,
  `valueFun_hamiltonian_hjb_visc_ge`, `valueFun_hamiltonian_hjb_visc_touch_above`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace NNReal Topology

/-! ### 1. Discrete-Time Mean-Field Control Formulation -/

section MFCFormulation

/-- State sequence from `X` at step `k` under policy `f` with step `dt`. -/
def mfcStateFrom {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) : ℕ → Matrix (Fin d) (Fin n) ℝ
  | 0 => X
  | i + 1 =>
    if i < k then X
    else if h : i < K then let Xi := mfcStateFrom dt f k X i; Xi + dt • f ⟨i, h⟩ Xi
    else mfcStateFrom dt f k X i

lemma mfcStateFrom_le {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) {i : ℕ} (hi : i ≤ k) :
    mfcStateFrom dt f k X i = X := by
  cases i with
  | zero => rfl
  | succ i => rw [mfcStateFrom, ite_eq_left (Nat.lt_of_succ_le hi)]

@[simp, grind =]
lemma mfcStateFrom_self {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) : mfcStateFrom dt f k X k = X :=
  mfcStateFrom_le dt f k X le_rfl

lemma mfcStateFrom_succ {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) {i : ℕ} (hki : k ≤ i) (hi : i < K) :
    mfcStateFrom dt f k X (i + 1) =
      mfcStateFrom dt f k X i + dt • f ⟨i, hi⟩ (mfcStateFrom dt f k X i) := by
  rw [mfcStateFrom, ite_eq_right (Nat.not_lt.mpr hki), dite_eq_left hi]

lemma mfcStateFrom_succ_ge {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) {i : ℕ} (hki : k ≤ i) (hi : K ≤ i) :
    mfcStateFrom dt f k X (i + 1) = mfcStateFrom dt f k X i := by
  rw [mfcStateFrom, ite_eq_right (Nat.not_lt.mpr hki), dite_eq_right (Nat.not_lt.mpr hi)]

/-- Shifting the starting layer index from `k` to `k + 1` leaves the tail trajectory unchanged. -/
theorem mfcStateFrom_step_shift {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    {k : ℕ} (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ) : ∀ i, k + 1 ≤ i →
      mfcStateFrom dt f k X i = mfcStateFrom dt f (k + 1) (X + dt • f ⟨k, hk⟩ X) i := by
  intro i hi; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction m with
  | zero =>
    rw [zero_add, mfcStateFrom_succ dt f k X le_rfl hk, mfcStateFrom_self, mfcStateFrom_self]
  | succ m ih =>
    have hge : k + 1 ≤ m + (k + 1) := Nat.le_add_left _ _
    have hk_le : k ≤ m + (k + 1) := Nat.le_trans (Nat.le_succ k) hge
    have ih' := ih hge
    rw [Nat.add_right_comm m 1 (k + 1)]
    by_cases hlt : m + (k + 1) < K
    · rw [mfcStateFrom_succ dt f k X hk_le hlt, mfcStateFrom_succ dt f (k + 1) _ hge hlt, ih']
    · have hle := Nat.le_of_not_lt hlt
      rw [mfcStateFrom_succ_ge dt f k X hk_le hle, mfcStateFrom_succ_ge dt f (k + 1) _ hge hle, ih']

/-- Tail trajectory depends only on policy entries at indices `j ≥ k`. -/
theorem mfcStateFrom_congr_tail {K d n : ℕ} (dt : ℝ)
    (f g : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) (hfg : ∀ j : Fin K, k ≤ j.val → f j = g j) (i : ℕ) :
    mfcStateFrom dt f k X i = mfcStateFrom dt g k X i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hik : i < k
    · rw [mfcStateFrom, ite_eq_left hik, mfcStateFrom, ite_eq_left hik]
    · have hki := Nat.le_of_not_lt hik
      by_cases hiK : i < K
      · rw [mfcStateFrom_succ dt f k X hki hiK, mfcStateFrom_succ dt g k X hki hiK, ih,
          hfg ⟨i, hiK⟩ hki]
      · have hle := Nat.le_of_not_lt hiK
        rw [mfcStateFrom_succ_ge dt f k X hki hle, mfcStateFrom_succ_ge dt g k X hki hle, ih]

/-- Full `K`-step discrete-time MFC trajectory rollout `Fin (K + 1) → Matrix (Fin d) (Fin n) ℝ`. -/
def mfcState {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) (i : Fin (K + 1)) : Matrix (Fin d) (Fin n) ℝ :=
  mfcStateFrom dt f 0 X0 i.val

lemma mfcState_def {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) (i : Fin (K + 1)) :
    mfcState dt f X0 i = mfcStateFrom dt f 0 X0 i.val := rfl

@[simp, grind =]
lemma mfcState_zero {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) : mfcState dt f X0 0 = X0 := rfl

@[simp, grind =]
lemma mfcState_succ {K d n : ℕ} (dt : ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) (i : Fin K) :
    mfcState dt f X0 i.succ =
      mfcState dt f X0 i.castSucc + dt • f i (mfcState dt f X0 i.castSucc) := by
  rw [mfcState, mfcState, Fin.val_succ, mfcStateFrom_succ dt f 0 X0 (Nat.zero_le _) i.isLt]; rfl

/-- Interleave `D` attention and feed-forward residual velocity maps into a `2 * D`-step policy. -/
def interleaveSublayers {D d n : ℕ}
    (attn ffn : Fin D → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) :
    Fin (2 * D) → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
  fun i ↦ if Even i.val then attn ⟨i.val / 2, by omega⟩ else ffn ⟨i.val / 2, by omega⟩

private lemma interleaveSublayers_even {D d n : ℕ}
    (attn ffn : Fin D → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) (q : ℕ)
    (hq : q < D) : interleaveSublayers attn ffn ⟨2 * q, by omega⟩ = attn ⟨q, hq⟩ := by
  rw [interleaveSublayers, ite_eq_left (even_two_mul q)]; congr 1; ext; simp

private lemma interleaveSublayers_odd {D d n : ℕ}
    (attn ffn : Fin D → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) (q : ℕ)
    (hq : q < D) : interleaveSublayers attn ffn ⟨2 * q + 1, by omega⟩ = ffn ⟨q, hq⟩ := by
  have hnot : ¬ Even (2 * q + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨q, rfl⟩
  rw [interleaveSublayers, ite_eq_right hnot]; congr 1; ext; dsimp only; omega

private lemma mfcStateFrom_two_mul_step {D d n : ℕ} (dt : ℝ)
    (attn ffn : Fin (D + 1) → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) (m : ℕ) (hm : m ≤ 2 * D) :
    mfcStateFrom dt (interleaveSublayers attn ffn) 0 X0 m = mfcStateFrom dt
      (interleaveSublayers (fun i : Fin D ↦ attn i.castSucc) (fun i : Fin D ↦ ffn i.castSucc))
      0 X0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm' : m < 2 * D := hm; have hlt1 : m < 2 * (D + 1) := by omega
    rw [mfcStateFrom_succ dt _ 0 X0 (Nat.zero_le _) hlt1,
      mfcStateFrom_succ dt _ 0 X0 (Nat.zero_le _) hm', ih hm'.le]
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · have h1 : (⟨m, hlt1⟩ : Fin (2 * (D + 1))) = ⟨2 * q, by omega⟩ := by ext; dsimp only; omega
      have h2 : (⟨m, hm'⟩ : Fin (2 * D)) = ⟨2 * q, by omega⟩ := by ext; dsimp only; omega
      rw [h1, h2, interleaveSublayers_even attn ffn q (by omega),
        interleaveSublayers_even _ _ q (by omega)]; rfl
    · have h1 : (⟨m, hlt1⟩ : Fin (2 * (D + 1))) = ⟨2 * q + 1, by omega⟩ := by
        ext; dsimp only; omega
      have h2 : (⟨m, hm'⟩ : Fin (2 * D)) = ⟨2 * q + 1, by omega⟩ := by ext; dsimp only; omega
      rw [h1, h2, interleaveSublayers_odd attn ffn q (by omega),
        interleaveSublayers_odd _ _ q (by omega)]; rfl

private lemma mfcState_two_mul_succ_step {D d n : ℕ} (dt : ℝ)
    (attn ffn : Fin (D + 1) → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) :
    let prev := mfcState dt
      (interleaveSublayers (fun i : Fin D ↦ attn i.castSucc) (fun i : Fin D ↦ ffn i.castSucc))
      X0 (Fin.last (2 * D))
    let mid := prev + dt • attn (Fin.last D) prev
    mfcState dt (interleaveSublayers attn ffn) X0 (Fin.last (2 * (D + 1))) =
      mid + dt • ffn (Fin.last D) mid := by
  rw [mfcState, Fin.val_last]
  refine (congrArg (mfcStateFrom dt (interleaveSublayers attn ffn) 0 X0)
    (by omega : 2 * (D + 1) = (2 * D + 1) + 1)).trans ?_
  rw [mfcStateFrom_succ dt _ 0 X0 (Nat.zero_le _) (by omega),
    mfcStateFrom_succ dt _ 0 X0 (Nat.zero_le _) (by omega),
    interleaveSublayers_even attn ffn D (Nat.lt_succ_self D),
    interleaveSublayers_odd attn ffn D (Nat.lt_succ_self D),
    mfcStateFrom_two_mul_step dt attn ffn X0 (2 * D) le_rfl]; rfl

/-- `2 * D`-step MFC rollout with interleaved Pre-LN sublayers matches `preLNRolloutScaled`. -/
theorem mfcState_two_mul_eq_preLNRolloutScaled {D d k H d_ff n : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    mfcState dt
      (interleaveSublayers (fun i ↦ preLNAttn eps (blocks i)) (fun i ↦ preLNFFN eps (blocks i)))
      X0 (Fin.last (2 * D)) = preLNRolloutScaled dt eps blocks X0 := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have hs := mfcState_two_mul_succ_step dt
      (fun i ↦ preLNAttn eps (blocks i)) (fun i ↦ preLNFFN eps (blocks i)) X0
    dsimp only at hs; rw [hs, ih (fun i ↦ blocks i.castSucc)]; rfl

/-- `2 * D`-step MFC rollout with interleaved Peri-LN sublayers matches `periLNRolloutScaled`. -/
theorem mfcState_two_mul_eq_periLNRolloutScaled {D d k H d_ff n : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    mfcState dt
      (interleaveSublayers (fun i ↦ periLNAttn eps (blocks i)) (fun i ↦ periLNFFN eps (blocks i)))
      X0 (Fin.last (2 * D)) = periLNRolloutScaled dt eps blocks X0 := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have hs := mfcState_two_mul_succ_step dt
      (fun i ↦ periLNAttn eps (blocks i)) (fun i ↦ periLNFFN eps (blocks i)) X0
    dsimp only at hs; rw [hs, ih (fun i ↦ blocks i.castSucc)]; rfl

/-- Tail trajectory cost starting from state `X` at step `k`. -/
noncomputable def tailCost {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (k : ℕ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : EReal :=
  (G (mfcStateFrom dt f k X K) y : EReal) +
    (dt : EReal) * ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ k ≤ i.val),
      L i (f i (mfcStateFrom dt f k X i.val))

/-- Single-trajectory MFC objective `J_y(X_0; f) = G(X_K, y) + dt * ∑ i, L_i(f_i(X_i))`. -/
noncomputable def trajCost {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) : EReal :=
  (G (mfcState dt f X0 (Fin.last K)) y : EReal) +
    (dt : EReal) * ∑ i : Fin K, L i (f i (mfcState dt f X0 i.castSucc))

lemma trajCost_def {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) :
    trajCost G L dt y f X0 = (G (mfcState dt f X0 (Fin.last K)) y : EReal) +
      (dt : EReal) * ∑ i : Fin K, L i (f i (mfcState dt f X0 i.castSucc)) := rfl

@[simp, grind =]
theorem tailCost_zero_eq_trajCost {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X0 : Matrix (Fin d) (Fin n) ℝ) : tailCost G L dt y 0 f X0 = trajCost G L dt y f X0 := by
  simp only [tailCost, trajCost]
  rw [show Finset.univ.filter (fun i : Fin K ↦ 0 ≤ i.val) = Finset.univ by ext; simp]; rfl

@[simp, grind =]
theorem tailCost_terminal {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : tailCost G L dt y K f X = (G X y : EReal) := by
  simp only [tailCost, mfcStateFrom_self]
  rw [show Finset.univ.filter (fun i : Fin K ↦ K ≤ i.val) = ∅ by
    ext i; simp [Nat.not_le.mpr i.isLt], Finset.sum_empty, mul_zero, add_zero]

/-- Pointwise single-trajectory optimal cost `Υ_y(X_0) = ⨅ f, trajCost G L dt y f X_0`. -/
noncomputable def optTrajCost {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (X0 : Matrix (Fin d) (Fin n) ℝ) : EReal :=
  ⨅ f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ, trajCost G L dt y f X0

/-- Value function `Φ_{k, y}(X)` giving the optimal cost from step `k` and state `X`. -/
noncomputable def valueFun {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) : EReal :=
  ⨅ f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ, tailCost G L dt y k f X

@[simp, grind =]
theorem valueFun_zero_eq_optTrajCost {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    valueFun G L dt y 0 X0 = optTrajCost G L dt y X0 := by
  simp only [valueFun, optTrajCost, tailCost_zero_eq_trajCost]

@[simp, grind =]
theorem valueFun_terminal {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (X : Matrix (Fin d) (Fin n) ℝ) :
    valueFun G L dt y K X = (G X y : EReal) := by
  simp only [valueFun, tailCost_terminal, iInf_const]

end MFCFormulation

/-! ### 2. Pointwise Reduction -/

section PointwiseReduction

/-- Shifted `ℝ≥0∞`-valued Lebesgue integral reduction over measurable policies, avoiding
`EReal.toReal ⊤ = 0` truncation. -/
theorem pointwise_reduction_lintegral {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (M : ℝ) (μ : Measure (Matrix (Fin d) (Fin n) ℝ))
    (fStar : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (hfStar_meas : ∀ i : Fin K, Measurable (fStar i))
    (hfStar_opt : ∀ X0, trajCost G L dt y fStar X0 = optTrajCost G L dt y X0) :
    ⨅ f : {f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ //
        ∀ i : Fin K, Measurable (f i)},
      ∫⁻ X0, (trajCost G L dt y f.1 X0 + (M : EReal)).toENNReal ∂μ =
      ∫⁻ X0, (optTrajCost G L dt y X0 + (M : EReal)).toENNReal ∂μ :=
  le_antisymm ((iInf_le _ ⟨fStar, hfStar_meas⟩).trans_eq
    (lintegral_congr fun X0 ↦ by rw [hfStar_opt X0]))
    (le_iInf fun f ↦ lintegral_mono fun X0 ↦ EReal.toENNReal_le_toENNReal
      (add_le_add (iInf_le (fun g ↦ trajCost G L dt y g X0) f.1) le_rfl))

/-- Unconstrained `ℝ≥0∞`-shifted `lintegral` pointwise reduction over all policies. -/
theorem pointwise_reduction_lintegral_all {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (M : ℝ) (μ : Measure (Matrix (Fin d) (Fin n) ℝ))
    (fStar : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (hfStar_opt : ∀ X0, trajCost G L dt y fStar X0 = optTrajCost G L dt y X0) :
    ⨅ f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ,
      ∫⁻ X0, (trajCost G L dt y f X0 + (M : EReal)).toENNReal ∂μ =
      ∫⁻ X0, (optTrajCost G L dt y X0 + (M : EReal)).toENNReal ∂μ :=
  le_antisymm ((iInf_le _ fStar).trans_eq (lintegral_congr fun X0 ↦ by rw [hfStar_opt X0]))
    (le_iInf fun f ↦ lintegral_mono fun X0 ↦ EReal.toENNReal_le_toENNReal
      (add_le_add (iInf_le (fun g ↦ trajCost G L dt y g X0) f) le_rfl))

/-- Real-valued Bochner integral pointwise reduction over finite-cost, measurable, integrable
policies on a measure space, guarded against `EReal.toReal ⊤ = 0`. -/
theorem pointwise_reduction_bochner {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (μ : Measure (Matrix (Fin d) (Fin n) ℝ))
    (hopt_ne_bot : ∀ X0, optTrajCost G L dt y X0 ≠ ⊥)
    (hopt_ne_top : ∀ X0, optTrajCost G L dt y X0 ≠ ⊤)
    (hopt_int : Integrable (fun X0 ↦ (optTrajCost G L dt y X0).toReal) μ)
    (fStar : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (hfStar_meas : ∀ i : Fin K, Measurable (fStar i))
    (hfStar_opt : ∀ X0, trajCost G L dt y fStar X0 = optTrajCost G L dt y X0) :
    ⨅ f : {f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ //
        (∀ i : Fin K, Measurable (f i)) ∧ (∀ X0, trajCost G L dt y f X0 ≠ ⊤) ∧
        Integrable (fun X0 ↦ (trajCost G L dt y f X0).toReal) μ},
      ∫ X0, (trajCost G L dt y f.1 X0).toReal ∂μ =
      ∫ X0, (optTrajCost G L dt y X0).toReal ∂μ := by
  let S := {f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ //
    (∀ i : Fin K, Measurable (f i)) ∧ (∀ X0, trajCost G L dt y f X0 ≠ ⊤) ∧
    Integrable (fun X0 ↦ (trajCost G L dt y f X0).toReal) μ}
  let fStarMem : S := ⟨fStar, hfStar_meas, fun X0 ↦ (hfStar_opt X0) ▸ hopt_ne_top X0,
    hopt_int.congr (Filter.Eventually.of_forall fun X0 ↦ by dsimp only; rw [hfStar_opt X0])⟩
  have hbound : ∀ f : S, ∫ X0, (optTrajCost G L dt y X0).toReal ∂μ ≤
      ∫ X0, (trajCost G L dt y f.1 X0).toReal ∂μ := fun f ↦
    integral_mono hopt_int f.2.2.2 fun X0 ↦ EReal.toReal_le_toReal
      (iInf_le (fun g ↦ trajCost G L dt y g X0) f.1) (hopt_ne_bot X0) (f.2.2.1 X0)
  have hbdd : BddBelow (Set.range fun f : S ↦ ∫ X0, (trajCost G L dt y f.1 X0).toReal ∂μ) :=
    ⟨∫ X0, (optTrajCost G L dt y X0).toReal ∂μ, Set.forall_mem_range.mpr hbound⟩
  refine le_antisymm ((ciInf_le hbdd fStarMem).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun X0 ↦ by dsimp only; rw [hfStar_opt X0])))
    ?_
  have : Nonempty S := ⟨fStarMem⟩; exact le_ciInf hbound

end PointwiseReduction

/-! ### 3. Admissibility Assumptions (A1)--(A4) and Bellman Equation -/

section AssumptionsAndBellman

/-- Standing admissibility assumptions `(A1)`--`(A4)` for discrete-time MFC and HJB theory. -/
structure IsMFCAdmissible {K d n : ℕ} {Y : Type*}
    (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) (M : ℝ) : Prop where
  proper : ∀ i : Fin K, ∃ V : Matrix (Fin d) (Fin n) ℝ, L i V ≠ ⊤
  convex : ∀ i : Fin K,
    Convex ℝ {p : Matrix (Fin d) (Fin n) ℝ × ℝ | L i p.1 ≤ (p.2 : EReal)}
  lsc : ∀ i : Fin K, LowerSemicontinuous (L i)
  coercive : ∀ i : Fin K,
    Tendsto (fun V : Matrix (Fin d) (Fin n) ℝ ↦ L i V / (‖V‖ : EReal))
      (Filter.cocompact (Matrix (Fin d) (Fin n) ℝ)) (𝓝 ⊤)
  nonneg : ∀ i : Fin K, ∀ V : Matrix (Fin d) (Fin n) ℝ, 0 ≤ L i V
  continuous_G : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ G X y)
  M_pos : 0 < M
  G_ge : ∀ X : Matrix (Fin d) (Fin n) ℝ, -M ≤ G X y

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert _ _ hnot ih =>
    simp only [Finset.sum_insert hnot]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_add_smul_matrix {d n : ℕ} (dt : ℝ) :
    Continuous (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ ↦ p.1 + dt • p.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    let f1 : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ → ℝ := fun p ↦ p.1 i j
    let f2 : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ → ℝ := fun p ↦ p.2 i j
    have hf1 : Continuous f1 := (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    have hf2 : Continuous f2 := (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    hf1.add (continuous_const.mul hf2)

private lemma isCompact_frobenius_norm_le {d n : ℕ} (B : ℝ) :
    IsCompact {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} := by
  let box : Set (Matrix (Fin d) (Fin n) ℝ) :=
    Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin n ↦ Icc (-B) B
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} ⊆ box := fun V hV i _ j _ ↦
    abs_le.mp ((Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_frobenius_norm V i j).trans hV)
  by_cases hB : 0 ≤ B
  · have hclosed : IsClosed {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} := by
      have heq : {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} =
          (fun V : Matrix (Fin d) (Fin n) ℝ ↦ ∑ i : Fin d, ∑ j : Fin n, V i j ^ 2) ⁻¹'
            Iic (B ^ 2) := by
        ext V; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, ← frobenius_norm_sq_eq_sum_sq]
        exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg V) h 2, fun h ↦ le_of_sq_le_sq h hB⟩
      rw [heq]
      exact isClosed_Iic.preimage (continuous_sum_finset _ _ fun i _ ↦
        continuous_sum_finset _ _ fun j _ ↦ ((continuous_apply j).comp (continuous_apply i)).pow 2)
    exact hbox.of_isClosed_subset hclosed hsub
  · have hemp : {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} = ∅ := by
      ext V; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [norm_nonneg V]
    exact hemp ▸ isCompact_empty

/-- Superlinear coercivity implies the explicit superlinear growth lower bound. -/
theorem exists_mul_norm_le_of_coercive {d n : ℕ} {f : Matrix (Fin d) (Fin n) ℝ → EReal}
    (hf : Tendsto (fun V : Matrix (Fin d) (Fin n) ℝ ↦ f V / (‖V‖ : EReal))
      (Filter.cocompact (Matrix (Fin d) (Fin n) ℝ)) (𝓝 ⊤)) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ V, B ≤ ‖V‖ → (R : EReal) * (‖V‖ : EReal) ≤ f V := by
  have hev : {V : Matrix (Fin d) (Fin n) ℝ | (R : EReal) < f V / (‖V‖ : EReal)} ∈
      Filter.cocompact (Matrix (Fin d) (Fin n) ℝ) := hf (Ioi_mem_nhds (EReal.coe_lt_top R))
  rw [Filter.mem_cocompact] at hev; obtain ⟨K_set, hK_comp, hK_sub⟩ := hev
  obtain ⟨B0, hB0⟩ := hK_comp.isBounded.subset_closedBall (0 : Matrix (Fin d) (Fin n) ℝ)
  refine ⟨max B0 0 + 1, by positivity, fun V hV ↦ ?_⟩
  have hpos : (0 : ℝ) < ‖V‖ := lt_of_lt_of_le zero_lt_one
    ((le_add_of_nonneg_left (le_max_right B0 0)).trans hV)
  have hV_not_K : V ∉ K_set := fun hVK ↦ by
    have hmem := hB0 hVK; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left B0 0]
  have hdiv : (R : EReal) < f V / (‖V‖ : EReal) := hK_sub hV_not_K
  cases hfV : f V with
  | bot =>
    rw [hfV, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hpos) (EReal.coe_ne_top _)] at hdiv
    exact False.elim ((EReal.bot_lt_coe R).not_gt hdiv)
  | top => rw [← EReal.coe_mul]; exact le_top
  | coe r =>
    rw [hfV] at hdiv
    have hdiv_real : ((r / ‖V‖ : ℝ) : EReal) = (r : EReal) / (‖V‖ : EReal) := by rw [EReal.coe_div]
    rw [← hdiv_real, EReal.coe_lt_coe_iff, lt_div_iff₀ hpos] at hdiv
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact hdiv.le

/-- Superlinear coercivity implies sublevel sets `{V | f V ≤ c}` are norm-bounded. -/
theorem exists_norm_le_of_coercive {d n : ℕ} {f : Matrix (Fin d) (Fin n) ℝ → EReal}
    (hf : Tendsto (fun V : Matrix (Fin d) (Fin n) ℝ ↦ f V / (‖V‖ : EReal))
      (Filter.cocompact (Matrix (Fin d) (Fin n) ℝ)) (𝓝 ⊤)) (c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V, f V ≤ (c : EReal) → ‖V‖ ≤ B := by
  obtain ⟨B1, hB1_pos, hB1⟩ := exists_mul_norm_le_of_coercive hf 1
  refine ⟨max B1 (max c 0), le_trans hB1_pos.le (le_max_left _ _), fun V hVc ↦ ?_⟩
  by_contra hlt
  have hle := hB1 V ((le_max_left B1 _).trans (lt_of_not_ge hlt).le)
  rw [EReal.coe_one, one_mul] at hle
  linarith [EReal.coe_le_coe_iff.mp (hle.trans hVc),
    le_trans (le_max_left c 0) (le_max_right B1 (max c 0)), lt_of_not_ge hlt]

private lemma tailCost_step_split {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    {dt : ℝ} (hdt : 0 ≤ dt) (y : Y) {k : ℕ} (hk : k < K)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    tailCost G L dt y k f X =
      tailCost G L dt y (k + 1) f (X + dt • f ⟨k, hk⟩ X) +
        (dt : EReal) * L ⟨k, hk⟩ (f ⟨k, hk⟩ X) := by
  let S_hi := Finset.univ.filter (fun i : Fin K ↦ k + 1 ≤ i.val)
  let S_lo := Finset.univ.filter (fun i : Fin K ↦ k ≤ i.val)
  have hk_not : (⟨k, hk⟩ : Fin K) ∉ S_hi := by simp [S_hi]
  have hfilt : S_lo = insert ⟨k, hk⟩ S_hi := by
    ext i; simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]; omega
  have hsum_eq : ∑ i ∈ S_hi, L i (f i (mfcStateFrom dt f k X i.val)) =
      ∑ i ∈ S_hi, L i (f i (mfcStateFrom dt f (k + 1) (X + dt • f ⟨k, hk⟩ X) i.val)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [mfcStateFrom_step_shift dt f hk X i.val hi]
  change (G (mfcStateFrom dt f k X K) y : EReal) +
      (dt : EReal) * ∑ i ∈ S_lo, L i (f i (mfcStateFrom dt f k X i.val)) =
    ((G (mfcStateFrom dt f (k + 1) (X + dt • f ⟨k, hk⟩ X) K) y : EReal) +
      (dt : EReal) * ∑ i ∈ S_hi,
        L i (f i (mfcStateFrom dt f (k + 1) (X + dt • f ⟨k, hk⟩ X) i.val))) +
    (dt : EReal) * L ⟨k, hk⟩ (f ⟨k, hk⟩ X)
  rw [mfcStateFrom_step_shift dt f hk X K (Nat.succ_le_of_lt hk), hfilt,
    Finset.sum_insert hk_not, mfcStateFrom_self, hsum_eq,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hdt) (EReal.coe_ne_top dt)]
  abel

private lemma tailCost_ge_neg {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    {dt : ℝ} (hdt : 0 ≤ dt) (y : Y) {M : ℝ} (hL_nonneg : ∀ i V, 0 ≤ L i V)
    (hG_ge : ∀ X, -M ≤ G X y) (k : ℕ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : -(M : EReal) ≤ tailCost G L dt y k f X := by
  have hrun : 0 ≤ (dt : EReal) * ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ k ≤ i.val),
      L i (f i (mfcStateFrom dt f k X i.val)) :=
    mul_nonneg (EReal.coe_nonneg.mpr hdt) (Finset.sum_nonneg fun i _ ↦ hL_nonneg i _)
  have hterm : -(M : EReal) ≤ (G (mfcStateFrom dt f k X K) y : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; exact hG_ge _
  simpa [tailCost] using add_le_add hterm hrun

private lemma valueFun_bellman_eq_aux {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    {dt : ℝ} (hdt : 0 < dt) (y : Y) {M : ℝ} (hL_nonneg : ∀ i V, 0 ≤ L i V)
    (hG_ge : ∀ X, -M ≤ G X y) {k : ℕ} (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ) :
    valueFun G L dt y k X = ⨅ v : Matrix (Fin d) (Fin n) ℝ,
      valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v := by
  refine le_antisymm (le_iInf fun v ↦ ?_) (le_iInf fun f ↦ (iInf_le _ (f ⟨k, hk⟩ X)).trans ?_)
  · have hval_ge : -(M : EReal) ≤ valueFun G L dt y (k + 1) (X + dt • v) :=
      le_iInf fun g ↦ tailCost_ge_neg G L hdt.le y hL_nonneg hG_ge (k + 1) g (X + dt • v)
    have hval_ne_bot : valueFun G L dt y (k + 1) (X + dt • v) ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hval_ge; exact (EReal.bot_lt_coe (-M)).not_ge (by simp at hval_ge)
    cases hL : L ⟨k, hk⟩ v with
    | bot => exact False.elim ((EReal.bot_lt_coe 0).not_ge (hL ▸ hL_nonneg ⟨k, hk⟩ v))
    | top => rw [EReal.coe_mul_top_of_pos hdt, EReal.add_top_of_ne_bot hval_ne_bot]; exact le_top
    | coe r =>
      have hmul : (dt : EReal) * (r : EReal) = ((dt * r : ℝ) : EReal) := by rw [← EReal.coe_mul]
      rw [hmul, ← EReal.sub_le_iff_le_add (b := ((dt * r : ℝ) : EReal))
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
      change valueFun G L dt y k X - ((dt * r : ℝ) : EReal) ≤
        ⨅ g : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ,
          tailCost G L dt y (k + 1) g (X + dt • v)
      refine le_iInf fun g ↦ ?_
      rw [EReal.sub_le_iff_le_add (b := ((dt * r : ℝ) : EReal))
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
      let f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
        fun i W ↦ if i.val = k then v else g i W
      have hcongr : ∀ j : Fin K, k + 1 ≤ j.val → f j = g j := fun j hj ↦ by
        simp [f, show j.val ≠ k by omega]
      have htail : tailCost G L dt y (k + 1) f (X + dt • v) =
          tailCost G L dt y (k + 1) g (X + dt • v) := by
        simp only [tailCost, mfcStateFrom_congr_tail dt f g (k + 1) (X + dt • v) hcongr K]
        congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [mfcStateFrom_congr_tail dt f g (k + 1) (X + dt • v) hcongr i.val, hcongr i hi]
      calc valueFun G L dt y k X ≤ tailCost G L dt y k f X := iInf_le _ f
        _ = tailCost G L dt y (k + 1) g (X + dt • v) + ((dt * r : ℝ) : EReal) := by
            rw [tailCost_step_split G L hdt.le y hk f X]
            simp only [f, ↓reduceIte, htail, hL, hmul]
  · rw [tailCost_step_split G L hdt.le y hk f X]; exact add_le_add (iInf_le _ f) le_rfl

private lemma const_policy_upper_bound {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    (dt : ℝ) (y : Y) (hL_proper : ∀ i : Fin K, ∃ V : Matrix (Fin d) (Fin n) ℝ, L i V ≠ ⊤)
    (hL_nonneg : ∀ i : Fin K, ∀ V : Matrix (Fin d) (Fin n) ℝ, 0 ≤ L i V)
    (hG_cont : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ G X y))
    (k : ℕ) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    ∃ C : ℝ, ∀ X, ‖X - X0‖ ≤ 1 → valueFun G L dt y k X ≤ (C : EReal) := by
  choose V0 hV0 using hL_proper
  let f0 : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ := fun i _ ↦ V0 i
  have hshift_cont : ∀ m : ℕ,
      Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ mfcStateFrom dt f0 k X m) := fun m ↦ by
    induction m with
    | zero => exact continuous_id
    | succ m ih =>
      by_cases hmk : m < k
      · simp only [mfcStateFrom, ite_eq_left hmk]; exact continuous_id
      · by_cases hmK : m < K
        · simp_rw [mfcStateFrom_succ dt f0 k _ (Nat.le_of_not_lt hmk) hmK]
          dsimp only [f0]; exact ih.add continuous_const
        · simp_rw [mfcStateFrom_succ_ge dt f0 k _ (Nat.le_of_not_lt hmk) (Nat.le_of_not_lt hmK)]
          exact ih
  let S := Finset.univ.filter (fun i : Fin K ↦ k ≤ i.val)
  let c_run : ℝ := dt * ∑ i ∈ S, (L i (V0 i)).toReal
  have hc_run : (dt : EReal) * ∑ i ∈ S, L i (V0 i) = (c_run : EReal) := by
    have hsum : ∑ i ∈ S, L i (V0 i) = ((∑ i ∈ S, (L i (V0 i)).toReal : ℝ) : EReal) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hbot : L a (V0 a) ≠ ⊥ := fun hb ↦
          (EReal.bot_lt_coe 0).not_ge (hb ▸ hL_nonneg a (V0 a))
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add,
          EReal.coe_toReal (hV0 a) hbot]
    rw [hsum, ← EReal.coe_mul]
  let phi : Matrix (Fin d) (Fin n) ℝ → ℝ := fun X ↦ G (mfcStateFrom dt f0 k X K) y + c_run
  let Bset : Set (Matrix (Fin d) (Fin n) ℝ) := {X | ‖X - X0‖ ≤ 1}
  have hB_comp : IsCompact Bset := by
    have heq : Bset = (fun Y ↦ X0 + Y) '' {Y : Matrix (Fin d) (Fin n) ℝ | ‖Y‖ ≤ 1} := by
      ext X; exact ⟨fun hX ↦ ⟨X - X0, hX, add_sub_cancel X0 X⟩,
        fun ⟨Y, hY, hYX⟩ ↦ by simpa [Bset, ← hYX] using hY⟩
    exact heq ▸ (isCompact_frobenius_norm_le 1).image (continuous_const.add continuous_id)
  obtain ⟨Xm, _, hXm⟩ := hB_comp.exists_isMaxOn ⟨X0, by simp [Bset]⟩
    ((hG_cont.comp (hshift_cont K)).add continuous_const).continuousOn
  refine ⟨phi Xm, fun X hX ↦ ?_⟩
  have htail : tailCost G L dt y k f0 X = (phi X : EReal) := by
    change (G (mfcStateFrom dt f0 k X K) y : EReal) + (dt : EReal) * ∑ i ∈ S, L i (V0 i) =
      (phi X : EReal); rw [hc_run, ← EReal.coe_add]
  exact (iInf_le _ f0).trans (htail ▸ EReal.coe_le_coe_iff.mpr (hXm hX))

private lemma lsc_const_mul_ereal {α : Type*} [TopologicalSpace α]
    {dt : ℝ} (hdt : 0 < dt) {f : α → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ (dt : EReal) * f x) :=
  (continuous_iff_continuousAt.mpr fun _ ↦ EReal.Tendsto.const_mul tendsto_id
    (.inl (EReal.coe_ne_bot dt)) (.inl (EReal.coe_ne_top dt))).comp_lowerSemicontinuous
    hf fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hdt.le)

private lemma bellman_backward_aux {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    {dt : ℝ} (hdt : 0 < dt) (y : Y) {M : ℝ}
    (hL_proper : ∀ i : Fin K, ∃ V : Matrix (Fin d) (Fin n) ℝ, L i V ≠ ⊤)
    (hL_lsc : ∀ i : Fin K, LowerSemicontinuous (L i))
    (hL_coer : ∀ i : Fin K,
      Tendsto (fun V : Matrix (Fin d) (Fin n) ℝ ↦ L i V / (‖V‖ : EReal))
        (Filter.cocompact (Matrix (Fin d) (Fin n) ℝ)) (𝓝 ⊤))
    (hL_nonneg : ∀ i : Fin K, ∀ V : Matrix (Fin d) (Fin n) ℝ, 0 ≤ L i V)
    (hG_cont : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ G X y))
    (hG_ge : ∀ X : Matrix (Fin d) (Fin n) ℝ, -M ≤ G X y) :
    ∀ m : ℕ, m ≤ K →
      (∀ X, -(M : EReal) ≤ valueFun G L dt y (K - m) X) ∧
      (∀ X, valueFun G L dt y (K - m) X ≠ ⊤) ∧
      LowerSemicontinuous (valueFun G L dt y (K - m)) ∧
      (∀ hk : K - m < K, ∀ X, ∃ v, valueFun G L dt y (K - m) X =
        valueFun G L dt y (K - m + 1) (X + dt • v) + (dt : EReal) * L ⟨K - m, hk⟩ v) := by
  intro m hm; classical
  induction m with
  | zero =>
    rw [Nat.sub_zero]
    refine ⟨fun X ↦ ?_, fun X ↦ ?_, ?_, fun hk ↦ False.elim ((lt_irrefl K) hk)⟩
    · rw [valueFun_terminal, ← EReal.coe_neg, EReal.coe_le_coe_iff]; exact hG_ge X
    · rw [valueFun_terminal]; exact EReal.coe_ne_top _
    · rw [show valueFun G L dt y K = fun X ↦ (G X y : EReal) from
        funext (valueFun_terminal G L dt y)]
      exact (continuous_coe_real_ereal.comp hG_cont).lowerSemicontinuous
  | succ m ih =>
    obtain ⟨ih_ge, ih_ne_top, ih_lsc, _⟩ := ih (Nat.le_of_succ_le hm)
    set k := K - (m + 1)
    have hk : k < K := by omega
    have hk_succ : k + 1 = K - m := by omega
    have hbell := valueFun_bellman_eq_aux G L hdt y hL_nonneg hG_ge hk
    have h_ge : ∀ X, -(M : EReal) ≤ valueFun G L dt y k X := fun X ↦ by
      rw [hbell X]; exact le_iInf fun v ↦ by
        simpa using add_le_add (hk_succ ▸ ih_ge (X + dt • v))
          (mul_nonneg (EReal.coe_nonneg.mpr hdt.le) (hL_nonneg _ v))
    have h_ne_top : ∀ X, valueFun G L dt y k X ≠ ⊤ := fun X ↦ by
      obtain ⟨V0, hV0⟩ := hL_proper ⟨k, hk⟩
      have hmul_ne_top : (dt : EReal) * L ⟨k, hk⟩ V0 ≠ ⊤ := (EReal.mul_ne_top _ _).mpr
        ⟨.inl (EReal.coe_ne_bot dt), .inl (EReal.coe_nonneg.mpr hdt.le),
          .inl (EReal.coe_ne_top dt), .inr hV0⟩
      exact ne_top_of_le_ne_top (EReal.add_ne_top (hk_succ ▸ ih_ne_top _) hmul_ne_top)
        ((hbell X).symm ▸ iInf_le _ V0)
    let F : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ → EReal :=
      fun p ↦ valueFun G L dt y (k + 1) (p.1 + dt • p.2) + (dt : EReal) * L ⟨k, hk⟩ p.2
    have hF_lsc : LowerSemicontinuous F := by
      have h1 : LowerSemicontinuous (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
          valueFun G L dt y (k + 1) (p.1 + dt • p.2)) :=
        hk_succ ▸ ih_lsc.comp (continuous_add_smul_matrix dt)
      have hsnd : Continuous (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ ↦ p.2) :=
        continuous_snd
      have h2 := (lsc_const_mul_ereal hdt (hL_lsc ⟨k, hk⟩)).comp hsnd
      refine h1.add' h2 fun p ↦ EReal.continuousAt_add (.inr fun hbot ↦ ?_) (.inl fun hbot ↦ ?_)
      · exact (EReal.bot_lt_coe 0).not_ge (hbot ▸ mul_nonneg (EReal.coe_nonneg.mpr hdt.le)
          (hL_nonneg _ p.2))
      · dsimp only at hbot; have hg := hk_succ ▸ ih_ge (p.1 + dt • p.2); rw [hbot] at hg
        exact (EReal.bot_lt_coe (-M)).not_ge (by simp at hg)
    have h_att_of_bound : ∀ C : ℝ, ∃ B : ℝ, 0 ≤ B ∧ (∀ X v, F (X, v) ≤ (C : EReal) → ‖v‖ ≤ B) :=
      fun C ↦ by
        obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_coercive (hL_coer ⟨k, hk⟩) ((C + M) / dt)
        refine ⟨B, hB0, fun X v hv ↦ hB v ?_⟩
        have hge1 : -(M : EReal) ≤ valueFun G L dt y (k + 1) (X + dt • v) := hk_succ ▸ ih_ge _
        have hstep : (dt : EReal) * L ⟨k, hk⟩ v + ((-M : ℝ) : EReal) ≤ (C : EReal) := by
          rw [EReal.coe_neg, add_comm]; exact (add_le_add hge1 le_rfl).trans hv
        have hsub : (dt : EReal) * L ⟨k, hk⟩ v ≤ ((C + M : ℝ) : EReal) := by
          have hs := (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot (-M)))
            (.inl (EReal.coe_ne_top (-M)))).mpr hstep
          rwa [← EReal.coe_sub, sub_neg_eq_add] at hs
        rw [← EReal.coe_mul_le_coe_mul_iff hdt]
        simpa [← EReal.coe_mul, mul_div_cancel₀ _ hdt.ne'] using hsub
    have h_att : ∀ X, ∃ v, valueFun G L dt y k X = F (X, v) := fun X ↦ by
      obtain ⟨V0, hV0⟩ := hL_proper ⟨k, hk⟩
      let Ψ : Matrix (Fin d) (Fin n) ℝ → EReal := fun v ↦ F (X, v)
      have hΨ_top : Ψ V0 ≠ ⊤ := EReal.add_ne_top (hk_succ ▸ ih_ne_top _)
        ((EReal.mul_ne_top _ _).mpr ⟨.inl (EReal.coe_ne_bot dt),
          .inl (EReal.coe_nonneg.mpr hdt.le), .inl (EReal.coe_ne_top dt), .inr hV0⟩)
      have hΨ_bot : Ψ V0 ≠ ⊥ := fun hbot ↦ by
        have hsum := add_le_add (hk_succ ▸ ih_ge (X + dt • V0))
          (mul_nonneg (EReal.coe_nonneg.mpr hdt.le) (hL_nonneg ⟨k, hk⟩ V0))
        rw [add_zero] at hsum; change -(M : EReal) ≤ Ψ V0 at hsum; rw [hbot] at hsum; simp at hsum
      let c : ℝ := (Ψ V0).toReal
      have hc_eq : Ψ V0 = (c : EReal) := (EReal.coe_toReal hΨ_top hΨ_bot).symm
      obtain ⟨B, _, hB⟩ := h_att_of_bound c
      let S : Set (Matrix (Fin d) (Fin n) ℝ) := Ψ ⁻¹' Iic (c : EReal)
      have hpair : Continuous (fun v : Matrix (Fin d) (Fin n) ℝ ↦ (X, v)) :=
        Continuous.prodMk continuous_const continuous_id
      have hΨ_lsc : LowerSemicontinuous Ψ := hF_lsc.comp hpair
      have hS_comp : IsCompact S := (isCompact_frobenius_norm_le B).of_isClosed_subset
        (hΨ_lsc.isClosed_preimage (c : EReal)) fun v hv ↦ hB X v (by simpa [S, Ψ] using hv)
      obtain ⟨vStar, hvStar_mem, hvStar_min⟩ := LowerSemicontinuousOn.exists_isMinOn
        ⟨V0, by simp [S, hc_eq]⟩ hS_comp (hΨ_lsc.lowerSemicontinuousOn S)
      refine ⟨vStar, le_antisymm (by rw [hbell X]; exact iInf_le (fun v ↦ F (X, v)) vStar) ?_⟩
      rw [hbell X]; refine le_iInf fun v ↦ ?_; change Ψ vStar ≤ Ψ v
      by_cases hv : v ∈ S
      · exact hvStar_min hv
      · exact (hvStar_mem : Ψ vStar ≤ (c : EReal)).trans (lt_of_not_ge hv).le
    have h_lsc : LowerSemicontinuous (valueFun G L dt y k) := by
      rw [lowerSemicontinuous_iff]; intro X0 a ha
      obtain ⟨C, hC⟩ := const_policy_upper_bound G L dt y hL_proper hL_nonneg hG_cont k X0
      obtain ⟨B, _, hB⟩ := h_att_of_bound C
      let Kball : Set (Matrix (Fin d) (Fin n) ℝ) := {V | ‖V‖ ≤ B}
      have hsub : ({X0} : Set (Matrix (Fin d) (Fin n) ℝ)) ×ˢ Kball ⊆ F ⁻¹' Ioi a := by
        rintro ⟨X, v⟩ ⟨hX, _⟩; rw [Set.mem_singleton_iff] at hX; subst hX
        exact ha.trans_le (by rw [hbell X]; exact iInf_le (fun v ↦ F (X, v)) v)
      obtain ⟨W, V, hW_open, _, hX0_W, hK_V, hWV_sub⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_frobenius_norm_le B)
          (hF_lsc.isOpen_preimage a) hsub
      have hball_nhds : {X : Matrix (Fin d) (Fin n) ℝ | ‖X - X0‖ < 1} ∈ 𝓝 X0 :=
        (isOpen_Iio.preimage (continuous_id.sub continuous_const).norm).mem_nhds (by simp)
      refine Filter.eventually_of_mem (Filter.inter_mem
        (hW_open.mem_nhds (hX0_W (Set.mem_singleton X0))) hball_nhds)
        fun X ⟨hXW, hXball⟩ ↦ ?_
      obtain ⟨vX, hvX⟩ := h_att X
      have hvX_K : vX ∈ Kball := hB X vX (hvX ▸ hC X (le_of_lt hXball))
      have hmem := hWV_sub (Set.mk_mem_prod hXW (hK_V hvX_K))
      simp only [Set.mem_preimage, Set.mem_Ioi] at hmem; rwa [hvX]
    exact ⟨h_ge, h_ne_top, h_lsc, fun _ X ↦ h_att X⟩

/-- Backward-induction Bellman equation and infimum attainment without bundling
`IsMFCAdmissible`. -/
lemma bellman_of_backward_aux {K d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal)
    {dt : ℝ} (hdt : 0 < dt) (y : Y) {M : ℝ} (hL_proper : ∀ i, ∃ V, L i V ≠ ⊤)
    (hL_lsc : ∀ i, LowerSemicontinuous (L i))
    (hL_coer : ∀ i, Tendsto (fun V ↦ L i V / (‖V‖ : EReal)) (Filter.cocompact _) (𝓝 ⊤))
    (hL_nonneg : ∀ i V, 0 ≤ L i V) (hG_cont : Continuous (fun X ↦ G X y))
    (hG_ge : ∀ X, -M ≤ G X y) :
    (∀ k ≤ K, ∀ X, -(M : EReal) ≤ valueFun G L dt y k X) ∧
    (∀ k ≤ K, ∀ X, valueFun G L dt y k X ≠ ⊤) ∧
    (∀ k ≤ K, LowerSemicontinuous (valueFun G L dt y k)) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ), valueFun G L dt y k X =
      ⨅ v, valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ), ∃ v, valueFun G L dt y k X =
      valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) := by
  have hmain := bellman_backward_aux G L hdt y hL_proper hL_lsc hL_coer hL_nonneg hG_cont hG_ge
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk X ↦ ?_, fun k hk X ↦ ?_⟩
  · have := (hmain (K - k) (Nat.sub_le K k)).1; rwa [Nat.sub_sub_self hk] at this
  · have := (hmain (K - k) (Nat.sub_le K k)).2.1; rwa [Nat.sub_sub_self hk] at this
  · have := (hmain (K - k) (Nat.sub_le K k)).2.2.1; rwa [Nat.sub_sub_self hk] at this
  · exact valueFun_bellman_eq_aux G L hdt y hL_nonneg hG_ge hk X
  · obtain ⟨v, hv⟩ := (hmain (K - k) (Nat.sub_le K k)).2.2.2 (by omega) X
    have h1 : K - (K - k) = k := Nat.sub_sub_self hk.le
    refine ⟨v, ?_⟩; convert hv using 2 <;> simp [h1]

/-- **Bellman Equation**: under `(A1)`--`(A4)` and `0 < dt`, for all `k ≤ K` the
value function is finite, bounded below by `-M`, and lower semicontinuous; for all `k < K` it
satisfies the Bellman recursion and attains its infimum at every state `X`. -/
theorem prop_bellman {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt) :
    (∀ k ≤ K, ∀ X, -(M : EReal) ≤ valueFun G L dt y k X) ∧
    (∀ k ≤ K, ∀ X, valueFun G L dt y k X ≠ ⊤) ∧
    (∀ k ≤ K, LowerSemicontinuous (valueFun G L dt y k)) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ),
      valueFun G L dt y k X =
        ⨅ v : Matrix (Fin d) (Fin n) ℝ,
          valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ),
      ∃ v : Matrix (Fin d) (Fin n) ℝ,
        valueFun G L dt y k X =
          valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) :=
  bellman_of_backward_aux G L hdt y hAdm.proper hAdm.lsc hAdm.coercive hAdm.nonneg
    hAdm.continuous_G hAdm.G_ge

/-- Lower bound `-M ≤ valueFun k X` under `(A1)`--`(A4)` and `0 < dt`. -/
theorem valueFun_ge_neg {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k ≤ K) (X : Matrix (Fin d) (Fin n) ℝ) :
    -(M : EReal) ≤ valueFun G L dt y k X := (prop_bellman hAdm hdt).1 k hk X

/-- `valueFun k X ≠ ⊥` under `(A1)`--`(A4)` and `0 < dt`. -/
theorem valueFun_ne_bot {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k ≤ K) (X : Matrix (Fin d) (Fin n) ℝ) :
    valueFun G L dt y k X ≠ ⊥ := fun hbot ↦ by
  have h := valueFun_ge_neg hAdm hdt hk X; rw [hbot] at h
  exact (EReal.bot_lt_coe (-M)).not_ge (by simp at h)

/-- `valueFun k X ≠ ⊤` under `(A1)`--`(A4)` and `0 < dt`. -/
theorem valueFun_ne_top {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k ≤ K) (X : Matrix (Fin d) (Fin n) ℝ) :
    valueFun G L dt y k X ≠ ⊤ := (prop_bellman hAdm hdt).2.1 k hk X

/-- Exact Bellman recursion `valueFun k X = ⨅ v, valueFun (k + 1) (X + dt • v) + dt * L_k v`. -/
theorem valueFun_bellman_eq {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ) :
    valueFun G L dt y k X =
      ⨅ v : Matrix (Fin d) (Fin n) ℝ,
        valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v :=
  (prop_bellman hAdm hdt).2.2.2.1 k hk X

/-- Attainment of the Bellman infimum at every `(k, X)` under `(A1)`--`(A4)` and `0 < dt`. -/
theorem valueFun_bellman_exists_min {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ) :
    ∃ v : Matrix (Fin d) (Fin n) ℝ, valueFun G L dt y k X =
      valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v :=
  (prop_bellman hAdm hdt).2.2.2.2 k hk X

/-- Existence of a global optimal feedback policy attaining `valueFun 0 X0` for all `X0`. -/
theorem exists_optimal_policy {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt) :
    ∃ u : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ,
      ∀ X0 : Matrix (Fin d) (Fin n) ℝ, trajCost G L dt y u X0 = valueFun G L dt y 0 X0 := by
  let u : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun i X ↦ Classical.choose (valueFun_bellman_exists_min hAdm hdt i.isLt X)
  have hu : ∀ (i : Fin K) (X : Matrix (Fin d) (Fin n) ℝ), valueFun G L dt y i.val X =
      valueFun G L dt y (i.val + 1) (X + dt • u i X) + (dt : EReal) * L i (u i X) :=
    fun i X ↦ Classical.choose_spec (valueFun_bellman_exists_min hAdm hdt i.isLt X)
  have htail : ∀ m : ℕ, m ≤ K → ∀ X,
      tailCost G L dt y (K - m) u X = valueFun G L dt y (K - m) X := fun m hm ↦ by
    induction m with
    | zero => intro X; rw [Nat.sub_zero, tailCost_terminal, valueFun_terminal]
    | succ m ih =>
      intro X; have hk : K - (m + 1) < K := by omega
      have hsucc : K - (m + 1) + 1 = K - m := by omega
      rw [tailCost_step_split G L hdt.le y hk u X, hsucc, ih (Nat.le_of_succ_le hm) _]
      simpa [hsucc] using (hu ⟨K - (m + 1), hk⟩ X).symm
  refine ⟨u, fun X0 ↦ ?_⟩
  have h0 := htail K le_rfl X0; rwa [Nat.sub_self, tailCost_zero_eq_trajCost] at h0

/-- Pointwise single-trajectory optimal policy corollary: for every `X0`, there exists a policy
`u` attaining `optTrajCost G L dt y X0`. -/
theorem exists_optimal_policy_pointwise {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    (X0 : Matrix (Fin d) (Fin n) ℝ) :
    ∃ u : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ,
      trajCost G L dt y u X0 = optTrajCost G L dt y X0 := by
  obtain ⟨u, hu⟩ := exists_optimal_policy hAdm hdt
  exact ⟨u, (hu X0).trans (valueFun_zero_eq_optTrajCost G L dt y X0)⟩

/-- Unconditional pointwise reduction under `(A1)`--`(A4)` and `0 < dt`: since Bellman dynamic
programming guarantees the existence of an optimal feedback policy `u`, the unconstrained
mean-field control infimum equals the pointwise optimal trajectory cost integral without
assuming `fStar`. -/
theorem pointwise_reduction_of_isMFCAdmissible {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) :
    ⨅ f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ,
      ∫⁻ X0, (trajCost G L dt y f X0 + (M : EReal)).toENNReal ∂μ =
      ∫⁻ X0, (optTrajCost G L dt y X0 + (M : EReal)).toENNReal ∂μ := by
  obtain ⟨u, hu⟩ := exists_optimal_policy hAdm hdt
  exact pointwise_reduction_lintegral_all G L dt y M μ u
    fun X0 ↦ (hu X0).trans (valueFun_zero_eq_optTrajCost G L dt y X0)

end AssumptionsAndBellman

/-! ### 4. Hamiltonian and Discrete-Time HJB Equation -/

section HamiltonianAndHJB

/-- Bilinear Frobenius pairing on `Matrix (Fin d) (Fin n) ℝ` built directly on `Matrix.module`. -/
noncomputable def frobeniusInnerLM (d n : ℕ) :
    Matrix (Fin d) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun := fun B ↦ ⟪A, B⟫_ℝ
      map_add' := fun X Y ↦ inner_add_right A X Y
      map_smul' := fun r X ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          real_inner_comm] }
  map_add' A B := by ext Z; exact inner_add_left A B Z
  map_smul' r A := by
    ext Z; change ⟪r • A, Z⟫_ℝ = r * ⟪A, Z⟫_ℝ
    rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

@[simp, grind =]
lemma frobeniusInnerLM_apply {d n : ℕ} (A B : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusInnerLM d n A B = ⟪A, B⟫_ℝ := rfl

/-- Discrete-time MFC Hamiltonian `H(P) = ⨆ V, ⟪V, P⟫ - L(V)` via `TauCeti.fenchelConjugate`. -/
noncomputable def mfcHamiltonian {d n : ℕ}
    (L : Matrix (Fin d) (Fin n) ℝ → EReal) (P : Matrix (Fin d) (Fin n) ℝ) : EReal :=
  TauCeti.fenchelConjugate (frobeniusInnerLM d n) L P

@[simp, grind =]
lemma mfcHamiltonian_apply {d n : ℕ}
    (L : Matrix (Fin d) (Fin n) ℝ → EReal) (P : Matrix (Fin d) (Fin n) ℝ) :
    mfcHamiltonian L P = ⨆ V : Matrix (Fin d) (Fin n) ℝ, (⟪V, P⟫_ℝ : EReal) - L V := by
  rw [mfcHamiltonian, TauCeti.fenchelConjugate_apply]; rfl

/-- Continuous linear functional `Z ↦ ⟪A, Z⟫_ℝ` on `Matrix.module` for `HasFDerivAt`. -/
noncomputable def frobeniusInnerCLM {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous (frobeniusInnerLM d n A) ‖A‖ fun Z ↦ by
    rw [Real.norm_eq_abs, frobeniusInnerLM_apply]; exact abs_real_inner_le_norm A Z

@[simp, grind =]
lemma frobeniusInnerCLM_apply {d n : ℕ} (A Z : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusInnerCLM A Z = ⟪A, Z⟫_ℝ := rfl

/-- General Hamiltonian form of the Bellman equation for any differentiable continuation value
`Φ_next` minimized at `vStar` when `Lk` has convex epigraph and never takes `⊥`. -/
theorem hamiltonian_hjb_of_isMinOn {d n : ℕ} (Lk : Matrix (Fin d) (Fin n) ℝ → EReal)
    (hLk_conv : Convex ℝ {p : Matrix (Fin d) (Fin n) ℝ × ℝ | Lk p.1 ≤ (p.2 : EReal)})
    (hLk_bot : ∀ V, Lk V ≠ ⊥) {Φ_next : Matrix (Fin d) (Fin n) ℝ → ℝ}
    {dt : ℝ} (hdt : 0 < dt) (X vStar : Matrix (Fin d) (Fin n) ℝ) (hvStar_top : Lk vStar ≠ ⊤)
    (hmin : ∀ v : Matrix (Fin d) (Fin n) ℝ,
      (Φ_next (X + dt • vStar) : EReal) + (dt : EReal) * Lk vStar ≤
        (Φ_next (X + dt • v) : EReal) + (dt : EReal) * Lk v)
    {gradΦ : Matrix (Fin d) (Fin n) ℝ}
    (hgrad : HasFDerivAt Φ_next (frobeniusInnerCLM gradΦ) (X + dt • vStar)) :
    let P := -gradΦ; let T := X + dt • vStar
    (P ∈ TauCeti.subdifferential (frobeniusInnerLM d n) Lk vStar) ∧
    (Lk vStar + mfcHamiltonian Lk P = (⟪P, vStar⟫_ℝ : EReal)) ∧
    ((Lk vStar).toReal + (mfcHamiltonian Lk P).toReal = ⟪P, vStar⟫_ℝ) ∧
    ((Φ_next T : EReal) + (dt : EReal) * Lk vStar =
      (Φ_next T : EReal) - (dt : EReal) * ((⟪gradΦ, vStar⟫_ℝ : EReal) + mfcHamiltonian Lk P)) := by
  dsimp only
  let E := Matrix (Fin d) (Fin n) ℝ; let B := frobeniusInnerLM d n
  let s : Set E := {v | Lk v ≠ ⊤}; let g : E → ℝ := fun v ↦ -(1 / dt) * Φ_next (X + dt • v)
  have hg_fderiv : HasFDerivAt g (frobeniusInnerCLM (-gradΦ)) vStar := by
    have hcomp := (hgrad.comp vStar (((hasFDerivAt_id vStar).const_smul dt).const_add X)).const_smul
      (-(1 / dt))
    refine hcomp.congr_fderiv ?_; ext w; change -(1 / dt) * ⟪gradΦ, dt • w⟫_ℝ = ⟪-gradΦ, w⟫_ℝ
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      inner_neg_left]; field_simp
  have hmin_sub : IsLocalMinOn (fun v ↦ (Lk v).toReal - g v) s vStar := by
    refine IsMinOn.isLocalMinOn fun v hv ↦ ?_; have hv' := hmin v
    rw [← EReal.coe_toReal hvStar_top (hLk_bot vStar), ← EReal.coe_toReal hv (hLk_bot v),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hv'
    have hmul : dt * (Lk vStar).toReal - dt * (Lk v).toReal ≤
        Φ_next (X + dt • v) - Φ_next (X + dt • vStar) := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hdt.le
    rw [show (dt * (Lk vStar).toReal - dt * (Lk v).toReal) / dt =
      (Lk vStar).toReal - (Lk v).toReal by field_simp, sub_div] at hdiv
    change (Lk vStar).toReal - g vStar ≤ (Lk v).toReal - g v; dsimp only [g]
    rw [show -(1 / dt) * Φ_next (X + dt • v) = -(Φ_next (X + dt • v) / dt) by ring,
      show -(1 / dt) * Φ_next (X + dt • vStar) = -(Φ_next (X + dt • vStar) / dt) by ring]
    linarith
  have hsupp := (TauCeti.convexOn_toReal hLk_conv hLk_bot).add_le_of_isLocalMinOn_sub
    hvStar_top hg_fderiv.hasFDerivWithinAt hmin_sub
  have hsub : -gradΦ ∈ TauCeti.subdifferential B Lk vStar :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le B hLk_bot hvStar_top).2 fun v hv ↦ by
      dsimp only [B]; rw [frobeniusInnerLM_apply, real_inner_comm]; exact hsupp v hv
  have hfy : Lk vStar + mfcHamiltonian Lk (-gradΦ) = (⟪-gradΦ, vStar⟫_ℝ : EReal) := by
    have h1 := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq B).1 hsub
    change Lk vStar + mfcHamiltonian Lk (-gradΦ) = (B vStar (-gradΦ) : EReal) at h1
    dsimp only [B] at h1; rwa [frobeniusInnerLM_apply, real_inner_comm] at h1
  have hfy_real : (Lk vStar).toReal + (mfcHamiltonian Lk (-gradΦ)).toReal = ⟪-gradΦ, vStar⟫_ℝ := by
    have h1 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential B hsub
    change (Lk vStar).toReal + (mfcHamiltonian Lk (-gradΦ)).toReal = B vStar (-gradΦ) at h1
    dsimp only [B] at h1; rwa [frobeniusInnerLM_apply, real_inner_comm] at h1
  have hLk_eq : Lk vStar = (⟪-gradΦ, vStar⟫_ℝ - (mfcHamiltonian Lk (-gradΦ)).toReal : ℝ) := by
    rw [← EReal.coe_toReal hvStar_top (hLk_bot vStar), EReal.coe_eq_coe_iff]; linarith
  have hH_eq : mfcHamiltonian Lk (-gradΦ) = ((mfcHamiltonian Lk (-gradΦ)).toReal : EReal) :=
    (EReal.coe_toReal (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential B hsub)
      (TauCeti.fenchelConjugate_ne_bot B hvStar_top (-gradΦ))).symm
  refine ⟨hsub, hfy, hfy_real, ?_⟩
  rw [hLk_eq, hH_eq, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_sub]
  simp only [EReal.toReal_coe]; congr 1; rw [inner_neg_left]; ring

/-- **Hamiltonian Form of the Bellman Equation** specialized to `valueFun` under `(A1)`--`(A4)`. -/
theorem valueFun_hamiltonian_hjb {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k < K) (X vStar : Matrix (Fin d) (Fin n) ℝ)
    (hvStar : valueFun G L dt y k X =
      valueFun G L dt y (k + 1) (X + dt • vStar) + (dt : EReal) * L ⟨k, hk⟩ vStar)
    {gradΦ : Matrix (Fin d) (Fin n) ℝ}
    (hgrad : HasFDerivAt (fun Z ↦ (valueFun G L dt y (k + 1) Z).toReal)
      (frobeniusInnerCLM gradΦ) (X + dt • vStar)) :
    let P := -gradΦ; let T := X + dt • vStar
    (P ∈ TauCeti.subdifferential (frobeniusInnerLM d n) (L ⟨k, hk⟩) vStar) ∧
    (L ⟨k, hk⟩ vStar + mfcHamiltonian (L ⟨k, hk⟩) P = (⟪P, vStar⟫_ℝ : EReal)) ∧
    ((L ⟨k, hk⟩ vStar).toReal + (mfcHamiltonian (L ⟨k, hk⟩) P).toReal = ⟪P, vStar⟫_ℝ) ∧
    (valueFun G L dt y k X =
      valueFun G L dt y (k + 1) T -
        (dt : EReal) * ((⟪gradΦ, vStar⟫_ℝ : EReal) + mfcHamiltonian (L ⟨k, hk⟩) P)) := by
  dsimp only
  have hval_eq : ∀ Z, valueFun G L dt y (k + 1) Z =
      ((valueFun G L dt y (k + 1) Z).toReal : EReal) :=
    fun Z ↦ (EReal.coe_toReal (valueFun_ne_top hAdm hdt hk Z)
      (valueFun_ne_bot hAdm hdt hk Z)).symm
  have hLk_bot : ∀ V, L ⟨k, hk⟩ V ≠ ⊥ := fun V hbot ↦
    (EReal.bot_lt_coe 0).not_ge (hbot ▸ hAdm.nonneg ⟨k, hk⟩ V)
  have hvStar_top : L ⟨k, hk⟩ vStar ≠ ⊤ := fun htop ↦ by
    have hk_top := valueFun_ne_top hAdm hdt hk.le X
    rw [hvStar, htop, EReal.coe_mul_top_of_pos hdt,
      EReal.add_top_of_ne_bot (valueFun_ne_bot hAdm hdt hk _)] at hk_top; exact hk_top rfl
  have hmin : ∀ v : Matrix (Fin d) (Fin n) ℝ,
      ((valueFun G L dt y (k + 1) (X + dt • vStar)).toReal : EReal) +
        (dt : EReal) * L ⟨k, hk⟩ vStar ≤
      ((valueFun G L dt y (k + 1) (X + dt • v)).toReal : EReal) +
        (dt : EReal) * L ⟨k, hk⟩ v := fun v ↦ by
    rw [← hval_eq, ← hval_eq, ← hvStar, valueFun_bellman_eq hAdm hdt hk X]; exact iInf_le _ v
  obtain ⟨h1, h2, h3, h4⟩ := hamiltonian_hjb_of_isMinOn (L ⟨k, hk⟩) (hAdm.convex ⟨k, hk⟩) hLk_bot
    hdt X vStar hvStar_top hmin hgrad
  refine ⟨h1, h2, h3, ?_⟩; rw [hvStar, hval_eq (X + dt • vStar)]; exact h4

/-- **Discrete-Time Viscosity HJB Sub-Inequality**: if a differentiable test function `ψ`
majorizes `(valueFun G L dt y (k + 1) ·).toReal` and `vStar` with `L ⟨k, hk⟩ vStar ≠ ⊤` minimizes
`v ↦ (ψ (X + dt • v) : EReal) + dt * L ⟨k, hk⟩ v` with `HasFDerivAt ψ (frobeniusInnerCLM gradψ)`
at `T = X + dt • vStar`, then `-gradψ ∈ ∂(L ⟨k, hk⟩)(vStar)` and `valueFun` satisfies the
discrete-time HJB sub-inequality at `(k, X)`. -/
theorem valueFun_hamiltonian_hjb_visc_le {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k < K) (X vStar : Matrix (Fin d) (Fin n) ℝ) (hvStar_top : L ⟨k, hk⟩ vStar ≠ ⊤)
    {ψ : Matrix (Fin d) (Fin n) ℝ → ℝ}
    (habove : ∀ Z, (valueFun G L dt y (k + 1) Z).toReal ≤ ψ Z)
    (hmin : ∀ v : Matrix (Fin d) (Fin n) ℝ,
      (ψ (X + dt • vStar) : EReal) + (dt : EReal) * L ⟨k, hk⟩ vStar ≤
        (ψ (X + dt • v) : EReal) + (dt : EReal) * L ⟨k, hk⟩ v)
    {gradψ : Matrix (Fin d) (Fin n) ℝ}
    (hgrad : HasFDerivAt ψ (frobeniusInnerCLM gradψ) (X + dt • vStar)) :
    let P := -gradψ; let T := X + dt • vStar
    (P ∈ TauCeti.subdifferential (frobeniusInnerLM d n) (L ⟨k, hk⟩) vStar) ∧
    (L ⟨k, hk⟩ vStar + mfcHamiltonian (L ⟨k, hk⟩) P = (⟪P, vStar⟫_ℝ : EReal)) ∧
    (valueFun G L dt y k X ≤
      (ψ T : EReal) -
        (dt : EReal) * ((⟪gradψ, vStar⟫_ℝ : EReal) + mfcHamiltonian (L ⟨k, hk⟩) P)) := by
  dsimp only
  have hLk_bot : ∀ V, L ⟨k, hk⟩ V ≠ ⊥ := fun V hbot ↦
    (EReal.bot_lt_coe 0).not_ge (hbot ▸ hAdm.nonneg ⟨k, hk⟩ V)
  obtain ⟨hsub, hfy, _, hhjb⟩ :=
    hamiltonian_hjb_of_isMinOn (L ⟨k, hk⟩) (hAdm.convex ⟨k, hk⟩) hLk_bot hdt X vStar hvStar_top
      hmin hgrad
  refine ⟨hsub, hfy, ?_⟩
  have hval_le : valueFun G L dt y (k + 1) (X + dt • vStar) ≤ (ψ (X + dt • vStar) : EReal) := by
    rw [← EReal.coe_toReal (valueFun_ne_top hAdm hdt hk _) (valueFun_ne_bot hAdm hdt hk _)]
    exact EReal.coe_le_coe_iff.mpr (habove (X + dt • vStar))
  calc
    valueFun G L dt y k X
      ≤ valueFun G L dt y (k + 1) (X + dt • vStar) + (dt : EReal) * L ⟨k, hk⟩ vStar := by
        rw [valueFun_bellman_eq hAdm hdt hk X]; exact iInf_le _ vStar
    _ ≤ (ψ (X + dt • vStar) : EReal) + (dt : EReal) * L ⟨k, hk⟩ vStar :=
        add_le_add hval_le le_rfl
    _ = (ψ (X + dt • vStar) : EReal) -
          (dt : EReal) * ((⟪gradψ, vStar⟫_ℝ : EReal) + mfcHamiltonian (L ⟨k, hk⟩) (-gradψ)) :=
        hhjb

/-- **Discrete-Time Viscosity HJB Super-Inequality**: if `vStar` attains the Bellman infimum of
`valueFun` at `(k, X)` and a test function `ψ` minorizes `(valueFun G L dt y (k + 1) ·).toReal`
(in particular when `ψ` touches from below at `T = X + dt • vStar`), then by Fenchel-Young
`valueFun` satisfies the discrete-time HJB super-inequality for every candidate gradient `gradψ`. -/
theorem valueFun_hamiltonian_hjb_visc_ge {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k < K) (X vStar : Matrix (Fin d) (Fin n) ℝ)
    (hvStar : valueFun G L dt y k X =
      valueFun G L dt y (k + 1) (X + dt • vStar) + (dt : EReal) * L ⟨k, hk⟩ vStar)
    {ψ : Matrix (Fin d) (Fin n) ℝ → ℝ}
    (hbelow : ∀ Z, ψ Z ≤ (valueFun G L dt y (k + 1) Z).toReal)
    (gradψ : Matrix (Fin d) (Fin n) ℝ) :
    let P := -gradψ; let T := X + dt • vStar
    (ψ T : EReal) - (dt : EReal) * ((⟪gradψ, vStar⟫_ℝ : EReal) + mfcHamiltonian (L ⟨k, hk⟩) P) ≤
      valueFun G L dt y k X := by
  dsimp only
  set T := X + dt • vStar
  set H := mfcHamiltonian (L ⟨k, hk⟩) (-gradψ)
  have hLk_bot : L ⟨k, hk⟩ vStar ≠ ⊥ := fun hbot ↦
    (EReal.bot_lt_coe 0).not_ge (hbot ▸ hAdm.nonneg ⟨k, hk⟩ vStar)
  have hvStar_top : L ⟨k, hk⟩ vStar ≠ ⊤ := fun htop ↦ by
    have hk_top := valueFun_ne_top hAdm hdt hk.le X
    rw [hvStar, htop, EReal.coe_mul_top_of_pos hdt,
      EReal.add_top_of_ne_bot (valueFun_ne_bot hAdm hdt hk _)] at hk_top
    exact hk_top rfl
  have hLk_eq : L ⟨k, hk⟩ vStar = ((L ⟨k, hk⟩ vStar).toReal : EReal) :=
    (EReal.coe_toReal hvStar_top hLk_bot).symm
  have hfy_le : ((⟪vStar, -gradψ⟫_ℝ - (L ⟨k, hk⟩ vStar).toReal : ℝ) : EReal) ≤ H := by
    rw [EReal.coe_sub, ← hLk_eq,
      show H = ⨆ V, (⟪V, -gradψ⟫_ℝ : EReal) - L ⟨k, hk⟩ V from mfcHamiltonian_apply _ _]
    exact le_iSup (fun V ↦ (⟪V, -gradψ⟫_ℝ : EReal) - L ⟨k, hk⟩ V) vStar
  by_cases hH_top : H = ⊤
  · rw [hH_top, EReal.coe_add_top, EReal.coe_mul_top_of_pos hdt]
    simp
  · have hH_bot : H ≠ ⊥ := fun hbot ↦ (EReal.bot_lt_coe _).not_ge (hbot ▸ hfy_le)
    have hH_eq : H = (H.toReal : EReal) := (EReal.coe_toReal hH_top hH_bot).symm
    have hfy_real : ⟪vStar, -gradψ⟫_ℝ - (L ⟨k, hk⟩ vStar).toReal ≤ H.toReal :=
      EReal.coe_le_coe_iff.mp (hH_eq ▸ hfy_le)
    have hinner : ⟪vStar, -gradψ⟫_ℝ = -⟪gradψ, vStar⟫_ℝ := by
      rw [real_inner_comm, inner_neg_left]
    have hmul : -dt * (⟪gradψ, vStar⟫_ℝ + H.toReal) ≤ dt * (L ⟨k, hk⟩ vStar).toReal := by
      have h1 : -(⟪gradψ, vStar⟫_ℝ + H.toReal) ≤ (L ⟨k, hk⟩ vStar).toReal := by linarith
      linarith [mul_le_mul_of_nonneg_left h1 hdt.le]
    have hval_eq : valueFun G L dt y (k + 1) T = ((valueFun G L dt y (k + 1) T).toReal : EReal) :=
      (EReal.coe_toReal (valueFun_ne_top hAdm hdt hk T) (valueFun_ne_bot hAdm hdt hk T)).symm
    rw [hvStar, hval_eq, hLk_eq, hH_eq, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_sub,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hbelow T]

/-- **Discrete-Time Viscosity HJB for Smooth Touching from Above**: if `vStar` attains the Bellman
infimum of `valueFun` at `(k, X)` and a differentiable test function `ψ` touches
`(valueFun G L dt y (k + 1) ·).toReal` from above at `T = X + dt • vStar` (`∀ Z, Φ_{k+1}(Z) ≤ ψ(Z)`
and `ψ(T) = Φ_{k+1}(T)`), then `-gradψ ∈ ∂(L ⟨k, hk⟩)(vStar)`, Fenchel-Young equality holds, and
the discrete-time HJB equation holds with `ψ` at `(k, X)`. -/
theorem valueFun_hamiltonian_hjb_visc_touch_above {K d n : ℕ} {Y : Type*}
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k < K) (X vStar : Matrix (Fin d) (Fin n) ℝ)
    (hvStar : valueFun G L dt y k X =
      valueFun G L dt y (k + 1) (X + dt • vStar) + (dt : EReal) * L ⟨k, hk⟩ vStar)
    {ψ : Matrix (Fin d) (Fin n) ℝ → ℝ}
    (habove : ∀ Z, (valueFun G L dt y (k + 1) Z).toReal ≤ ψ Z)
    (htouch : ψ (X + dt • vStar) = (valueFun G L dt y (k + 1) (X + dt • vStar)).toReal)
    {gradψ : Matrix (Fin d) (Fin n) ℝ}
    (hgrad : HasFDerivAt ψ (frobeniusInnerCLM gradψ) (X + dt • vStar)) :
    let P := -gradψ; let T := X + dt • vStar
    (P ∈ TauCeti.subdifferential (frobeniusInnerLM d n) (L ⟨k, hk⟩) vStar) ∧
    (L ⟨k, hk⟩ vStar + mfcHamiltonian (L ⟨k, hk⟩) P = (⟪P, vStar⟫_ℝ : EReal)) ∧
    ((L ⟨k, hk⟩ vStar).toReal + (mfcHamiltonian (L ⟨k, hk⟩) P).toReal = ⟪P, vStar⟫_ℝ) ∧
    (valueFun G L dt y k X =
      (ψ T : EReal) -
        (dt : EReal) * ((⟪gradψ, vStar⟫_ℝ : EReal) + mfcHamiltonian (L ⟨k, hk⟩) P)) := by
  dsimp only
  have hval_eq : ∀ Z, valueFun G L dt y (k + 1) Z =
      ((valueFun G L dt y (k + 1) Z).toReal : EReal) :=
    fun Z ↦ (EReal.coe_toReal (valueFun_ne_top hAdm hdt hk Z)
      (valueFun_ne_bot hAdm hdt hk Z)).symm
  have hLk_bot : ∀ V, L ⟨k, hk⟩ V ≠ ⊥ := fun V hbot ↦
    (EReal.bot_lt_coe 0).not_ge (hbot ▸ hAdm.nonneg ⟨k, hk⟩ V)
  have hvStar_top : L ⟨k, hk⟩ vStar ≠ ⊤ := fun htop ↦ by
    have hk_top := valueFun_ne_top hAdm hdt hk.le X
    rw [hvStar, htop, EReal.coe_mul_top_of_pos hdt,
      EReal.add_top_of_ne_bot (valueFun_ne_bot hAdm hdt hk _)] at hk_top
    exact hk_top rfl
  have hmin : ∀ v : Matrix (Fin d) (Fin n) ℝ,
      (ψ (X + dt • vStar) : EReal) + (dt : EReal) * L ⟨k, hk⟩ vStar ≤
        (ψ (X + dt • v) : EReal) + (dt : EReal) * L ⟨k, hk⟩ v := fun v ↦ by
    calc
      (ψ (X + dt • vStar) : EReal) + (dt : EReal) * L ⟨k, hk⟩ vStar
        = valueFun G L dt y k X := by rw [htouch, ← hval_eq, hvStar]
      _ ≤ valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v := by
          rw [valueFun_bellman_eq hAdm hdt hk X]; exact iInf_le _ v
      _ ≤ (ψ (X + dt • v) : EReal) + (dt : EReal) * L ⟨k, hk⟩ v := by
          rw [hval_eq (X + dt • v)]
          exact add_le_add (EReal.coe_le_coe_iff.mpr (habove (X + dt • v))) le_rfl
  obtain ⟨h1, h2, h3, h4⟩ := hamiltonian_hjb_of_isMinOn (L ⟨k, hk⟩) (hAdm.convex ⟨k, hk⟩) hLk_bot
    hdt X vStar hvStar_top hmin hgrad
  refine ⟨h1, h2, h3, ?_⟩
  rw [hvStar, hval_eq (X + dt • vStar), ← htouch]
  exact h4

end HamiltonianAndHJB


end Papers.arxiv_2510_09904
