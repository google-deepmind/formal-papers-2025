module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.MambaWarmup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Binary Order-1 MambaZero Representation Theorem (Theorem 4)

Formalizes the constructive proof of Theorem 4 (`appendix.tex:158-164`,
proof `appendix.tex:165-405`; also discussed in `theory.tex:77-78`) from `arXiv:2502.10178v2`
for the `d = N = 2, e = 1, w = 2` binary `MambaZeroParams 2 1 2 2` model with `w_C = 1`
(`convC _ 1 = 0`), including the explicit parameter family `order1Witness β ε`, algebraic
orthogonality and normalization identities, closed-form hidden states and strictly positive
logits, and the KL divergence bound `discreteKLDiv (laplacianProb ...) (mambaZeroProb ...) ≤ ε`.
Conjecture `conj:orderk` (and the zero-padded `d = N = 4` corollary) was removed in `v2`.

## Main declarations

- Explicit witness and parameter identities: `order1Alpha0`, `order1Alpha1`, `order1Gamma0`,
  `order1Gamma1`, `order1_alpha_gamma_cancel`, `order1_alpha_gamma_cross`,
  `order1_alpha_add_mul_gamma_add`, `order1_det_pos`, `order1Witness`, `order1Witness_aParam`,
  `order1Witness_convC_one_eq_zero`, `order1Witness_delta_eq_one`,
  `order1Witness_decay_eq_one`.
- Closed forms and main theorem: `order1Witness_state_eq`, `order1Witness_logit_eq_false`,
  `order1Witness_logit_eq_true`, `order1Witness_logit_pos`, `order1Witness_prob_eq_false`,
  `order1Witness_prob_eq_true`, `mambaZero_represents_order1_laplacian`.

## Source correspondence

From `arXiv:2502.10178v2`:
- `appendix.tex` (`Appendix C.3`, Theorem 4 at `appendix.tex:158-164`,
  proof `appendix.tex:165-405`): explicit `d = N = 2, e = 1, w = 2` binary parameter construction
  with `w_C = 1`, hidden state and logit expansions, positivity, and `KL ≤ ε` bound.
- `theory.tex` (`Section 4.2.1`, `theory.tex:77-78`): binary dimension reduction
  (`d = S = 2`) pointing to Theorem 4 (`conj:orderk` removed in `v2`).

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

/-! ### Explicit order-`1` parameter family and algebraic identities -/

/-- Convolution lag-`1` coefficient `α₀ = -β ε` of `conv_X` (`appendix.tex:213-220`). -/
def order1Alpha0 (β ε : ℝ) : ℝ := -(β * ε)

lemma order1Alpha0_def (β ε : ℝ) : order1Alpha0 β ε = -(β * ε) := by rfl

/-- Convolution lag-`0` coefficient `α₁ = -√(β ε (1 + β ε))` of `conv_X`. -/
noncomputable def order1Alpha1 (β ε : ℝ) : ℝ := -Real.sqrt (β * ε * (1 + β * ε))

lemma order1Alpha1_def (β ε : ℝ) :
    order1Alpha1 β ε = -Real.sqrt (β * ε * (1 + β * ε)) := by rfl

/-- Convolution lag-`1` coefficient `γ₀ = -√(1 + 1 / (β ε))` of `conv_B`. -/
noncomputable def order1Gamma0 (β ε : ℝ) : ℝ := -Real.sqrt (1 + 1 / (β * ε))

lemma order1Gamma0_def (β ε : ℝ) : order1Gamma0 β ε = -Real.sqrt (1 + 1 / (β * ε)) := by rfl

/-- Convolution lag-`0` coefficient `γ₁ = 1` of `conv_B`. -/
def order1Gamma1 : ℝ := 1

lemma order1Gamma1_def : order1Gamma1 = 1 := by rfl

private lemma order1_sqrt_mul_one_add {s : ℝ} (hs : 0 < s) :
    s * Real.sqrt (1 + 1 / s) = Real.sqrt (s * (1 + s)) := by
  calc s * Real.sqrt (1 + 1 / s)
      = Real.sqrt (s ^ 2) * Real.sqrt (1 + 1 / s) := by rw [Real.sqrt_sq hs.le]
    _ = Real.sqrt (s ^ 2 * (1 + 1 / s)) := (Real.sqrt_mul (sq_nonneg s) (1 + 1 / s)).symm
    _ = Real.sqrt (s * (1 + s)) := by congr 1; field_simp; ring

/-- Orthogonality condition `α₀ γ₀ + α₁ γ₁ = 0` (`appendix.tex:215`). -/
theorem order1_alpha_gamma_cancel {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    order1Alpha0 β ε * order1Gamma0 β ε + order1Alpha1 β ε * order1Gamma1 = 0 := by
  have hs : 0 < β * ε := mul_pos hβ hε
  rw [order1Alpha0_def, order1Alpha1_def, order1Gamma0_def, order1Gamma1_def]
  have hsq := order1_sqrt_mul_one_add hs
  linarith

/-- Cross-normalization condition `α₀ γ₁ + α₁ γ₀ = 1` (`appendix.tex:216, 218`). -/
theorem order1_alpha_gamma_cross {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    order1Alpha0 β ε * order1Gamma1 + order1Alpha1 β ε * order1Gamma0 β ε = 1 := by
  have hs : 0 < β * ε := mul_pos hβ hε
  rw [order1Alpha0_def, order1Alpha1_def, order1Gamma0_def, order1Gamma1_def]
  have hmul :
      Real.sqrt (β * ε * (1 + β * ε)) * Real.sqrt (1 + 1 / (β * ε)) = 1 + β * ε := by
    rw [← Real.sqrt_mul (by positivity)]
    have hid : β * ε * (1 + β * ε) * (1 + 1 / (β * ε)) = (1 + β * ε) ^ 2 := by
      field_simp
      ring
    rw [hid, Real.sqrt_sq (by positivity)]
  linarith

/-- Diagonal sum identity `(α₀ + α₁) (γ₀ + γ₁) = 1`. -/
theorem order1_alpha_add_mul_gamma_add {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    (order1Alpha0 β ε + order1Alpha1 β ε) * (order1Gamma0 β ε + order1Gamma1) = 1 := by
  have h1 := order1_alpha_gamma_cancel hβ hε
  have h2 := order1_alpha_gamma_cross hβ hε
  linarith

/-- Non-collinearity determinant `e₀₀^2 - e₀₁^2 > 0` (`appendix.tex:179, 217`). -/
theorem order1_det_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    0 < (β + Real.sqrt (β * ε * (1 + β * ε))) ^ 2 - (β + β * ε) ^ 2 := by
  have hs : 0 < β * ε := mul_pos hβ hε
  have hlt_sq : (β * ε) ^ 2 < β * ε * (1 + β * ε) := by nlinarith
  have hlt : β * ε < Real.sqrt (β * ε * (1 + β * ε)) := by
    calc β * ε = Real.sqrt ((β * ε) ^ 2) := (Real.sqrt_sq hs.le).symm
      _ < Real.sqrt (β * ε * (1 + β * ε)) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  have hsub : 0 < (β + Real.sqrt (β * ε * (1 + β * ε))) - (β + β * ε) := by linarith
  have hadd : 0 < (β + Real.sqrt (β * ε * (1 + β * ε))) + (β + β * ε) := by positivity
  nlinarith

private noncomputable def order1Emb0 (β ε : ℝ) : Fin 2 → ℝ :=
  ![β + Real.sqrt (β * ε * (1 + β * ε)), β + β * ε]

private noncomputable def order1Emb1 (β ε : ℝ) : Fin 2 → ℝ :=
  ![β + β * ε, β + Real.sqrt (β * ε * (1 + β * ε))]

private noncomputable def order1Proj (β ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := β + Real.sqrt (β * ε * (1 + β * ε))
  let b := β + β * ε
  (1 / (a ^ 2 - b ^ 2)) • !![a, -b; -b, a]

/-- Explicit `MambaZeroParams 2 1 2 2` parameter witness for Theorem `thm:binary`
(`appendix.tex:166-288`, embedding choice `appendix.tex:360-364`), with `w_C = 1`
(`convC _ 1 = 0`). -/
noncomputable def order1Witness (β ε : ℝ) : MambaZeroParams 2 1 2 2 where
  emb0 := order1Emb0 β ε
  emb1 := order1Emb1 β ε
  wO := 1
  aParam := 0
  wDelta := 0
  delta := Real.log (Real.exp 1 - 1)
  wX := order1Proj β ε
  wB := order1Proj β ε
  wC := order1Proj β ε
  convX := fun _ ℓ ↦ if ℓ = 0 then order1Alpha1 β ε else order1Alpha0 β ε
  convB := fun _ ℓ ↦ if ℓ = 0 then order1Gamma1 else order1Gamma0 β ε
  convC := fun _ ℓ ↦ if ℓ = 0 then 1 else 0
  wL := 1

/-- The order-`1` witness satisfies `aParam = 0` (`a_t = 1`). -/
lemma order1Witness_aParam (β ε : ℝ) : (order1Witness β ε).aParam = 0 := by rfl

/-- The order-`1` witness satisfies `convC i ℓ = 0` at lag `ℓ = 1` (`w_C = 1`). -/
lemma order1Witness_convC_one_eq_zero (β ε : ℝ) (i ℓ : Fin 2) (hℓ : ℓ.1 = 1) :
    (order1Witness β ε).convC i ℓ = 0 := by
  have hne : ℓ ≠ 0 := by
    intro h
    rw [h] at hℓ
    simp at hℓ
  dsimp only [order1Witness]
  simp only [hne, ↓reduceIte]

/-! ### Selective terms and state recurrence for `order1Witness` -/

private lemma order1Proj_mulVec_emb0 {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    (order1Proj β ε).mulVec (order1Emb0 β ε) = ![1, 0] := by
  have hdet := (order1_det_pos hβ hε).ne'
  ext i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, order1Proj,
      order1Emb0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc _ = ((β + Real.sqrt (β * ε * (1 + β * ε))) ^ 2 - (β + β * ε) ^ 2) /
          ((β + Real.sqrt (β * ε * (1 + β * ε))) ^ 2 - (β + β * ε) ^ 2) := by ring
      _ = 1 := div_self hdet
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, order1Proj,
      order1Emb0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma order1Proj_mulVec_emb1 {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    (order1Proj β ε).mulVec (order1Emb1 β ε) = ![0, 1] := by
  have hdet := (order1_det_pos hβ hε).ne'
  ext i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, order1Proj,
      order1Emb1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, order1Proj,
      order1Emb1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc _ = ((β + Real.sqrt (β * ε * (1 + β * ε))) ^ 2 - (β + β * ε) ^ 2) /
          ((β + Real.sqrt (β * ε * (1 + β * ε))) ^ 2 - (β + β * ε) ^ 2) := by ring
      _ = 1 := div_self hdet

/-- Step size `Δ_t = 1` for `order1Witness` (`appendix.tex:166`). -/
lemma order1Witness_delta_eq_one (β ε : ℝ) (x : ℕ → Bool) (s : ℕ) :
    mambaZeroDelta (order1Witness β ε) x s = 1 := by
  rw [mambaZeroDelta_def]
  have hdot : dotProduct (order1Witness β ε).wDelta
      (mambaTokenEmb (order1Witness β ε).emb0 (order1Witness β ε).emb1 x s) = 0 := by
    simp [order1Witness, dotProduct]
  have hdel : (order1Witness β ε).delta = Real.log (Real.exp 1 - 1) := by rfl
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  rw [hdot, zero_add, hdel, Real.exp_log (sub_pos.mpr hexp), add_sub_cancel, Real.log_exp]

/-- State decay `a_t = 1` for `order1Witness` (`appendix.tex:166`). -/
lemma order1Witness_decay_eq_one (β ε : ℝ) (x : ℕ → Bool) (s : ℕ) :
    mambaZeroDecay (order1Witness β ε) x s = 1 := by
  rw [mambaZeroDecay_def, order1Witness_aParam]
  simp

private lemma order1Witness_proj_emb {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x : ℕ → Bool) (τ : ℕ) :
    (order1Proj β ε).mulVec
        (mambaTokenEmb (order1Witness β ε).emb0 (order1Witness β ε).emb1 x τ) =
      if x τ then ![0, 1] else ![1, 0] := by
  cases hx : x τ
  · rw [mambaTokenEmb_false _ _ hx]; exact order1Proj_mulVec_emb0 hβ hε
  · rw [mambaTokenEmb_true _ _ hx]; exact order1Proj_mulVec_emb1 hβ hε

private lemma order1Witness_c_eq {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x : ℕ → Bool) (s : ℕ) :
    mambaZeroC (order1Witness β ε) x s = if x s then ![0, 1] else ![1, 0] := by
  rw [mambaZeroC_def]
  ext i
  rw [causalConv_def, Fin.sum_univ_two]
  have hwC : (order1Witness β ε).wC = order1Proj β ε := by rfl
  have hconv0 : (order1Witness β ε).convC i 0 = 1 := by rfl
  have hconv1 : (order1Witness β ε).convC i 1 = 0 := order1Witness_convC_one_eq_zero β ε i 1 rfl
  simp only [Fin.isValue, Fin.val_zero, zero_le, ↓reduceIte, tsub_zero, hconv0, one_mul,
    Fin.val_one, hconv1, zero_mul, ite_self, add_zero]
  rw [hwC, order1Witness_proj_emb hβ hε]

private lemma order1Witness_xTilde_zero {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (x : ℕ → Bool) :
    mambaZeroXTilde (order1Witness β ε) x 0 =
      if x 0 then ![0, order1Alpha1 β ε] else ![order1Alpha1 β ε, 0] := by
  rw [mambaZeroXTilde_def]
  ext i
  rw [order1Witness_delta_eq_one, one_mul, causalConv_def, Fin.sum_univ_two]
  have hwX : (order1Witness β ε).wX = order1Proj β ε := by rfl
  have hconv0 : ∀ i : Fin 2, (order1Witness β ε).convX i 0 = order1Alpha1 β ε := fun _ ↦ rfl
  rw [hwX, order1Witness_proj_emb hβ hε]
  cases x 0 <;> fin_cases i <;> simp [hconv0]

private lemma order1Witness_b_zero {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (x : ℕ → Bool) :
    mambaZeroB (order1Witness β ε) x 0 =
      if x 0 then ![0, order1Gamma1] else ![order1Gamma1, 0] := by
  rw [mambaZeroB_def]
  ext i
  rw [causalConv_def, Fin.sum_univ_two]
  have hwB : (order1Witness β ε).wB = order1Proj β ε := by rfl
  have hconv0 : ∀ i : Fin 2, (order1Witness β ε).convB i 0 = order1Gamma1 := fun _ ↦ rfl
  rw [hwB, order1Witness_proj_emb hβ hε]
  cases x 0 <;> fin_cases i <;> simp [hconv0]

private noncomputable def order1StepX (β ε : ℝ) : Bool → Bool → Fin 2 → ℝ
  | false, false => ![order1Alpha0 β ε + order1Alpha1 β ε, 0]
  | false, true => ![order1Alpha0 β ε, order1Alpha1 β ε]
  | true, false => ![order1Alpha1 β ε, order1Alpha0 β ε]
  | true, true => ![0, order1Alpha0 β ε + order1Alpha1 β ε]

private noncomputable def order1StepB (β ε : ℝ) : Bool → Bool → Fin 2 → ℝ
  | false, false => ![order1Gamma0 β ε + order1Gamma1, 0]
  | false, true => ![order1Gamma0 β ε, order1Gamma1]
  | true, false => ![order1Gamma1, order1Gamma0 β ε]
  | true, true => ![0, order1Gamma0 β ε + order1Gamma1]

private lemma order1Witness_xTilde_succ {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x : ℕ → Bool) (τ : ℕ) :
    mambaZeroXTilde (order1Witness β ε) x (τ + 1) = order1StepX β ε (x τ) (x (τ + 1)) := by
  rw [mambaZeroXTilde_def]
  ext i
  rw [order1Witness_delta_eq_one, one_mul, causalConv_def, Fin.sum_univ_two]
  have hwX : (order1Witness β ε).wX = order1Proj β ε := by rfl
  have hconv0 : ∀ i : Fin 2, (order1Witness β ε).convX i 0 = order1Alpha1 β ε := fun _ ↦ rfl
  have hconv1 : ∀ i : Fin 2, (order1Witness β ε).convX i 1 = order1Alpha0 β ε := fun _ ↦ by
    dsimp only [order1Witness]; simp
  rw [hwX, order1Witness_proj_emb hβ hε, order1Witness_proj_emb hβ hε]
  cases hxτ : x τ <;> cases x (τ + 1) <;> fin_cases i <;>
    simp [hxτ, hconv0, hconv1, order1StepX] <;> ring

private lemma order1Witness_b_succ {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x : ℕ → Bool) (τ : ℕ) :
    mambaZeroB (order1Witness β ε) x (τ + 1) = order1StepB β ε (x τ) (x (τ + 1)) := by
  rw [mambaZeroB_def]
  ext i
  rw [causalConv_def, Fin.sum_univ_two]
  have hwB : (order1Witness β ε).wB = order1Proj β ε := by rfl
  have hconv0 : ∀ i : Fin 2, (order1Witness β ε).convB i 0 = order1Gamma1 := fun _ ↦ rfl
  have hconv1 : ∀ i : Fin 2, (order1Witness β ε).convB i 1 = order1Gamma0 β ε := fun _ ↦ by
    dsimp only [order1Witness]; simp
  rw [hwB, order1Witness_proj_emb hβ hε, order1Witness_proj_emb hβ hε]
  cases hxτ : x τ <;> cases x (τ + 1) <;> fin_cases i <;>
    simp [hxτ, hconv0, hconv1, order1StepB] <;> ring

private lemma order1Witness_state_eq_sum {β ε : ℝ} (x : ℕ → Bool) (s : ℕ) :
    mambaZeroState (order1Witness β ε) x (s + 1) =
      Matrix.vecMulVec (mambaZeroXTilde (order1Witness β ε) x 0)
          (mambaZeroB (order1Witness β ε) x 0) +
        ∑ τ ∈ Finset.range s,
          Matrix.vecMulVec (mambaZeroXTilde (order1Witness β ε) x (τ + 1))
            (mambaZeroB (order1Witness β ε) x (τ + 1)) := by
  induction s with
  | zero =>
    rw [mambaZeroState_succ, mambaZeroState_zero, order1Witness_decay_eq_one, smul_zero, zero_add,
      Finset.range_zero, Finset.sum_empty, add_zero]
  | succ s ih =>
    rw [mambaZeroState_succ, order1Witness_decay_eq_one, one_smul, ih, Finset.sum_range_succ,
      add_assoc]

/-! ### Closed-form hidden state, logits, positivity, and normalized probabilities -/

/-- Closed-form hidden state `H_t` (`1 ≤ t`) of `order1Witness β ε` (`appendix.tex:222-286`,
`theory.tex:63, 77-78`). -/
theorem order1Witness_state_eq {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t) :
    let xFin : Fin t → Bool := fun i ↦ x i.1
    let n00 : ℝ := transitionCount 1 t xFin (fun _ ↦ false) false
    let n01 : ℝ := transitionCount 1 t xFin (fun _ ↦ false) true
    let n10 : ℝ := transitionCount 1 t xFin (fun _ ↦ true) false
    let n11 : ℝ := transitionCount 1 t xFin (fun _ ↦ true) true
    mambaZeroState (order1Witness β ε) x t =
      !![n00 + (if x (t - 1) then 0 else order1Alpha1 β ε * order1Gamma1),
          n10 + ((if x (t - 1) then 1 else 0) - (if x 0 then 1 else 0)) *
            (order1Alpha0 β ε * order1Gamma1);
         n01 + ((if x 0 then 1 else 0) - (if x (t - 1) then 1 else 0)) *
            (order1Alpha0 β ε * order1Gamma1),
          n11 + (if x (t - 1) then order1Alpha1 β ε * order1Gamma1 else 0)] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hbal :
      (transitionCount 1 (s + 1) (fun i ↦ x i.1) (fun _ ↦ true) false : ℝ) =
        (transitionCount 1 (s + 1) (fun i ↦ x i.1) (fun _ ↦ false) true : ℝ) +
          ((if x 0 then (1 : ℝ) else 0) - (if x s then (1 : ℝ) else 0)) := by
    have h := transitionCount_one_balance_real x (s + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    linarith
  simp only [Nat.add_sub_cancel]
  rw [order1Witness_state_eq_sum, order1Witness_xTilde_zero hβ hε, order1Witness_b_zero hβ hε]
  have hsum :
      (∑ τ ∈ Finset.range s,
        Matrix.vecMulVec (mambaZeroXTilde (order1Witness β ε) x (τ + 1))
          (mambaZeroB (order1Witness β ε) x (τ + 1))) =
      ∑ τ ∈ Finset.range s,
        Matrix.vecMulVec (order1StepX β ε (x τ) (x (τ + 1)))
          (order1StepB β ε (x τ) (x (τ + 1))) :=
    Finset.sum_congr rfl fun τ _ ↦ by
      rw [order1Witness_xTilde_succ hβ hε, order1Witness_b_succ hβ hε]
  rw [hsum, sum_range_bool_pair_smul x s (fun a b ↦
    Matrix.vecMulVec (order1StepX β ε a b) (order1StepB β ε a b))]
  have hcancel := order1_alpha_gamma_cancel hβ hε
  have hcross := order1_alpha_gamma_cross hβ hε
  have hdiag := order1_alpha_add_mul_gamma_add hβ hε
  have hag00 : order1Alpha0 β ε * order1Gamma0 β ε = -(order1Alpha1 β ε * order1Gamma1) := by
    linarith
  have hag10 : order1Alpha1 β ε * order1Gamma0 β ε = 1 - order1Alpha0 β ε * order1Gamma1 := by
    linarith
  have hv0 : ∀ (a b : ℝ), (![a, b] : Fin (1 * 2) → ℝ) 0 = a := fun _ _ ↦ rfl
  have hv1 : ∀ (a b : ℝ), (![a, b] : Fin (1 * 2) → ℝ) 1 = b := fun _ _ ↦ rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    (cases hx0 : x 0 <;> cases hxs : x s <;>
      simp only [hx0, hxs, Bool.false_eq_true, ↓reduceIte, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, order1StepX, order1StepB, hv0, hv1, mul_zero, zero_mul,
        add_zero, zero_add] at hbal ⊢ <;>
      (try rw [hag00]) <;> (try rw [hag10]) <;> (try rw [hdiag]) <;> rw [hbal] <;>
      ring)

/-- Closed-form logits of `order1Witness β ε` when `x (t - 1) = false` (`appendix.tex:289-359`,
specifically `appendix.tex:289-324` and `appendix.tex:360-364`). -/
theorem order1Witness_logit_eq_false {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {x : ℕ → Bool} {t : ℕ} (ht : 1 ≤ t) (hxt : x (t - 1) = false) :
    let xFin : Fin t → Bool := fun i ↦ x i.1
    mambaZeroLogit (order1Witness β ε) x t =
      ![(transitionCount 1 t xFin (fun _ ↦ false) false : ℝ) + β,
        (transitionCount 1 t xFin (fun _ ↦ false) true : ℝ) + β +
          if x 0 then 0 else β * ε] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hxs : x s = false := by simpa only [Nat.add_sub_cancel] using hxt
  have hst := order1Witness_state_eq hβ hε x (s + 1) (by omega)
  simp only [Nat.add_sub_cancel, hxs, Bool.false_eq_true, ↓reduceIte] at hst
  rw [mambaZeroLogit_succ, mambaZeroOutput_succ, hst, order1Witness_c_eq hβ hε, hxs]
  have hwO : (order1Witness β ε).wO = 1 := by rfl
  have hwL : (order1Witness β ε).wL = 1 := by rfl
  have hemb :
      mambaTokenEmb (order1Witness β ε).emb0 (order1Witness β ε).emb1 x s = order1Emb0 β ε :=
    mambaTokenEmb_false _ _ hxs
  rw [hemb, hwO, hwL, Matrix.one_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;>
    (cases x 0 <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, order1Emb0,
        order1Alpha0_def, order1Alpha1_def, order1Gamma1_def, Bool.false_eq_true, ↓reduceIte,
        mul_one, mul_zero, add_zero] <;>
      ring)

/-- Closed-form logits of `order1Witness β ε` when `x (t - 1) = true` (`appendix.tex:289-359`,
specifically `appendix.tex:325-359` and `appendix.tex:360-364`). -/
theorem order1Witness_logit_eq_true {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {x : ℕ → Bool} {t : ℕ} (ht : 1 ≤ t) (hxt : x (t - 1) = true) :
    let xFin : Fin t → Bool := fun i ↦ x i.1
    mambaZeroLogit (order1Witness β ε) x t =
      ![(transitionCount 1 t xFin (fun _ ↦ true) false : ℝ) + β +
          if x 0 then β * ε else 0,
        (transitionCount 1 t xFin (fun _ ↦ true) true : ℝ) + β] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hxs : x s = true := by simpa only [Nat.add_sub_cancel] using hxt
  have hst := order1Witness_state_eq hβ hε x (s + 1) (by omega)
  simp only [Nat.add_sub_cancel, hxs, ↓reduceIte] at hst
  rw [mambaZeroLogit_succ, mambaZeroOutput_succ, hst, order1Witness_c_eq hβ hε, hxs]
  have hwO : (order1Witness β ε).wO = 1 := by rfl
  have hwL : (order1Witness β ε).wL = 1 := by rfl
  have hemb :
      mambaTokenEmb (order1Witness β ε).emb0 (order1Witness β ε).emb1 x s = order1Emb1 β ε :=
    mambaTokenEmb_true _ _ hxs
  rw [hemb, hwO, hwL, Matrix.one_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;>
    (cases x 0 <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, order1Emb1,
        order1Alpha0_def, order1Alpha1_def, order1Gamma1_def, Bool.false_eq_true, ↓reduceIte,
        mul_one, mul_zero, zero_add] <;>
      ring)

/-- Strict positivity of both logits of `order1Witness β ε` for all `x` and `t ≥ 1`. -/
theorem order1Witness_logit_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x : ℕ → Bool) {t : ℕ} (ht : 1 ≤ t) (i : Fin 2) :
    0 < mambaZeroLogit (order1Witness β ε) x t i := by
  cases hxt : x (t - 1)
  · rw [order1Witness_logit_eq_false hβ hε ht hxt]
    fin_cases i <;> [skip; cases x 0] <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
        ↓reduceIte] <;> positivity
  · rw [order1Witness_logit_eq_true hβ hε ht hxt]
    fin_cases i <;> [cases x 0; skip] <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
        ↓reduceIte] <;> positivity

/-- Exact predicted probabilities of `order1Witness β ε` when `x (t - 1) = false`
(`appendix.tex:365-373`, specifically `appendix.tex:366-368`). -/
theorem order1Witness_prob_eq_false {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {x : ℕ → Bool} {t : ℕ} (ht : 1 ≤ t) (hxt : x (t - 1) = false) (b : Bool) :
    let xFin : Fin t → Bool := fun i ↦ x i.1
    let n00 : ℝ := transitionCount 1 t xFin (fun _ ↦ false) false
    let n01 : ℝ := transitionCount 1 t xFin (fun _ ↦ false) true
    let δ : ℝ := if x 0 then 0 else β * ε
    mambaZeroProb (order1Witness β ε) x t b =
      (if b then n01 + β + δ else n00 + β) / (n00 + n01 + 2 * β + δ) := by
  have hpos := order1Witness_logit_pos hβ hε x ht
  rw [mambaZeroProb_def, abs_of_pos (hpos 0), abs_of_pos (hpos 1),
    order1Witness_logit_eq_false hβ hε ht hxt]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

/-- Exact predicted probabilities of `order1Witness β ε` when `x (t - 1) = true`
(`appendix.tex:365-373`, specifically `appendix.tex:370-372`). -/
theorem order1Witness_prob_eq_true {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {x : ℕ → Bool} {t : ℕ} (ht : 1 ≤ t) (hxt : x (t - 1) = true) (b : Bool) :
    let xFin : Fin t → Bool := fun i ↦ x i.1
    let n10 : ℝ := transitionCount 1 t xFin (fun _ ↦ true) false
    let n11 : ℝ := transitionCount 1 t xFin (fun _ ↦ true) true
    let δ : ℝ := if x 0 then β * ε else 0
    mambaZeroProb (order1Witness β ε) x t b =
      (if b then n11 + β else n10 + β + δ) / (n10 + n11 + 2 * β + δ) := by
  have hpos := order1Witness_logit_pos hβ hε x ht
  rw [mambaZeroProb_def, abs_of_pos (hpos 0), abs_of_pos (hpos 1),
    order1Witness_logit_eq_true hβ hε ht hxt]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

/-! ### KL divergence bound and Theorem `thm:binary` -/

private lemma discreteKLDiv_laplace_perturb_le {a b δ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (hε : 0 < ε) (hle : δ ≤ (a + b) * ε) :
    InformationTheory.discreteKLDiv
      (fun u : Bool ↦ if u then b / (a + b) else a / (a + b))
      (fun u : Bool ↦ if u then (b + δ) / (a + b + δ) else a / (a + b + δ)) ≤ ε := by
  rw [InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hab : 0 < a + b := add_pos ha hb
  have habδ : 0 < a + b + δ := by linarith
  have hterm_b :
      b / (a + b) * Real.log ((b / (a + b)) / ((b + δ) / (a + b + δ))) ≤ 0 := by
    have hpos : 0 < (b / (a + b)) / ((b + δ) / (a + b + δ)) := by positivity
    have hle1 : (b / (a + b)) / ((b + δ) / (a + b + δ)) ≤ 1 := by
      rw [div_le_one (div_pos (by positivity) habδ), div_le_div_iff₀ hab habδ]
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos hpos.le hle1)
  have hterm_a :
      a / (a + b) * Real.log ((a / (a + b)) / (a / (a + b + δ))) ≤ ε := by
    have hratio : (a / (a + b)) / (a / (a + b + δ)) = 1 + δ / (a + b) := by field_simp
    have hlog : Real.log (1 + δ / (a + b)) ≤ δ / (a + b) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + δ / (a + b) by positivity)]
    have hδ_le : δ / (a + b) ≤ ε := (div_le_iff₀ hab).mpr (by linarith)
    have ha_le : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    rw [hratio]
    calc a / (a + b) * Real.log (1 + δ / (a + b))
        ≤ a / (a + b) * (δ / (a + b)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ a / (a + b) * ε := mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ha_le hε.le
      _ = ε := one_mul ε
  linarith

private lemma discreteKLDiv_laplace_perturb_symm_le {a b δ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (hε : 0 < ε) (hle : δ ≤ (a + b) * ε) :
    InformationTheory.discreteKLDiv
      (fun u : Bool ↦ if u then b / (a + b) else a / (a + b))
      (fun u : Bool ↦ if u then b / (a + b + δ) else (a + δ) / (a + b + δ)) ≤ ε := by
  have h := discreteKLDiv_laplace_perturb_le hb ha hδ hε (by linarith)
  rw [InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_bool] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  rw [add_comm b a] at h
  linarith

/-- Theorem `thm:binary` (`appendix.tex:158-164`, proof `appendix.tex:165-405`; also referenced
in `theory.tex:77-78`): for every `β > 0` and `0 < ε`, `order1Witness β ε` (of type
`MambaZeroParams 2 1 2 2`) satisfies `0 ≤ θ.aParam`, `w_C = 1` (`convC i ℓ = 0` at lag `1`),
strictly positive logits, and `KL ≤ ε` against the order-`1` add-`β` Laplacian estimator
uniformly over all sequences `x` and lengths `t ≥ 1`. -/
theorem mambaZero_represents_order1_laplacian (β : ℝ) (hβ : 0 < β)
    (ε : ℝ) (hε0 : 0 < ε) :
    ∃ θ : MambaZeroParams 2 1 2 2,
      0 ≤ θ.aParam ∧
      (∀ i ℓ : Fin 2, ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      ∀ (x : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t),
        (∀ i : Fin 2, 0 < mambaZeroLogit θ x t i) ∧
        InformationTheory.discreteKLDiv
          (laplacianProb 1 t ht β fun i : Fin t ↦ x i.1)
          (mambaZeroProb θ x t) ≤ ε := by
  refine ⟨order1Witness β ε, by rw [order1Witness_aParam], order1Witness_convC_one_eq_zero β ε,
    fun x t ht ↦ ⟨order1Witness_logit_pos hβ hε0 x ht, ?_⟩⟩
  set xFin : Fin t → Bool := fun i ↦ x i.1
  have hlast : lastContext 1 t ht xFin = fun _ ↦ x (t - 1) := by
    ext j; fin_cases j; rw [lastContext_apply]; rfl
  have hnn : ∀ u b, (0 : ℝ) ≤ (transitionCount 1 t xFin (fun _ ↦ u) b : ℝ) := fun _ _ ↦ by
    positivity
  cases hxt : x (t - 1)
  · set a : ℝ := (transitionCount 1 t xFin (fun _ ↦ false) false : ℝ) + β
    set b : ℝ := (transitionCount 1 t xFin (fun _ ↦ false) true : ℝ) + β
    set δ : ℝ := if x 0 then 0 else β * ε
    have hp : laplacianProb 1 t ht β xFin =
        fun u : Bool ↦ if u then b / (a + b) else a / (a + b) := by
      funext u; rw [laplacianProb_def, hlast, hxt, contextCount_def]; push_cast
      cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, a, b] <;> congr 1 <;> ring
    have hq : mambaZeroProb (order1Witness β ε) x t =
        fun u : Bool ↦ if u then (b + δ) / (a + b + δ) else a / (a + b + δ) := by
      funext u; rw [order1Witness_prob_eq_false hβ hε0 ht hxt u]
      cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, a, b, δ] <;> congr 1 <;> ring
    rw [hp, hq]
    refine discreteKLDiv_laplace_perturb_le (by positivity) (by positivity)
      (by cases x 0 <;> positivity) hε0 ?_
    cases hx0 : x 0 <;> simp only [δ, hx0, Bool.false_eq_true, ↓reduceIte]
    · nlinarith [hnn false false, hnn false true]
    · positivity
  · set a : ℝ := (transitionCount 1 t xFin (fun _ ↦ true) false : ℝ) + β
    set b : ℝ := (transitionCount 1 t xFin (fun _ ↦ true) true : ℝ) + β
    set δ : ℝ := if x 0 then β * ε else 0
    have hp : laplacianProb 1 t ht β xFin =
        fun u : Bool ↦ if u then b / (a + b) else a / (a + b) := by
      funext u; rw [laplacianProb_def, hlast, hxt, contextCount_def]; push_cast
      cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, a, b] <;> congr 1 <;> ring
    have hq : mambaZeroProb (order1Witness β ε) x t =
        fun u : Bool ↦ if u then b / (a + b + δ) else (a + δ) / (a + b + δ) := by
      funext u; rw [order1Witness_prob_eq_true hβ hε0 ht hxt u]
      cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, a, b, δ] <;> congr 1 <;> ring
    rw [hp, hq]
    refine discreteKLDiv_laplace_perturb_symm_le (by positivity) (by positivity)
      (by cases x 0 <;> positivity) hε0 ?_
    cases hx0 : x 0 <;> simp only [δ, hx0, Bool.false_eq_true, ↓reduceIte]
    · positivity
    · nlinarith [hnn true false, hnn true true]

end Papers.arxiv_2502_10178
