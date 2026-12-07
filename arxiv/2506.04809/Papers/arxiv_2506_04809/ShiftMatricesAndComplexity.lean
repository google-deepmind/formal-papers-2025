module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04809.ShiftMatrices
public import Papers.arxiv_2506_04809.AdvancedTimeMatrix
public import Papers.arxiv_2506_04809.AzimuthalQuadrature
public import Papers.arxiv_2506_04809.StaticSolidAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Shift Matrices (Algorithms 5--6), Scatter, Complexity Bounds, and Test Cases

Formalizes Algorithms 5--6 (`Manuscript.tex:1091-1146`, Eqs. (19)-(20),
`Manuscript.tex:691-699`), Alg. 5's missing $w_i^{(\psi)}$ on $(C, S)$, multi-step
scatter polynomial exactness, Alg. 1--6 octahedral verification, omitted surface-prefactor
counterexamples, and Sec. 2.5--3 bounds/cases.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_04809

open Finset Matrix Quadrature
open scoped Polynomial Real

/-! ### Algorithms 5 and 6: Shift matrices and radiated field accumulation -/

/-- Shift matrix $\mathbf{S}$ acting on surface pressure $\boldsymbol{\sigma}_i$ (Alg. 5). -/
@[expose] def alg5ShiftS {nPsi nW NQ : ℕ} (W : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 : Fin nPsi → Fin NQ → ℝ) : Matrix (Fin nW) (Fin NQ) ℝ :=
  Matrix.of fun j col ↦ ∑ i : Fin nPsi, W j i * wPsi i * q0 i col
theorem alg5ShiftS_def {nPsi nW NQ : ℕ} (W : Matrix (Fin nW) (Fin nPsi) ℝ) (wPsi : Fin nPsi → ℝ)
    (q0 : Fin nPsi → Fin NQ → ℝ) :
    alg5ShiftS W wPsi q0 = Matrix.of fun j col ↦ ∑ i : Fin nPsi, W j i * wPsi i * q0 i col := rfl

/-- Shift matrix $\mathbf{S}_N$ acting on $\boldsymbol{\sigma}_i^{(n)}$ (Alg. 5). -/
@[expose] def alg5ShiftSN {nPsi nW NQ : ℕ} (V : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 : Fin nPsi → Fin NQ → ℝ) : Matrix (Fin nW) (Fin NQ) ℝ :=
  Matrix.of fun j col ↦ ∑ i : Fin nPsi, V j i * wPsi i * q0 i col
theorem alg5ShiftSN_def {nPsi nW NQ : ℕ} (V : Matrix (Fin nW) (Fin nPsi) ℝ) (wPsi : Fin nPsi → ℝ)
    (q0 : Fin nPsi → Fin NQ → ℝ) :
    alg5ShiftSN V wPsi q0 = Matrix.of fun j col ↦ ∑ i : Fin nPsi, V j i * wPsi i * q0 i col := rfl

/-- Printed $\overline{\mathbf{S}}$ (Alg. 5, lines 1116--1117), omitting $w_i^{(\psi)}$ on
$(C, S)$. -/
@[expose] def paperAlg5ShiftSBar {nPsi nW NQ : ℕ} (WBar0 WBarC WBarS : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) : Matrix (Fin nW) (Fin NQ) ℝ :=
  Matrix.of fun j col ↦ ∑ i : Fin nPsi,
    (wPsi i * WBar0 j i * q0 i col + WBarC j i * qC i col + WBarS j i * qS i col)
theorem paperAlg5ShiftSBar_def {nPsi nW NQ : ℕ} (WBar0 WBarC WBarS : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) :
    paperAlg5ShiftSBar WBar0 WBarC WBarS wPsi q0 qC qS = Matrix.of fun j col ↦ ∑ i : Fin nPsi,
      (wPsi i * WBar0 j i * q0 i col + WBarC j i * qC i col + WBarS j i * qS i col) := rfl

/-- Printed $\overline{\mathbf{S}}_N$ (Alg. 5, lines 1119--1120), omitting $w_i^{(\psi)}$ on
$(C, S)$. -/
@[expose] def paperAlg5ShiftSBarN {nPsi nW NQ : ℕ}
    (VBar0 VBarC VBarS : Matrix (Fin nW) (Fin nPsi) ℝ) (wPsi : Fin nPsi → ℝ)
    (q0 qC qS : Fin nPsi → Fin NQ → ℝ) : Matrix (Fin nW) (Fin NQ) ℝ :=
  paperAlg5ShiftSBar VBar0 VBarC VBarS wPsi q0 qC qS
theorem paperAlg5ShiftSBarN_def {nPsi nW NQ : ℕ} (VBar0 VBarC VBarS : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) :
    paperAlg5ShiftSBarN VBar0 VBarC VBarS wPsi q0 qC qS = Matrix.of fun j col ↦ ∑ i : Fin nPsi,
      (wPsi i * VBar0 j i * q0 i col + VBarC j i * qC i col + VBarS j i * qS i col) := rfl

/-- Repaired $\overline{\mathbf{S}}$ with uniform $w_i^{(\psi)}$ on all three terms. -/
@[expose] def alg5ShiftSBar {nPsi nW NQ : ℕ} (WBar0 WBarC WBarS : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) : Matrix (Fin nW) (Fin NQ) ℝ :=
  Matrix.of fun j col ↦ ∑ i : Fin nPsi,
    wPsi i * (WBar0 j i * q0 i col + WBarC j i * qC i col + WBarS j i * qS i col)
theorem alg5ShiftSBar_def {nPsi nW NQ : ℕ} (WBar0 WBarC WBarS : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) :
    alg5ShiftSBar WBar0 WBarC WBarS wPsi q0 qC qS = Matrix.of fun j col ↦ ∑ i : Fin nPsi,
      wPsi i * (WBar0 j i * q0 i col + WBarC j i * qC i col + WBarS j i * qS i col) := rfl

/-- Repaired $\overline{\mathbf{S}}_N$ with uniform $w_i^{(\psi)}$ on all three terms. -/
@[expose] def alg5ShiftSBarN {nPsi nW NQ : ℕ} (VBar0 VBarC VBarS : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) : Matrix (Fin nW) (Fin NQ) ℝ :=
  alg5ShiftSBar VBar0 VBarC VBarS wPsi q0 qC qS
theorem alg5ShiftSBarN_def {nPsi nW NQ : ℕ} (VBar0 VBarC VBarS : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) :
    alg5ShiftSBarN VBar0 VBarC VBarS wPsi q0 qC qS = Matrix.of fun j col ↦ ∑ i : Fin nPsi,
      wPsi i * (VBar0 j i * q0 i col + VBarC j i * qC i col + VBarS j i * qS i col) := rfl

/-- Counterexample to Algorithm 5 (lines 1116--1120): when `wPsi 0 ≠ 1` and `(C, S)` is nonzero,
`paperAlg5ShiftSBar` disagrees with `alg5ShiftSBar`. For `M = 0`, `wPsi 0 = π ≠ 1`. -/
theorem errata_alg5_missing_wPsi_counterexample {nW NQ : ℕ}
    (WBar0 WBarC WBarS : Matrix (Fin nW) (Fin 1) ℝ) (wPsi : Fin 1 → ℝ)
    (q0 qC qS : Fin 1 → Fin NQ → ℝ) (j : Fin nW) (col : Fin NQ) (hw : wPsi 0 ≠ 1)
    (hcs : WBarC j 0 * qC 0 col + WBarS j 0 * qS 0 col ≠ 0) :
    paperAlg5ShiftSBar WBar0 WBarC WBarS wPsi q0 qC qS j col ≠
      alg5ShiftSBar WBar0 WBarC WBarS wPsi q0 qC qS j col ∧
    gaussLegendrePsiWeight 0 0 = Real.pi ∧ gaussLegendrePsiWeight 0 0 ≠ 1 := by
  have hwpi : gaussLegendrePsiWeight 0 0 = Real.pi := by
    rw [gaussLegendrePsiWeight_def, Quadrature.gaussLegendreUnitRule_zero_weights_zero, mul_one]
  refine ⟨fun heq ↦ ?_, hwpi, by rw [hwpi]; linarith [Real.two_le_pi]⟩
  have hdiff : (1 - wPsi 0) * (WBarC j 0 * qC 0 col + WBarS j 0 * qS 0 col) = 0 := by
    have := sub_eq_zero.mpr heq; simp only [paperAlg5ShiftSBar_def, alg5ShiftSBar_def,
      Matrix.of_apply, Fin.sum_univ_one] at this; linarith
  rcases mul_eq_zero.mp hdiff with h | h <;> [exact hw (sub_eq_zero.mp h).symm; exact hcs h]

/-- Single time-step increment $\mathbf{S}\boldsymbol{\sigma} +
\mathbf{S}_N\boldsymbol{\sigma}^{(n)}$ (Eqs. (19)-(20), `Manuscript.tex:691-699`, Algorithm 6). -/
@[expose] def alg6StepIncrement {nW NQ : ℕ} (S SN : Matrix (Fin nW) (Fin NQ) ℝ)
    (σ σN : Fin NQ → ℝ) : Fin nW → ℝ := S.mulVec σ + SN.mulVec σN
theorem alg6StepIncrement_def {nW NQ : ℕ} (S SN : Matrix (Fin nW) (Fin NQ) ℝ)
    (σ σN : Fin NQ → ℝ) : alg6StepIncrement S SN σ σN = S.mulVec σ + SN.mulVec σN := rfl

/-- Single-step equivalence: Algorithm 6 pressure increment vs. quadrature sum over $\psi_i$. -/
theorem alg5_alg6_step_eq_quadrature {nPsi nW NQ : ℕ} (W V : Matrix (Fin nW) (Fin nPsi) ℝ)
    (wPsi : Fin nPsi → ℝ) (q0 : Fin nPsi → Fin NQ → ℝ) (σ σN : Fin NQ → ℝ) (j : Fin nW) :
    alg6StepIncrement (alg5ShiftS W wPsi q0) (alg5ShiftSN V wPsi q0) σ σN j =
      ∑ i : Fin nPsi, wPsi i * (W j i * dotProduct (q0 i) σ + V j i * dotProduct (q0 i) σN) := by
  simp only [alg6StepIncrement_def, alg5ShiftS_def, alg5ShiftSN_def, Pi.add_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Single-step equivalence: Algorithm 6 normal-derivative increment vs. quadrature sum. -/
theorem alg5_alg6_normal_step_eq_quadrature {nPsi nW NQ : ℕ}
    (WBar0 WBarC WBarS VBar0 VBarC VBarS : Matrix (Fin nW) (Fin nPsi) ℝ) (wPsi : Fin nPsi → ℝ)
    (q0 qC qS : Fin nPsi → Fin NQ → ℝ) (σ σN : Fin NQ → ℝ) (j : Fin nW) :
    alg6StepIncrement (alg5ShiftSBar WBar0 WBarC WBarS wPsi q0 qC qS)
        (alg5ShiftSBarN VBar0 VBarC VBarS wPsi q0 qC qS) σ σN j =
      ∑ i : Fin nPsi, wPsi i *
        ((WBar0 j i * dotProduct (q0 i) σ + WBarC j i * dotProduct (qC i) σ +
            WBarS j i * dotProduct (qS i) σ) +
          (VBar0 j i * dotProduct (q0 i) σN + VBarC j i * dotProduct (qC i) σN +
            VBarS j i * dotProduct (qS i) σN)) := by
  simp only [alg6StepIncrement_def, alg5ShiftSBar_def, alg5ShiftSBarN_def, Pi.add_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multi-step Algorithm 6 pressure time-marching accumulation `p(m)`. -/
@[expose] def alg6PressureScatter {nW NQ nt nOut : ℕ} (S SN : Matrix (Fin nW) (Fin NQ) ℝ)
    (nMin : ℕ) (σ σN : Fin nt → Fin NQ → ℝ) (m : Fin nOut) : ℝ :=
  ∑ i : Fin nt, ∑ j : Fin nW,
    if i.1 + nMin + j.1 = m.1 then alg6StepIncrement S SN (σ i) (σN i) j else 0
theorem alg6PressureScatter_def {nW NQ nt nOut : ℕ} (S SN : Matrix (Fin nW) (Fin NQ) ℝ)
    (nMin : ℕ) (σ σN : Fin nt → Fin NQ → ℝ) (m : Fin nOut) :
    alg6PressureScatter S SN nMin σ σN m = ∑ i : Fin nt, ∑ j : Fin nW,
      if i.1 + nMin + j.1 = m.1 then alg6StepIncrement S SN (σ i) (σN i) j else 0 := rfl

/-- Multi-step Algorithm 6 normal-derivative time-marching accumulation `dp/dn(m)`. -/
@[expose] def alg6NormalScatter {nW NQ nt nOut : ℕ} (SBar SBarN : Matrix (Fin nW) (Fin NQ) ℝ)
    (nMin : ℕ) (σ σN : Fin nt → Fin NQ → ℝ) (m : Fin nOut) : ℝ :=
  alg6PressureScatter SBar SBarN nMin σ σN m
theorem alg6NormalScatter_def {nW NQ nt nOut : ℕ} (SBar SBarN : Matrix (Fin nW) (Fin NQ) ℝ)
    (nMin : ℕ) (σ σN : Fin nt → Fin NQ → ℝ) (m : Fin nOut) :
    alg6NormalScatter SBar SBarN nMin σ σN m = alg6PressureScatter SBar SBarN nMin σ σN m := rfl

private theorem sum_ite_sum_w {nt nW nPsi : ℕ} (nMin mVal : ℕ) (wPsi : Fin nPsi → ℝ)
    (F : Fin nPsi → Fin nt → Fin nW → ℝ) :
    (∑ i : Fin nt, ∑ j : Fin nW,
      if i.1 + nMin + j.1 = mVal then ∑ s : Fin nPsi, wPsi s * F s i j else 0) =
      ∑ s : Fin nPsi, wPsi s *
        ∑ i : Fin nt, ∑ j : Fin nW, if i.1 + nMin + j.1 = mVal then F s i j else 0 := by
  have h : ∀ i j, (if i.1 + nMin + j.1 = mVal then ∑ s, wPsi s * F s i j else 0) =
      ∑ s, wPsi s * (if i.1 + nMin + j.1 = mVal then F s i j else 0) := fun _ _ ↦ by
    split_ifs <;> simp
  simp_rw [h]; simp_rw [show ∀ i : Fin nt, (∑ j : Fin nW, ∑ s : Fin nPsi, wPsi s *
    if i.1 + nMin + j.1 = mVal then F s i j else 0) = ∑ s, ∑ j, _ from fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]

private theorem sum_ite_add {nt nW : ℕ} (nMin mVal : ℕ) (A B : Fin nt → Fin nW → ℝ) :
    (∑ i : Fin nt, ∑ j : Fin nW, if i.1 + nMin + j.1 = mVal then A i j + B i j else 0) =
      (∑ i : Fin nt, ∑ j : Fin nW, if i.1 + nMin + j.1 = mVal then A i j else 0) +
      (∑ i : Fin nt, ∑ j : Fin nW, if i.1 + nMin + j.1 = mVal then B i j else 0) := by
  have h : ∀ i j, (if i.1 + nMin + j.1 = mVal then A i j + B i j else 0) =
      (if i.1 + nMin + j.1 = mVal then A i j else 0) +
      (if i.1 + nMin + j.1 = mVal then B i j else 0) := fun _ _ ↦ by split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]

private theorem alg4_scatter_poly_linear {K nW nt nOut NQ : ℕ} {dt c R : ℝ}
    (hdt : dt ≠ 0) (hc : c ≠ 0) (nShift_s nMin : ℕ)
    (hShift : (nMin + nShift_s : ℤ) = delayStep dt c R) (m : Fin nOut)
    (hm_ge : ∀ k : Fin (K + 1), nMin + nShift_s + k.1 ≤ m.1)
    (hm_lt : ∀ k : Fin (K + 1), m.1 - (nMin + nShift_s + k.1) < nt)
    (hRow : ∀ k : Fin (K + 1), nShift_s + k.1 < nW) (Mcol : Fin nW → ℝ) (α β γ : ℝ)
    (hM : ∀ j : Fin nW, Mcol j = if nShift_s ≤ j.1 then if h2 : j.1 - nShift_s ≤ K then
      let k : Fin (K + 1) := ⟨j.1 - nShift_s, Nat.lt_succ_of_le h2⟩; let x := 1 - delayFrac dt c R
      α * lagrangeDeriv2Weights K dt x k + β * lagrangeDeriv1Weights K dt x k +
        γ * lagrangeInterpWeights K x k else 0 else 0)
    (qv : Fin NQ → ℝ) (P : Fin NQ → ℝ[X]) (hP : ∀ q, (P q).natDegree ≤ K) :
    (∑ i : Fin nt, ∑ j : Fin nW, if i.1 + nMin + j.1 = m.1 then
      Mcol j * dotProduct qv (fun q ↦ (P q).eval ((i.1 : ℝ) * dt)) else 0) =
      let τ := ((m.1 : ℝ) - (K : ℝ) + 1) * dt - R / c
      α * dotProduct qv (fun q ↦ (Polynomial.derivative^[2] (P q)).eval τ) +
        β * dotProduct qv (fun q ↦ (P q).derivative.eval τ) +
        γ * dotProduct qv (fun q ↦ (P q).eval τ) := by
  let x := 1 - delayFrac dt c R
  let S_idx := Finset.univ.image fun k : Fin (K + 1) ↦ (⟨nShift_s + k.1, hRow k⟩ : Fin nW)
  let A : ℝ[X] := Polynomial.C (((m.1 : ℝ) - nMin - nShift_s - K) * dt) +
    Polynomial.C dt * Polynomial.X
  have hA_deg : A.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (max_le
    (by rw [Polynomial.natDegree_C]; omega)
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hA_deriv : A.derivative = Polynomial.C dt := by simp [A]
  have hA_eval : A.eval x = ((m.1 : ℝ) - (K : ℝ) + 1) * dt - R / c := by
    have hShiftR : (nMin : ℝ) + (nShift_s : ℝ) = (delayStep dt c R : ℝ) := by exact_mod_cast hShift
    simp only [A, x, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [delay_decomp_eq (mul_ne_zero hc hdt) R, ← hShiftR]; ring
  have hLHS_q : (∑ i : Fin nt, ∑ j : Fin nW, if i.1 + nMin + j.1 = m.1 then
      Mcol j * dotProduct qv (fun q ↦ (P q).eval ((i.1 : ℝ) * dt)) else 0) =
      ∑ q : Fin NQ, qv q * ∑ j : Fin nW, ∑ i : Fin nt,
        if i.1 + nMin + j.1 = m.1 then Mcol j * (P q).eval ((i.1 : ℝ) * dt) else 0 := by
    have h := sum_ite_sum_w (nt := nt) nMin m.1 qv fun q i j ↦ Mcol j * (P q).eval ((i.1 : ℝ) * dt)
    simp_rw [show ∀ (j : Fin nW) (t : ℝ), ∑ q, qv q * (Mcol j * (P q).eval t) =
        Mcol j * dotProduct qv (fun q ↦ (P q).eval t) from fun _ _ ↦ by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at h
    rw [h]; exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ Finset.sum_comm
  have hRHS_q : α * dotProduct qv (fun q ↦ (Polynomial.derivative^[2] (P q)).eval (A.eval x)) +
      β * dotProduct qv (fun q ↦ (P q).derivative.eval (A.eval x)) +
      γ * dotProduct qv (fun q ↦ (P q).eval (A.eval x)) = ∑ q : Fin NQ, qv q *
      (α * (Polynomial.derivative^[2] (P q)).eval (A.eval x) +
        β * (P q).derivative.eval (A.eval x) + γ * (P q).eval (A.eval x)) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only; rw [hLHS_q, ← hA_eval, hRHS_q]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg (qv q * ·) ?_
  have hSub : (∑ j : Fin nW, ∑ i : Fin nt, if i.1 + nMin + j.1 = m.1 then
      Mcol j * (P q).eval ((i.1 : ℝ) * dt) else 0) =
      ∑ k : Fin (K + 1), (α * lagrangeDeriv2Weights K dt x k +
        β * lagrangeDeriv1Weights K dt x k + γ * lagrangeInterpWeights K x k) *
        ((P q).comp A).eval ((Fin.rev k : ℕ) : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S_idx)]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk2 : nShift_s + k.1 - nShift_s ≤ K := by omega
      have hMk : Mcol ⟨nShift_s + k.1, hRow k⟩ = α * lagrangeDeriv2Weights K dt x k +
          β * lagrangeDeriv1Weights K dt x k + γ * lagrangeInterpWeights K x k := by
        rw [hM]; simp only [Nat.le_add_right, hk2, ↓reduceIte, ↓reduceDIte]
        rw [show (⟨nShift_s + k.1 - nShift_s, Nat.lt_succ_of_le hk2⟩ : Fin (K + 1)) = k from
          Fin.ext (Nat.add_sub_cancel_left _ _)]
      let i₀ : Fin nt := ⟨m.1 - (nMin + nShift_s + k.1), hm_lt k⟩
      rw [Finset.sum_eq_single i₀]
      · have hi0 : i₀.1 + nMin + (nShift_s + k.1) = m.1 := by have := hm_ge k; simp only [i₀]; omega
        have hrev : ((Fin.rev k : ℕ) : ℝ) = (K : ℝ) - k.1 := by
          rw [show (Fin.rev k : ℕ) = K - k.1 by simp [Fin.val_rev], Nat.cast_sub (by omega)]
        have hsub : (i₀.1 : ℝ) = (m.1 : ℝ) - nMin - nShift_s - k.1 := by
          dsimp only [i₀]; rw [Nat.cast_sub (hm_ge k), Nat.cast_add, Nat.cast_add]; ring
        simp only [hi0, ↓reduceIte, hMk]; congr 1
        simp only [A, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, hrev, hsub]; congr 1; ring
      · intro i _ hne; rw [ite_eq_right_iff]; intro heq; exfalso; apply hne; apply Fin.ext
        dsimp only [i₀] at heq ⊢; have := hm_ge k; omega
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    · intro j _ hjS; refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun _ ↦ ?_
      have hMz : Mcol j = 0 := by
        rw [hM]; split_ifs with h1 h2
        · exact absurd (Finset.mem_image.mpr ⟨⟨j.1 - nShift_s, Nat.lt_succ_of_le h2⟩,
            Finset.mem_univ _, Fin.ext (Nat.add_sub_cancel' h1)⟩) hjS
        all_goals rfl
      rw [hMz, zero_mul]
  have hQdeg : ((P q).comp A).natDegree ≤ K :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (hP q) hA_deg).trans (by omega))
  have hd1 : ((P q).comp A).derivative.eval x = (P q).derivative.eval (A.eval x) * dt := by
    simp [Polynomial.derivative_comp, hA_deriv]; ring
  have hd2 : (Polynomial.derivative^[2] ((P q).comp A)).eval x =
      (Polynomial.derivative^[2] (P q)).eval (A.eval x) * dt ^ 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      Polynomial.derivative_comp, hA_deriv, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C]; ring
  rw [hSub]; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [lagrangeInterpWeights_poly_exact hQdeg x, lagrangeDeriv1Weights_poly_exact hQdeg dt x,
    lagrangeDeriv2Weights_poly_exact hQdeg dt x, Polynomial.eval_comp, hd1, hd2]
  field_simp [hdt]

/-- End-to-end polynomial quadrature exactness for `alg6PressureScatter` (Algorithms 4--6)
matching Eq. (14) (`Manuscript.tex:479-499`) at `τ = ((m - K + 1) * dt) - R / c`. -/
theorem alg6PressureScatter_eq_poly_quadrature {nPsi nW NQ nt nOut : ℕ}
    (K : ℕ) {dt c a ρ : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) (wPsi : Fin nPsi → ℝ) (q0 : Fin nPsi → Fin NQ → ℝ) (nMin : ℕ)
    (hShift : ∀ s : Fin nPsi, (nMin + nShift s : ℤ) = delayStep dt c (rotatedDist a ρ (ψ s)))
    (P Q : Fin NQ → ℝ[X]) (hP : ∀ q, (P q).natDegree ≤ K) (hQ : ∀ q, (Q q).natDegree ≤ K)
    (m : Fin nOut)
    (hm_ge : ∀ (s : Fin nPsi) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin nPsi) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin nPsi) (k : Fin (K + 1)), nShift s + k.1 < nW) :
    alg6PressureScatter (alg5ShiftS (alg4W (nW := nW) K dt c a ρ ψ nShift) wPsi q0)
        (alg5ShiftSN (alg4V (nW := nW) K dt c a ρ ψ nShift) wPsi q0) nMin
        (fun (i : Fin nt) q ↦ (P q).eval ((i.1 : ℝ) * dt))
        (fun (i : Fin nt) q ↦ (Q q).eval ((i.1 : ℝ) * dt)) m =
      ∑ s : Fin nPsi, wPsi s *
        (let R := rotatedDist a ρ (ψ s); let τ := ((m.1 : ℝ) - (K : ℝ) + 1) * dt - R / c
         let f₀ := geomFactorF0 a ρ (ψ s)
         f₀ / (R * c) * dotProduct (q0 s) (fun q ↦ (P q).derivative.eval τ) +
           f₀ / R ^ 2 * dotProduct (q0 s) (fun q ↦ (P q).eval τ) -
           dotProduct (q0 s) (fun q ↦ (Q q).eval τ) / R) := by
  rw [alg6PressureScatter_def]; simp only [alg5_alg6_step_eq_quadrature]; rw [sum_ite_sum_w]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (wPsi s * ·) ?_; rw [sum_ite_add]
  let R := rotatedDist a ρ (ψ s); let f₀ := geomFactorF0 a ρ (ψ s)
  let lin := @alg4_scatter_poly_linear K nW nt nOut NQ dt c R hdt hc (nShift s) nMin
    (hShift s) m (hm_ge s) (hm_lt s) (hRow s)
  rw [lin (fun j ↦ alg4W (nW := nW) K dt c a ρ ψ nShift j s) 0 (f₀ / (R * c)) (f₀ / R ^ 2)
    (fun j ↦ by rw [alg4W_def, Matrix.of_apply]; split_ifs <;> simp [div_eq_mul_inv, f₀, R]; ring)
    (q0 s) P hP,
    lin (fun j ↦ alg4V (nW := nW) K dt c a ρ ψ nShift j s) 0 0 (-R⁻¹)
    (fun j ↦ by rw [alg4V_def, Matrix.of_apply]; split_ifs <;> simp [div_eq_mul_inv, R]; ring)
    (q0 s) Q hQ]; dsimp only [f₀, R]; ring

/-- End-to-end polynomial quadrature exactness for `alg6NormalScatter` (repaired Algorithms 4--6)
matching all seven terms of Eq. (15) (`Manuscript.tex:501-563`) at
`τ = ((m - K + 1) * dt) - R / c`. -/
theorem alg6NormalScatter_eq_poly_quadrature {nPsi nW NQ nt nOut : ℕ}
    (K : ℕ) {dt c a ρ nx ny nz : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) (wPsi : Fin nPsi → ℝ) (q0 qC qS : Fin nPsi → Fin NQ → ℝ) (nMin : ℕ)
    (hShift : ∀ s : Fin nPsi, (nMin + nShift s : ℤ) = delayStep dt c (rotatedDist a ρ (ψ s)))
    (P Q : Fin NQ → ℝ[X]) (hP : ∀ q, (P q).natDegree ≤ K) (hQ : ∀ q, (Q q).natDegree ≤ K)
    (m : Fin nOut)
    (hm_ge : ∀ (s : Fin nPsi) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin nPsi) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin nPsi) (k : Fin (K + 1)), nShift s + k.1 < nW) :
    alg6NormalScatter
        (alg5ShiftSBar (repairedAlg4WBar0 (nW := nW) K dt c a ρ nz ψ nShift)
          (repairedAlg4WBarC (nW := nW) K dt c a ρ nx ψ nShift)
          (repairedAlg4WBarS (nW := nW) K dt c a ρ ny ψ nShift) wPsi q0 qC qS)
        (alg5ShiftSBarN (repairedAlg4VBar0 (nW := nW) K dt c a ρ nz ψ nShift)
          (repairedAlg4VBarC (nW := nW) K dt c a ρ nx ψ nShift)
          (repairedAlg4VBarS (nW := nW) K dt c a ρ ny ψ nShift) wPsi q0 qC qS) nMin
        (fun (i : Fin nt) q ↦ (P q).eval ((i.1 : ℝ) * dt))
        (fun (i : Fin nt) q ↦ (Q q).eval ((i.1 : ℝ) * dt)) m =
      ∑ s : Fin nPsi, wPsi s *
        (let R := rotatedDist a ρ (ψ s); let τ := ((m.1 : ℝ) - (K : ℝ) + 1) * dt - R / c
         let f₀ := geomFactorF0 a ρ (ψ s); let f₁ := geomFactorF1 a ρ nx (ψ s)
         let f₂ := geomFactorF2 a ρ ny (ψ s); let f₃ := geomFactorF3 a ρ nz (ψ s)
         let d2Plin := f₁ * dotProduct (qC s) (fun q ↦ (Polynomial.derivative^[2] (P q)).eval τ) +
           f₂ * dotProduct (qS s) (fun q ↦ (Polynomial.derivative^[2] (P q)).eval τ) +
           f₃ * dotProduct (q0 s) (fun q ↦ (Polynomial.derivative^[2] (P q)).eval τ)
         let dPlin := f₁ * dotProduct (qC s) (fun q ↦ (P q).derivative.eval τ) +
           f₂ * dotProduct (qS s) (fun q ↦ (P q).derivative.eval τ) +
           f₃ * dotProduct (q0 s) (fun q ↦ (P q).derivative.eval τ)
         let Plin := f₁ * dotProduct (qC s) (fun q ↦ (P q).eval τ) +
           f₂ * dotProduct (qS s) (fun q ↦ (P q).eval τ) +
           f₃ * dotProduct (q0 s) (fun q ↦ (P q).eval τ)
         let dPn := nx * Real.sin (ψ s) * dotProduct (qC s) (fun q ↦ (P q).derivative.eval τ) +
           ny * Real.sin (ψ s) * dotProduct (qS s) (fun q ↦ (P q).derivative.eval τ) +
           nz * Real.cos (ψ s) * dotProduct (q0 s) (fun q ↦ (P q).derivative.eval τ)
         let Pn := nx * Real.sin (ψ s) * dotProduct (qC s) (fun q ↦ (P q).eval τ) +
           ny * Real.sin (ψ s) * dotProduct (qS s) (fun q ↦ (P q).eval τ) +
           nz * Real.cos (ψ s) * dotProduct (q0 s) (fun q ↦ (P q).eval τ)
         let dNlin := f₁ * dotProduct (qC s) (fun q ↦ (Q q).derivative.eval τ) +
           f₂ * dotProduct (qS s) (fun q ↦ (Q q).derivative.eval τ) +
           f₃ * dotProduct (q0 s) (fun q ↦ (Q q).derivative.eval τ)
         let Nlin := f₁ * dotProduct (qC s) (fun q ↦ (Q q).eval τ) +
           f₂ * dotProduct (qS s) (fun q ↦ (Q q).eval τ) +
           f₃ * dotProduct (q0 s) (fun q ↦ (Q q).eval τ)
         f₀ / (R * c ^ 2) * d2Plin + 1 / (R ^ 2 * c) * dPn + 3 * f₀ / (R ^ 2 * c) * dPlin +
           1 / R ^ 3 * Pn + 3 * f₀ / R ^ 3 * Plin - 1 / (R * c) * dNlin -
           1 / R ^ 2 * Nlin) := by
  rw [alg6NormalScatter_def, alg6PressureScatter_def]
  simp only [alg5_alg6_normal_step_eq_quadrature]; rw [sum_ite_sum_w]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (wPsi s * ·) ?_; simp_rw [sum_ite_add]
  let R := rotatedDist a ρ (ψ s); let c₀ := geomFactorF0 a ρ (ψ s)
  let c₁ := geomFactorF1 a ρ nx (ψ s); let c₂ := geomFactorF2 a ρ ny (ψ s)
  let c₃ := geomFactorF3 a ρ nz (ψ s)
  let lin := @alg4_scatter_poly_linear K nW nt nOut NQ dt c R hdt hc (nShift s) nMin
    (hShift s) m (hm_ge s) (hm_lt s) (hRow s)
  rw [lin (fun j ↦ repairedAlg4WBar0 (nW := nW) K dt c a ρ nz ψ nShift j s) (c₀ * c₃ / (R * c ^ 2))
      ((nz * Real.cos (ψ s) + 3 * c₀ * c₃) / (R ^ 2 * c))
      ((nz * Real.cos (ψ s) + 3 * c₀ * c₃) / R ^ 3) (fun j ↦ by
        rw [repairedAlg4WBar0_def, Matrix.of_apply]
        split_ifs <;> simp [div_eq_mul_inv, c₀, c₃, R]; ring) (q0 s) P hP,
    lin (fun j ↦ repairedAlg4WBarC (nW := nW) K dt c a ρ nx ψ nShift j s) (c₀ * c₁ / (R * c ^ 2))
      ((nx * Real.sin (ψ s) + 3 * c₀ * c₁) / (R ^ 2 * c))
      ((nx * Real.sin (ψ s) + 3 * c₀ * c₁) / R ^ 3) (fun j ↦ by
        rw [repairedAlg4WBarC_def, Matrix.of_apply]
        split_ifs <;> simp [div_eq_mul_inv, c₀, c₁, R]; ring) (qC s) P hP,
    lin (fun j ↦ repairedAlg4WBarS (nW := nW) K dt c a ρ ny ψ nShift j s) (c₀ * c₂ / (R * c ^ 2))
      ((ny * Real.sin (ψ s) + 3 * c₀ * c₂) / (R ^ 2 * c))
      ((ny * Real.sin (ψ s) + 3 * c₀ * c₂) / R ^ 3) (fun j ↦ by
        rw [repairedAlg4WBarS_def, Matrix.of_apply]
        split_ifs <;> simp [div_eq_mul_inv, c₀, c₂, R]; ring) (qS s) P hP,
    lin (fun j ↦ repairedAlg4VBar0 (nW := nW) K dt c a ρ nz ψ nShift j s) 0 (-(c₃ / (R * c)))
      (-(c₃ / R ^ 2)) (fun j ↦ by
        rw [repairedAlg4VBar0_def, Matrix.of_apply]
        split_ifs <;> simp [div_eq_mul_inv, c₃, R]; ring) (q0 s) Q hQ,
    lin (fun j ↦ repairedAlg4VBarC (nW := nW) K dt c a ρ nx ψ nShift j s) 0 (-(c₁ / (R * c)))
      (-(c₁ / R ^ 2)) (fun j ↦ by
        rw [repairedAlg4VBarC_def, Matrix.of_apply]
        split_ifs <;> simp [div_eq_mul_inv, c₁, R]; ring) (qC s) Q hQ,
    lin (fun j ↦ repairedAlg4VBarS (nW := nW) K dt c a ρ ny ψ nShift j s) 0 (-(c₂ / (R * c)))
      (-(c₂ / R ^ 2)) (fun j ↦ by
        rw [repairedAlg4VBarS_def, Matrix.of_apply]
        split_ifs <;> simp [div_eq_mul_inv, c₂, R]; ring) (qS s) Q hQ]
  dsimp only [c₀, c₁, c₂, c₃, R]; ring

private theorem dotProduct_octahedral_trapz0_one (ψ : ℝ) :
    dotProduct (azimuthalTrapzVec0 1 6 3 octahedralLebedevWeights octahedralLebedevTheta
      octahedralLebedevPhi 0 0 ψ) (fun _ ↦ (1 : ℝ)) = 2 * Real.pi := by
  let aC : ℕ → ℕ → ℝ := fun n m ↦ if n = 0 ∧ m = 0 then Real.sqrt 2 else 0
  have hcos0 : ∀ t s : ℝ, carleyHarmonicCos 0 0 t s = (Real.sqrt 2)⁻¹ := fun _ _ ↦ by
    rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Real.assocLegendreUnsigned_natCast]
    simp [Nat.factorial, one_div, Real.sqrt_inv]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hex := (dotProduct_azimuthalTrapzVec_octahedral_exact 3 (by norm_num) 0 0 ψ aC 0).1
  simp only [Pi.zero_apply] at hex
  simp_rw [show ∀ t s : ℝ, (∑ n ∈ Finset.range 2, ∑ m ∈ Finset.range (n + 1),
    (aC n m * carleyHarmonicCos n m t s + 0 * carleyHarmonicSin n m t s)) = 1 from
    fun _ _ ↦ by simp [aC, Finset.sum_range_succ, hcos0, hs2]] at hex
  rw [hex, azimuthalMoment0_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private theorem static_unit_origin_scatter_eval {dt a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hdt_eq : dt = 2 * a / c) (ψ wPsi : Fin 1 → ℝ) :
    let q0 : Fin 1 → Fin 6 → ℝ := fun s ↦ azimuthalTrapzVec0 1 6 3 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi 0 0 (ψ s)
    let S := alg5ShiftS (alg4W (nW := 1) 0 dt c a 0 ψ (fun _ ↦ 0)) wPsi q0
    let SN := alg5ShiftSN (alg4V (nW := 1) 0 dt c a 0 ψ (fun _ ↦ 0)) wPsi q0
    alg6PressureScatter S SN 0 (fun (_ : Fin 1) (_ : Fin 6) ↦ (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 6) ↦ (0 : ℝ)) (0 : Fin 1) = -(2 * Real.pi * wPsi 0 / a ^ 2) := by
  extract_lets q0 S SN; have hdt : dt ≠ 0 := by rw [hdt_eq]; positivity
  have hR : ∀ s, rotatedDist a 0 (ψ s) = a := fun _ ↦ by simp [rotatedDist_def, Real.sqrt_sq ha.le]
  have hpoly := alg6PressureScatter_eq_poly_quadrature (nPsi := 1) (nW := 1) (NQ := 6) (nt := 1)
    (nOut := 1) 0 hdt hc.ne' ψ (fun _ ↦ 0) wPsi q0 0 (fun s ↦ by
      rw [delayStep_def, hR s, show a / (c * dt) = 1 / 2 by
        rw [hdt_eq]; field_simp [ha.ne', hc.ne']]
      norm_num) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ by simp) (fun _ ↦ by simp) (0 : Fin 1)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hf0 : geomFactorF0 a 0 (ψ 0) = -1 := by
    rw [geomFactorF0_def, hR 0]; simp; field_simp [ha.ne']
  simp only [Polynomial.eval_one, Polynomial.eval_zero, Polynomial.derivative_one, Fin.sum_univ_one]
    at hpoly
  rw [hpoly, hR 0, hf0, dotProduct_octahedral_trapz0_one (ψ 0)]
  simp only [dotProduct, mul_zero, Finset.sum_const_zero, zero_div, sub_zero, zero_add]; ring

/-- Full end-to-end Algorithms 1--6 octahedral verification for a static unit pressure field at the
origin: with `cos ψ`-weighted Gauss--Legendre quadrature (`M = 0`) and surface factor `a^2/(4π)`,
Algorithm 6 reproduces `kirchhoffSphereIntegral ... 0 t = -1`. -/
theorem alg4_to_alg6_octahedral_static_unit_origin {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    let dt : ℝ := 2 * a / c; let ψ : Fin 1 → ℝ := gaussLegendreCosPsiNode 0
    let wPsi : Fin 1 → ℝ := gaussLegendreCosPsiWeight 0
    let q0 : Fin 1 → Fin 6 → ℝ := fun s ↦ azimuthalTrapzVec0 1 6 3 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi 0 0 (ψ s)
    let nShift : Fin 1 → ℕ := fun _ ↦ 0
    let S := alg5ShiftS (alg4W (nW := 1) 0 dt c a 0 ψ nShift) wPsi q0
    let SN := alg5ShiftSN (alg4V (nW := 1) 0 dt c a 0 ψ nShift) wPsi q0
    let σ1 : Fin 1 → Fin 6 → ℝ := fun _ _ ↦ 1; let σ0 : Fin 1 → Fin 6 → ℝ := fun _ _ ↦ 0
    (a ^ 2 / (4 * Real.pi)) * alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) =
      kirchhoffSphereIntegral a c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 t ∧
    (a ^ 2 / (4 * Real.pi)) * alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) = -1 := by
  extract_lets dt ψ wPsi q0 nShift S SN σ1 σ0
  have hw0 : wPsi 0 = 2 := by rw [show wPsi 0 = gaussLegendreCosPsiWeight 0 0 from rfl,
    gaussLegendreCosPsiWeight_def, Quadrature.gaussLegendreUnitRule_zero_weights_zero, mul_one]
  have hS := static_unit_origin_scatter_eval ha hc rfl ψ wPsi
  change alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) = _ at hS
  have hval : (a ^ 2 / (4 * Real.pi)) * alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) = -1 := by
    rw [hS, hw0]; field_simp [ha.ne', Real.pi_ne_zero]; norm_num
  exact ⟨hval.trans (kirchhoffSphereIntegral_static_unit_interior ha (by simpa using ha) t).symm,
    hval⟩

/-- Full end-to-end Algorithms 1--6 octahedral verification for the normal derivative of a static
unit pressure field at the origin (`M = 0`, `K = 0`): reproduces
`kirchhoffNormalSphereIntegral ... 0 t = 0`. -/
theorem alg4_to_alg6_normal_octahedral_static_unit_origin {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (n : E3) (t : ℝ) :
    let dt : ℝ := 2 * a / c; let ψ : Fin 1 → ℝ := gaussLegendreCosPsiNode 0
    let wPsi : Fin 1 → ℝ := gaussLegendreCosPsiWeight 0
    let q0 : Fin 1 → Fin 6 → ℝ := fun s ↦ azimuthalTrapzVec0 1 6 3 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi 0 0 (ψ s)
    let qC : Fin 1 → Fin 6 → ℝ := fun s ↦ azimuthalTrapzVecC 1 6 3 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi 0 0 (ψ s)
    let qS : Fin 1 → Fin 6 → ℝ := fun s ↦ azimuthalTrapzVecS 1 6 3 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi 0 0 (ψ s)
    let nShift : Fin 1 → ℕ := fun _ ↦ 0
    let SBar := alg5ShiftSBar
      (repairedAlg4WBar0 (nW := 1) 0 dt c a 0 (n 2) ψ nShift)
      (repairedAlg4WBarC (nW := 1) 0 dt c a 0 (n 0) ψ nShift)
      (repairedAlg4WBarS (nW := 1) 0 dt c a 0 (n 1) ψ nShift) wPsi q0 qC qS
    let SBarN := alg5ShiftSBarN
      (repairedAlg4VBar0 (nW := 1) 0 dt c a 0 (n 2) ψ nShift)
      (repairedAlg4VBarC (nW := 1) 0 dt c a 0 (n 0) ψ nShift)
      (repairedAlg4VBarS (nW := 1) 0 dt c a 0 (n 1) ψ nShift) wPsi q0 qC qS
    let σ1 : Fin 1 → Fin 6 → ℝ := fun _ _ ↦ 1; let σ0 : Fin 1 → Fin 6 → ℝ := fun _ _ ↦ 0
    (a ^ 2 / (4 * Real.pi)) * alg6NormalScatter SBar SBarN 0 σ1 σ0 (0 : Fin 1) =
      kirchhoffNormalSphereIntegral a c (fun _ _ ↦ 1) 0 0 0 0 n 0 t ∧
    (a ^ 2 / (4 * Real.pi)) * alg6NormalScatter SBar SBarN 0 σ1 σ0 (0 : Fin 1) = 0 := by
  extract_lets dt ψ wPsi q0 qC qS nShift SBar SBarN σ1 σ0
  have hdt : dt ≠ 0 := by dsimp only [dt]; positivity
  have hR : ∀ s, rotatedDist a 0 (ψ s) = a := fun _ ↦ by
    simp [rotatedDist_def, Real.sqrt_sq ha.le]
  have hShift : ∀ s : Fin 1, (0 + nShift s : ℤ) = delayStep dt c (rotatedDist a 0 (ψ s)) :=
    fun s ↦ by
      rw [delayStep_def, hR s, show a / (c * dt) = 1 / 2 by
        dsimp only [dt]; field_simp [ha.ne', hc.ne']]
      simp [nShift]; norm_num
  have hpoly := alg6NormalScatter_eq_poly_quadrature (nPsi := 1) (nW := 1) (NQ := 6) (nt := 1)
    (nOut := 1) 0 (nx := n 0) (ny := n 1) (nz := n 2) hdt hc.ne' ψ nShift wPsi q0 qC qS 0 hShift
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ by simp) (fun _ ↦ by simp) (0 : Fin 1)
    (fun _ _ ↦ by simp [nShift]) (fun _ _ ↦ by simp [nShift]) (fun _ _ ↦ by simp [nShift])
  have hcos_psi0 : Real.cos (ψ 0) = 0 := by
    rw [show ψ 0 = gaussLegendreCosPsiNode 0 0 from rfl, cos_gaussLegendreCosPsiNode 0 0,
      Quadrature.gaussLegendreUnitRule_nodes 0, Quadrature.gaussLegendreUnitNodes_zero_zero]
    norm_num
  have hf3 : geomFactorF3 a 0 (n 2) (ψ 0) = 0 := by rw [geomFactorF3_def, hcos_psi0]; simp
  have hqCS : dotProduct (qC 0) (fun _ ↦ (1 : ℝ)) = 0 ∧
      dotProduct (qS 0) (fun _ ↦ (1 : ℝ)) = 0 := by
    let aC : ℕ → ℕ → ℝ := fun k m ↦ if k = 0 ∧ m = 0 then Real.sqrt 2 else 0
    have hcos0 : ∀ t s : ℝ, carleyHarmonicCos 0 0 t s = (Real.sqrt 2)⁻¹ := fun _ _ ↦ by
      rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Real.assocLegendreUnsigned_natCast]
      simp [Nat.factorial, one_div, Real.sqrt_inv]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hex := dotProduct_azimuthalTrapzVec_octahedral_exact 3 (by norm_num) 0 0 (ψ 0) aC 0
    simp only [Pi.zero_apply] at hex
    simp_rw [show ∀ t s : ℝ, (∑ k ∈ Finset.range 2, ∑ m ∈ Finset.range (k + 1),
      (aC k m * carleyHarmonicCos k m t s + 0 * carleyHarmonicSin k m t s)) = 1 from
      fun _ _ ↦ by simp [aC, Finset.sum_range_succ, hcos0, hs2]] at hex
    refine ⟨?_, ?_⟩
    · rw [show qC 0 = azimuthalTrapzVecC 1 6 3 octahedralLebedevWeights octahedralLebedevTheta
        octahedralLebedevPhi 0 0 (ψ 0) from rfl, hex.2.1, azimuthalMomentC_def]
      have hcos_int := (azimuthalTrapz_cos_eq_integral (Nγ := 2) (k := 1) (by omega)
        (by omega)).symm
      simp only [Nat.cast_one, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
        zero_add, mul_zero, zero_div, Real.cos_zero, mul_one,
        show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi,
        add_neg_cancel, mul_zero] at hcos_int
      simpa using hcos_int
    · rw [show qS 0 = azimuthalTrapzVecS 1 6 3 octahedralLebedevWeights octahedralLebedevTheta
        octahedralLebedevPhi 0 0 (ψ 0) from rfl, hex.2.2, azimuthalMomentS_def]
      have hsin_int := (azimuthalTrapz_sin_eq_integral (Nγ := 2) (k := 1) (by omega)).symm
      simp only [Nat.cast_one, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
        mul_zero, zero_div, Real.sin_zero, mul_one,
        show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring, Real.sin_pi,
        add_zero] at hsin_int
      simpa using hsin_int
  have hval : (a ^ 2 / (4 * Real.pi)) * alg6NormalScatter SBar SBarN 0 σ1 σ0 (0 : Fin 1) = 0 := by
    simp only [Polynomial.eval_one, Polynomial.eval_zero, Polynomial.derivative_one,
      Polynomial.derivative_zero, Function.iterate_succ_apply', Function.iterate_zero_apply,
      Fin.sum_univ_one] at hpoly
    rw [show alg6NormalScatter SBar SBarN 0 σ1 σ0 (0 : Fin 1) = _ from hpoly,
      hqCS.1, hqCS.2, hf3, hcos_psi0]
    simp only [dotProduct, mul_zero, Finset.sum_const_zero, zero_mul, add_zero, sub_zero]
  exact ⟨hval.trans (kirchhoffNormalSphereIntegral_static_unit_interior ha (by simpa using ha)
    n t).symm, hval⟩

/-- Concrete 2-elevation-node (`nPsi = 2`, `a = 1`, `ρ = 2`, `c = 1`, `dt = 1`, `K = 1`) witness
instantiating `alg6PressureScatter_eq_poly_quadrature` with distinct elevation distances
(`R 0 = 1`, `R 1 = 3`) and distinct shifts (`nMin = 1`, `nShift := ![0, 2]`). -/
theorem alg6PressureScatter_multiNode_exterior_witness :
    let ψ : Fin 2 → ℝ := ![0, Real.pi]
    let wPsi : Fin 2 → ℝ := ![1, 1]
    let q0 : Fin 2 → Fin 6 → ℝ := fun _ _ ↦ 1
    let nShift : Fin 2 → ℕ := ![0, 2]
    let S := alg5ShiftS (alg4W (nW := 4) 1 1 1 1 2 ψ nShift) wPsi q0
    let SN := alg5ShiftSN (alg4V (nW := 4) 1 1 1 1 2 ψ nShift) wPsi q0
    let P : Fin 6 → ℝ[X] := fun _ ↦ Polynomial.X
    let Q : Fin 6 → ℝ[X] := fun _ ↦ 0
    alg6PressureScatter S SN 1 (fun (i : Fin 5) q ↦ (P q).eval (i.1 : ℝ))
        (fun (i : Fin 5) q ↦ (Q q).eval (i.1 : ℝ)) (⟨4, by omega⟩ : Fin 6) = 64 / 3 ∧
      alg6PressureScatter S SN 1 (fun (i : Fin 5) q ↦ (P q).eval (i.1 : ℝ))
        (fun (i : Fin 5) q ↦ (Q q).eval (i.1 : ℝ)) (⟨4, by omega⟩ : Fin 6) ≠ 0 := by
  extract_lets ψ wPsi q0 nShift S SN P Q
  have hR0 : rotatedDist 1 2 (ψ 0) = 1 := by
    rw [rotatedDist_def]; simp only [ψ, Matrix.cons_val_zero, Real.cos_zero]; norm_num
  have hR1 : rotatedDist 1 2 (ψ 1) = 3 := by
    rw [rotatedDist_def]; simp only [ψ, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_pi]
    rw [show (2 : ℝ) ^ 2 + 1 ^ 2 - 2 * 2 * 1 * (-1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hShift : ∀ s : Fin 2, (1 + nShift s : ℤ) = delayStep 1 1 (rotatedDist 1 2 (ψ s)) :=
    fun s ↦ by
      by_cases hs : s = 0
      · subst hs; rw [delayStep_def, hR0]; simp [nShift]
      · have hs1 : s = 1 := Fin.ext (by omega)
        subst hs1; rw [delayStep_def, hR1]; simp [nShift]
  have hpoly := alg6PressureScatter_eq_poly_quadrature (nPsi := 2) (nW := 4) (NQ := 6) (nt := 5)
    (nOut := 6) 1 one_ne_zero one_ne_zero ψ nShift wPsi q0 1 hShift P Q
    (fun _ ↦ by simp [P]) (fun _ ↦ by simp [Q]) (⟨4, by omega⟩ : Fin 6)
    (fun s k ↦ by fin_cases s <;> fin_cases k <;> simp [nShift])
    (fun s k ↦ by fin_cases s <;> fin_cases k <;> simp [nShift])
    (fun s k ↦ by fin_cases s <;> fin_cases k <;> simp [nShift])
  have hf0_0 : geomFactorF0 1 2 (ψ 0) = 1 := by
    rw [geomFactorF0_def, hR0]; simp [ψ]; norm_num
  have hf0_1 : geomFactorF0 1 2 (ψ 1) = -1 := by
    rw [geomFactorF0_def, hR1]; simp [ψ]; norm_num
  have hval : alg6PressureScatter S SN 1 (fun (i : Fin 5) q ↦ (P q).eval (i.1 : ℝ))
      (fun (i : Fin 5) q ↦ (Q q).eval (i.1 : ℝ)) (⟨4, by omega⟩ : Fin 6) = 64 / 3 := by
    simp only [mul_one] at hpoly
    rw [hpoly, Fin.sum_univ_two, hR0, hR1, hf0_0, hf0_1]
    simp only [wPsi, q0, P, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.derivative_X, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_zero,
      dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample showing omitted factors relative to Eq. (14) (`Manuscript.tex:479-499`) at
`a = 1, ρ = 0, c = 1, dt = 2`: (1) unscaled `alg6PressureScatter` returns `-4π ≠ -1`;
(2) unweighted `gaussLegendrePsiWeight` returns `-π/2 ≠ -1` even with `1/(4π)`. -/
theorem errata_alg4_alg5_missing_surface_prefactor_counterexample :
    let ψ := gaussLegendreCosPsiNode 0; let wPsi := gaussLegendreCosPsiWeight 0
    let q0 : Fin 1 → Fin 6 → ℝ := fun s ↦ azimuthalTrapzVec0 1 6 3 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi 0 0 (ψ s)
    let S := alg5ShiftS (alg4W (nW := 1) 0 2 1 1 0 ψ (fun _ ↦ 0)) wPsi q0
    let SN := alg5ShiftSN (alg4V (nW := 1) 0 2 1 1 0 ψ (fun _ ↦ 0)) wPsi q0
    let ψUnw := gaussLegendrePsiNode 0; let wPsiUnw := gaussLegendrePsiWeight 0
    let q0Unw : Fin 1 → Fin 6 → ℝ := fun s ↦ azimuthalTrapzVec0 1 6 3 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi 0 0 (ψUnw s)
    let SUnw := alg5ShiftS (alg4W (nW := 1) 0 2 1 1 0 ψUnw (fun _ ↦ 0)) wPsiUnw q0Unw
    let SNUnw := alg5ShiftSN (alg4V (nW := 1) 0 2 1 1 0 ψUnw (fun _ ↦ 0)) wPsiUnw q0Unw
    let σ1 : Fin 1 → Fin 6 → ℝ := fun _ _ ↦ 1; let σ0 : Fin 1 → Fin 6 → ℝ := fun _ _ ↦ 0
    alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) = -(4 * Real.pi) ∧
    alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) ≠
      kirchhoffSphereIntegral 1 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 ∧
    (1 / (4 * Real.pi)) * alg6PressureScatter SUnw SNUnw 0 σ1 σ0 (0 : Fin 1) = -Real.pi / 2 ∧
    (1 / (4 * Real.pi)) * alg6PressureScatter SUnw SNUnw 0 σ1 σ0 (0 : Fin 1) ≠
      kirchhoffSphereIntegral 1 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 := by
  extract_lets ψ wPsi q0 S SN ψUnw wPsiUnw q0Unw SUnw SNUnw σ1 σ0
  have hint := kirchhoffSphereIntegral_static_unit_interior (a := 1) (c := 1) (x := 0)
    zero_lt_one (by norm_num) 0
  have hwC : wPsi 0 = 2 := by rw [show wPsi 0 = gaussLegendreCosPsiWeight 0 0 from rfl,
    gaussLegendreCosPsiWeight_def, Quadrature.gaussLegendreUnitRule_zero_weights_zero, mul_one]
  have hwU : wPsiUnw 0 = Real.pi := by rw [show wPsiUnw 0 = gaussLegendrePsiWeight 0 0 from rfl,
    gaussLegendrePsiWeight_def, Quadrature.gaussLegendreUnitRule_zero_weights_zero, mul_one]
  have hunscaled : alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) = -(4 * Real.pi) := by
    rw [(static_unit_origin_scatter_eval zero_lt_one zero_lt_one (by norm_num) ψ wPsi :
      alg6PressureScatter S SN 0 σ1 σ0 (0 : Fin 1) = _), hwC]; norm_num; ring
  have hunw : (1 / (4 * Real.pi)) * alg6PressureScatter SUnw SNUnw 0 σ1 σ0 (0 : Fin 1) =
      -Real.pi / 2 := by
    rw [(static_unit_origin_scatter_eval zero_lt_one zero_lt_one (by norm_num) ψUnw wPsiUnw :
      alg6PressureScatter SUnw SNUnw 0 σ1 σ0 (0 : Fin 1) = _), hwU]
    field_simp [Real.pi_ne_zero]; ring
  have hpi_ne_two : Real.pi ≠ 2 := fun hpi ↦ by
    have hs := Real.sin_lt (by norm_num : (0 : ℝ) < 1 / 2)
    have hsin : Real.sin (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.pi / 4 by linarith, Real.sin_pi_div_four]
    rw [hsin] at hs
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨hunscaled, by rw [hunscaled, hint]; linarith [Real.two_le_pi],
    hunw, by rw [hunw, hint]; intro h; apply hpi_ne_two; linarith⟩

/-! ### Section 2.5 Complexity & Memory Bounds and Section 3 Test Cases -/

/-- Tensor-product sphere node count $(N_S + 1)^2 / 2$ (Section 2.5). -/
@[expose] def tensorQuadNodeCount (NS : ℕ) : ℝ := ((NS : ℝ) + 1) ^ 2 / 2
theorem tensorQuadNodeCount_def (NS : ℕ) : tensorQuadNodeCount NS = ((NS : ℝ) + 1) ^ 2 / 2 := rfl
/-- Asymptotic Lebedev sphere node count $(N_S + 1)^2 / 3$ (Section 2.5). -/
@[expose] def lebedevApproxNodeCount (NS : ℕ) : ℝ := ((NS : ℝ) + 1) ^ 2 / 3
theorem lebedevApproxNodeCount_def (NS : ℕ) :
    lebedevApproxNodeCount NS = ((NS : ℝ) + 1) ^ 2 / 3 := rfl
/-- Per-step storage $3(N_S + 1)^2 / 2$ of the previous three-field method (Section 2.5). -/
@[expose] def prevMethodMemory (NS : ℕ) : ℝ := 3 * tensorQuadNodeCount NS
theorem prevMethodMemory_def (NS : ℕ) : prevMethodMemory NS = 3 * tensorQuadNodeCount NS := rfl
/-- Per-step storage $2(N_S + 1)^2 / 3$ of the present two-field method (Section 2.5). -/
@[expose] def currentMethodMemory (NS : ℕ) : ℝ := 2 * lebedevApproxNodeCount NS
theorem currentMethodMemory_def (NS : ℕ) :
    currentMethodMemory NS = 2 * lebedevApproxNodeCount NS := rfl
/-- Per-step matrix-vector multiplication cost $3(N_S + 1)^4 / 4$ of the previous method. -/
@[expose] def prevMethodMatVecOps (NS : ℕ) : ℝ := 3 * ((NS : ℝ) + 1) ^ 4 / 4
theorem prevMethodMatVecOps_def (NS : ℕ) :
    prevMethodMatVecOps NS = 3 * ((NS : ℝ) + 1) ^ 4 / 4 := rfl
/-- Per-step matrix-vector multiplication cost $2(N_S + 1)^4 / 9$ of the present method. -/
@[expose] def currentMethodMatVecOps (NS : ℕ) : ℝ := 2 * ((NS : ℝ) + 1) ^ 4 / 9
theorem currentMethodMatVecOps_def (NS : ℕ) :
    currentMethodMatVecOps NS = 2 * ((NS : ℝ) + 1) ^ 4 / 9 := rfl
theorem prevMethodMatVecOps_eq_sq (NS : ℕ) : prevMethodMatVecOps NS =
    3 * tensorQuadNodeCount NS ^ 2 := by rw [prevMethodMatVecOps_def, tensorQuadNodeCount_def]; ring
theorem currentMethodMatVecOps_eq_sq (NS : ℕ) : currentMethodMatVecOps NS =
    2 * lebedevApproxNodeCount NS ^ 2 := by
  rw [currentMethodMatVecOps_def, lebedevApproxNodeCount_def]; ring
/-- Memory reduction: $2(N_S + 1)^2 / 3 < \frac{1}{2} \cdot 3(N_S + 1)^2 / 2$. -/
theorem currentMethodMemory_lt_half_prev (NS : ℕ) : currentMethodMemory NS <
    (1 / 2 : ℝ) * prevMethodMemory NS := by
  rw [currentMethodMemory_def, prevMethodMemory_def, lebedevApproxNodeCount_def,
    tensorQuadNodeCount_def]; linarith [show 0 < ((NS : ℝ) + 1) ^ 2 by positivity]
/-- Operation count reduction: $2(N_S + 1)^4 / 9 < \frac{1}{3} \cdot 3(N_S + 1)^4 / 4$. -/
theorem currentMethodMatVecOps_lt_third_prev (NS : ℕ) : currentMethodMatVecOps NS <
    (1 / 3 : ℝ) * prevMethodMatVecOps NS := by
  rw [currentMethodMatVecOps_def, prevMethodMatVecOps_def]
  linarith [show 0 < ((NS : ℝ) + 1) ^ 4 by positivity]

/-- Break-even number of field points $n_f = t_p / (t_d - t_s)$ (Section 3, line 877). -/
@[expose] def breakEvenFieldPoints (tp td ts : ℝ) : ℝ := tp / (td - ts)
theorem breakEvenFieldPoints_def (tp td ts : ℝ) :
    breakEvenFieldPoints tp td ts = tp / (td - ts) := rfl
theorem breakEvenFieldPoints_spec {tp td ts : ℝ} (hne : td ≠ ts) :
    breakEvenFieldPoints tp td ts * td = tp + breakEvenFieldPoints tp td ts * ts := by
  rw [breakEvenFieldPoints_def]; field_simp [sub_ne_zero.mpr hne]; ring
theorem breakEvenFieldPoints_pos {tp td ts : ℝ} (htp : 0 < tp) (ht : ts < td) :
    0 < breakEvenFieldPoints tp td ts := div_pos htp (sub_pos.mpr ht)
theorem breakEvenFieldPoints_iff {tp td ts nf : ℝ} (hne : td ≠ ts) :
    nf = breakEvenFieldPoints tp td ts ↔ nf * td = tp + nf * ts := by
  have hsub := sub_ne_zero.mpr hne; rw [breakEvenFieldPoints_def]
  exact ⟨fun h ↦ by rw [h]; field_simp [hsub]; ring, fun h ↦ (eq_div_iff hsub).mpr (by linarith)⟩
theorem breakEvenFieldPoints_lt_iff {tp td ts nf : ℝ} (ht : ts < td) :
    breakEvenFieldPoints tp td ts < nf ↔ tp + nf * ts < nf * td := by
  rw [breakEvenFieldPoints_def, div_lt_iff₀ (sub_pos.mpr ht)]; constructor <;> intro h <;> linarith

/-- Benchmark spherical surface radius $a = 1$ (Section 3). -/
@[expose] def testCase1SphereRadius : ℝ := 1
theorem testCase1SphereRadius_def : testCase1SphereRadius = 1 := rfl
/-- Benchmark exterior field evaluation radius $\rho = 2$ (Section 3). -/
@[expose] def testCase1FieldRadius : ℝ := 2
theorem testCase1FieldRadius_def : testCase1FieldRadius = 2 := rfl

/-- Test case 1 interior point-source position $0.7 \times (1, -1, 1) / \sqrt{3}$ (Section 3). -/
@[expose] def testCase1SourcePos : E3 := (7 / (10 * Real.sqrt 3)) •
  (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1)
theorem testCase1SourcePos_def : testCase1SourcePos = (7 / (10 * Real.sqrt 3)) •
    (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1) := rfl
theorem norm_testCase1SourcePos : ‖testCase1SourcePos‖ = 7 / 10 := by
  let v : E3 := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
  have hv_norm : ‖v‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      EuclideanSpace.inner_single_left]; norm_num
  rw [testCase1SourcePos_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  change _ * ‖v‖ = _; rw [hv_norm]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
theorem norm_testCase1SourcePos_lt_one : ‖testCase1SourcePos‖ < 1 := by
  rw [norm_testCase1SourcePos]; norm_num

/-- Test case 1 Gaussian-modulated cosine pulse (Eq. (21), `Manuscript.tex:780-783`). -/
@[expose] def testCase1SourceStrength (α t₀ Ω τ : ℝ) : ℝ :=
  Real.exp (-α * (τ - t₀) ^ 2) * Real.cos (Ω * τ)
theorem testCase1SourceStrength_def (α t₀ Ω τ : ℝ) :
    testCase1SourceStrength α t₀ Ω τ = Real.exp (-α * (τ - t₀) ^ 2) * Real.cos (Ω * τ) := rfl
/-- Test case 1 default pulse ($\alpha = 1/2$, $t_0 = 2$, $\Omega = 10$, Section 3). -/
@[expose] def testCase1DefaultPulse (τ : ℝ) : ℝ := testCase1SourceStrength (1 / 2) 2 10 τ
theorem testCase1DefaultPulse_def (τ : ℝ) :
    testCase1DefaultPulse τ = testCase1SourceStrength (1 / 2) 2 10 τ := rfl
/-- Test case 1 surface pressure at `(y, τ)` generated by `testCase1SourcePos`. -/
@[expose] def testCase1SurfacePressure (y : E3) (c τ : ℝ) : ℝ :=
  directPointSourceField (ns := 1) (fun _ ↦ testCase1DefaultPulse)
    (fun _ ↦ testCase1SourcePos) y c τ
theorem testCase1SurfacePressure_def (y : E3) (c τ : ℝ) : testCase1SurfacePressure y c τ =
    directPointSourceField (ns := 1) (fun _ ↦ testCase1DefaultPulse)
      (fun _ ↦ testCase1SourcePos) y c τ := rfl
theorem testCase1SourcePos_ne_sphere {y : E3} (hy : ‖y‖ = testCase1SphereRadius) :
    y ≠ testCase1SourcePos ∧ 0 < dispDist y testCase1SourcePos :=
  let h : y ≠ testCase1SourcePos := fun h ↦ by
    rw [h, norm_testCase1SourcePos, testCase1SphereRadius_def] at hy; norm_num at hy
  ⟨h, dispDist_pos_of_ne h⟩

/-- Test case 2 multi-source direct acoustic pressure field (Section 3). -/
@[expose] def testCase2MultiSourceField {ns : ℕ} (c : ℝ) (y : Fin ns → E3) (Ω : Fin ns → ℝ)
    (x : E3) (t : ℝ) : ℝ :=
  ∑ k : Fin ns, Real.cos (Ω k * (t - dispDist x (y k) / c)) / (4 * Real.pi * dispDist x (y k))
theorem testCase2MultiSourceField_def {ns : ℕ} (c : ℝ) (y : Fin ns → E3) (Ω : Fin ns → ℝ)
    (x : E3) (t : ℝ) : testCase2MultiSourceField c y Ω x t = ∑ k : Fin ns,
      Real.cos (Ω k * (t - dispDist x (y k) / c)) / (4 * Real.pi * dispDist x (y k)) := rfl
theorem testCase2MultiSourceField_eq_directPointSourceField {ns : ℕ} (c : ℝ)
    (y : Fin ns → E3) (Ω : Fin ns → ℝ) (x : E3) (t : ℝ) :
    testCase2MultiSourceField c y Ω x t =
      directPointSourceField (fun k τ ↦ Real.cos (Ω k * τ)) y x c t := by
  simp only [testCase2MultiSourceField_def, directPointSourceField_def, dispDist_apply]
theorem testCase2SourcePos_ne_field {y x : E3} (hy : ‖y‖ ≤ 7 / 10)
    (hx : ‖x‖ = testCase1FieldRadius) : x ≠ y ∧ 0 < dispDist x y :=
  let h : x ≠ y := fun h ↦ by rw [h, testCase1FieldRadius_def] at hx; linarith
  ⟨h, dispDist_pos_of_ne h⟩

/-- Relative time-record error $\epsilon = \max_m |p_d(m) - p_c(m)| / \max_m |p_d(m)|$
(Eq. (22), `Manuscript.tex:792-797`). -/
@[expose] def relativeRecordError {nt : ℕ} (pd pc : Fin (nt + 1) → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |pd m - pc m|) /
    (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |pd m|)
theorem relativeRecordError_def {nt : ℕ} (pd pc : Fin (nt + 1) → ℝ) : relativeRecordError pd pc =
    (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |pd m - pc m|) /
      (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |pd m|) := rfl
theorem relativeRecordError_nonneg {nt : ℕ} (pd pc : Fin (nt + 1) → ℝ) :
    0 ≤ relativeRecordError pd pc := by
  rw [relativeRecordError_def]; exact div_nonneg
    (le_trans (abs_nonneg _) (Finset.le_sup' (fun m ↦ |pd m - pc m|) (Finset.mem_univ 0)))
    (le_trans (abs_nonneg _) (Finset.le_sup' (fun m ↦ |pd m|) (Finset.mem_univ 0)))
theorem relativeRecordError_self {nt : ℕ} (pd : Fin (nt + 1) → ℝ) :
    relativeRecordError pd pd = 0 := by simp [relativeRecordError_def]
theorem relativeRecordError_eq_zero_iff {nt : ℕ} {pd pc : Fin (nt + 1) → ℝ}
    (hpd : ∃ m, pd m ≠ 0) : relativeRecordError pd pc = 0 ↔ pc = pd := by
  obtain ⟨m₀, hm₀⟩ := hpd
  have hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun m ↦ |pd m| :=
    lt_of_lt_of_le (abs_pos.mpr hm₀) (Finset.le_sup' (fun m ↦ |pd m|) (Finset.mem_univ m₀))
  rw [relativeRecordError_def, div_eq_zero_iff]; refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases h with hnum | hden
  · ext m; linarith [abs_nonpos_iff.mp (show |pd m - pc m| ≤ 0 from
      hnum ▸ Finset.le_sup' (fun m ↦ |pd m - pc m|) (Finset.mem_univ m))]
  · exact absurd hden hden_pos.ne'

end Papers.arxiv_2506_04809
