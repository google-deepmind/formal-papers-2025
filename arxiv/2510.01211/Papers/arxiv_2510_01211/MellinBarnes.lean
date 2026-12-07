module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MellinBarnesShift

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multidimensional Mellin–Barnes Contour Integrals and Characteristic Vectors

Formalization of Section 3.1 of `sections/3_series_ts_new_notations.tex` in Agazzotti and Aguilar
(`arXiv:2510.01211v2`) under standard Lean axioms:

- `gammaProdRatio`, `mbContourPoint`, `vecPrefix`, `affGammaArg`, `multiVerticalIntegral`,
  `mellinBarnesIntegral`: multidimensional Mellin–Barnes integrals (`\eqref{eq:int-mb-def}`)
  and Fubini bridges in low dimensions (`n = 1, 2, 3, 4`).
- `mbCharVec`, `rowSubmatrix`, `mbAdmissibleHalfSpace`: characteristic vector $\bm{\Delta}$
  (`\eqref{eq:def_Delta}`), admissible half-space $\Pi_{\bm{\Delta}}$ (`\eqref{eq:Pi_def}`),
  and Example 1.

## Source correspondence

- `sections/3_series_ts_new_notations.tex`: `\label{eq:int-mb-def}`, `\label{eq:Pi_def}`.

## Formalization Notes

- In `sections/3_series_ts_new_notations.tex` (`\label{example:notations}`, line 122,
  `arXiv:2510.01211v2`), the characteristic vector of Example 1 is printed as
  $\bm{\Delta} = (3, 2, -5)^\top$, whereas applying `\eqref{eq:def_Delta}` to the stated matrices
  gives $\Delta_2 = (0 + 3 - 1) - (0 + 1) = 1$, so $\bm{\Delta} = (3, 1, -5)^\top$.
  `example_mbCharVec` proves the exact value and `example_mbCharVec_ne_source_typo` disproves
  $(3, 2, -5)^\top$.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Section 3.1: Multidimensional Mellin–Barnes Notation and Fubini Bridges -/

/-- Ratio of products of Gamma functions $\frac{\prod_{i=1}^{m_u} \Gamma(v_i)}
{\prod_{j=1}^{m_d} \Gamma(w_j)}$ (`\eqref{eq:69}`). -/
def gammaProdRatio {mu md : ℕ} (v : Fin mu → ℂ) (w : Fin md → ℂ) : ℂ :=
  (∏ i, Complex.Gamma (v i)) / (∏ j, Complex.Gamma (w j))

theorem gammaProdRatio_def {mu md : ℕ} (v : Fin mu → ℂ) (w : Fin md → ℂ) :
    gammaProdRatio v w = (∏ i, Complex.Gamma (v i)) / (∏ j, Complex.Gamma (w j)) := by
  delta gammaProdRatio; rfl

@[simp] theorem gammaProdRatio_empty (v : Fin 0 → ℂ) (w : Fin 0 → ℂ) :
    gammaProdRatio v w = 1 := by simp [gammaProdRatio_def]

@[simp] theorem gammaProdRatio_empty_left {mu : ℕ} (w : Fin 0 → ℂ) (v : Fin mu → ℂ) :
    gammaProdRatio v w = ∏ i, Complex.Gamma (v i) := by simp [gammaProdRatio_def]

@[simp] theorem gammaProdRatio_empty_right {md : ℕ} (v : Fin 0 → ℂ) (w : Fin md → ℂ) :
    gammaProdRatio v w = (∏ j, Complex.Gamma (w j))⁻¹ := by simp [gammaProdRatio_def]

theorem gammaProdRatio_succ_left {mu md : ℕ} (z : ℂ) (v : Fin mu → ℂ) (w : Fin md → ℂ) :
    gammaProdRatio (Fin.cons z v) w = Complex.Gamma z * gammaProdRatio v w := by
  simp [gammaProdRatio_def, Fin.prod_univ_succ, mul_div_assoc]

theorem gammaProdRatio_succ_right {mu md : ℕ} (v : Fin mu → ℂ) (z : ℂ) (w : Fin md → ℂ) :
    gammaProdRatio v (Fin.cons z w) = gammaProdRatio v w / Complex.Gamma z := by
  simp [gammaProdRatio_def, Fin.prod_univ_succ, div_div, mul_comm (Complex.Gamma z)]

/-- Point on the multidimensional vertical contour $\bm{c} + \mathrm{i}\mathbb{R}^n$. -/
def mbContourPoint {n : ℕ} (c y : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ (c i : ℂ) + (y i : ℂ) * Complex.I

theorem mbContourPoint_def {n : ℕ} (c y : Fin n → ℝ) :
    mbContourPoint c y = fun i ↦ (c i : ℂ) + (y i : ℂ) * Complex.I := by
  delta mbContourPoint; rfl

@[simp] theorem mbContourPoint_apply {n : ℕ} (c y : Fin n → ℝ) (i : Fin n) :
    mbContourPoint c y i = (c i : ℂ) + (y i : ℂ) * Complex.I := by
  delta mbContourPoint; rfl

/-- Prefix restriction $\bm{s}_{\le \ell} = (s_1, \dots, s_\ell)$ of a vector of length $n$. -/
def vecPrefix {α : Type*} {n : ℕ} (ℓ : ℕ) (hℓ : ℓ ≤ n) (s : Fin n → α) : Fin ℓ → α :=
  fun i ↦ s ⟨i.1, i.2.trans_le hℓ⟩

theorem vecPrefix_def {α : Type*} {n : ℕ} (ℓ : ℕ) (hℓ : ℓ ≤ n) (s : Fin n → α) :
    vecPrefix ℓ hℓ s = fun i ↦ s ⟨i.1, i.2.trans_le hℓ⟩ := by
  delta vecPrefix; rfl

@[simp] theorem vecPrefix_apply {α : Type*} {n : ℕ} (ℓ : ℕ) (hℓ : ℓ ≤ n) (s : Fin n → α)
    (i : Fin ℓ) : vecPrefix ℓ hℓ s i = s ⟨i.1, i.2.trans_le hℓ⟩ := by
  delta vecPrefix; rfl

/-- Affine Gamma argument vector $(U \bm{s} + \bm{u})_p = \sum_{k=1}^\ell U_{p,k} s_k + u_p$. -/
def affGammaArg {m ℓ : ℕ} (U : Matrix (Fin m) (Fin ℓ) ℝ) (u : Fin m → ℝ) (s : Fin ℓ → ℂ) :
    Fin m → ℂ :=
  fun p ↦ (∑ k, (U p k : ℂ) * s k) + (u p : ℂ)

theorem affGammaArg_def {m ℓ : ℕ} (U : Matrix (Fin m) (Fin ℓ) ℝ) (u : Fin m → ℝ)
    (s : Fin ℓ → ℂ) :
    affGammaArg U u s = fun p ↦ (∑ k, (U p k : ℂ) * s k) + (u p : ℂ) := by
  delta affGammaArg; rfl

@[simp] theorem affGammaArg_apply {m ℓ : ℕ} (U : Matrix (Fin m) (Fin ℓ) ℝ) (u : Fin m → ℝ)
    (s : Fin ℓ → ℂ) (p : Fin m) :
    affGammaArg U u s p = (∑ k, (U p k : ℂ) * s k) + (u p : ℂ) := by
  delta affGammaArg; rfl

/-- General $n$-dimensional normalized vertical contour integral
$\frac{1}{(2\pi)^n}\int_{\mathbb{R}^n} F(\bm{c} + \mathrm{i}\bm{y})\,d\bm{y}$. -/
def multiVerticalIntegral {n : ℕ} (c : Fin n → ℝ) (F : (Fin n → ℂ) → ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ y : Fin n → ℝ, F (mbContourPoint c y)

theorem multiVerticalIntegral_def {n : ℕ} (c : Fin n → ℝ) (F : (Fin n → ℂ) → ℂ) :
    multiVerticalIntegral c F =
      ((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ y : Fin n → ℝ, F (mbContourPoint c y) := by
  delta multiVerticalIntegral; rfl

/-- $n$-dimensional Mellin–Barnes integral (`\eqref{eq:int-mb-def}`):
$\int_{\bm{c}+\mathrm{i}\mathbb{R}^n}
\Gamma\binom{U \bm{s}_{\le \ell_u} + \bm{u}}{D \bm{s}_{\le \ell_d} + \bm{d}}
\prod_{i=1}^n q_i^{s_i}\frac{d\bm{s}}{(\mathrm{i}2\pi)^n}$. -/
def mellinBarnesIntegral {n mu md lu ld : ℕ} (hlu : lu ≤ n) (hld : ld ≤ n)
    (U : Matrix (Fin mu) (Fin lu) ℝ) (u : Fin mu → ℝ)
    (D : Matrix (Fin md) (Fin ld) ℝ) (d : Fin md → ℝ) (c q : Fin n → ℝ) : ℂ :=
  multiVerticalIntegral c fun s ↦
    gammaProdRatio (affGammaArg U u (vecPrefix lu hlu s))
      (affGammaArg D d (vecPrefix ld hld s)) * ∏ i : Fin n, (q i : ℂ) ^ (s i)

theorem mellinBarnesIntegral_eq {n mu md lu ld : ℕ} (hlu : lu ≤ n) (hld : ld ≤ n)
    (U : Matrix (Fin mu) (Fin lu) ℝ) (u : Fin mu → ℝ)
    (D : Matrix (Fin md) (Fin ld) ℝ) (d : Fin md → ℝ) (c q : Fin n → ℝ) :
    mellinBarnesIntegral hlu hld U u D d c q =
      multiVerticalIntegral c fun s ↦
        gammaProdRatio (affGammaArg U u (vecPrefix lu hlu s))
          (affGammaArg D d (vecPrefix ld hld s)) * ∏ i : Fin n, (q i : ℂ) ^ (s i) := by
  delta mellinBarnesIntegral; rfl

theorem mellinBarnesIntegral_def {n mu md lu ld : ℕ} (hlu : lu ≤ n) (hld : ld ≤ n)
    (U : Matrix (Fin mu) (Fin lu) ℝ) (u : Fin mu → ℝ)
    (D : Matrix (Fin md) (Fin ld) ℝ) (d : Fin md → ℝ) (c q : Fin n → ℝ) :
    mellinBarnesIntegral hlu hld U u D d c q =
      ((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ y : Fin n → ℝ,
        gammaProdRatio (affGammaArg U u (vecPrefix lu hlu (mbContourPoint c y)))
          (affGammaArg D d (vecPrefix ld hld (mbContourPoint c y))) *
        ∏ i : Fin n, (q i : ℂ) ^ (mbContourPoint c y i) := by
  delta mellinBarnesIntegral multiVerticalIntegral; rfl

private lemma multiVerticalIntegral_succ {n : ℕ} (c : Fin (n + 1) → ℝ)
    (F : (Fin (n + 1) → ℂ) → ℂ)
    (hF : Integrable (fun y : Fin (n + 1) → ℝ ↦ F (mbContourPoint c y))) :
    multiVerticalIntegral c F =
      Complex.verticalIntegral (c 0) fun s₀ ↦
        multiVerticalIntegral (fun j : Fin n ↦ c j.succ) fun s' ↦ F (Fin.cons s₀ s') := by
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he_eq : ∀ p : ℝ × (Fin n → ℝ), mbContourPoint c (e p) =
      Fin.cons ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I)
        (mbContourPoint (fun j : Fin n ↦ c j.succ) p.2) := fun p ↦ by
    funext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  have hF_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      F (Fin.cons ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I)
        (mbContourPoint (fun j : Fin n ↦ c j.succ) p.2))) volume :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hF).congr
      (.of_forall fun p ↦ congrArg F (he_eq p))
  have hint_eq : (∫ y : Fin (n + 1) → ℝ, F (mbContourPoint c y)) =
      ∫ y₀ : ℝ, ∫ y' : Fin n → ℝ,
        F (Fin.cons ((c 0 : ℂ) + (y₀ : ℂ) * Complex.I)
          (mbContourPoint (fun j : Fin n ↦ c j.succ) y')) := by
    rw [← hmp.integral_comp' (fun y ↦ F (mbContourPoint c y))]
    simp_rw [show ∀ p, mbContourPoint c ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) = _ from he_eq]
    exact MeasureTheory.integral_prod _ hF_prod
  rw [multiVerticalIntegral_def, hint_eq, Complex.verticalIntegral_def]
  simp_rw [multiVerticalIntegral_def, integral_const_mul]
  rw [show (2 * Real.pi : ℂ) ^ (n + 1) = (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ n by ring,
    mul_inv, mul_assoc]

theorem multiVerticalIntegral_fin_one (c : Fin 1 → ℝ) (F : (Fin 1 → ℂ) → ℂ) :
    multiVerticalIntegral c F = Complex.verticalIntegral (c 0) fun s₀ ↦ F (fun _ ↦ s₀) := by
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
  rw [multiVerticalIntegral_def, pow_one, Complex.verticalIntegral_def]
  congr 1
  refine (hmp.integral_comp' (fun y ↦ F (mbContourPoint c y))).symm.trans ?_
  congr 1; funext y; congr 1; funext i; simp [Fin.eq_zero i]

theorem multiVerticalIntegral_fin_two (c : Fin 2 → ℝ) (F : (Fin 2 → ℂ) → ℂ)
    (hF : Integrable (fun y : Fin 2 → ℝ ↦ F (mbContourPoint c y))) :
    multiVerticalIntegral c F =
      Complex.verticalIntegral (c 0) fun s₀ ↦
        Complex.verticalIntegral (c 1) fun s₁ ↦ F ![s₀, s₁] := by
  rw [multiVerticalIntegral_succ c F hF]
  refine Complex.verticalIntegral_congr fun y₀ ↦ ?_
  rw [multiVerticalIntegral_fin_one]
  refine Complex.verticalIntegral_congr fun y₁ ↦ ?_
  congr 1; funext i; fin_cases i <;> rfl

theorem multiVerticalIntegral_fin_three (c : Fin 3 → ℝ) (F : (Fin 3 → ℂ) → ℂ)
    (hF : Integrable (fun y : Fin 3 → ℝ ↦ F (mbContourPoint c y))) :
    multiVerticalIntegral c F =
      Complex.verticalIntegral (c 0) fun s₀ ↦
        Complex.verticalIntegral (c 1) fun s₁ ↦
          Complex.verticalIntegral (c 2) fun s₂ ↦ F ![s₀, s₁, s₂] := by
  let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have he_eq : ∀ p : ℝ × (Fin 2 → ℝ), mbContourPoint c (e p) =
      Fin.cons ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I)
        (mbContourPoint (fun j : Fin 2 ↦ c j.succ) p.2) := fun p ↦ by
    funext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  have hF_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦
      F (Fin.cons ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I)
        (mbContourPoint (fun j : Fin 2 ↦ c j.succ) p.2))) volume :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hF).congr
      (.of_forall fun p ↦ congrArg F (he_eq p))
  rw [multiVerticalIntegral_succ c F hF, Complex.verticalIntegral_def, Complex.verticalIntegral_def]
  congr 1
  refine integral_congr_ae (hF_prod.prod_right_ae.mono fun y₀ hy₀ ↦ ?_)
  change multiVerticalIntegral _ _ = _
  rw [multiVerticalIntegral_fin_two _ _ hy₀]
  refine Complex.verticalIntegral_congr fun _ ↦ Complex.verticalIntegral_congr fun _ ↦ ?_
  congr 1

theorem multiVerticalIntegral_fin_four (c : Fin 4 → ℝ) (F : (Fin 4 → ℂ) → ℂ)
    (hF : Integrable (fun y : Fin 4 → ℝ ↦ F (mbContourPoint c y))) :
    multiVerticalIntegral c F =
      Complex.verticalIntegral (c 0) fun s₀ ↦
        Complex.verticalIntegral (c 1) fun s₁ ↦
          Complex.verticalIntegral (c 2) fun s₂ ↦
            Complex.verticalIntegral (c 3) fun s₃ ↦ F ![s₀, s₁, s₂, s₃] := by
  let e : (ℝ × (Fin 3 → ℝ)) ≃ᵐ (Fin 4 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).symm
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).symm
  have he_eq : ∀ p : ℝ × (Fin 3 → ℝ), mbContourPoint c (e p) =
      Fin.cons ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I)
        (mbContourPoint (fun j : Fin 3 ↦ c j.succ) p.2) := fun p ↦ by
    funext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  have hF_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) ↦
      F (Fin.cons ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I)
        (mbContourPoint (fun j : Fin 3 ↦ c j.succ) p.2))) volume :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hF).congr
      (.of_forall fun p ↦ congrArg F (he_eq p))
  rw [multiVerticalIntegral_succ c F hF, Complex.verticalIntegral_def, Complex.verticalIntegral_def]
  congr 1
  refine integral_congr_ae (hF_prod.prod_right_ae.mono fun y₀ hy₀ ↦ ?_)
  change multiVerticalIntegral _ _ = _
  rw [multiVerticalIntegral_fin_three _ _ hy₀]
  refine Complex.verticalIntegral_congr fun _ ↦ Complex.verticalIntegral_congr fun _ ↦
    Complex.verticalIntegral_congr fun _ ↦ ?_
  congr 1

/-- Characteristic vector $\bm{\Delta}_k = \sum_{p=1}^{m_u} U_{p,k} - \sum_{p=1}^{m_d} D_{p,k}$
with zero extension for indices past $\ell_u$ or $\ell_d$ (`\eqref{eq:def_Delta}`). -/
def mbCharVec {n mu md lu ld : ℕ} (_hlu : lu ≤ n) (_hld : ld ≤ n)
    (U : Matrix (Fin mu) (Fin lu) ℝ) (D : Matrix (Fin md) (Fin ld) ℝ) : Fin n → ℝ :=
  fun k ↦
    (if hk : k.1 < lu then ∑ p : Fin mu, U p ⟨k.1, hk⟩ else 0) -
      if hk : k.1 < ld then ∑ p : Fin md, D p ⟨k.1, hk⟩ else 0

theorem mbCharVec_def {n mu md lu ld : ℕ} (hlu : lu ≤ n) (hld : ld ≤ n)
    (U : Matrix (Fin mu) (Fin lu) ℝ) (D : Matrix (Fin md) (Fin ld) ℝ) :
    mbCharVec hlu hld U D = fun k ↦
      (if hk : k.1 < lu then ∑ p : Fin mu, U p ⟨k.1, hk⟩ else 0) -
        if hk : k.1 < ld then ∑ p : Fin md, D p ⟨k.1, hk⟩ else 0 := by
  delta mbCharVec; rfl

/-- Row submatrix $M_{\{i_1, \dots, i_k\}}$ formed by selecting rows `idx`. -/
def rowSubmatrix {m p k : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (idx : Fin k → Fin m) :
    Matrix (Fin k) (Fin p) ℝ :=
  M.submatrix idx id

theorem rowSubmatrix_def {m p k : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (idx : Fin k → Fin m) :
    rowSubmatrix M idx = M.submatrix idx id := by
  delta rowSubmatrix; rfl

@[simp] theorem rowSubmatrix_apply {m p k : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (idx : Fin k → Fin m) (i : Fin k) (j : Fin p) :
    rowSubmatrix M idx i j = M (idx i) j := by
  delta rowSubmatrix; rfl

/-- Numerator matrix $U$ in Example 1. -/
def exampleU : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 3; 1, -1]

/-- Numerator shift vector $\bm{u} = (0, 2, 1)^\top$ in Example 1. -/
def exampleVecU : Fin 3 → ℝ := ![0, 2, 1]

/-- Denominator matrix $D$ in Example 1. -/
def exampleD : Matrix (Fin 2) (Fin 3) ℝ := !![-2, 0, 0; 1, 1, 5]

/-- Denominator shift vector $\bm{d} = (1, 0)^\top$ in Example 1. -/
def exampleVecD : Fin 2 → ℝ := ![1, 0]

/-- Power-base vector $\bm{q} = (x_1^{-1}, x_2^{-1}, x_3^{-1})$ in Example 1. -/
def exampleQ (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦ (x i)⁻¹

theorem exampleU_def : exampleU = !![1, 0; 0, 3; 1, -1] := by delta exampleU; rfl
theorem exampleVecU_def : exampleVecU = ![0, 2, 1] := by delta exampleVecU; rfl
theorem exampleD_def : exampleD = !![-2, 0, 0; 1, 1, 5] := by delta exampleD; rfl
theorem exampleVecD_def : exampleVecD = ![1, 0] := by delta exampleVecD; rfl
theorem exampleQ_def (x : Fin 3 → ℝ) : exampleQ x = fun i ↦ (x i)⁻¹ := by delta exampleQ; rfl

/-- Characteristic vector of Example 1: $\bm{\Delta} = (3, 1, -5)^\top$. -/
theorem example_mbCharVec :
    mbCharVec (n := 3) (by decide : 2 ≤ 3) (by decide : 3 ≤ 3) exampleU exampleD = ![3, 1, -5] := by
  ext k; rw [mbCharVec_def]; fin_cases k
  · simp [exampleU_def, exampleD_def, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  · simp [exampleU_def, exampleD_def, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  · simp [exampleD_def, Fin.sum_univ_two]

/-- Counterexample refuting the source typo $\bm{\Delta} = (3, 2, -5)^\top$ in Example 1. -/
theorem example_mbCharVec_ne_source_typo :
    mbCharVec (n := 3) (by decide : 2 ≤ 3) (by decide : 3 ≤ 3) exampleU exampleD ≠
      ![3, 2, -5] := by
  intro h
  have h1 := congrFun h 1
  rw [example_mbCharVec] at h1
  norm_num at h1

/-- Integrand identity in Example 1 for $x_1, x_2, x_3 > 0$. -/
theorem example_integrand_eq {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) (s : Fin 3 → ℂ) :
    gammaProdRatio (affGammaArg exampleU exampleVecU (vecPrefix 2 (by decide) s))
        (affGammaArg exampleD exampleVecD (vecPrefix 3 (by decide) s)) *
        ∏ i : Fin 3, (exampleQ x i : ℂ) ^ (s i) =
      (Complex.Gamma (s 0) * Complex.Gamma (2 + 3 * s 1) * Complex.Gamma (1 + s 0 - s 1)) /
          (Complex.Gamma (1 - 2 * s 0) * Complex.Gamma (s 0 + s 1 + 5 * s 2)) *
        (x 0 : ℂ) ^ (-s 0) * (x 1 : ℂ) ^ (-s 1) * (x 2 : ℂ) ^ (-s 2) := by
  have hpow : ∀ i : Fin 3, ((exampleQ x i : ℂ) ^ (s i)) = (x i : ℂ) ^ (-s i) := fun i ↦ by
    have hxi : 0 < x i := hx i
    rw [exampleQ_def, Complex.ofReal_inv,
      Complex.cpow_def_of_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hxi.ne')),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxi.ne'),
      ← Complex.ofReal_log hxi.le,
      Complex.log_inv _ (by rw [Complex.arg_ofReal_of_nonneg hxi.le]; exact Real.pi_ne_zero.symm),
      ← Complex.ofReal_log hxi.le, neg_mul, mul_neg]
  simp only [gammaProdRatio_def, Fin.prod_univ_three, Fin.prod_univ_two, hpow,
    affGammaArg_apply, vecPrefix_apply, exampleU_def, exampleVecU_def, exampleD_def,
    exampleVecD_def, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num
  rw [show 3 * s 1 + 2 = 2 + 3 * s 1 by ring, show s 0 + -s 1 + 1 = 1 + s 0 - s 1 by ring,
    show -(2 * s 0) + 1 = 1 - 2 * s 0 by ring]
  ring

/-- Admissible half-space $\Pi_{\bm{\Delta}} = \{\bm{s} \in \mathbb{C}^n :
\Re[\langle \bm{\Delta}, \bm{s}\rangle] < \langle \bm{\Delta}, \bm{c}\rangle\}$
(`\eqref{eq:Pi_def}`). -/
def mbAdmissibleHalfSpace {n : ℕ} (Δ c : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {s | (∑ i, (Δ i : ℂ) * s i).re < ∑ i, Δ i * c i}

theorem mbAdmissibleHalfSpace_def {n : ℕ} (Δ c : Fin n → ℝ) :
    mbAdmissibleHalfSpace Δ c = {s | (∑ i, (Δ i : ℂ) * s i).re < ∑ i, Δ i * c i} := by
  delta mbAdmissibleHalfSpace; rfl

@[simp] theorem mem_mbAdmissibleHalfSpace_iff {n : ℕ} {Δ c : Fin n → ℝ} {s : Fin n → ℂ} :
    s ∈ mbAdmissibleHalfSpace Δ c ↔ (∑ i, (Δ i : ℂ) * s i).re < ∑ i, Δ i * c i := by
  delta mbAdmissibleHalfSpace; exact Iff.rfl

/-- In dimension $n = 1$ with $\Delta_0 > 0$, $\Pi_\Delta$ is the left half-plane
$\Re(s_0) < c_0$. -/
theorem mem_mbAdmissibleHalfSpace_fin_one_of_pos {Δ c : Fin 1 → ℝ} (hΔ : 0 < Δ 0)
    {s : Fin 1 → ℂ} :
    s ∈ mbAdmissibleHalfSpace Δ c ↔ (s 0).re < c 0 := by
  simp only [mem_mbAdmissibleHalfSpace_iff, Fin.sum_univ_one, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_lt_mul_iff_right₀ hΔ

/-- In dimension $n = 1$ with $\Delta_0 < 0$, $\Pi_\Delta$ is the right half-plane
$c_0 < \Re(s_0)$. -/
theorem mem_mbAdmissibleHalfSpace_fin_one_of_neg {Δ c : Fin 1 → ℝ} (hΔ : Δ 0 < 0)
    {s : Fin 1 → ℂ} :
    s ∈ mbAdmissibleHalfSpace Δ c ↔ c 0 < (s 0).re := by
  simp only [mem_mbAdmissibleHalfSpace_iff, Fin.sum_univ_one, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact ⟨fun h ↦ by
      by_contra hle; rw [not_lt] at hle; linarith [mul_le_mul_of_nonpos_left hle hΔ.le],
    fun h ↦ mul_lt_mul_of_neg_left h hΔ⟩


end Papers.arxiv_2510_01211
