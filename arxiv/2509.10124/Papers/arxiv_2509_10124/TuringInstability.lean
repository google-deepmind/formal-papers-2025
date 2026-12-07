module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, S. Nirmala Jenifer, Timoteo
   Carletti, "Turing patterns on adaptive networks", arXiv:2509.10124 (v2),
   https://arxiv.org/abs/2509.10124v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10124.SpectralReduction
public import PaperLib.Analysis.PDE.TuringInstability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turing Instability Criteria and Unstable Spectral Band on Adaptive Networks

Formalizes Subsection 2.2 and Appendix C (`MainDocument.tex:604–653`) of
*Turing patterns on adaptive networks* (`arXiv:2509.10124v2`) under standard Lean axioms:

1. **Mode characteristic polynomial & dispersion relation**:
   `modeTrace`, `modeDet`, `modeDisc`, `charRootPlus`, `charRootMinus`, `dispersionRel`,
   `modeMatrix_charpoly`, `dispersionRel_pos_iff_modeDet_neg`,
   `modeMatrix_isHurwitzStable_iff_modeDet_pos`,
   and `modeMatrix_exists_pos_eigenvalue_of_modeDet_neg`.
2. **Continuous Turing instability criterion & unstable band `(Λ_-, Λ_+)`**:
   `IsContinuousTuringUnstable`, `unstableBandLower`, `unstableBandUpper`,
   `exists_nonpos_modeDet_neg_iff_isContinuousTuringUnstable`,
   `modeDet_neg_iff_mem_Ioo_unstableBand`, and `dispersionRel_pos_iff_mem_Ioo_unstableBand`.
3. **Discrete network Turing instability & stability theorems**:
   `exists_pos_eigenvalue_of_eigenvalue_mem_unstableBand`,
   `exists_pos_eigenvalue_linearizedBlockLowerMatrix_of_eigenvalue_mem_unstableBand`,
   `not_lyapunov_stable_linearizedSystem_of_eigenvalue_mem_unstableBand`,
   `not_isUniformlyStable_linearizedSystem_of_eigenvalue_mem_unstableBand`,
   `isHurwitzStable_reactionDiffBlock_of_forall_eigenvalue_not_mem`,
   `isHurwitzStable_activeEdgeMatrix_of_forall_eigenvalue_not_mem`, and
   `isHurwitzStable_reactionDiffBlock_of_not_isContinuousTuringUnstable`.
4. **Gierer–Meinhardt activator–inhibitor conditions (`MainDocument.tex:262–266`)**:
   `activator_inhibitor_opposite_sign`, `gierer_meinhardt_diffusion_ratio`, and
   `isContinuousTuringUnstable_iff_isTuringUnstable_div`.

## Source correspondence

- `MainDocument.tex` Subsection 2.2, Eq. (13), Eq. (14), and Gierer–Meinhardt inequalities
  (`MainDocument.tex:262–266`).
- `MainDocument.tex` Appendix C, Eq. (S-10), Eq. (S-11) (`MainDocument.tex:596–653`).

## Formalization Notes

None for the definitions and theorems in this module.
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators
open Matrix

public section

section ModeDispersion

/-- Trace of the `2 × 2` mode matrix `J₀ + w₁* x diag(D_u, D_v)`. -/
def modeTrace (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) : ℝ :=
  J₀.trace + w₁Star * x * (D_u + D_v)
theorem modeTrace_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    modeTrace J₀ w₁Star D_u D_v x = J₀.trace + w₁Star * x * (D_u + D_v) := by unfold modeTrace; rfl
@[simp] theorem modeTrace_apply (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    modeTrace J₀ w₁Star D_u D_v x = J₀.trace + w₁Star * x * (D_u + D_v) := by unfold modeTrace; rfl

/-- Determinant `Δ(x)` of `J₀ + w₁* x diag(D_u, D_v)`, using
`J₀ 0 0 = ∂_u f` and `J₀ 1 1 = ∂_v g` from Eq. (4). -/
def modeDet (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) : ℝ :=
  J₀.det + w₁Star * x * (D_u * J₀ 1 1 + D_v * J₀ 0 0) + w₁Star ^ 2 * D_u * D_v * x ^ 2
theorem modeDet_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    modeDet J₀ w₁Star D_u D_v x =
      J₀.det + w₁Star * x * (D_u * J₀ 1 1 + D_v * J₀ 0 0) + w₁Star ^ 2 * D_u * D_v * x ^ 2 := by
  unfold modeDet; rfl
@[simp] theorem modeDet_apply (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    modeDet J₀ w₁Star D_u D_v x =
      J₀.det + w₁Star * x * (D_u * J₀ 1 1 + D_v * J₀ 0 0) + w₁Star ^ 2 * D_u * D_v * x ^ 2 :=
  modeDet_def J₀ w₁Star D_u D_v x

/-- Quadratic discriminant `(modeTrace) ^ 2 - 4 * modeDet` of `modeMatrix`. -/
def modeDisc (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) : ℝ :=
  (modeTrace J₀ w₁Star D_u D_v x) ^ 2 - 4 * modeDet J₀ w₁Star D_u D_v x
theorem modeDisc_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    modeDisc J₀ w₁Star D_u D_v x =
      (modeTrace J₀ w₁Star D_u D_v x) ^ 2 - 4 * modeDet J₀ w₁Star D_u D_v x := by
  unfold modeDisc; rfl

/-- Upper characteristic root `λ_+(x)` of `modeMatrix J₀ w₁Star D_u D_v x`. -/
noncomputable def charRootPlus (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) : ℂ :=
  ((modeTrace J₀ w₁Star D_u D_v x : ℂ) +
    TauCeti.PDE.csqrtReal (modeDisc J₀ w₁Star D_u D_v x)) / 2
theorem charRootPlus_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    charRootPlus J₀ w₁Star D_u D_v x =
      ((modeTrace J₀ w₁Star D_u D_v x : ℂ) +
        TauCeti.PDE.csqrtReal (modeDisc J₀ w₁Star D_u D_v x)) / 2 := by unfold charRootPlus; rfl

/-- Lower characteristic root `λ_-(x)` of `modeMatrix J₀ w₁Star D_u D_v x`. -/
noncomputable def charRootMinus (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) : ℂ :=
  ((modeTrace J₀ w₁Star D_u D_v x : ℂ) -
    TauCeti.PDE.csqrtReal (modeDisc J₀ w₁Star D_u D_v x)) / 2
theorem charRootMinus_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    charRootMinus J₀ w₁Star D_u D_v x =
      ((modeTrace J₀ w₁Star D_u D_v x : ℂ) -
        TauCeti.PDE.csqrtReal (modeDisc J₀ w₁Star D_u D_v x)) / 2 := by unfold charRootMinus; rfl

@[simp] theorem charRootPlus_re (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    (charRootPlus J₀ w₁Star D_u D_v x).re =
      (modeTrace J₀ w₁Star D_u D_v x +
        Real.sqrt (max (modeDisc J₀ w₁Star D_u D_v x) 0)) / 2 := by simp [charRootPlus_def, add_div]
@[simp] theorem charRootMinus_re (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    (charRootMinus J₀ w₁Star D_u D_v x).re =
      (modeTrace J₀ w₁Star D_u D_v x -
        Real.sqrt (max (modeDisc J₀ w₁Star D_u D_v x) 0)) / 2 := by
  simp [charRootMinus_def, sub_div]

/-- Dispersion relation `ρ(x) = max (Re λ_+(x)) (Re λ_-(x))`. -/
noncomputable def dispersionRel (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) : ℝ :=
  max (charRootPlus J₀ w₁Star D_u D_v x).re (charRootMinus J₀ w₁Star D_u D_v x).re
theorem dispersionRel_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    dispersionRel J₀ w₁Star D_u D_v x =
      max (charRootPlus J₀ w₁Star D_u D_v x).re (charRootMinus J₀ w₁Star D_u D_v x).re := by
  unfold dispersionRel; rfl

/-- The trace of `modeMatrix J₀ w₁Star D_u D_v x` equals `modeTrace J₀ w₁Star D_u D_v x`. -/
theorem modeMatrix_trace (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    (modeMatrix J₀ w₁Star D_u D_v x).trace = modeTrace J₀ w₁Star D_u D_v x := by
  simp [Matrix.trace_fin_two, modeMatrix_apply, modeTrace_apply]; ring

/-- The determinant of `modeMatrix J₀ w₁Star D_u D_v x` equals `modeDet J₀ w₁Star D_u D_v x`. -/
theorem modeMatrix_det (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    (modeMatrix J₀ w₁Star D_u D_v x).det = modeDet J₀ w₁Star D_u D_v x := by
  simp [Matrix.det_fin_two, modeMatrix_apply, modeDet_apply]; ring

/-- Characteristic polynomial of `modeMatrix J₀ w₁Star D_u D_v x`. -/
theorem modeMatrix_charpoly (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    (modeMatrix J₀ w₁Star D_u D_v x).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (modeTrace J₀ w₁Star D_u D_v x) * Polynomial.X +
        Polynomial.C (modeDet J₀ w₁Star D_u D_v x) := by
  rw [Matrix.charpoly_fin_two, modeMatrix_trace, modeMatrix_det]

/-- Complex roots of `(modeMatrix J₀ w₁Star D_u D_v x).charpoly` are `charRootPlus` and
`charRootMinus`. -/
theorem aeval_modeMatrix_charpoly_eq_zero_iff (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v x : ℝ) (μ : ℂ) :
    Polynomial.aeval μ (modeMatrix J₀ w₁Star D_u D_v x).charpoly = 0 ↔
      μ = charRootPlus J₀ w₁Star D_u D_v x ∨ μ = charRootMinus J₀ w₁Star D_u D_v x := by
  rw [modeMatrix_charpoly]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Complex.coe_algebraMap]
  have hsq : TauCeti.PDE.csqrtReal (modeDisc J₀ w₁Star D_u D_v x) ^ 2 =
      ((modeTrace J₀ w₁Star D_u D_v x : ℝ) : ℂ) ^ 2 -
        4 * ((modeDet J₀ w₁Star D_u D_v x : ℝ) : ℂ) := by
    rw [TauCeti.PDE.csqrtReal_sq, modeDisc_def]; push_cast; ring
  have hfac : μ ^ 2 - ((modeTrace J₀ w₁Star D_u D_v x : ℝ) : ℂ) * μ +
      ((modeDet J₀ w₁Star D_u D_v x : ℝ) : ℂ) =
      (μ - charRootPlus J₀ w₁Star D_u D_v x) * (μ - charRootMinus J₀ w₁Star D_u D_v x) := by
    rw [charRootPlus_def, charRootMinus_def]; linear_combination (1 / 4 : ℂ) * hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The real part of `charRootMinus` never exceeds that of `charRootPlus`. -/
theorem charRootMinus_re_le_charRootPlus_re (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v x : ℝ) :
    (charRootMinus J₀ w₁Star D_u D_v x).re ≤ (charRootPlus J₀ w₁Star D_u D_v x).re := by
  rw [charRootMinus_re, charRootPlus_re]
  linarith [Real.sqrt_nonneg (max (modeDisc J₀ w₁Star D_u D_v x) 0)]

/-- The dispersion relation equals the real part of `charRootPlus`. -/
theorem dispersionRel_eq_charRootPlus_re (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    dispersionRel J₀ w₁Star D_u D_v x = (charRootPlus J₀ w₁Star D_u D_v x).re := by
  rw [dispersionRel_def, max_eq_left (charRootMinus_re_le_charRootPlus_re J₀ w₁Star D_u D_v x)]

/-- When `J₀.trace < 0`, `w₁* > 0`, `D_u > 0`, `D_v > 0`, and `x ≤ 0`, the mode trace is
strictly negative. -/
theorem modeTrace_neg_of_nonpos {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {w₁Star D_u D_v x : ℝ}
    (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v) (hx : x ≤ 0) :
    modeTrace J₀ w₁Star D_u D_v x < 0 := by
  rw [modeTrace_apply]
  have hwx : w₁Star * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le hx
  have hsum : 0 < D_u + D_v := add_pos hDu hDv
  nlinarith

/-- Under negative mode trace, `dispersionRel > 0` if and only if `modeDet < 0`. -/
theorem dispersionRel_pos_iff_modeDet_neg {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {w₁Star D_u D_v x : ℝ}
    (htr : modeTrace J₀ w₁Star D_u D_v x < 0) :
    0 < dispersionRel J₀ w₁Star D_u D_v x ↔ modeDet J₀ w₁Star D_u D_v x < 0 := by
  rw [dispersionRel_eq_charRootPlus_re, charRootPlus_re, modeDisc_def]
  set tr := modeTrace J₀ w₁Star D_u D_v x; set dt := modeDet J₀ w₁Star D_u D_v x
  refine ⟨fun hpos ↦ ?_, fun hdt ↦ ?_⟩
  · by_contra hdt_nn; push Not at hdt_nn
    have hsqrt : Real.sqrt (max (tr ^ 2 - 4 * dt) 0) ≤ -tr :=
      (Real.sqrt_le_sqrt (max_le (by linarith) (sq_nonneg tr))).trans_eq
        ((Real.sqrt_sq_eq_abs tr).trans (abs_of_neg htr))
    linarith
  · have hdisc_pos : 0 < tr ^ 2 - 4 * dt := by nlinarith [sq_nonneg tr]
    rw [max_eq_left hdisc_pos.le]
    have hgt : -tr < Real.sqrt (tr ^ 2 - 4 * dt) :=
      ((abs_of_neg htr).symm.trans (Real.sqrt_sq_eq_abs tr).symm).trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg tr) (by linarith))
    linarith

/-- Under negative mode trace, `modeMatrix J₀ w₁Star D_u D_v x` is Hurwitz stable if and only if
`0 < modeDet J₀ w₁Star D_u D_v x`. -/
theorem modeMatrix_isHurwitzStable_iff_modeDet_pos {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁Star D_u D_v x : ℝ} (htr : modeTrace J₀ w₁Star D_u D_v x < 0) :
    (modeMatrix J₀ w₁Star D_u D_v x).IsHurwitzStable ↔ 0 < modeDet J₀ w₁Star D_u D_v x := by
  rw [Matrix.isHurwitzStable_iff]
  simp_rw [aeval_modeMatrix_charpoly_eq_zero_iff]
  have hiff_top : (∀ z : ℂ, (z = charRootPlus J₀ w₁Star D_u D_v x ∨
      z = charRootMinus J₀ w₁Star D_u D_v x) → z.re < 0) ↔
      dispersionRel J₀ w₁Star D_u D_v x < 0 := by
    rw [dispersionRel_eq_charRootPlus_re]
    refine ⟨fun h ↦ h _ (Or.inl rfl), fun h z hz ↦ ?_⟩
    rcases hz with rfl | rfl
    · exact h
    · exact (charRootMinus_re_le_charRootPlus_re J₀ w₁Star D_u D_v x).trans_lt h
  rw [hiff_top, dispersionRel_eq_charRootPlus_re, charRootPlus_re, modeDisc_def]
  set tr := modeTrace J₀ w₁Star D_u D_v x; set dt := modeDet J₀ w₁Star D_u D_v x
  refine ⟨fun hneg ↦ ?_, fun hdt ↦ ?_⟩
  · by_contra hdt_le; push Not at hdt_le
    have hsqrt : -tr ≤ Real.sqrt (max (tr ^ 2 - 4 * dt) 0) :=
      ((abs_of_neg htr).symm.trans (Real.sqrt_sq_eq_abs tr).symm).trans_le
        (Real.sqrt_le_sqrt ((show tr ^ 2 ≤ tr ^ 2 - 4 * dt by linarith).trans (le_max_left _ _)))
    linarith
  · have hmax_lt : max (tr ^ 2 - 4 * dt) 0 < tr ^ 2 :=
      max_lt (by linarith) (sq_pos_of_neg htr)
    have hsqrt : Real.sqrt (max (tr ^ 2 - 4 * dt) 0) < -tr :=
      (Real.sqrt_lt_sqrt (le_max_right _ _) hmax_lt).trans_eq
        ((Real.sqrt_sq_eq_abs tr).trans (abs_of_neg htr))
    linarith

private lemma exists_ne_zero_real_mulVec_eq_zero_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : B.det = 0) : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ B *ᵥ v = 0 := by
  rw [Matrix.det_fin_two] at hdet
  by_cases hrow0 : B 0 0 = 0 ∧ B 0 1 = 0
  · by_cases hrow1 : B 1 0 = 0 ∧ B 1 1 = 0
    · exact ⟨![1, 0], fun hc ↦ one_ne_zero (congrFun hc 0), funext (Fin.forall_fin_two.mpr
        ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2],
         by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow1.1, hrow1.2]⟩)⟩
    · exact ⟨![-B 1 1, B 1 0], fun hc ↦ hrow1 ⟨congrFun hc 1, neg_eq_zero.mp (congrFun hc 0)⟩,
        funext (Fin.forall_fin_two.mpr
          ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2],
           by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩)⟩
  · refine ⟨![-B 0 1, B 0 0], fun hc ↦ hrow0 ⟨congrFun hc 1, neg_eq_zero.mp (congrFun hc 0)⟩,
      funext (Fin.forall_fin_two.mpr
        ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring, ?_⟩)⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
    linear_combination hdet

/-- Whenever `modeDet J₀ w₁Star D_u D_v x < 0`, `modeMatrix J₀ w₁Star D_u D_v x` has a strictly
positive real eigenvalue `lam > 0` with a nonzero real eigenvector `v : Fin 2 → ℝ`. -/
theorem modeMatrix_exists_pos_eigenvalue_of_modeDet_neg {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁Star D_u D_v x : ℝ} (hdt : modeDet J₀ w₁Star D_u D_v x < 0) :
    ∃ (lam : ℝ) (v : Fin 2 → ℝ),
      0 < lam ∧ v ≠ 0 ∧ modeMatrix J₀ w₁Star D_u D_v x *ᵥ v = lam • v := by
  set tr := modeTrace J₀ w₁Star D_u D_v x; set dt := modeDet J₀ w₁Star D_u D_v x
  have hdisc_pos : 0 < tr ^ 2 - 4 * dt := by nlinarith [sq_nonneg tr]
  let lam : ℝ := (tr + Real.sqrt (tr ^ 2 - 4 * dt)) / 2
  have hlam_pos : 0 < lam := by
    have hgt : |tr| < Real.sqrt (tr ^ 2 - 4 * dt) :=
      (Real.sqrt_sq_eq_abs tr).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg tr) (by linarith))
    have hneg_tr : -tr ≤ |tr| := neg_le_abs tr
    dsimp [lam]; linarith
  have hquad : lam ^ 2 - tr * lam + dt = 0 := by
    have hsq : Real.sqrt (tr ^ 2 - 4 * dt) ^ 2 = tr ^ 2 - 4 * dt := Real.sq_sqrt hdisc_pos.le
    dsimp [lam]; linear_combination (1 / 4 : ℝ) * hsq
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    modeMatrix J₀ w₁Star D_u D_v x - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hBdet : B.det = 0 := by
    have hdetM := modeMatrix_det J₀ w₁Star D_u D_v x
    have htrM := modeMatrix_trace J₀ w₁Star D_u D_v x
    change _ = dt at hdetM; change _ = tr at htrM
    rw [Matrix.det_fin_two] at hdetM ⊢; rw [Matrix.trace_fin_two] at htrM
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, mul_one, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
    linear_combination hquad + hdetM - lam * htrM
  obtain ⟨v, hv, hBv⟩ := exists_ne_zero_real_mulVec_eq_zero_fin_two B hBdet
  refine ⟨lam, v, hlam_pos, hv, sub_eq_zero.mp ?_⟩
  simpa [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hBv

end ModeDispersion

section ContinuousTuringBand

/-- Continuous Turing instability conditions Eq. (14) (`MainDocument.tex:256–261`):
`J₀.det - (D_u J₀ 1 1 + D_v J₀ 0 0)^2 / (4 D_u D_v) < 0` and `0 < D_u J₀ 1 1 + D_v J₀ 0 0`. -/
def IsContinuousTuringUnstable (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) : Prop :=
  J₀.det - (D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 / (4 * D_u * D_v) < 0 ∧
    0 < D_u * J₀ 1 1 + D_v * J₀ 0 0
theorem isContinuousTuringUnstable_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) :
    IsContinuousTuringUnstable J₀ D_u D_v =
      (J₀.det - (D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 / (4 * D_u * D_v) < 0 ∧
        0 < D_u * J₀ 1 1 + D_v * J₀ 0 0) := by unfold IsContinuousTuringUnstable; rfl

/-- Lower boundary `Λ_-` of the unstable Laplacian-eigenvalue interval. -/
noncomputable def unstableBandLower (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v : ℝ) : ℝ :=
  (-(D_u * J₀ 1 1 + D_v * J₀ 0 0) -
    Real.sqrt ((D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 - 4 * D_u * D_v * J₀.det)) /
    (2 * w₁Star * D_u * D_v)
theorem unstableBandLower_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) :
    unstableBandLower J₀ w₁Star D_u D_v =
      (-(D_u * J₀ 1 1 + D_v * J₀ 0 0) -
        Real.sqrt ((D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 - 4 * D_u * D_v * J₀.det)) /
        (2 * w₁Star * D_u * D_v) := by unfold unstableBandLower; rfl

/-- Upper boundary `Λ_+` of the unstable Laplacian-eigenvalue interval. -/
noncomputable def unstableBandUpper (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v : ℝ) : ℝ :=
  (-(D_u * J₀ 1 1 + D_v * J₀ 0 0) +
    Real.sqrt ((D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 - 4 * D_u * D_v * J₀.det)) /
    (2 * w₁Star * D_u * D_v)
theorem unstableBandUpper_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) :
    unstableBandUpper J₀ w₁Star D_u D_v =
      (-(D_u * J₀ 1 1 + D_v * J₀ 0 0) +
        Real.sqrt ((D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 - 4 * D_u * D_v * J₀.det)) /
        (2 * w₁Star * D_u * D_v) := by unfold unstableBandUpper; rfl

private lemma modeDet_eq_vertex_form {w₁Star D_u D_v : ℝ}
    (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v) (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    let B := D_u * J₀ 1 1 + D_v * J₀ 0 0
    modeDet J₀ w₁Star D_u D_v x =
      (J₀.det - B ^ 2 / (4 * D_u * D_v)) +
        (w₁Star ^ 2 * D_u * D_v) * (x + B / (2 * w₁Star * D_u * D_v)) ^ 2 := by
  intro B; rw [modeDet_apply]; field_simp [hw.ne', hDu.ne', hDv.ne']; ring

/-- Existence of a non-positive `x ≤ 0` with `modeDet J₀ w₁Star D_u D_v x < 0` is equivalent to
the continuous Turing instability condition Eq. (14). -/
theorem exists_nonpos_modeDet_neg_iff_isContinuousTuringUnstable {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁Star D_u D_v : ℝ} (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v) (hdet : 0 < J₀.det) :
    (∃ x ≤ 0, modeDet J₀ w₁Star D_u D_v x < 0) ↔ IsContinuousTuringUnstable J₀ D_u D_v := by
  set B := D_u * J₀ 1 1 + D_v * J₀ 0 0; rw [isContinuousTuringUnstable_def]
  refine ⟨fun ⟨x, hx, hmd⟩ ↦ ?_, fun ⟨hmin, hB⟩ ↦ ?_⟩
  · have hv := modeDet_eq_vertex_form hw hDu hDv J₀ x; dsimp only at hv
    have hsq : 0 ≤ (w₁Star ^ 2 * D_u * D_v) * (x + B / (2 * w₁Star * D_u * D_v)) ^ 2 := by
      positivity
    refine ⟨by linarith, ?_⟩
    rw [modeDet_apply] at hmd
    have hmul : (w₁Star * x) * B < 0 := by
      nlinarith [show 0 ≤ w₁Star ^ 2 * D_u * D_v * x ^ 2 by positivity]
    by_contra hB_le; push Not at hB_le; nlinarith [mul_nonpos_of_nonneg_of_nonpos hw.le hx]
  · refine ⟨-B / (2 * w₁Star * D_u * D_v), div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity), ?_⟩
    have hv := modeDet_eq_vertex_form hw hDu hDv J₀ (-B / (2 * w₁Star * D_u * D_v))
    dsimp only at hv; rw [hv, show -B / (2 * w₁Star * D_u * D_v) + B / (2 * w₁Star * D_u * D_v) = 0
      by ring]; linarith

/-- Under `IsContinuousTuringUnstable J₀ D_u D_v`, the unstable band endpoints satisfy
`Λ_- < Λ_+`. -/
theorem unstableBandLower_lt_unstableBandUpper {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁Star D_u D_v : ℝ} (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v) :
    unstableBandLower J₀ w₁Star D_u D_v < unstableBandUpper J₀ w₁Star D_u D_v := by
  obtain ⟨hmin, _⟩ := isContinuousTuringUnstable_def J₀ D_u D_v ▸ hT
  have hdisc : 0 < (D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 - 4 * D_u * D_v * J₀.det := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * D_u * D_v)).mp (sub_neg.mp hmin); linarith
  have hsqrt := Real.sqrt_pos.mpr hdisc
  rw [unstableBandLower_def, unstableBandUpper_def]
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * w₁Star * D_u * D_v)).mpr (by linarith)

/-- Under `IsContinuousTuringUnstable J₀ D_u D_v` and `0 < J₀.det`, `Λ_+ < 0`. -/
theorem unstableBandUpper_neg {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {w₁Star D_u D_v : ℝ}
    (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v) (hdet : 0 < J₀.det)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v) :
    unstableBandUpper J₀ w₁Star D_u D_v < 0 := by
  obtain ⟨_, hB⟩ := isContinuousTuringUnstable_def J₀ D_u D_v ▸ hT
  set B := D_u * J₀ 1 1 + D_v * J₀ 0 0
  have hlt : B ^ 2 - 4 * D_u * D_v * J₀.det < B ^ 2 := by
    nlinarith [mul_pos (mul_pos (by positivity : (0 : ℝ) < 4) hDu) (mul_pos hDv hdet)]
  have hsqrt : Real.sqrt (B ^ 2 - 4 * D_u * D_v * J₀.det) < B := by
    by_cases hnn : 0 ≤ B ^ 2 - 4 * D_u * D_v * J₀.det
    · exact (Real.sqrt_lt_sqrt hnn hlt).trans_eq ((Real.sqrt_sq_eq_abs B).trans (abs_of_pos hB))
    · push Not at hnn; rw [Real.sqrt_eq_zero_of_nonpos hnn.le]; exact hB
  rw [unstableBandUpper_def]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Under `IsContinuousTuringUnstable J₀ D_u D_v` and `0 < J₀.det`, `Λ_- < 0`. -/
theorem unstableBandLower_neg {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {w₁Star D_u D_v : ℝ}
    (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v) (hdet : 0 < J₀.det)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v) :
    unstableBandLower J₀ w₁Star D_u D_v < 0 :=
  (unstableBandLower_lt_unstableBandUpper hw hDu hDv hT).trans
    (unstableBandUpper_neg hw hDu hDv hdet hT)

private lemma modeDet_eq_factored {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {w₁Star D_u D_v : ℝ}
    (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v) (x : ℝ) :
    modeDet J₀ w₁Star D_u D_v x =
      (w₁Star ^ 2 * D_u * D_v) *
        (x - unstableBandLower J₀ w₁Star D_u D_v) *
        (x - unstableBandUpper J₀ w₁Star D_u D_v) := by
  obtain ⟨hmin, _⟩ := isContinuousTuringUnstable_def J₀ D_u D_v ▸ hT
  set B := D_u * J₀ 1 1 + D_v * J₀ 0 0
  have hdisc : 0 < B ^ 2 - 4 * D_u * D_v * J₀.det := by
    have hlt := sub_neg.mp hmin
    rw [lt_div_iff₀ (by positivity : 0 < 4 * D_u * D_v)] at hlt; linarith
  let s := Real.sqrt (B ^ 2 - 4 * D_u * D_v * J₀.det)
  have hs2 : s ^ 2 = B ^ 2 - 4 * D_u * D_v * J₀.det := Real.sq_sqrt hdisc.le
  rw [modeDet_apply, unstableBandLower_def, unstableBandUpper_def]
  change J₀.det + w₁Star * x * B + w₁Star ^ 2 * D_u * D_v * x ^ 2 =
    w₁Star ^ 2 * D_u * D_v *
      (x - (-B - s) / (2 * w₁Star * D_u * D_v)) *
      (x - (-B + s) / (2 * w₁Star * D_u * D_v))
  field_simp [hw.ne', hDu.ne', hDv.ne']; linear_combination (1 : ℝ) * hs2

/-- Under `IsContinuousTuringUnstable J₀ D_u D_v`, `modeDet J₀ w₁Star D_u D_v x < 0` holds if
and only if `x ∈ Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v)
(unstableBandUpper J₀ w₁Star D_u D_v)`. -/
theorem modeDet_neg_iff_mem_Ioo_unstableBand {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁Star D_u D_v x : ℝ} (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v) :
    modeDet J₀ w₁Star D_u D_v x < 0 ↔
      x ∈ Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v) := by
  have hlt := unstableBandLower_lt_unstableBandUpper hw hDu hDv hT
  rw [modeDet_eq_factored hw hDu hDv hT x, Set.mem_Ioo]
  set Λ₁ := unstableBandLower J₀ w₁Star D_u D_v; set Λ₂ := unstableBandUpper J₀ w₁Star D_u D_v
  refine ⟨fun hneg ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · by_contra hle; push Not at hle
    nlinarith [show 0 < w₁Star ^ 2 * D_u * D_v by positivity,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hle.trans hlt.le))]
  · by_contra hge; push Not at hge
    nlinarith [show 0 < w₁Star ^ 2 * D_u * D_v by positivity,
      mul_nonneg (sub_nonneg.mpr (hlt.le.trans hge)) (sub_nonneg.mpr hge)]
  · exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr h1)) (sub_neg.mpr h2)

/-- For `J₀.trace < 0` and `x ≤ 0`, `0 < dispersionRel J₀ w₁Star D_u D_v x` holds if and only
if `x ∈ Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v)`. -/
theorem dispersionRel_pos_iff_mem_Ioo_unstableBand {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁Star D_u D_v x : ℝ} (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u)
    (hDv : 0 < D_v) (hT : IsContinuousTuringUnstable J₀ D_u D_v) (hx : x ≤ 0) :
    0 < dispersionRel J₀ w₁Star D_u D_v x ↔
      x ∈ Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v) :=
  (dispersionRel_pos_iff_modeDet_neg (modeTrace_neg_of_nonpos htr hw hDu hDv hx)).trans
    (modeDet_neg_iff_mem_Ioo_unstableBand hw hDu hDv hT)

end ContinuousTuringBand

section NetworkTuringInstability

variable {V : Type*}

private lemma exists_unstable_mode_eigenpair [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ) {w₁Star D_u D_v : ℝ}
    (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (heig : ∃ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∈
      Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v)) :
    ∃ (α : V) (lam : ℝ) (v : Fin 2 → ℝ), 0 < lam ∧ v ≠ 0 ∧
      modeMatrix J₀ w₁Star D_u D_v ((unweightedLaplacian_isHermitian G).eigenvalues α) *ᵥ v =
        lam • v := by
  obtain ⟨α, hα⟩ := heig
  obtain ⟨lam, v, hlam, hv, hmv⟩ := modeMatrix_exists_pos_eigenvalue_of_modeDet_neg
    ((modeDet_neg_iff_mem_Ioo_unstableBand hw hDu hDv hT).mpr hα)
  exact ⟨α, lam, v, hlam, hv, hmv⟩

/-- **Network Turing instability**: if `IsContinuousTuringUnstable`
holds and at least one eigenvalue `Λ^(α)` of `unweightedLaplacian G` falls inside `(Λ_-, Λ_+)`,
then `linearizedSystemMatrix` admits a strictly positive real eigenvalue `lam > 0`. -/
theorem exists_pos_eigenvalue_of_eigenvalue_mem_unstableBand [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v AStar dwk : ℝ)
    (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (heig : ∃ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∈
      Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v)) :
    ∃ (lam : ℝ) (z : (V × Fin 2) ⊕ (V × V) → ℝ),
      0 < lam ∧ z ≠ 0 ∧
      linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk *ᵥ z = lam • z := by
  obtain ⟨α, lam, v, hlam, hv, hmv⟩ := exists_unstable_mode_eigenpair G J₀ hw hDu hDv hT heig
  exact exists_pos_eigenvalue_linearizedSystemMatrix_of_modeMatrix G J₀ w₁Star D_u D_v AStar dwk
    α hlam hv hmv

/-- **Block-lower-triangular network Turing instability (`Appendix C`)**: when `c_w ≤ 0` and a
Laplacian eigenvalue falls in `(Λ_-, Λ_+)`,
`linearizedBlockLowerMatrix` admits a strictly positive real eigenvalue `lam > 0`. -/
theorem exists_pos_eigenvalue_linearizedBlockLowerMatrix_of_eigenvalue_mem_unstableBand
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v : ℝ) (C : Matrix (V × V) (V × Fin 2) ℝ) {c_w : ℝ} (hcw : c_w ≤ 0)
    (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (heig : ∃ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∈
      Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v)) :
    ∃ (lam : ℝ) (z : (V × Fin 2) ⊕ (V × V) → ℝ),
      0 < lam ∧ z ≠ 0 ∧
      linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w *ᵥ z = lam • z := by
  obtain ⟨α, lam, v, hlam, hv, hmv⟩ := exists_unstable_mode_eigenpair G J₀ hw hDu hDv hT heig
  exact exists_pos_eigenvalue_linearizedBlockLowerMatrix_of_modeMatrix G J₀ w₁Star D_u D_v C hcw
    α hlam hv hmv

/-- **Lyapunov instability of the full coupled linearized ODE** whenever a Laplacian eigenvalue
falls inside `(Λ_-, Λ_+)`. -/
theorem not_lyapunov_stable_linearizedSystem_of_eigenvalue_mem_unstableBand
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v AStar dwk : ℝ) (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (heig : ∃ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∈
      Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v))
    {g x : ℝ → ((V × Fin 2) ⊕ (V × V)) → ℝ}
    (hx : ODE.IsLinearSol
      (LinearMap.toContinuousLinearMap
        (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin) g x)
    (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ → ((V × Fin 2) ⊕ (V × V)) → ℝ,
      ODE.IsLinearSol
        (LinearMap.toContinuousLinearMap
          (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin) g y ∧
      ‖y t₀ - x t₀‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t - x t‖ := by
  obtain ⟨α, lam, v, hlam, hv, hmv⟩ := exists_unstable_mode_eigenpair G J₀ hw hDu hDv hT heig
  exact not_lyapunov_stable_linearizedSystem G J₀ w₁Star D_u D_v AStar dwk α hlam hv hmv hx t₀ hδ

/-- **Failure of uniform stability for the full coupled linearized ODE** whenever a Laplacian
eigenvalue falls inside `(Λ_-, Λ_+)`. -/
theorem not_isUniformlyStable_linearizedSystem_of_eigenvalue_mem_unstableBand
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v AStar dwk : ℝ) (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (heig : ∃ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∈
      Set.Ioo (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v))
    (g x : ℝ → ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    ¬ ODE.IsUniformlyStable
      (LinearMap.toContinuousLinearMap
        (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin) g x := by
  obtain ⟨α, lam, v, hlam, hv, hmv⟩ := exists_unstable_mode_eigenpair G J₀ hw hDu hDv hT heig
  exact not_isUniformlyStable_linearizedSystem G J₀ w₁Star D_u D_v AStar dwk α hlam hv hmv g x

/-- **Discrete spectral gap stabilization**: even when `IsContinuousTuringUnstable` holds, if
every Laplacian eigenvalue `Λ^(α)` lies outside `[Λ_-, Λ_+]`, `reactionDiffBlock` is Hurwitz
stable (`MainDocument.tex:645`). -/
theorem isHurwitzStable_reactionDiffBlock_of_forall_eigenvalue_not_mem [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (hnot : ∀ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∉
      Set.Icc (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v)) :
    (reactionDiffBlock G J₀ w₁Star D_u D_v).IsHurwitzStable := by
  rw [isHurwitzStable_reactionDiffBlock_iff]; intro α
  set x := (unweightedLaplacian_isHermitian G).eigenvalues α
  have htr_x : modeTrace J₀ w₁Star D_u D_v x < 0 :=
    modeTrace_neg_of_nonpos htr hw hDu hDv (unweightedLaplacian_eigenvalue_nonpos G α)
  rw [modeMatrix_isHurwitzStable_iff_modeDet_pos htr_x, modeDet_eq_factored hw hDu hDv hT x]
  have hlt := unstableBandLower_lt_unstableBandUpper hw hDu hDv hT
  have hx : x ∉
      Set.Icc (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v) :=
    hnot α
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlow | hhigh
  · exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlow)) (sub_neg.mpr (hlow.trans hlt))
  · exact mul_pos (mul_pos (by positivity) (sub_pos.mpr (hlt.trans hhigh))) (sub_pos.mpr hhigh)

/-- **Active-edge Hurwitz stability outside `[Λ_-, Λ_+]`**: when `c_w < 0`, `G.edgeFinset.Nonempty`,
and every Laplacian eigenvalue lies outside `[Λ_-, Λ_+]`, `activeEdgeMatrix` is Hurwitz stable. -/
theorem isHurwitzStable_activeEdgeMatrix_of_forall_eigenvalue_not_mem [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hedge : G.edgeFinset.Nonempty)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C_act : Matrix {p : V × V // G.Adj p.1 p.2} (V × Fin 2) ℝ) {c_w : ℝ} (hcw : c_w < 0)
    (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (hnot : ∀ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∉
      Set.Icc (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v)) :
    (activeEdgeMatrix G J₀ w₁Star D_u D_v C_act c_w).IsHurwitzStable :=
  (isHurwitzStable_activeEdgeMatrix_iff G hedge J₀ w₁Star D_u D_v C_act c_w).mpr
    ⟨hcw, (isHurwitzStable_reactionDiffBlock_iff G J₀ w₁Star D_u D_v).mp
      (isHurwitzStable_reactionDiffBlock_of_forall_eigenvalue_not_mem G J₀ w₁Star D_u D_v
        htr hw hDu hDv hT hnot)⟩

/-- **Necessity of `IsContinuousTuringUnstable` for network Turing instability**: if
`¬ IsContinuousTuringUnstable J₀ D_u D_v` and no Laplacian mode hits a zero-determinant
tangency (`modeDet ... ≠ 0`), then `reactionDiffBlock` is Hurwitz stable on every finite graph. -/
theorem isHurwitzStable_reactionDiffBlock_of_not_isContinuousTuringUnstable
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁Star D_u D_v : ℝ) (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u)
    (hDv : 0 < D_v) (hdet : 0 < J₀.det) (hnotT : ¬ IsContinuousTuringUnstable J₀ D_u D_v)
    (hnondeg : ∀ α : V, modeDet J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α) ≠ 0) :
    (reactionDiffBlock G J₀ w₁Star D_u D_v).IsHurwitzStable := by
  rw [isHurwitzStable_reactionDiffBlock_iff]; intro α
  set x := (unweightedLaplacian_isHermitian G).eigenvalues α
  have hx_le : x ≤ 0 := unweightedLaplacian_eigenvalue_nonpos G α
  rw [modeMatrix_isHurwitzStable_iff_modeDet_pos (modeTrace_neg_of_nonpos htr hw hDu hDv hx_le)]
  refine lt_of_le_of_ne ?_ (hnondeg α).symm
  by_contra hlt; push Not at hlt
  exact hnotT ((exists_nonpos_modeDet_neg_iff_isContinuousTuringUnstable hw hDu hDv hdet).mp
    ⟨x, hx_le, hlt⟩)

/-- **Nonlinear local exponential stability outside `[Λ_-, Λ_+]`**: when `A* k'(w₁*) < 0`,
`G.edgeFinset.Nonempty`, and every Laplacian eigenvalue lies outside `[Λ_-, Λ_+]`, the active-edge
nonlinear ODE `adaptiveSystemActiveRHS` is locally exponentially stable around
`homogEquilibriumActiveState G uStar vStar w₁Star`. -/
theorem exists_ball_localExpDecay_adaptiveSystem_of_forall_eigenvalue_not_mem
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedge : G.edgeFinset.Nonempty) (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star)
    (hcw : AStar * dwk < 0) (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u)
    (hDv : 0 < D_v) (hT : IsContinuousTuringUnstable J₀ D_u D_v)
    (hnot : ∀ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α ∉
      Set.Icc (unstableBandLower J₀ w₁Star D_u D_v) (unstableBandUpper J₀ w₁Star D_u D_v))
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ,
        ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            (adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k (y t))
            (Set.Ici 0) t) →
        ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ < r ∧
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ ≤
            K * Real.exp (-α * t) *
              ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ :=
  exists_ball_localExpDecay_adaptiveSystem G hedge f g J₀ D_u D_v uStar vStar AStar w₁Star dwk k
    hf hg hk hfderiv hkderiv hcw
    ((isHurwitzStable_reactionDiffBlock_iff G J₀ w₁Star D_u D_v).mp
      (isHurwitzStable_reactionDiffBlock_of_forall_eigenvalue_not_mem G J₀ w₁Star D_u D_v
        htr hw hDu hDv hT hnot))
    hr

/-- **Nonlinear local exponential stability when continuous Turing instability fails**: under
`A* k'(w₁*) < 0`, `¬ IsContinuousTuringUnstable J₀ D_u D_v`, and nondegeneracy `modeDet ≠ 0`,
`adaptiveSystemActiveRHS` is locally exponentially stable around
`homogEquilibriumActiveState G uStar vStar w₁Star`. -/
theorem exists_ball_localExpDecay_adaptiveSystem_of_not_isContinuousTuringUnstable
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedge : G.edgeFinset.Nonempty) (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star)
    (hcw : AStar * dwk < 0) (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u)
    (hDv : 0 < D_v) (hdet : 0 < J₀.det) (hnotT : ¬ IsContinuousTuringUnstable J₀ D_u D_v)
    (hnondeg : ∀ α : V, modeDet J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α) ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ,
        ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            (adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k (y t))
            (Set.Ici 0) t) →
        ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ < r ∧
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ ≤
            K * Real.exp (-α * t) *
              ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ :=
  exists_ball_localExpDecay_adaptiveSystem G hedge f g J₀ D_u D_v uStar vStar AStar w₁Star dwk k
    hf hg hk hfderiv hkderiv hcw
    ((isHurwitzStable_reactionDiffBlock_iff G J₀ w₁Star D_u D_v).mp
      (isHurwitzStable_reactionDiffBlock_of_not_isContinuousTuringUnstable G J₀ w₁Star D_u D_v
        htr hw hDu hDv hdet hnotT hnondeg))
    hr

end NetworkTuringInstability

section GiererMeinhardt

/-- **Activator–inhibitor opposite-sign condition (`MainDocument.tex:262–263`)**:
if `J₀.trace < 0`, `0 < D_u`, `0 < D_v`, and `0 < D_u * J₀ 1 1 + D_v * J₀ 0 0`, then
`J₀ 0 0 * J₀ 1 1 < 0`. -/
theorem activator_inhibitor_opposite_sign {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {D_u D_v : ℝ}
    (htr : J₀.trace < 0) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hlin : 0 < D_u * J₀ 1 1 + D_v * J₀ 0 0) :
    J₀ 0 0 * J₀ 1 1 < 0 := by
  rw [Matrix.trace_fin_two] at htr
  rcases lt_trichotomy (J₀ 0 0) 0 with h00_neg | h00_zero | h00_pos
  · exact mul_neg_of_neg_of_pos h00_neg (by nlinarith)
  · simp [h00_zero] at htr hlin; nlinarith
  · exact mul_neg_of_pos_of_neg h00_pos (by linarith)

/-- **Gierer–Meinhardt differential diffusion ratio (`MainDocument.tex:264–266`)**:
for an activator `u` (`0 < J₀ 0 0`) and inhibitor `v` (`J₀ 1 1 < 0`) with `J₀.trace < 0` and
`0 < D_u * J₀ 1 1 + D_v * J₀ 0 0`, `1 < -J₀ 1 1 / J₀ 0 0 < D_v / D_u`. -/
theorem gierer_meinhardt_diffusion_ratio {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {D_u D_v : ℝ}
    (htr : J₀.trace < 0) (hDu : 0 < D_u) (h00 : 0 < J₀ 0 0)
    (hlin : 0 < D_u * J₀ 1 1 + D_v * J₀ 0 0) :
    1 < -J₀ 1 1 / J₀ 0 0 ∧ -J₀ 1 1 / J₀ 0 0 < D_v / D_u := by
  rw [Matrix.trace_fin_two] at htr
  refine ⟨(one_lt_div h00).mpr (by linarith), (div_lt_div_iff₀ h00 hDu).mpr (by linarith)⟩

/-- Bridge between `IsContinuousTuringUnstable J₀ D_u D_v` and the canonical ratio-normalized
predicate `TauCeti.PDE.IsTuringUnstable J₀ (D_v / D_u)`. -/
theorem isContinuousTuringUnstable_iff_isTuringUnstable_div {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {D_u D_v : ℝ} (htr : J₀.trace < 0) (hdet : 0 < J₀.det) (hDu : 0 < D_u) (hDv : 0 < D_v) :
    IsContinuousTuringUnstable J₀ D_u D_v ↔ TauCeti.PDE.IsTuringUnstable J₀ (D_v / D_u) := by
  rw [isContinuousTuringUnstable_def, TauCeti.PDE.isTuringUnstable_iff]
  have hd : 0 < D_v / D_u := div_pos hDv hDu
  have heq1 : (D_v / D_u) * J₀ 0 0 + J₀ 1 1 = (D_u * J₀ 1 1 + D_v * J₀ 0 0) / D_u := by
    field_simp [hDu.ne']; ring
  have heq2 : ((D_v / D_u) * J₀ 0 0 + J₀ 1 1) ^ 2 - 4 * (D_v / D_u) * J₀.det =
      ((D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 - J₀.det * (4 * D_u * D_v)) / D_u ^ 2 := by
    field_simp [hDu.ne']; ring
  have hlin_iff : 0 < D_u * J₀ 1 1 + D_v * J₀ 0 0 ↔ 0 < (D_v / D_u) * J₀ 0 0 + J₀ 1 1 := by
    rw [heq1, div_pos_iff_of_pos_right hDu]
  have hdisc_iff : J₀.det - (D_u * J₀ 1 1 + D_v * J₀ 0 0) ^ 2 / (4 * D_u * D_v) < 0 ↔
      4 * (D_v / D_u) * J₀.det < ((D_v / D_u) * J₀ 0 0 + J₀ 1 1) ^ 2 := by
    rw [sub_neg, lt_div_iff₀ (by positivity : 0 < 4 * D_u * D_v),
      ← sub_pos (b := 4 * (D_v / D_u) * J₀.det), heq2,
      div_pos_iff_of_pos_right (sq_pos_of_pos hDu), sub_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hd, htr, hdet, hlin_iff.mp h2, hdisc_iff.mp h1⟩,
    fun ⟨_, _, _, h2, h1⟩ ↦ ⟨hdisc_iff.mpr h1, hlin_iff.mpr h2⟩⟩
end GiererMeinhardt
end
end Papers.arxiv_2509_10124
