module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2511_23257.AppendixB.CaseN2Even

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Appendix B.3: Odd Kernel Analysis and Real-Zeros Proof for `N = 2` (`arXiv:2511.23257v1`)

Formalization of the `N = 2` odd kernel analysis in Appendix B.3 of Alain Connes and
Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
(`arXiv:2511.23257v1`, `Araki-final-oct25.tex`, lines 1976–2050,
together with `condminus1.pdf`, `condminus2.pdf`, and `condminus3.pdf`).

## Main declarations

- **Rank-1 odd block parametrization**: `proj1Mat`, `bSolOdd`, `zSolOdd`, `tSolOdd`,
  `alpha5_eq_proj1Mat_iff`, `mu5_smul`, `sigma5_smul`, `alpha5_smul`,
  `exists_proj1Mat_of_posSemidef_ker_eq_one`.
- **Restricted even matrix & three positivity conditions**: `sigmaOdd`, `sigmaOdd_eq`,
  `monic_splits_roots_nonneg_iff`, `condOddDet`, `condOddMinors`, `condOddTrace`,
  `det_sigmaOdd_eq`, `minorsSum3_sigmaOdd_eq`, `trace_sigmaOdd_eq`,
  `posSemidef_sigmaOdd_iff_condOdd`, `posDef_sigmaOdd_iff_condOdd`.
- **Angle condition and `arctan` intervals**: `sigmaOdd_posSemidef_imp_angleCond`,
  `exists_posDef_sigmaOdd_iff`, `exists_posSemidef_sigmaOdd_iff`, `exists_condOdd_nonneg_iff`,
  `oddBetaIntervals`, `oddAnglePosCond_on_Ioc_iff`, `neg_cot_not_mem_Icc_of_angleCond`.
- **Main `N = 2` odd real-zeros theorems & witnesses**: `lagrangePoly_two_eq_lagrange5`,
  `qPaperOdd`, `lagrange5_oddEta5_eq_mul_qPaperOdd`, `caseN2Odd_ker_roots_real`,
  `caseN2Odd_intervalFourier_roots_real`, `exists_active_caseN2Odd`,
  `not_caseN2Odd_of_angle_violation`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1976–2050, and
Figures `condminus1.pdf`, `condminus2.pdf`, `condminus3.pdf`.
-/

public section

noncomputable section

open Complex Matrix
open scoped Real

namespace Papers.arxiv_2511_23257.AppendixB

open Papers.arxiv_2511_23257

private lemma sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt2_ne0 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-! ### 1. Rank-1 odd block parametrization `proj1Mat β` -/

/-- Rank-1 orthogonal projection `P_1(β)` on the `2`-dimensional odd subspace. -/
@[expose] def proj1Mat (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (Real.cos β ^ 2) (Real.sin β * Real.cos β)
    (Real.sin β * Real.cos β) (Real.sin β ^ 2)

/-- Definitional formula for `proj1Mat`. -/
theorem proj1Mat_def (β : ℝ) :
    proj1Mat β =
      mat2 (Real.cos β ^ 2) (Real.sin β * Real.cos β)
        (Real.sin β * Real.cos β) (Real.sin β ^ 2) := rfl

@[simp, grind =] theorem proj1Mat_apply_zero_zero (β : ℝ) :
    proj1Mat β 0 0 = Real.cos β ^ 2 := rfl
@[simp, grind =] theorem proj1Mat_apply_zero_one (β : ℝ) :
    proj1Mat β 0 1 = Real.sin β * Real.cos β := rfl
@[simp, grind =] theorem proj1Mat_apply_one_zero (β : ℝ) :
    proj1Mat β 1 0 = Real.sin β * Real.cos β := rfl
@[simp, grind =] theorem proj1Mat_apply_one_one (β : ℝ) :
    proj1Mat β 1 1 = Real.sin β ^ 2 := rfl

/-- `proj1Mat β` is symmetric. -/
@[simp, grind =]
theorem proj1Mat_transpose (β : ℝ) : (proj1Mat β)ᵀ = proj1Mat β := by
  rw [proj1Mat_def, mat2_transpose]

/-- The trace of `proj1Mat β` is `1`. -/
@[simp, grind =]
theorem proj1Mat_trace (β : ℝ) : (proj1Mat β).trace = 1 := by
  rw [proj1Mat_def, trace_mat2, Real.cos_sq_add_sin_sq]

/-- The determinant of `proj1Mat β` is `0`. -/
@[simp, grind =]
theorem proj1Mat_det (β : ℝ) : (proj1Mat β).det = 0 := by
  rw [proj1Mat_def, det_mat2]; ring

/-- `proj1Mat β` is positive semidefinite for every `β : ℝ`. -/
theorem proj1Mat_posSemidef (β : ℝ) : (proj1Mat β).PosSemidef :=
  posSemidef_mat2_iff_trace_det.mpr
    ⟨proj1Mat_transpose β, by rw [proj1Mat_trace]; norm_num, by rw [proj1Mat_det]⟩

/-- The vector `[-sin β, cos β]` lies in the kernel of `proj1Mat β`. -/
theorem proj1Mat_mulVec_ker (β : ℝ) : proj1Mat β *ᵥ ![-Real.sin β, Real.cos β] = 0 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, proj1Mat_apply_zero_zero,
      proj1Mat_apply_zero_one, proj1Mat_apply_one_zero, proj1Mat_apply_one_one] <;>
    ring

/-- Kernel characterization for `proj1Mat β`. -/
theorem proj1Mat_mulVec_eq_zero_iff (β u v : ℝ) :
    proj1Mat β *ᵥ ![u, v] = 0 ↔ Real.cos β * u + Real.sin β * v = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, proj1Mat_apply_zero_zero, proj1Mat_apply_zero_one,
      proj1Mat_apply_one_zero, proj1Mat_apply_one_one, Pi.zero_apply] at h0 h1
    have hcomb : (Real.cos β ^ 2 + Real.sin β ^ 2) * (Real.cos β * u + Real.sin β * v) = 0 := by
      linear_combination Real.cos β * h0 + Real.sin β * h1
    rw [Real.cos_sq_add_sin_sq, one_mul] at hcomb
    exact hcomb
  · intro h
    have h0 : (proj1Mat β *ᵥ ![u, v]) 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, proj1Mat_apply_zero_zero, proj1Mat_apply_zero_one]
      linear_combination Real.cos β * h
    have h1 : (proj1Mat β *ᵥ ![u, v]) 1 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, proj1Mat_apply_one_zero, proj1Mat_apply_one_one]
      linear_combination Real.sin β * h
    ext i; fin_cases i
    · exact h0
    · exact h1

/-- The kernel of `proj1Mat β` has dimension `1`. -/
theorem finrank_ker_proj1Mat (β : ℝ) :
    Module.finrank ℝ (LinearMap.ker (proj1Mat β).mulVecLin) = 1 := by
  have hv_ne : (![-Real.sin β, Real.cos β] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have hs : -Real.sin β = 0 := by simpa using congrFun h0 0
    have hc : Real.cos β = 0 := by simpa using congrFun h0 1
    have hs' : Real.sin β = 0 := by linarith
    have hsc := Real.sin_sq_add_cos_sq β
    rw [hs', hc] at hsc; norm_num at hsc
  have hge1 : 1 ≤ Module.finrank ℝ (LinearMap.ker (proj1Mat β).mulVecLin) :=
    Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
      ⟨![-Real.sin β, Real.cos β], LinearMap.mem_ker.mpr (proj1Mat_mulVec_ker β), hv_ne⟩)
  have hle2 : Module.finrank ℝ (LinearMap.ker (proj1Mat β).mulVecLin) ≤ 2 := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le (LinearMap.ker (proj1Mat β).mulVecLin)
  have hne2 : Module.finrank ℝ (LinearMap.ker (proj1Mat β).mulVecLin) ≠ 2 := fun h2 ↦ by
    have htop : LinearMap.ker (proj1Mat β).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h2)
    have hmem0 : (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker (proj1Mat β).mulVecLin := by
      rw [htop]; trivial
    have hmem1 : (![0, 1] : Fin 2 → ℝ) ∈ LinearMap.ker (proj1Mat β).mulVecLin := by
      rw [htop]; trivial
    have hc : Real.cos β = 0 := by
      have := (proj1Mat_mulVec_eq_zero_iff β 1 0).mp (LinearMap.mem_ker.mp hmem0)
      simpa using this
    have hs : Real.sin β = 0 := by
      have := (proj1Mat_mulVec_eq_zero_iff β 0 1).mp (LinearMap.mem_ker.mp hmem1)
      simpa using this
    have hsc := Real.sin_sq_add_cos_sq β
    rw [hs, hc] at hsc; norm_num at hsc
  omega

/-- Parameter `b(a, β)` solving `α(a, b, y, z, t) = proj1Mat β`. -/
@[expose] def bSolOdd (a β : ℝ) : ℝ := 2 * a + 3 / 2 * Real.sin β * Real.cos β

/-- Definitional formula for `bSolOdd`. -/
theorem bSolOdd_def (a β : ℝ) :
    bSolOdd a β = 2 * a + 3 / 2 * Real.sin β * Real.cos β := rfl

/-- Parameter `z(y, β)` solving `α(a, b, y, z, t) = proj1Mat β`. -/
@[expose] def zSolOdd (y β : ℝ) : ℝ :=
  (-4 * Real.sin β ^ 2 + 4 * Real.cos β ^ 2 + 3 * Real.sin β * Real.cos β) / 4 + y

/-- Definitional formula for `zSolOdd`. -/
theorem zSolOdd_def (y β : ℝ) :
    zSolOdd y β =
      (-4 * Real.sin β ^ 2 + 4 * Real.cos β ^ 2 + 3 * Real.sin β * Real.cos β) / 4 + y := rfl

/-- Parameter `t(a, y, β)` solving `α(a, b, y, z, t) = proj1Mat β`. -/
@[expose] def tSolOdd (a y β : ℝ) : ℝ := a + Real.sin β ^ 2 - y

/-- Definitional formula for `tSolOdd`. -/
theorem tSolOdd_def (a y β : ℝ) :
    tSolOdd a y β = a + Real.sin β ^ 2 - y := rfl

/-- Equivalence `α(a, b, y, z, t) = proj1Mat β ↔ b = bSolOdd a β ∧ z = zSolOdd y β ∧
t = tSolOdd a y β`. -/
theorem alpha5_eq_proj1Mat_iff (a b y z t β : ℝ) :
    alpha5 a b y z t = proj1Mat β ↔
      b = bSolOdd a β ∧ z = zSolOdd y β ∧ t = tSolOdd a y β := by
  rw [alpha5_def, proj1Mat_def, bSolOdd_def, zSolOdd_def, tSolOdd_def]
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp only [mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_one] at h00 h01 h11
    have hb : b = 2 * a + 3 / 2 * Real.sin β * Real.cos β := by linarith
    have ht : t = a + Real.sin β ^ 2 - y := by linarith
    have hz :
        z = (-4 * Real.sin β ^ 2 + 4 * Real.cos β ^ 2 + 3 * Real.sin β * Real.cos β) / 4 + y := by
      linarith
    exact ⟨hb, hz, ht⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Scalar scaling of `mu5`. -/
theorem mu5_smul (r a b y z t : ℝ) :
    r • mu5 a b y z t = mu5 (r * a) (r * b) (r * y) (r * z) (r * t) := by
  rw [mu5_def, mu5_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Scalar scaling of `sigma5`. -/
theorem sigma5_smul (r a b y z t : ℝ) :
    r • sigma5 a b y z t = sigma5 (r * a) (r * b) (r * y) (r * z) (r * t) := by
  rw [sigma5_def, sigma5_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Scalar scaling of `alpha5`. -/
theorem alpha5_smul (r a b y z t : ℝ) :
    r • alpha5 a b y z t = alpha5 (r * a) (r * b) (r * y) (r * z) (r * t) := by
  rw [alpha5_def, alpha5_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Any `2 × 2` real PSD matrix with `1`-dimensional kernel is a positive multiple `r • proj1Mat β`
for some `r > 0` and `β ∈ Set.Ioc (-Real.pi) Real.pi`. -/
theorem exists_proj1Mat_of_posSemidef_ker_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) (hker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ β ∈ Set.Ioc (-Real.pi) Real.pi, A = r • proj1Mat β := by
  obtain ⟨hsym, h00, h11, _⟩ := posSemidef_mat2_iff.mp hA
  have h10 : A 1 0 = A 0 1 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsym
  have hdet0 : A.det = 0 := by
    by_contra hne
    have hne_bot : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hbot ↦ by
      have h0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 :=
        Submodule.finrank_eq_zero.mpr hbot
      omega
    obtain ⟨v, hv0, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hmul : A *ᵥ v = 0 := by simpa [LinearMap.mem_ker] using hv0
    exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hne hmul)
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
    omega
  have htr_pos : 0 < A.trace := by
    have htr_nonneg : 0 ≤ A.trace := by
      rw [Matrix.trace, Fin.sum_univ_two]; exact add_nonneg h00 h11
    refine lt_of_le_of_ne htr_nonneg fun h0 ↦ hA_ne ?_
    have htr0 : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h0.symm
    have ha0 : A 0 0 = 0 := by linarith
    have ha1 : A 1 1 = 0 := by linarith
    have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by rw [← det_fin2]; exact hdet0
    have ha01 : A 0 1 = 0 := by nlinarith [ha0, ha1, h10]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, ha1, ha01, h10]
  let r : ℝ := A.trace
  let B : Matrix (Fin 2) (Fin 2) ℝ := r⁻¹ • A
  have hr_pos : 0 < r := htr_pos
  have hb00 : 0 ≤ B 0 0 := mul_nonneg (inv_nonneg.mpr hr_pos.le) h00
  have hb11 : 0 ≤ B 1 1 := mul_nonneg (inv_nonneg.mpr hr_pos.le) h11
  have hbtr : B 0 0 + B 1 1 = 1 := by
    have hsum : A 0 0 + A 1 1 = r := by simp [r, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    simp only [B, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_add, hsum, inv_mul_cancel₀ hr_pos.ne']
  have hbdet : B 0 0 * B 1 1 = B 0 1 ^ 2 := by
    have hdet' : A 0 0 * A 1 1 = A 0 1 ^ 2 := by
      have := hdet0; rw [det_fin2, h10] at this; linarith
    simp only [B, Matrix.smul_apply, smul_eq_mul]
    calc (r⁻¹ * A 0 0) * (r⁻¹ * A 1 1) = (r⁻¹) ^ 2 * (A 0 0 * A 1 1) := by ring
      _ = (r⁻¹) ^ 2 * A 0 1 ^ 2 := by rw [hdet']
      _ = (r⁻¹ * A 0 1) ^ 2 := by ring
  let sgn : ℝ := if 0 ≤ B 0 1 then 1 else -1
  let z : ℂ := ⟨Real.sqrt (B 0 0), sgn * Real.sqrt (B 1 1)⟩
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hnormSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    dsimp [z]
    rw [← sq, ← sq, mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hb00, Real.sq_sqrt hb11, hbtr]
  have hnorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnormSq]
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by
    intro hz0; rw [hz0, norm_zero] at hnorm; norm_num at hnorm
  let β : ℝ := z.arg
  have hβ_mem : β ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hcos : Real.cos β = Real.sqrt (B 0 0) := by
    rw [show β = z.arg from rfl, Complex.cos_arg hz_ne, hnorm, div_one]
  have hsin : Real.sin β = sgn * Real.sqrt (B 1 1) := by
    rw [show β = z.arg from rfl, Complex.sin_arg, hnorm, div_one]
  have hB_eq : B = proj1Mat β := by
    have hsgn_abs : sgn * |B 0 1| = B 0 1 := by
      dsimp [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hsc_eq : Real.sin β * Real.cos β = B 0 1 := by
      rw [hsin, hcos, mul_assoc, ← Real.sqrt_mul hb11, mul_comm (B 1 1) (B 0 0), hbdet,
        Real.sqrt_sq_eq_abs, hsgn_abs]
    have hb10 : B 1 0 = B 0 1 := by simp [B, h10]
    ext i j; fin_cases i <;> fin_cases j
    · simp [proj1Mat_apply_zero_zero, hcos, Real.sq_sqrt hb00]
    · simp [proj1Mat_apply_zero_one, hsc_eq]
    · simp [proj1Mat_apply_one_zero, hsc_eq, hb10]
    · simp [proj1Mat_apply_one_one, hsin, mul_pow, hsgn_sq, Real.sq_sqrt hb11]
  refine ⟨r, hr_pos, β, hβ_mem, ?_⟩
  rw [← hB_eq, show B = r⁻¹ • A from rfl, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]

/-! ### 2. Restricted even matrix `sigmaOdd`, `Fact B.4`, and three positivity conditions -/

/-- Restricted `3 × 3` even matrix `σ(a, b(a, β), y, z(y, β), t(a, y, β))`. -/
@[expose] def sigmaOdd (a y β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  sigma5 a (bSolOdd a β) y (zSolOdd y β) (tSolOdd a y β)

/-- Definitional formula for `sigmaOdd`. -/
theorem sigmaOdd_def (a y β : ℝ) :
    sigmaOdd a y β = sigma5 a (bSolOdd a β) y (zSolOdd y β) (tSolOdd a y β) := rfl

/-- `sigmaOdd a y β` is symmetric. -/
theorem sigmaOdd_transpose (a y β : ℝ) : (sigmaOdd a y β)ᵀ = sigmaOdd a y β :=
  sigma5_transpose a (bSolOdd a β) y (zSolOdd y β) (tSolOdd a y β)

/-- Explicit entry formula for `sigmaOdd a y β`. -/
theorem sigmaOdd_eq (a y β : ℝ) :
    sigmaOdd a y β =
      mat3
        (a + Real.sin β ^ 2 - y)
        (Real.sqrt 2 * a)
        ((2 * a + 3 / 4 * Real.sin (2 * β)) / Real.sqrt 2)
        (Real.sqrt 2 * a)
        (2 * a + Real.sin β ^ 2)
        (2 * a + Real.sin (2 * β))
        ((2 * a + 3 / 4 * Real.sin (2 * β)) / Real.sqrt 2)
        (2 * a + Real.sin (2 * β))
        (2 * a + 3 / 4 * Real.sin (2 * β) + Real.cos β ^ 2) := by
  rw [sigmaOdd_def, sigma5_def, bSolOdd_def, zSolOdd_def, tSolOdd_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.sin_two_mul] <;> ring

private lemma coeff_prod_X_sub_C_nonneg (s : Multiset ℝ) (hs : ∀ r ∈ s, 0 ≤ r) :
    ∀ k : ℕ, 0 ≤ (-1 : ℝ) ^ (s.card - k) *
      (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ a => simp [Polynomial.coeff_one]
  | @cons r s ih =>
    intro k
    have hr : 0 ≤ r := hs r (Multiset.mem_cons_self r s)
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have ih' := ih hs'
    let f : Polynomial ℝ := (s.map fun x ↦ Polynomial.X - Polynomial.C x).prod
    have hmonic : ∀ g ∈ s.map (fun x ↦ Polynomial.X - Polynomial.C x), g.Monic := by
      intro g hg
      rcases Multiset.mem_map.mp hg with ⟨x, _, rfl⟩
      exact Polynomial.monic_X_sub_C x
    have hdeg : f.natDegree = s.card := by
      dsimp [f]
      rw [Polynomial.natDegree_multiset_prod_of_monic _ hmonic, Multiset.map_map]
      simp
    have hprod : ((r ::ₘ s).map fun x ↦ Polynomial.X - Polynomial.C x).prod =
        (Polynomial.X - Polynomial.C r) * f := by
      simp [f, Multiset.map_cons, Multiset.prod_cons]
    rw [hprod, Multiset.card_cons]
    cases k with
    | zero =>
      have hc0 : ((Polynomial.X - Polynomial.C r) * f).coeff 0 = -r * f.coeff 0 := by
        simp [Polynomial.mul_coeff_zero]
      rw [hc0, Nat.sub_zero, pow_succ]
      have h0 := ih' 0
      rw [Nat.sub_zero] at h0
      calc
        (-1 : ℝ) ^ s.card * (-1 : ℝ) * (-r * f.coeff 0)
            = r * ((-1 : ℝ) ^ s.card * f.coeff 0) := by ring
        _ ≥ 0 := mul_nonneg hr h0
    | succ a =>
      rw [Polynomial.coeff_X_sub_C_mul]
      rcases lt_trichotomy a s.card with has | rfl | hsa
      · have h1 : s.card + 1 - (a + 1) = s.card - a := by omega
        have h2 : s.card - a = (s.card - (a + 1)) + 1 := by omega
        rw [h1]
        have ha := ih' a
        have ha1 := ih' (a + 1)
        calc
          (-1 : ℝ) ^ (s.card - a) * (f.coeff a - r * f.coeff (a + 1))
              = (-1 : ℝ) ^ (s.card - a) * f.coeff a +
                  r * ((-1 : ℝ) ^ (s.card - (a + 1)) * f.coeff (a + 1)) := by
                rw [h2, pow_succ]; ring
          _ ≥ 0 := add_nonneg ha (mul_nonneg hr ha1)
      · have hc : f.coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h1 : s.card + 1 - (s.card + 1) = 0 := by omega
        have h2 : s.card - s.card = 0 := by omega
        rw [hc, mul_zero, sub_zero, h1]
        have hs' := ih' s.card
        rw [h2] at hs'
        exact hs'
      · have hc1 : f.coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hc2 : f.coeff (a + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hc1, hc2]; norm_num

/-- A monic split real polynomial has all roots `≥ 0` iff `(-1)^j * a_j ≥ 0` for all
`j ∈ {1, ..., n}`, where `a_j = P.coeff (P.natDegree - j)`. -/
theorem monic_splits_roots_nonneg_iff {P : Polynomial ℝ} (hP : P.Monic) (hsp : P.Splits) :
    (∀ r : ℝ, P.IsRoot r → 0 ≤ r) ↔
      ∀ j ∈ Finset.Icc 1 P.natDegree, 0 ≤ (-1 : ℝ) ^ j * P.coeff (P.natDegree - j) := by
  constructor
  · intro hroots j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hpos : ∀ r ∈ P.roots, 0 ≤ r := fun r hr ↦
      hroots r ((Polynomial.mem_roots hP.ne_zero).mp hr)
    have hcoeff := coeff_prod_X_sub_C_nonneg P.roots hpos (P.natDegree - j)
    have heq := hsp.eq_prod_roots
    rw [hP.leadingCoeff, Polynomial.C_1, one_mul] at heq
    have hcard : P.roots.card = P.natDegree := hsp.natDegree_eq_card_roots.symm
    rw [← heq, hcard, show P.natDegree - (P.natDegree - j) = j by omega] at hcoeff
    exact hcoeff
  · intro hcoeff r hr
    by_contra hneg
    have hr_neg : r < 0 := not_le.mp hneg
    have hmr_pos : 0 < -r := neg_pos.mpr hr_neg
    have heval : P.eval r = 0 := hr
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at heval
    have hmul : (-1 : ℝ) ^ P.natDegree * (∑ x ∈ Finset.range P.natDegree, P.coeff x * r ^ x +
        r ^ P.natDegree) = 0 := by rw [heval, mul_zero]
    rw [mul_add, Finset.mul_sum] at hmul
    have hterm_nonneg : ∀ x ∈ Finset.range P.natDegree,
        0 ≤ (-1 : ℝ) ^ P.natDegree * (P.coeff x * r ^ x) := by
      intro x hx
      have hx_lt : x < P.natDegree := Finset.mem_range.mp hx
      let j := P.natDegree - x
      have hj_mem : j ∈ Finset.Icc 1 P.natDegree := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hj_coeff := hcoeff j hj_mem
      have hpow : (-1 : ℝ) ^ P.natDegree * (P.coeff x * r ^ x) =
          ((-1 : ℝ) ^ j * P.coeff (P.natDegree - j)) * (-r) ^ x := by
        have hdeg_eq : P.natDegree = j + x := by omega
        have hxj : P.natDegree - j = x := by omega
        rw [hxj, hdeg_eq, pow_add, show (-r) ^ x = (-1 : ℝ) ^ x * r ^ x by
          rw [neg_eq_neg_one_mul, mul_pow]]
        ring
      rw [hpow]
      exact mul_nonneg hj_coeff (pow_nonneg hmr_pos.le x)
    have hsum_nonneg : 0 ≤ ∑ x ∈ Finset.range P.natDegree,
        (-1 : ℝ) ^ P.natDegree * (P.coeff x * r ^ x) :=
      Finset.sum_nonneg hterm_nonneg
    have hlead_pos : 0 < (-1 : ℝ) ^ P.natDegree * r ^ P.natDegree := by
      rw [← mul_pow, show (-1 : ℝ) * r = -r by ring]
      exact pow_pos hmr_pos P.natDegree
    linarith

/-- Corollary of `monic_splits_roots_nonneg_iff` for the characteristic polynomial of a real
symmetric `3 × 3` matrix. -/
theorem charpoly_roots_nonneg_iff_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Aᵀ = A) :
    (∀ r : ℝ, A.charpoly.IsRoot r → 0 ≤ r) ↔
      0 ≤ A.trace ∧ 0 ≤ minorsSum3 A ∧ 0 ≤ A.det := by
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hsp : A.charpoly.Splits := by
    rw [hA.charpoly_eq]
    exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C _
  have hdeg : A.charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcp := charpoly_fin3 A
  have hc2 : (-1 : ℝ) ^ 1 * A.charpoly.coeff (3 - 1) = A.trace := by
    rw [hcp]
    simp only [Nat.reduceSub, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hc1 : (-1 : ℝ) ^ 2 * A.charpoly.coeff (3 - 2) = minorsSum3 A := by
    rw [hcp]
    simp only [Nat.reduceSub, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hc0 : (-1 : ℝ) ^ 3 * A.charpoly.coeff (3 - 3) = A.det := by
    rw [hcp]
    simp only [Nat.sub_self, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  rw [monic_splits_roots_nonneg_iff hmonic hsp, hdeg]
  constructor
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 := h 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h3 := h 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hc2] at h1
    rw [hc1] at h2
    rw [hc0] at h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨htr, hmin, hdet⟩ j hj
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.mp hj
    interval_cases j
    · rw [hc2]; exact htr
    · rw [hc1]; exact hmin
    · rw [hc0]; exact hdet

/-- First positivity condition `-a_3` (`det (sigmaOdd a y β)`). -/
@[expose] def condOddDet (a y β : ℝ) : ℝ :=
  1 / 8 * (4 * a * Real.sin β + Real.cos β * (3 * Real.sin β ^ 2 - 2 * a)) *
    (4 * Real.sin β ^ 3 - 4 * y * Real.sin β + Real.cos β * (8 * y - 11 * Real.sin β ^ 2))

/-- Definitional formula for `condOddDet`. -/
theorem condOddDet_def (a y β : ℝ) :
    condOddDet a y β =
      1 / 8 * (4 * a * Real.sin β + Real.cos β * (3 * Real.sin β ^ 2 - 2 * a)) *
        (4 * Real.sin β ^ 3 - 4 * y * Real.sin β + Real.cos β * (8 * y - 11 * Real.sin β ^ 2)) :=
  rfl

/-- Second positivity condition `a_2` (`minorsSum3 (sigmaOdd a y β)`). -/
@[expose] def condOddMinors (a y β : ℝ) : ℝ :=
  -(13 / 4) * a * Real.sin (2 * β) - (2 * a + 1 / 2) * Real.cos (2 * β) - 4 * a * y + 5 * a +
    3 / 4 * Real.sin (2 * β) - 3 / 8 * Real.sin (4 * β) + 33 / 64 * Real.cos (4 * β) -
    3 / 4 * y * Real.sin (2 * β) - y - 1 / 64

/-- Definitional formula for `condOddMinors`. -/
theorem condOddMinors_def (a y β : ℝ) :
    condOddMinors a y β =
      -(13 / 4) * a * Real.sin (2 * β) - (2 * a + 1 / 2) * Real.cos (2 * β) - 4 * a * y + 5 * a +
        3 / 4 * Real.sin (2 * β) - 3 / 8 * Real.sin (4 * β) + 33 / 64 * Real.cos (4 * β) -
        3 / 4 * y * Real.sin (2 * β) - y - 1 / 64 := rfl

/-- Third positivity condition `-a_1` (`(sigmaOdd a y β).trace`). -/
@[expose] def condOddTrace (a y β : ℝ) : ℝ :=
  5 * a + 2 * Real.sin β ^ 2 + Real.cos β ^ 2 + 3 / 2 * Real.sin β * Real.cos β - y

/-- Definitional formula for `condOddTrace`. -/
theorem condOddTrace_def (a y β : ℝ) :
    condOddTrace a y β =
      5 * a + 2 * Real.sin β ^ 2 + Real.cos β ^ 2 + 3 / 2 * Real.sin β * Real.cos β - y := rfl

/-- Exact determinant identity `(sigmaOdd a y β).det = condOddDet a y β`. -/
theorem det_sigmaOdd_eq (a y β : ℝ) : (sigmaOdd a y β).det = condOddDet a y β := by
  have hs2 := sqrt2_sq
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hne := sqrt2_ne0
  have hsc := Real.sin_sq_add_cos_sq β
  rw [sigmaOdd_eq, condOddDet_def, det_mat3, Real.sin_two_mul]
  field_simp [hne]
  ring_nf
  simp only [hs2, hs4]
  have hc2 : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith
  rw [hc2]
  ring

/-- Exact `2 × 2` principal minors sum `minorsSum3 (sigmaOdd a y β) = condOddMinors a y β`. -/
theorem minorsSum3_sigmaOdd_eq (a y β : ℝ) :
    minorsSum3 (sigmaOdd a y β) = condOddMinors a y β := by
  have hs2 := sqrt2_sq
  have hs4_pow : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hne := sqrt2_ne0
  have hsc := Real.sin_sq_add_cos_sq β
  rw [sigmaOdd_eq, condOddMinors_def, minorsSum3_mat3]
  have hs4 : Real.sin (4 * β) = 2 * Real.sin (2 * β) * Real.cos (2 * β) := by
    rw [show (4 * β : ℝ) = 2 * (2 * β) by ring, Real.sin_two_mul]
  have hc4 : Real.cos (4 * β) = 2 * Real.cos (2 * β) ^ 2 - 1 := by
    rw [show (4 * β : ℝ) = 2 * (2 * β) by ring, Real.cos_two_mul]
  rw [hs4, hc4, Real.sin_two_mul, Real.cos_two_mul]
  field_simp [hne]
  ring_nf
  simp only [hs2, hs4_pow]
  have hc2 : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith
  have hc4' : Real.cos β ^ 4 = (1 - Real.sin β ^ 2) ^ 2 := by
    calc Real.cos β ^ 4 = (Real.cos β ^ 2) ^ 2 := by ring
      _ = (1 - Real.sin β ^ 2) ^ 2 := by rw [hc2]
  have hc3 : Real.cos β ^ 3 = Real.cos β * (1 - Real.sin β ^ 2) := by
    calc Real.cos β ^ 3 = Real.cos β * Real.cos β ^ 2 := by ring
      _ = Real.cos β * (1 - Real.sin β ^ 2) := by rw [hc2]
  rw [hc4', hc3, hc2]
  ring

/-- Exact trace identity `(sigmaOdd a y β).trace = condOddTrace a y β`. -/
theorem trace_sigmaOdd_eq (a y β : ℝ) : (sigmaOdd a y β).trace = condOddTrace a y β := by
  rw [sigmaOdd_eq, condOddTrace_def, trace_mat3, Real.sin_two_mul]; ring

/-- `sigmaOdd a y β` is positive semidefinite iff the three positivity conditions hold weakly. -/
theorem posSemidef_sigmaOdd_iff_condOdd (a y β : ℝ) :
    (sigmaOdd a y β).PosSemidef ↔
      0 ≤ condOddTrace a y β ∧ 0 ≤ condOddMinors a y β ∧ 0 ≤ condOddDet a y β := by
  rw [posSemidef_mat3_iff, trace_sigmaOdd_eq, minorsSum3_sigmaOdd_eq, det_sigmaOdd_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨sigmaOdd_transpose a y β, h⟩⟩

/-- `sigmaOdd a y β` is positive definite iff the three positivity conditions hold strictly. -/
theorem posDef_sigmaOdd_iff_condOdd (a y β : ℝ) :
    (sigmaOdd a y β).PosDef ↔
      0 < condOddTrace a y β ∧ 0 < condOddMinors a y β ∧ 0 < condOddDet a y β := by
  rw [posDef_mat3_iff, trace_sigmaOdd_eq, minorsSum3_sigmaOdd_eq, det_sigmaOdd_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨sigmaOdd_transpose a y β, h⟩⟩

/-! ### 3. Angle condition `2 - 5 sin β cos β > 0` and `arctan` intervals -/

/-- Positive semidefiniteness of `sigmaOdd a y β` forces `0 < 2 - 5 * sin β * cos β`. -/
theorem sigmaOdd_posSemidef_imp_angleCond {a y β : ℝ} (hpsd : (sigmaOdd a y β).PosSemidef) :
    0 < 2 - 5 * Real.sin β * Real.cos β := by
  let v : Fin 3 → ℝ := ![0, 1, -1]
  have hquad : star v ⬝ᵥ (sigmaOdd a y β *ᵥ v) = (2 - 5 * Real.sin β * Real.cos β) / 2 := by
    rw [sigmaOdd_eq]
    simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two,
      mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero,
      mat3_apply_two_one, mat3_apply_two_two, Real.sin_two_mul]
    linarith [Real.sin_sq_add_cos_sq β]
  have hnonneg : 0 ≤ (2 - 5 * Real.sin β * Real.cos β) / 2 := by
    rw [← hquad]
    exact hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ ?_
  have hq0 : star v ⬝ᵥ (sigmaOdd a y β *ᵥ v) = 0 := by rw [hquad, ← h0, zero_div]
  have hker := (hpsd.dotProduct_mulVec_zero_iff).mp hq0
  have hrow0 := congrFun hker 0
  rw [sigmaOdd_eq] at hrow0
  simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two, Real.sin_two_mul,
    Pi.zero_apply] at hrow0
  have hsc : Real.sin β * Real.cos β = 2 / 5 := by linarith
  have hne := sqrt2_ne0
  have hmul := congrArg (Real.sqrt 2 * ·) hrow0
  rw [mul_zero] at hmul
  field_simp [hne] at hmul
  ring_nf at hmul
  rw [sqrt2_sq] at hmul
  linarith

/-- Existence of `(a, y)` making `sigmaOdd a y β` positive definite is equivalent to
`0 < 2 - 5 * sin β * cos β`. -/
theorem exists_posDef_sigmaOdd_iff (β : ℝ) :
    (∃ a y : ℝ, (sigmaOdd a y β).PosDef) ↔ 0 < 2 - 5 * Real.sin β * Real.cos β := by
  constructor
  · rintro ⟨a, y, hpd⟩
    exact sigmaOdd_posSemidef_imp_angleCond hpd.posSemidef
  · intro hβ
    let c1 : ℝ := Real.sin β ^ 2 * (3 / 2 * Real.sin β * Real.cos β - 3 * Real.cos β ^ 2)
    let a : ℝ := (|c1| + 1) / (2 - 5 * Real.sin β * Real.cos β)
    have ha_pos : 0 < a := div_pos (by positivity) hβ
    have h11 : 0 < sigmaOdd a 0 β 1 1 := by
      rw [sigmaOdd_eq, mat3_apply_one_one]
      nlinarith [sq_nonneg (Real.sin β)]
    have hm12_eq : ∀ y : ℝ, sigmaOdd a y β 1 1 * sigmaOdd a y β 2 2 -
        sigmaOdd a y β 1 2 * sigmaOdd a y β 2 1 =
        (2 - 5 * Real.sin β * Real.cos β) * a + c1 := fun y ↦ by
      rw [sigmaOdd_eq]
      simp only [mat3_apply_one_one, mat3_apply_two_two, mat3_apply_one_two, mat3_apply_two_one,
        Real.sin_two_mul]
      have hsc := Real.sin_sq_add_cos_sq β
      dsimp [c1]
      linear_combination 2 * a * hsc
    have hm12_val : (2 - 5 * Real.sin β * Real.cos β) * a + c1 = |c1| + 1 + c1 := by
      dsimp [a]
      rw [mul_div_cancel₀ _ hβ.ne']
    have hm12_ge : 1 ≤ (2 - 5 * Real.sin β * Real.cos β) * a + c1 := by
      rw [hm12_val]; linarith [neg_le_abs c1]
    let m12 : ℝ := (2 - 5 * Real.sin β * Real.cos β) * a + c1
    have hm12_pos : 0 < m12 := by linarith
    let y : ℝ := ((sigmaOdd a 0 β).det - 1) / m12
    have h11y : 0 < sigmaOdd a y β 1 1 := by
      simpa [sigmaOdd_eq] using h11
    have hm12y : 0 < sigmaOdd a y β 1 1 * sigmaOdd a y β 2 2 -
        sigmaOdd a y β 1 2 * sigmaOdd a y β 2 1 := by
      rw [hm12_eq y]; exact hm12_pos
    have hdet_rel : (sigmaOdd a y β).det = (sigmaOdd a 0 β).det - y * m12 := by
      have hm12_0 := hm12_eq 0
      rw [det_fin3, det_fin3]
      simp only [sigmaOdd_eq, mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two,
        mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero,
        mat3_apply_two_one, mat3_apply_two_two] at hm12_0 ⊢
      dsimp [m12]
      rw [← hm12_0]
      ring
    have hdet_pos : 0 < (sigmaOdd a y β).det := by
      rw [hdet_rel]
      dsimp [y]
      rw [div_mul_cancel₀ _ hm12_pos.ne']
      norm_num
    exact ⟨a, y, posDef_mat3_of_sylvester (sigmaOdd_transpose a y β) h11y hm12y hdet_pos⟩

/-- Existence of `(a, y)` making `sigmaOdd a y β` positive semidefinite is equivalent to
`0 < 2 - 5 * sin β * cos β`. -/
theorem exists_posSemidef_sigmaOdd_iff (β : ℝ) :
    (∃ a y : ℝ, (sigmaOdd a y β).PosSemidef) ↔ 0 < 2 - 5 * Real.sin β * Real.cos β :=
  ⟨fun ⟨_, _, hpsd⟩ ↦ sigmaOdd_posSemidef_imp_angleCond hpsd, fun hβ ↦
    let ⟨a, y, hpd⟩ := (exists_posDef_sigmaOdd_iff β).mpr hβ
    ⟨a, y, hpd.posSemidef⟩⟩

/-- Existence of `(a, y)` satisfying the three weak positivity conditions is equivalent to
`0 < 2 - 5 * sin β * cos β`. -/
theorem exists_condOdd_nonneg_iff (β : ℝ) :
    (∃ a y : ℝ, 0 ≤ condOddTrace a y β ∧ 0 ≤ condOddMinors a y β ∧ 0 ≤ condOddDet a y β) ↔
      0 < 2 - 5 * Real.sin β * Real.cos β := by
  simp only [← posSemidef_sigmaOdd_iff_condOdd]
  exact exists_posSemidef_sigmaOdd_iff β

/-- Union of the three `arctan` intervals for `β ∈ (-π, π]`. -/
@[expose] def oddBetaIntervals (β : ℝ) : Prop :=
  (-Real.pi < β ∧ β < -2 * Real.arctan (Real.sqrt 5 + 2)) ∨
    (2 * Real.arctan ((-Real.sqrt 5 - 1) / 2) < β ∧
      β < -2 * Real.arctan (2 - Real.sqrt 5)) ∨
    (2 * Real.arctan ((Real.sqrt 5 - 1) / 2) < β ∧ β ≤ Real.pi)

/-- Definitional formula for `oddBetaIntervals`. -/
theorem oddBetaIntervals_def (β : ℝ) :
    oddBetaIntervals β ↔
      (-Real.pi < β ∧ β < -2 * Real.arctan (Real.sqrt 5 + 2)) ∨
        (2 * Real.arctan ((-Real.sqrt 5 - 1) / 2) < β ∧
          β < -2 * Real.arctan (2 - Real.sqrt 5)) ∨
        (2 * Real.arctan ((Real.sqrt 5 - 1) / 2) < β ∧ β ≤ Real.pi) := Iff.rfl

private lemma quartic_root_pos_iff {r1 r2 r3 r4 t : ℝ}
    (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4) :
    0 < (t - r1) * (t - r2) * (t - r3) * (t - r4) ↔
      t < r1 ∨ (r2 < t ∧ t < r3) ∨ r4 < t := by
  constructor
  · intro hpos
    by_contra hnot
    simp only [not_or, not_and, not_lt] at hnot
    rcases hnot with ⟨h1, h23', h4⟩
    by_cases h2 : t ≤ r2
    · have ha : 0 ≤ t - r1 := sub_nonneg.mpr h1
      have hb : t - r2 ≤ 0 := sub_nonpos.mpr h2
      have hc : t - r3 ≤ 0 := sub_nonpos.mpr (h2.trans h23.le)
      have hd : t - r4 ≤ 0 := sub_nonpos.mpr ((h2.trans h23.le).trans h34.le)
      have hp : (t - r1) * (t - r2) * ((t - r3) * (t - r4)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hb)
          (mul_nonneg_of_nonpos_of_nonpos hc hd)
      linarith
    · have h2lt : r2 < t := lt_of_not_ge h2
      have h3 : r3 ≤ t := h23' h2lt
      have ha : 0 ≤ t - r1 := sub_nonneg.mpr h1
      have hb : 0 ≤ t - r2 := sub_nonneg.mpr h2lt.le
      have hc : 0 ≤ t - r3 := sub_nonneg.mpr h3
      have hd : t - r4 ≤ 0 := sub_nonpos.mpr h4
      have hp : (t - r1) * (t - r2) * (t - r3) * (t - r4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg ha hb) hc) hd
      linarith
  · rintro (h1 | ⟨h2, h3⟩ | h4)
    · have ha : t - r1 < 0 := sub_neg.mpr h1
      have hb : t - r2 < 0 := sub_neg.mpr (h1.trans h12)
      have hc : t - r3 < 0 := sub_neg.mpr ((h1.trans h12).trans h23)
      have hd : t - r4 < 0 := sub_neg.mpr (((h1.trans h12).trans h23).trans h34)
      exact mul_pos (mul_pos (mul_pos_of_neg_of_neg ha hb) (by linarith : 0 < -(t - r3)))
        (by linarith : 0 < -(t - r4)) |>.trans_eq (by ring)
    · have ha : 0 < t - r1 := sub_pos.mpr (h12.trans h2)
      have hb : 0 < t - r2 := sub_pos.mpr h2
      have hc : t - r3 < 0 := sub_neg.mpr h3
      have hd : t - r4 < 0 := sub_neg.mpr (h3.trans h34)
      exact mul_pos (mul_pos ha hb) (mul_pos_of_neg_of_neg hc hd) |>.trans_eq (by ring)
    · have ha : 0 < t - r1 := sub_pos.mpr (((h12.trans h23).trans h34).trans h4)
      have hb : 0 < t - r2 := sub_pos.mpr ((h23.trans h34).trans h4)
      have hc : 0 < t - r3 := sub_pos.mpr (h34.trans h4)
      have hd : 0 < t - r4 := sub_pos.mpr h4
      exact mul_pos (mul_pos (mul_pos ha hb) hc) hd

/-- On `β ∈ (-π, π]`, `0 < 2 - 5 * sin β * cos β` holds iff `β ∈ oddBetaIntervals`. -/
theorem oddAnglePosCond_on_Ioc_iff {β : ℝ} (hβ : β ∈ Set.Ioc (-Real.pi) Real.pi) :
    0 < 2 - 5 * Real.sin β * Real.cos β ↔ oddBetaIntervals β := by
  rw [oddBetaIntervals_def]
  rcases eq_or_lt_of_le hβ.2 with rfl | hlt
  · constructor
    · intro _
      right; right
      have harc : Real.arctan ((Real.sqrt 5 - 1) / 2) < Real.pi / 2 :=
        Real.arctan_lt_pi_div_two _
      exact ⟨by linarith, le_rfl⟩
    · intro _
      simp [Real.sin_pi]
  · have hpi1 : -(Real.pi / 2) < β / 2 := by linarith [hβ.1]
    have hpi2 : β / 2 < Real.pi / 2 := by linarith [hlt]
    let t : ℝ := Real.tan (β / 2)
    have hcos_pos : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo ⟨hpi1, hpi2⟩
    have hcos_ne : Real.cos (β / 2) ≠ 0 := hcos_pos.ne'
    have harctan : Real.arctan t = β / 2 := Real.arctan_tan hpi1 hpi2
    have hdenom : 0 < 1 + t ^ 2 := by positivity
    have h1t : 1 + t ^ 2 = (Real.cos (β / 2) ^ 2)⁻¹ := by
      dsimp [t]
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
        Real.cos_sq_add_sin_sq, one_div]
    have hsinβ : Real.sin β = 2 * t / (1 + t ^ 2) := by
      rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul, h1t, div_inv_eq_mul]
      dsimp [t]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_ne]
    have hcosβ : Real.cos β = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul, h1t, div_inv_eq_mul]
      dsimp [t]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_ne]
      linarith [Real.sin_sq_add_cos_sq (β / 2)]
    let r1 : ℝ := -(Real.sqrt 5 + 2)
    let r2 : ℝ := (-Real.sqrt 5 - 1) / 2
    let r3 : ℝ := Real.sqrt 5 - 2
    let r4 : ℝ := (Real.sqrt 5 - 1) / 2
    have hsqrt5_gt : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hr12 : r1 < r2 := by dsimp [r1, r2]; linarith
    have hr23 : r2 < r3 := by dsimp [r2, r3]; linarith
    have hr34 : r3 < r4 := by dsimp [r3, r4]; linarith
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hfac : (2 - 5 * Real.sin β * Real.cos β) * (1 + t ^ 2) ^ 2 =
        2 * ((t - r1) * (t - r2) * (t - r3) * (t - r4)) := by
      rw [hsinβ, hcosβ]
      field_simp [hdenom.ne']
      dsimp [r1, r2, r3, r4]
      ring_nf
      rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, hsq5]
      ring
    have hpos_iff : 0 < 2 - 5 * Real.sin β * Real.cos β ↔
        t < r1 ∨ (r2 < t ∧ t < r3) ∨ r4 < t := by
      have hm : 0 < (1 + t ^ 2) ^ 2 := sq_pos_of_pos hdenom
      rw [← mul_pos_iff_of_pos_right hm, hfac, mul_pos_iff_of_pos_left (by norm_num)]
      exact quartic_root_pos_iff hr12 hr23 hr34
    have hβ_eq : β = 2 * Real.arctan t := by linarith
    have hr1_eq : -2 * Real.arctan (Real.sqrt 5 + 2) = 2 * Real.arctan r1 := by
      dsimp [r1]; rw [Real.arctan_neg]; ring
    have hr3_eq : -2 * Real.arctan (2 - Real.sqrt 5) = 2 * Real.arctan r3 := by
      dsimp [r3]; rw [show Real.sqrt 5 - 2 = -(2 - Real.sqrt 5) by ring, Real.arctan_neg]; ring
    have ht_lt : ∀ x : ℝ, β < 2 * Real.arctan x ↔ t < x := fun x ↦ by
      rw [hβ_eq, mul_lt_mul_iff_right₀ (by norm_num), Real.arctan_strictMono.lt_iff_lt]
    have hlt_t : ∀ x : ℝ, 2 * Real.arctan x < β ↔ x < t := fun x ↦ by
      rw [hβ_eq, mul_lt_mul_iff_right₀ (by norm_num), Real.arctan_strictMono.lt_iff_lt]
    rw [hpos_iff, hr1_eq, hr3_eq]
    constructor
    · rintro (h1 | ⟨h2, h3⟩ | h4)
      · left; exact ⟨hβ.1, (ht_lt r1).mpr h1⟩
      · right; left; exact ⟨(hlt_t r2).mpr h2, (ht_lt r3).mpr h3⟩
      · right; right; exact ⟨(hlt_t r4).mpr h4, hlt.le⟩
    · rintro (⟨_, h1⟩ | ⟨h2, h3⟩ | ⟨h4, _⟩)
      · left; exact (ht_lt r1).mp h1
      · right; left; exact ⟨(hlt_t r2).mp h2, (ht_lt r3).mp h3⟩
      · right; right; exact (hlt_t r4).mp h4

/-- When `sin β ≠ 0` and `0 < 2 - 5 sin β cos β`, the odd-vector ratio `v = -cos β / sin β`
avoids `[-2, -1/2]` and satisfies `(1 + 2 v)(2 + v) > 0`. -/
theorem neg_cot_not_mem_Icc_of_angleCond {β : ℝ} (hsin : Real.sin β ≠ 0)
    (hβ : 0 < 2 - 5 * Real.sin β * Real.cos β) :
    -Real.cos β / Real.sin β ∉ Set.Icc (-2 : ℝ) (-1 / 2) ∧
      0 < (1 + 2 * (-Real.cos β / Real.sin β)) * (2 + (-Real.cos β / Real.sin β)) := by
  have hid : (1 + 2 * (-Real.cos β / Real.sin β)) * (2 + (-Real.cos β / Real.sin β)) =
      (2 - 5 * Real.sin β * Real.cos β) / Real.sin β ^ 2 := by
    field_simp [hsin]
    linear_combination 2 * Real.sin_sq_add_cos_sq β
  have hpos : 0 < (1 + 2 * (-Real.cos β / Real.sin β)) * (2 + (-Real.cos β / Real.sin β)) := by
    rw [hid]
    exact div_pos hβ (sq_pos_of_ne_zero hsin)
  refine ⟨fun hmem ↦ ?_, hpos⟩
  have h1 : 0 ≤ 2 + (-Real.cos β / Real.sin β) := by linarith [hmem.1]
  have h2 : 1 + 2 * (-Real.cos β / Real.sin β) ≤ 0 := by linarith [hmem.2]
  have hnonpos : (1 + 2 * (-Real.cos β / Real.sin β)) * (2 + (-Real.cos β / Real.sin β)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h2 h1
  linarith

/-! ### 4. Main `N = 2` odd real-zeros theorems & witnesses -/

/-- Exact identification `lagrangePoly 2 ξ s = lagrange5 ξ s`. -/
theorem lagrangePoly_two_eq_lagrange5 (ξ : Fin 5 → ℝ) (s : ℂ) :
    lagrangePoly 2 ξ s = lagrange5 ξ s := by
  rw [lagrangePoly_def, lagrange5_def]
  rfl

private lemma oddBasis5_mulVec_eq_zero_iff (u v : ℝ) :
    oddBasis5 *ᵥ ![u, v] = 0 ↔ u = 0 ∧ v = 0 := by
  rw [oddBasis5_mulVec, oddEta5_def]
  have hne := sqrt2_ne0
  constructor
  · intro h
    have h0 : u / Real.sqrt 2 = 0 := by simpa using congrFun h 0
    have h1 : v / Real.sqrt 2 = 0 := by simpa using congrFun h 1
    exact ⟨(div_eq_zero_iff.mp h0).resolve_right hne, (div_eq_zero_iff.mp h1).resolve_right hne⟩
  · rintro ⟨rfl, rfl⟩
    ext i; fin_cases i <;> simp

/-- The paper's polynomial `Q(s)` from line 2008. -/
@[expose] def qPaperOdd (u v : ℝ) (s : ℂ) : ℂ :=
  2 * Real.sqrt 2 *
    (-2 * Real.pi * s ^ 2 * u - Real.pi * s ^ 2 * v + 8 * Real.pi ^ 3 * u +
      16 * Real.pi ^ 3 * v)

theorem qPaperOdd_def (u v : ℝ) (s : ℂ) :
    qPaperOdd u v s =
      2 * Real.sqrt 2 *
        (-2 * Real.pi * s ^ 2 * u - Real.pi * s ^ 2 * v + 8 * Real.pi ^ 3 * u +
          16 * Real.pi ^ 3 * v) := rfl

@[simp, grind =]
theorem qPaperOdd_apply (u v : ℝ) (s : ℂ) :
    qPaperOdd u v s =
      2 * Real.sqrt 2 *
        (-2 * Real.pi * s ^ 2 * u - Real.pi * s ^ 2 * v + 8 * Real.pi ^ 3 * u +
          16 * Real.pi ^ 3 * v) := rfl

/-- Exact factorization `lagrange5 (oddEta5 u v) s = s * qPaperOdd u v s` (line 2008). -/
theorem lagrange5_oddEta5_eq_mul_qPaperOdd (u v : ℝ) (s : ℂ) :
    lagrange5 (oddEta5 u v) s = s * qPaperOdd u v s := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast sqrt2_sq
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast sqrt2_ne0
  rw [lagrange5_expand, qPaperOdd_def]
  simp only [oddEta5_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div,
    Complex.ofReal_neg]
  field_simp [hne]; ring_nf; simp [h2]; ring

private lemma sharp_odd5_real_roots_iff {u v : ℝ} (huv : (u, v) ≠ (0, 0)) :
    (∀ s : ℂ, lagrange5 (oddEta5 u v) s = 0 → s.im = 0) ↔ 0 ≤ (u + 2 * v) * (2 * u + v) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast sqrt2_ne0
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : ∀ s : ℂ, qPaperOdd u v s =
      2 * Real.sqrt 2 * Real.pi * (-((2 * u + v : ℝ) : ℂ) * s ^ 2 +
        ((8 * Real.pi ^ 2 * (u + 2 * v) : ℝ) : ℂ)) := fun s ↦ by simp; ring
  by_cases h2uv : 2 * u + v = 0
  · have hu : u ≠ 0 := fun hu0 ↦ huv (Prod.ext hu0 (by linarith))
    have hnum : u + 2 * v ≠ 0 := fun h0 ↦ hu (by linarith)
    refine ⟨fun _ ↦ by rw [h2uv, mul_zero], fun _ s hs ↦ ?_⟩
    rw [lagrange5_oddEta5_eq_mul_qPaperOdd, hq s, h2uv] at hs
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_add] at hs
    have hcoeff :
        2 * (Real.sqrt 2 : ℂ) * Real.pi * ((8 * Real.pi ^ 2 * (u + 2 * v) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsqrt) hpi)
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
          (pow_ne_zero 2 Real.pi_ne_zero)) hnum))
    rw [mul_eq_zero, or_iff_left hcoeff] at hs; rw [hs]; simp
  · have h2c : (2 * (u : ℂ) + v) ≠ 0 := by exact_mod_cast h2uv
    constructor
    · intro hreal; by_contra hneg; push Not at hneg
      let r : ℝ := -(8 * Real.pi ^ 2 * (u + 2 * v) / (2 * u + v))
      have hr : 0 < r := by
        have hmul : (u + 2 * v) / (2 * u + v) < 0 := div_neg_iff.mpr (by
          rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩)
        dsimp [r]; have hpi2 : 0 < 8 * Real.pi ^ 2 := by positivity
        nlinarith [mul_neg_of_pos_of_neg hpi2 hmul,
          show 8 * Real.pi ^ 2 * (u + 2 * v) / (2 * u + v) =
            8 * Real.pi ^ 2 * ((u + 2 * v) / (2 * u + v)) from by ring]
      let s₀ : ℂ := Real.sqrt r * Complex.I
      have hs₀_sq : s₀ ^ 2 = ((8 * Real.pi ^ 2 * (u + 2 * v) / (2 * u + v) : ℝ) : ℂ) := by
        simp only [s₀, mul_pow, Complex.I_sq, mul_neg, mul_one]
        rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]; push_cast; simp [r]
      have hs₀_zero : lagrange5 (oddEta5 u v) s₀ = 0 := by
        rw [lagrange5_oddEta5_eq_mul_qPaperOdd, hq s₀, hs₀_sq]
        have hz : -((2 * u + v : ℝ) : ℂ) *
            ((8 * Real.pi ^ 2 * (u + 2 * v) / (2 * u + v) : ℝ) : ℂ) +
            ((8 * Real.pi ^ 2 * (u + 2 * v) : ℝ) : ℂ) = 0 := by
          push_cast; field_simp [h2c]; ring
        rw [hz, mul_zero, mul_zero]
      have him := hreal s₀ hs₀_zero
      have hs₀_im : s₀.im = Real.sqrt r := by simp [s₀]
      linarith [Real.sqrt_pos.mpr hr]
    · intro hnonneg s hs
      rw [lagrange5_oddEta5_eq_mul_qPaperOdd, hq s, mul_eq_zero] at hs
      rcases hs with rfl | hq0
      · simp
      · have hc : 2 * (Real.sqrt 2 : ℂ) * Real.pi ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hsqrt) hpi
        rw [mul_eq_zero, or_iff_right hc] at hq0
        have hs2 : s ^ 2 = ((8 * Real.pi ^ 2 * (u + 2 * v) / (2 * u + v) : ℝ) : ℂ) := by
          have heq : s ^ 2 * (2 * (u : ℂ) + v) = 8 * (Real.pi : ℂ) ^ 2 * (u + 2 * v) := by
            push_cast at hq0; linear_combination -hq0
          push_cast; rw [eq_div_iff h2c]; exact heq
        have hdiv : 0 ≤ 8 * Real.pi ^ 2 * (u + 2 * v) / (2 * u + v) := by
          have hd : 0 ≤ (u + 2 * v) / (2 * u + v) := div_nonneg_iff.mpr (by
            rcases mul_nonneg_iff.mp hnonneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩)
          have hpi2 : 0 ≤ 8 * Real.pi ^ 2 := by positivity
          calc 0 ≤ 8 * Real.pi ^ 2 * ((u + 2 * v) / (2 * u + v)) := mul_nonneg hpi2 hd
            _ = 8 * Real.pi ^ 2 * (u + 2 * v) / (2 * u + v) := by ring
        have him2 : (s ^ 2).im = 0 := by rw [hs2, Complex.ofReal_im]
        have hre2 : 0 ≤ (s ^ 2).re := by rw [hs2, Complex.ofReal_re]; exact hdiv
        simp only [sq, Complex.mul_im, Complex.mul_re] at him2 hre2
        by_contra him_ne
        have h2 : 2 * s.re * s.im = 0 := by linarith
        have hre : s.re = 0 := by linarith [(mul_eq_zero.mp h2).resolve_right him_ne]
        rw [hre, zero_mul, zero_sub] at hre2
        nlinarith [sq_pos_of_ne_zero him_ne]

/-- **Main `N = 2` odd real-zeros theorem (Lagrange polynomial)**: if `μ(a, b, y, z, t)` is
positive semidefinite with `1`-dimensional kernel containing `oddEta5 u v` (`(u, v) ≠ (0, 0)`),
then all complex roots of `lagrange5 (oddEta5 u v)` are real. -/
theorem caseN2Odd_ker_roots_real {a b y z t u v : ℝ} (huv : (u, v) ≠ (0, 0))
    (hpsd : (mu5 a b y z t).PosSemidef)
    (hker1 : Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) = 1)
    (hker_v : mu5 a b y z t *ᵥ oddEta5 u v = 0) :
    ∀ s : ℂ, lagrange5 (oddEta5 u v) s = 0 → s.im = 0 := by
  have heven0 : evenBasis5 *ᵥ (0 : Fin 3 → ℝ) = 0 := Matrix.mulVec_zero evenBasis5
  have hdecomp := mu5_mulVec_decomp a b y z t 0 ![u, v]
  rw [heven0, zero_add, Matrix.mulVec_zero, heven0, zero_add, oddBasis5_mulVec, hker_v] at hdecomp
  have hα_ker : alpha5 a b y z t *ᵥ ![u, v] = 0 := by
    have hvec : ![ (alpha5 a b y z t *ᵥ ![u, v]) 0, (alpha5 a b y z t *ᵥ ![u, v]) 1 ] =
        alpha5 a b y z t *ᵥ ![u, v] := by
      ext i; fin_cases i <;> rfl
    have h0 := hdecomp.symm
    rw [← hvec] at h0
    obtain ⟨h00, h01⟩ := (oddBasis5_mulVec_eq_zero_iff _ _).mp h0
    ext i; fin_cases i
    · exact h00
    · exact h01
  have huv_vec : (![u, v] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ huv <| Prod.ext
    (by simpa using congrFun h0 0) (by simpa using congrFun h0 1)
  have hα_ge1 : 1 ≤ Module.finrank ℝ (LinearMap.ker (alpha5 a b y z t).mulVecLin) :=
    Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
      ⟨![u, v], LinearMap.mem_ker.mpr hα_ker, huv_vec⟩)
  obtain ⟨hσ_psd, hα_psd⟩ := (mu5_posSemidef_iff a b y z t).mp hpsd
  have hfin := finrank_ker_mu5 a b y z t
  have hα_ker1 : Module.finrank ℝ (LinearMap.ker (alpha5 a b y z t).mulVecLin) = 1 := by omega
  obtain ⟨r, hr_pos, β, _, hα_eq⟩ := exists_proj1Mat_of_posSemidef_ker_eq_one hα_psd hα_ker1
  have hα_scaled : alpha5 (r⁻¹ * a) (r⁻¹ * b) (r⁻¹ * y) (r⁻¹ * z) (r⁻¹ * t) = proj1Mat β := by
    rw [← alpha5_smul, hα_eq, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
  obtain ⟨hb', hz', ht'⟩ := (alpha5_eq_proj1Mat_iff _ _ _ _ _ β).mp hα_scaled
  have hσ_odd : sigmaOdd (r⁻¹ * a) (r⁻¹ * y) β = r⁻¹ • sigma5 a b y z t := by
    rw [sigmaOdd_def, ← hb', ← hz', ← ht', sigma5_smul]
  have hσ_odd_psd : (sigmaOdd (r⁻¹ * a) (r⁻¹ * y) β).PosSemidef := by
    rw [hσ_odd]
    exact hσ_psd.smul (inv_nonneg.mpr hr_pos.le)
  have hβ_cond : 0 < 2 - 5 * Real.sin β * Real.cos β :=
    sigmaOdd_posSemidef_imp_angleCond hσ_odd_psd
  have hp_ker : proj1Mat β *ᵥ ![u, v] = 0 := by
    have hsm : r • (proj1Mat β *ᵥ ![u, v]) = 0 := by
      rw [← Matrix.smul_mulVec, ← hα_eq, hα_ker]
    exact (smul_eq_zero.mp hsm).resolve_left hr_pos.ne'
  have hlin : Real.cos β * u + Real.sin β * v = 0 :=
    (proj1Mat_mulVec_eq_zero_iff β u v).mp hp_ker
  have hsharp : 0 ≤ (u + 2 * v) * (2 * u + v) := by
    by_cases hsin0 : Real.sin β = 0
    · have hcos2 : Real.cos β ^ 2 = 1 := by
        have h := Real.sin_sq_add_cos_sq β
        rw [hsin0] at h
        linarith
      have hcos0 : Real.cos β ≠ 0 := fun hc ↦ by rw [hc] at hcos2; norm_num at hcos2
      rw [hsin0, zero_mul, add_zero] at hlin
      have hu0 : u = 0 := (mul_eq_zero.mp hlin).resolve_left hcos0
      rw [hu0]; nlinarith [sq_nonneg v]
    · have hv_eq : v = (-Real.cos β / Real.sin β) * u := by
        field_simp [hsin0]; linarith
      have hprod_pos := (neg_cot_not_mem_Icc_of_angleCond hsin0 hβ_cond).2
      have hfac : (u + 2 * v) * (2 * u + v) =
          u ^ 2 * ((1 + 2 * (-Real.cos β / Real.sin β)) * (2 + (-Real.cos β / Real.sin β))) := by
        rw [hv_eq]; ring
      rw [hfac]
      exact mul_nonneg (sq_nonneg u) hprod_pos.le
  exact (sharp_odd5_real_roots_iff huv).mpr hsharp

/-- **Main `N = 2` odd real-zeros theorem (`[0, 1]` Fourier transform)**: under the same
hypotheses, all complex zeros of `intervalFourier 2 (oddEta5 u v)` are real. -/
theorem caseN2Odd_intervalFourier_roots_real {a b y z t u v : ℝ} (huv : (u, v) ≠ (0, 0))
    (hpsd : (mu5 a b y z t).PosSemidef)
    (hker1 : Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) = 1)
    (hker_v : mu5 a b y z t *ᵥ oddEta5 u v = 0) :
    ∀ s : ℂ, intervalFourier 2 (oddEta5 u v) s = 0 → s.im = 0 := by
  refine intervalFourier_roots_real_of_lagrange fun s hs ↦ ?_
  rw [lagrangePoly_two_eq_lagrange5] at hs
  exact caseN2Odd_ker_roots_real huv hpsd hker1 hker_v s hs

/-- Non-vacuity witness for the `N = 2` odd kernel hypotheses at `β = -π / 2`,
`(a, b, y, z, t) = (1, 2, 0, -1, 2)`, and `(u, v) = (1, 0)`. -/
theorem exists_active_caseN2Odd :
    ∃ a b y z t u v : ℝ, (u, v) ≠ (0, 0) ∧ (mu5 a b y z t).PosSemidef ∧
      Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) = 1 ∧
      mu5 a b y z t *ᵥ oddEta5 u v = 0 ∧
      (∀ s : ℂ, lagrange5 (oddEta5 u v) s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 2 (oddEta5 u v) s = 0 → s.im = 0) := by
  have hb : bSolOdd 1 (-Real.pi / 2) = 2 := by
    rw [bSolOdd_def, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]
    ring
  have hz : zSolOdd 0 (-Real.pi / 2) = -1 := by
    rw [zSolOdd_def, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have ht : tSolOdd 1 0 (-Real.pi / 2) = 2 := by
    rw [tSolOdd_def, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]
    norm_num
  have hα_eq : alpha5 1 2 0 (-1) 2 = proj1Mat (-Real.pi / 2) :=
    (alpha5_eq_proj1Mat_iff 1 2 0 (-1) 2 (-Real.pi / 2)).mpr ⟨hb.symm, hz.symm, ht.symm⟩
  have hσ_pd : (sigma5 1 2 0 (-1) 2).PosDef := by
    refine posDef_mat3_of_sylvester (sigma5_transpose 1 2 0 (-1) 2) ?_ ?_ ?_
    · rw [sigma5_def, mat3_apply_one_one]; norm_num
    · rw [sigma5_def, mat3_apply_one_one, mat3_apply_two_two, mat3_apply_one_two,
        mat3_apply_two_one]
      norm_num
    · rw [sigma5_def, det_mat3]
      have hs2 := sqrt2_sq
      have hs4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
      have hne := sqrt2_ne0
      field_simp [hne]; ring_nf; simp only [hs2, hs4]; norm_num
  have hσ_psd : (sigma5 1 2 0 (-1) 2).PosSemidef := hσ_pd.posSemidef
  have hα_psd : (alpha5 1 2 0 (-1) 2).PosSemidef := by
    rw [hα_eq]; exact proj1Mat_posSemidef _
  have hμ_psd : (mu5 1 2 0 (-1) 2).PosSemidef :=
    (mu5_posSemidef_iff 1 2 0 (-1) 2).mpr ⟨hσ_psd, hα_psd⟩
  have hσ_ker0 : Module.finrank ℝ (LinearMap.ker (sigma5 1 2 0 (-1) 2).mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hpos := hσ_pd.dotProduct_mulVec_pos hx0
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    simp [hx] at hpos
  have hα_ker1 : Module.finrank ℝ (LinearMap.ker (alpha5 1 2 0 (-1) 2).mulVecLin) = 1 := by
    rw [hα_eq]; exact finrank_ker_proj1Mat _
  have hμ_ker1 : Module.finrank ℝ (LinearMap.ker (mu5 1 2 0 (-1) 2).mulVecLin) = 1 := by
    rw [finrank_ker_mu5, hσ_ker0, hα_ker1]
  have hμ_vec : mu5 1 2 0 (-1) 2 *ᵥ oddEta5 1 0 = 0 := by
    have heven0 : evenBasis5 *ᵥ (0 : Fin 3 → ℝ) = 0 := Matrix.mulVec_zero evenBasis5
    have hdecomp := mu5_mulVec_decomp 1 2 0 (-1) 2 0 ![1, 0]
    rw [heven0, zero_add, Matrix.mulVec_zero, heven0, zero_add, oddBasis5_mulVec] at hdecomp
    have hα_v : alpha5 1 2 0 (-1) 2 *ᵥ ![1, 0] = 0 := by
      rw [hα_eq, proj1Mat_mulVec_eq_zero_iff,
        show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      ring
    rw [hdecomp, hα_v, Matrix.mulVec_zero]
  have huv : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by simp
  exact ⟨1, 2, 0, -1, 2, 1, 0, huv, hμ_psd, hμ_ker1, hμ_vec,
    caseN2Odd_ker_roots_real huv hμ_psd hμ_ker1 hμ_vec,
    caseN2Odd_intervalFourier_roots_real huv hμ_psd hμ_ker1 hμ_vec⟩

/-- Angle-violation counterexample at `β = π / 4` (`-cot(π / 4) = -1 ∈ (-2, -1/2)`):
`2 - 5 sin(π/4) cos(π/4) = -1/2 < 0`, `¬ oddBetaIntervals (π / 4)`, no `(a, y)` makes
`sigmaOdd a y (π / 4)` positive semidefinite, and `lagrange5 (oddEta5 1 (-1))` has the
non-real root `2 √2 π i`. -/
theorem not_caseN2Odd_of_angle_violation :
    2 - 5 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = -1 / 2 ∧
      -Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) = -1 ∧
      ¬ oddBetaIntervals (Real.pi / 4) ∧
      (¬ ∃ a y : ℝ, (sigmaOdd a y (Real.pi / 4)).PosSemidef) ∧
      proj1Mat (Real.pi / 4) *ᵥ ![1, -1] = 0 ∧
      (let s₀ : ℂ := 2 * Real.sqrt 2 * Real.pi * Complex.I
       lagrange5 (oddEta5 1 (-1)) s₀ = 0 ∧ s₀.im ≠ 0) ∧
      ¬ (∀ s : ℂ, lagrange5 (oddEta5 1 (-1)) s = 0 → s.im = 0) := by
  have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    nlinarith [sqrt2_sq]
  have hangle : 2 - 5 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = -1 / 2 := by
    rw [mul_assoc, hsc]; norm_num
  have hcot : -Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) = -1 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
    field_simp [hne]
  have hmem : Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnot_int : ¬ oddBetaIntervals (Real.pi / 4) := by
    rw [← oddAnglePosCond_on_Ioc_iff hmem, hangle]; norm_num
  have hno_psd : ¬ ∃ a y : ℝ, (sigmaOdd a y (Real.pi / 4)).PosSemidef := by
    rw [exists_posSemidef_sigmaOdd_iff, hangle]; norm_num
  have hker_p : proj1Mat (Real.pi / 4) *ᵥ ![1, -1] = 0 := by
    rw [proj1Mat_mulVec_eq_zero_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  let s₀ : ℂ := 2 * Real.sqrt 2 * Real.pi * Complex.I
  have hs₀_sq : s₀ ^ 2 = -8 * (Real.pi : ℂ) ^ 2 := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast sqrt2_sq
    dsimp [s₀]
    calc (2 * (Real.sqrt 2 : ℂ) * Real.pi * Complex.I) ^ 2
        = 4 * (Real.sqrt 2 : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 4 * 2 * (Real.pi : ℂ) ^ 2 * (-1) := by rw [h2, Complex.I_sq]
      _ = -8 * (Real.pi : ℂ) ^ 2 := by ring
  have hs₀_root : lagrange5 (oddEta5 1 (-1)) s₀ = 0 := by
    rw [lagrange5_oddEta5_eq_mul_qPaperOdd, qPaperOdd_def, hs₀_sq]
    push_cast; ring
  have hs₀_im : s₀.im ≠ 0 := by
    dsimp [s₀]
    have him : (2 * (Real.sqrt 2 : ℂ) * Real.pi * Complex.I).im = 2 * Real.sqrt 2 * Real.pi := by
      norm_cast
      simp [Complex.mul_im]
    rw [him]
    exact mul_ne_zero (mul_ne_zero (by norm_num) sqrt2_ne0) Real.pi_ne_zero
  have hnot_real : ¬ (∀ s : ℂ, lagrange5 (oddEta5 1 (-1)) s = 0 → s.im = 0) :=
    fun h ↦ hs₀_im (h s₀ hs₀_root)
  exact ⟨hangle, hcot, hnot_int, hno_psd, hker_p, ⟨hs₀_root, hs₀_im⟩, hnot_real⟩

end Papers.arxiv_2511_23257.AppendixB
end
