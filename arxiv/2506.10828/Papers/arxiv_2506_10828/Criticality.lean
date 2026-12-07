module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Coherence and Transients in
   Nonlocally Coupled Dissipative Kicked Rotors", arXiv:2506.10828 (v2),
   https://arxiv.org/abs/2506.10828, DOI: https://doi.org/10.1103/652d-6vhw. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Spectral Stability and Period-Doubling Criticality

Formalizes the analytical stability threshold and eigenvalue analysis from
Jin Yan, *Coherence and Transients in Nonlocally Coupled Dissipative Kicked Rotors*,
`arXiv:2506.10828v2` (Section III.A and Appendix B).

## Main declarations

- `Papers.arxiv_2506_10828.cosineSum`: finite cosine sum `∑ k ∈ Icc 1 Pc, cos (w * k)`.
- `Papers.arxiv_2506_10828.cosineSum_eq_div_sin`: Dirichlet-type closed form
  `sin (Pc * w / 2) * cos ((Pc + 1) * w / 2) / sin (w / 2)` for `sin (w / 2) ≠ 0`.
- `Papers.arxiv_2506_10828.modeCouplingCoeff`: effective Fourier coupling coefficient
  `A(w) = -(K₀ + K) + (K / Pc) * cosineSum Pc w`.
- `Papers.arxiv_2506_10828.modeEigenvaluePlus`,
  `Papers.arxiv_2506_10828.modeEigenvalueMinus`: complex characteristic roots `λ_w^±`
  of `λ^2 - (γ + 1 + A(w)) λ + γ = 0`.
- `Papers.arxiv_2506_10828.norm_modeEigenvaluePlus_lt_one`: upper-branch stability
  `‖λ_w^+‖ ≤ √γ < 1` for all `γ ∈ (0, 1)`, `K₀ > 1`, `K > 0`, and `Pc ≥ 1`.
- `Papers.arxiv_2506_10828.errata_modeEigenvaluePlus_counterexample`: witnesses that at the
  parameter choice `(γ, K₀) = (0.8, 2)` of Section III.A, the discriminant `(γ + 1 - K₀)^2 - 4γ`
  at `w = 0` is negative, so `‖λ_0^+‖ = √0.8 > 1 + (γ - K₀) = -0.2`, although `‖λ_w^+‖ < 1`
  holds unconditionally (see `README.md#formalization-notes`).
- `Papers.arxiv_2506_10828.modeEigenvalueMinus_re_lt_re_of_lt`: strict monotonicity of `λ_w^-(A)`
  for `A ≤ -(1 + γ + 2 * √γ)`.
- `Papers.arxiv_2506_10828.periodDoublingCriticalCoupling_iff`: exact period-doubling
  critical coupling threshold `K = (2 * (1 + γ) - K₀) * (Pc / (Pc - S_min))`.
- `Papers.arxiv_2506_10828.critical_coupling_dichotomy`: subcritical stability (`‖λ^±‖ < 1`
  for `0 < K < K_crit`) vs supercritical instability (`Re(λ^-) < -1`, `‖λ^-‖ > 1` for `K > K_crit`).
- `Papers.arxiv_2506_10828.nearestNeighborCriticalCurve`: specialization at `Pc = 1`
  yielding `K₀ = -2 * K + 2 * (1 + γ)` and `S_min = -1`.
- `Papers.arxiv_2506_10828.continuumCriticalCoupling_le_discrete`: continuum onset precedes
  any finite-`N` instability.

## Source correspondence

- `nonlocal_ckr_PRE_final.tex`, Section III.A (Eq. (2)) and Appendix B.
-/

public section

namespace Papers.arxiv_2506_10828

open Real Polynomial

section CosineSum

/-- Finite cosine sum `S(w) = ∑ k ∈ {1, ..., Pc}, cos (w * k)`. -/
@[expose] noncomputable def cosineSum (Pc : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 Pc, Real.cos (w * (k : ℝ))

theorem cosineSum_def (Pc : ℕ) (w : ℝ) :
    cosineSum Pc w = ∑ k ∈ Finset.Icc 1 Pc, Real.cos (w * (k : ℝ)) :=
  rfl

@[simp]
theorem cosineSum_zero_range (w : ℝ) : cosineSum 0 w = 0 := by
  simp [cosineSum_def]

@[simp]
theorem cosineSum_one (w : ℝ) : cosineSum 1 w = Real.cos w := by
  simp [cosineSum_def]

@[simp]
theorem cosineSum_eval_zero (Pc : ℕ) : cosineSum Pc 0 = (Pc : ℝ) := by
  simp [cosineSum_def]

/-- Telescoping product-to-sum identity `2 * sin (w / 2) * cos (w * k) = sin ((k + 1/2) w) -
sin ((k - 1/2) w)`. -/
private lemma two_mul_sin_half_mul_cos (w : ℝ) (k : ℕ) :
    2 * Real.sin (w / 2) * Real.cos (w * (k : ℝ)) =
      Real.sin (((k : ℝ) + 1 / 2) * w) - Real.sin (((k : ℝ) - 1 / 2) * w) := by
  have h1 : ((k : ℝ) + 1 / 2) * w = w * (k : ℝ) + w / 2 := by ring
  have h2 : ((k : ℝ) - 1 / 2) * w = w * (k : ℝ) - w / 2 := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma two_mul_sin_half_mul_cosineSum (Pc : ℕ) (w : ℝ) :
    2 * Real.sin (w / 2) * cosineSum Pc w =
      Real.sin (((Pc : ℝ) + 1 / 2) * w) - Real.sin (w / 2) := by
  induction Pc with
  | zero =>
    simp only [cosineSum_zero_range, mul_zero, CharP.cast_eq_zero, zero_add]
    have ha : (1 / 2 : ℝ) * w = w / 2 := by ring
    rw [ha, sub_self]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (n + 1) ∉ Finset.Icc 1 n := by simp
    have hstep : cosineSum (n + 1) w = cosineSum n w + Real.cos (w * ((n + 1 : ℕ) : ℝ)) := by
      simp only [cosineSum_def, hIcc, Finset.sum_insert hnotmem]
      ring
    rw [hstep, mul_add, ih, two_mul_sin_half_mul_cos]
    push_cast
    have harg : ((n : ℝ) + 1 - 1 / 2) * w = ((n : ℝ) + 1 / 2) * w := by ring
    rw [harg]
    ring

/-- Closed-form trigonometric identity (Section III.A `Eq. (2)` and Appendix B):
`∑ k ∈ {1, ..., Pc}, cos (w * k) = sin (Pc * w / 2) * cos ((Pc + 1) * w / 2) / sin (w / 2)`
whenever `sin (w / 2) ≠ 0`. -/
theorem cosineSum_eq_div_sin (Pc : ℕ) {w : ℝ} (hw : Real.sin (w / 2) ≠ 0) :
    cosineSum Pc w =
      Real.sin ((Pc : ℝ) * w / 2) * Real.cos (((Pc : ℝ) + 1) * w / 2) / Real.sin (w / 2) := by
  have htel := two_mul_sin_half_mul_cosineSum Pc w
  have hdiff :
      Real.sin (((Pc : ℝ) + 1 / 2) * w) - Real.sin (w / 2) =
        2 * Real.sin ((Pc : ℝ) * w / 2) * Real.cos (((Pc : ℝ) + 1) * w / 2) := by
    rw [Real.sin_sub_sin]
    have ha : (((Pc : ℝ) + 1 / 2) * w - w / 2) / 2 = (Pc : ℝ) * w / 2 := by ring
    have hb : (((Pc : ℝ) + 1 / 2) * w + w / 2) / 2 = ((Pc : ℝ) + 1) * w / 2 := by ring
    rw [ha, hb]
  rw [hdiff] at htel
  have h2 : 2 * Real.sin (w / 2) ≠ 0 := mul_ne_zero two_ne_zero hw
  apply mul_left_cancel₀ h2
  calc
    2 * Real.sin (w / 2) * cosineSum Pc w =
        2 * Real.sin ((Pc : ℝ) * w / 2) * Real.cos (((Pc : ℝ) + 1) * w / 2) := htel
    _ = 2 * Real.sin (w / 2) *
          (Real.sin ((Pc : ℝ) * w / 2) * Real.cos (((Pc : ℝ) + 1) * w / 2) /
            Real.sin (w / 2)) := by
        field_simp [hw]

/-- Elementary upper bound `cosineSum Pc w ≤ Pc`. -/
theorem cosineSum_le (Pc : ℕ) (w : ℝ) : cosineSum Pc w ≤ (Pc : ℝ) := by
  simp only [cosineSum_def]
  calc
    ∑ k ∈ Finset.Icc 1 Pc, Real.cos (w * (k : ℝ)) ≤ ∑ _k ∈ Finset.Icc 1 Pc, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ Real.cos_le_one _
    _ = (Pc : ℝ) := by simp

/-- Value of `cosineSum Pc π`: `-1` when `Pc` is odd and `0` when `Pc` is even. -/
theorem cosineSum_pi (Pc : ℕ) : cosineSum Pc Real.pi = if Even Pc then 0 else -1 := by
  induction Pc with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (n + 1) ∉ Finset.Icc 1 n := by simp
    have hstep : cosineSum (n + 1) Real.pi =
        cosineSum n Real.pi + Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ)) := by
      simp only [cosineSum_def, hIcc, Finset.sum_insert hnotmem]
      ring
    have hcos : Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ (n + 1) := by
      rw [mul_comm, Real.cos_nat_mul_pi]
    rw [hstep, ih, hcos]
    by_cases hn : Even n
    · have hodd : Odd (n + 1) := by
        rcases hn with ⟨m, rfl⟩
        exact ⟨m, by ring⟩
      have hne : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
      split_ifs
      rw [hodd.neg_one_pow]
      norm_num
    · have heven : Even (n + 1) := by
        rw [Nat.even_add_one]
        exact hn
      split_ifs
      rw [heven.neg_one_pow]
      norm_num

theorem cosineSum_pi_le_zero (Pc : ℕ) : cosineSum Pc Real.pi ≤ 0 := by
  rw [cosineSum_pi]
  split_ifs <;> norm_num

end CosineSum

section ModeEigenvalues

/-- Fourier mode coupling coefficient `A(w) = -(K₀ + K) + (K / Pc) * cosineSum Pc w`
(Appendix B). -/
@[expose] noncomputable def modeCouplingCoeff (K₀ K : ℝ) (Pc : ℕ) (w : ℝ) : ℝ :=
  -(K₀ + K) + (K / (Pc : ℝ)) * cosineSum Pc w

theorem modeCouplingCoeff_def (K₀ K : ℝ) (Pc : ℕ) (w : ℝ) :
    modeCouplingCoeff K₀ K Pc w = -(K₀ + K) + (K / (Pc : ℝ)) * cosineSum Pc w :=
  rfl

@[simp]
theorem modeCouplingCoeff_zero (K₀ K : ℝ) {Pc : ℕ} (hPc : 1 ≤ Pc) :
    modeCouplingCoeff K₀ K Pc 0 = -K₀ := by
  have hPc_ne : (Pc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [modeCouplingCoeff_def, cosineSum_eval_zero]
  field_simp [hPc_ne]
  ring

/-- Upper bound `A(w) ≤ -K₀` for all `K ≥ 0` and `Pc ≥ 1`. -/
theorem modeCouplingCoeff_le_neg_K₀ {K₀ K : ℝ} (hK : 0 ≤ K) {Pc : ℕ} (hPc : 1 ≤ Pc) (w : ℝ) :
    modeCouplingCoeff K₀ K Pc w ≤ -K₀ := by
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (K / (Pc : ℝ)) * cosineSum Pc w ≤ (K / (Pc : ℝ)) * (Pc : ℝ) :=
    mul_le_mul_of_nonneg_left (cosineSum_le Pc w) (div_nonneg hK hPc_pos.le)
  have hcancel : (K / (Pc : ℝ)) * (Pc : ℝ) = K := div_mul_cancel₀ K hPc_pos.ne'
  rw [modeCouplingCoeff_def]
  linarith

/-- Characteristic polynomial `λ^2 - (γ + 1 + A) λ + γ` of a Fourier mode Jacobian block
(Appendix B). -/
@[expose] noncomputable def modeCharpoly (γ A : ℝ) : ℂ[X] :=
  X ^ 2 - C ((γ + 1 + A : ℝ) : ℂ) * X + C (γ : ℂ)

theorem modeCharpoly_def (γ A : ℝ) :
    modeCharpoly γ A = X ^ 2 - C ((γ + 1 + A : ℝ) : ℂ) * X + C (γ : ℂ) :=
  rfl

/-- Upper characteristic root `λ_w^+` in `ℂ` of `λ^2 - (γ + 1 + A) λ + γ = 0` (Appendix B). -/
noncomputable def modeEigenvaluePlus (γ A : ℝ) : ℂ :=
  let b := γ + 1 + A
  let disc := b ^ 2 - 4 * γ
  if 0 ≤ disc then
    (((b + Real.sqrt disc) / 2 : ℝ) : ℂ)
  else
    ⟨b / 2, Real.sqrt (-disc) / 2⟩

/-- Lower characteristic root `λ_w^-` in `ℂ` of `λ^2 - (γ + 1 + A) λ + γ = 0` (Appendix B). -/
noncomputable def modeEigenvalueMinus (γ A : ℝ) : ℂ :=
  let b := γ + 1 + A
  let disc := b ^ 2 - 4 * γ
  if 0 ≤ disc then
    (((b - Real.sqrt disc) / 2 : ℝ) : ℂ)
  else
    ⟨b / 2, -(Real.sqrt (-disc) / 2)⟩

/-- Factorization `modeCharpoly γ A = (X - C λ^+) * (X - C λ^-)` over `ℂ`. -/
theorem modeCharpoly_eq_mul (γ A : ℝ) :
    modeCharpoly γ A =
      (X - C (modeEigenvaluePlus γ A)) * (X - C (modeEigenvalueMinus γ A)) := by
  set b := γ + 1 + A
  set disc := b ^ 2 - 4 * γ
  have hsum : modeEigenvaluePlus γ A + modeEigenvalueMinus γ A = (b : ℂ) := by
    unfold modeEigenvaluePlus modeEigenvalueMinus
    dsimp only
    split_ifs with h
    · exact_mod_cast (show (b + Real.sqrt disc) / 2 + (b - Real.sqrt disc) / 2 = b by ring)
    · apply Complex.ext
      · simp [b]
      · simp
  have hprod : modeEigenvaluePlus γ A * modeEigenvalueMinus γ A = (γ : ℂ) := by
    unfold modeEigenvaluePlus modeEigenvalueMinus
    dsimp only
    split_ifs with h
    · norm_cast
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt h
      calc
        (b + Real.sqrt disc) / 2 * ((b - Real.sqrt disc) / 2) =
            (b ^ 2 - Real.sqrt disc ^ 2) / 4 := by ring
        _ = (b ^ 2 - disc) / 4 := by rw [hsq]
        _ = γ := by dsimp [disc]; ring
    · have hneg : 0 ≤ -disc := by linarith
      have hsq : Real.sqrt (-disc) ^ 2 = -disc := Real.sq_sqrt hneg
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]
        calc
          b / 2 * (b / 2) - Real.sqrt (-disc) / 2 * -(Real.sqrt (-disc) / 2) =
              (b ^ 2 + Real.sqrt (-disc) ^ 2) / 4 := by ring
          _ = (b ^ 2 + -disc) / 4 := by rw [hsq]
          _ = γ := by dsimp [disc]; ring
      · simp only [Complex.mul_im, Complex.ofReal_im]
        ring
  rw [modeCharpoly_def, ← hsum, ← hprod, map_add, map_mul]
  ring

/-- `λ` is a root of `modeCharpoly γ A` iff `λ = modeEigenvaluePlus γ A` or
`λ = modeEigenvalueMinus γ A`. -/
theorem isRoot_modeCharpoly_iff (γ A : ℝ) (μ : ℂ) :
    (modeCharpoly γ A).IsRoot μ ↔
      μ = modeEigenvaluePlus γ A ∨ μ = modeEigenvalueMinus γ A := by
  rw [Polynomial.IsRoot.def, modeCharpoly_eq_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C,
    eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For `γ ∈ (0, 1)` and `A < -1`, the upper root satisfies `‖λ^+‖ ≤ √γ < 1` (Appendix B). -/
theorem norm_modeEigenvaluePlus_le_sqrt {γ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hA : A < -1) :
    ‖modeEigenvaluePlus γ A‖ ≤ Real.sqrt γ := by
  set b := γ + 1 + A
  set disc := b ^ 2 - 4 * γ
  have hb_lt : b < γ := by dsimp [b]; linarith
  unfold modeEigenvaluePlus
  dsimp only
  split_ifs with hdisc
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hsqrt_nonneg : 0 ≤ Real.sqrt disc := Real.sqrt_nonneg _
    have hb_neg : b < 0 := by
      by_contra hb0
      push Not at hb0
      have hb_sq : b ^ 2 < γ ^ 2 := by nlinarith
      have hγ_sq : γ ^ 2 < 4 * γ := by nlinarith
      linarith
    have hsqrt_le : Real.sqrt disc ≤ -b := by
      rw [Real.sqrt_le_left (by linarith)]
      dsimp [disc]
      linarith
    have hroot_nonpos : (b + Real.sqrt disc) / 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hroot_nonpos]
    have hprod_eq : (-((b + Real.sqrt disc) / 2)) * (-((b - Real.sqrt disc) / 2)) = γ := by
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc
      calc
        (-((b + Real.sqrt disc) / 2)) * (-((b - Real.sqrt disc) / 2)) =
            (b ^ 2 - Real.sqrt disc ^ 2) / 4 := by ring
        _ = (b ^ 2 - disc) / 4 := by rw [hsq]
        _ = γ := by dsimp [disc]; ring
    have hle_other : -((b + Real.sqrt disc) / 2) ≤ -((b - Real.sqrt disc) / 2) := by linarith
    have hsq_le : (-((b + Real.sqrt disc) / 2)) ^ 2 ≤ γ := by
      nlinarith [show 0 ≤ -((b + Real.sqrt disc) / 2) by linarith]
    exact Real.le_sqrt_of_sq_le hsq_le
  · have hneg : 0 ≤ -disc := by linarith
    have hsq : Real.sqrt (-disc) ^ 2 = -disc := Real.sq_sqrt hneg
    have hnsq : Complex.normSq ⟨b / 2, Real.sqrt (-disc) / 2⟩ = γ := by
      simp only [Complex.normSq_mk]
      calc
        b / 2 * (b / 2) + Real.sqrt (-disc) / 2 * (Real.sqrt (-disc) / 2) =
            (b ^ 2 + Real.sqrt (-disc) ^ 2) / 4 := by ring
        _ = (b ^ 2 + -disc) / 4 := by rw [hsq]
        _ = γ := by dsimp [disc]; ring
    rw [Complex.norm_def, hnsq]

/-- For all `γ ∈ (0, 1)`, `K₀ > 1`, `K > 0`, `Pc ≥ 1`, and `w : ℝ`, `‖λ_w^+‖ < 1` (Appendix B). -/
theorem norm_modeEigenvaluePlus_lt_one {γ K₀ K : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK₀ : 1 < K₀) (hK : 0 < K) {Pc : ℕ} (hPc : 1 ≤ Pc) (w : ℝ) :
    ‖modeEigenvaluePlus γ (modeCouplingCoeff K₀ K Pc w)‖ < 1 := by
  have hA : modeCouplingCoeff K₀ K Pc w < -1 := by
    have hle := modeCouplingCoeff_le_neg_K₀ (K₀ := K₀) hK.le hPc w
    linarith
  calc
    ‖modeEigenvaluePlus γ (modeCouplingCoeff K₀ K Pc w)‖ ≤ Real.sqrt γ :=
      norm_modeEigenvaluePlus_le_sqrt hγ0 hγ1 hA
    _ < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith

/-- Witness for `README.md#formalization-notes` (Appendix B): at the parameter choice
`(γ, K₀) = (0.8, 2)` and
`w = 0`, the discriminant `(γ + 1 - K₀)^2 - 4γ` is negative (`-3.16`), so `‖λ_0^+‖ = √0.8 > -0.2 =
1 + (γ - K₀)`, though `‖λ_0^+‖ < 1` remains true. -/
theorem errata_modeEigenvaluePlus_counterexample :
    let γ : ℝ := 4 / 5
    let K₀ : ℝ := 2
    let A0 : ℝ := modeCouplingCoeff K₀ 1 1 0
    1 + (γ - K₀) < ‖modeEigenvaluePlus γ A0‖ ∧ ‖modeEigenvaluePlus γ A0‖ < 1 := by
  dsimp only
  rw [modeCouplingCoeff_zero 2 1 (le_refl 1)]
  have hdisc : ¬ (0 ≤ ((4 / 5 : ℝ) + 1 + -2) ^ 2 - 4 * (4 / 5)) := by norm_num
  have hnsq : Complex.normSq (modeEigenvaluePlus (4 / 5) (-2)) = 4 / 5 := by
    unfold modeEigenvaluePlus
    dsimp only
    split_ifs with h
    · exact absurd h hdisc
    · simp only [Complex.normSq_mk]
      have hpos : (0 : ℝ) ≤ -(((4 / 5 : ℝ) + 1 + -2) ^ 2 - 4 * (4 / 5)) := by norm_num
      have hsq := Real.sq_sqrt hpos
      linarith
  have hnorm : ‖modeEigenvaluePlus (4 / 5) (-2)‖ = Real.sqrt (4 / 5) := by
    rw [Complex.norm_def, hnsq]
  rw [hnorm]
  constructor
  · have hpos : (0 : ℝ) ≤ Real.sqrt (4 / 5) := Real.sqrt_nonneg _
    linarith
  · rw [Real.sqrt_lt' zero_lt_one]
    norm_num

/-- `-1` is a characteristic root of `modeCharpoly γ A` iff `A = -2 * (1 + γ)` (Appendix B). -/
theorem isRoot_modeCharpoly_neg_one_iff (γ A : ℝ) :
    (modeCharpoly γ A).IsRoot (-1 : ℂ) ↔ A = -2 * (1 + γ) := by
  rw [Polynomial.IsRoot.def, modeCharpoly_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  have h1 : ((-1 : ℂ) ^ 2 - ((γ + 1 + A : ℝ) : ℂ) * (-1 : ℂ) + (γ : ℂ)) =
      (((1 : ℝ) + (γ + 1 + A) + γ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- When `A = -2 * (1 + γ)` and `γ ∈ (0, 1)`, the lower eigenvalue satisfies `λ^- = -1`. -/
theorem modeEigenvalueMinus_eq_neg_one_of_eq {γ A : ℝ} (hγ1 : γ < 1) (hA : A = -2 * (1 + γ)) :
    modeEigenvalueMinus γ A = (-1 : ℂ) := by
  subst hA
  unfold modeEigenvalueMinus
  dsimp only
  have hdisc : ((γ + 1 + -2 * (1 + γ)) ^ 2 - 4 * γ) = (1 - γ) ^ 2 := by ring
  have hdisc_nonneg : 0 ≤ (γ + 1 + -2 * (1 + γ)) ^ 2 - 4 * γ := by
    rw [hdisc]
    exact sq_nonneg _
  split_ifs with h
  · rw [hdisc, Real.sqrt_sq (by linarith)]
    have hval : ((γ + 1 + -2 * (1 + γ) - (1 - γ)) / 2 : ℝ) = -1 := by ring
    rw [hval]
    norm_num
  · exact absurd hdisc_nonneg h

/-- For `γ > 0` and `A₁ < A₂ ≤ -(1 + γ + 2 * √γ)` (covering `A ≤ -2 * (1 + γ)` when `γ ∈ (0, 1)`),
`modeEigenvalueMinus γ A` is real and strictly monotone increasing in `A`
(Appendix B, line 283: "Since `λ_w^-(A)` increases with `A`..."). -/
theorem modeEigenvalueMinus_re_lt_re_of_lt {γ A₁ A₂ : ℝ} (hγ0 : 0 < γ)
    (hA₁ : A₁ < A₂) (hA₂ : A₂ ≤ -(1 + γ + 2 * Real.sqrt γ)) :
    (modeEigenvalueMinus γ A₁).re < (modeEigenvalueMinus γ A₂).re := by
  have hb2_neg : γ + 1 + A₂ ≤ -2 * Real.sqrt γ := by linarith
  have hb1 : γ + 1 + A₁ < γ + 1 + A₂ := by linarith
  have h1 : 0 ≤ (γ + 1 + A₁) ^ 2 - 4 * γ := by
    have hsq : 4 * γ ≤ (γ + 1 + A₁) ^ 2 := by
      have hsq1 : (2 * Real.sqrt γ) ^ 2 ≤ (-(γ + 1 + A₁)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : (2 * Real.sqrt γ) ^ 2 = 4 * γ := by
        rw [mul_pow, Real.sq_sqrt hγ0.le]
        ring
      nlinarith
    linarith
  have h2 : 0 ≤ (γ + 1 + A₂) ^ 2 - 4 * γ := by
    have hsq : 4 * γ ≤ (γ + 1 + A₂) ^ 2 := by
      have hsq1 : (2 * Real.sqrt γ) ^ 2 ≤ (-(γ + 1 + A₂)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2' : (2 * Real.sqrt γ) ^ 2 = 4 * γ := by
        rw [mul_pow, Real.sq_sqrt hγ0.le]
        ring
      nlinarith
    linarith
  have hroot1 : modeEigenvalueMinus γ A₁ =
      ((((γ + 1 + A₁) - Real.sqrt ((γ + 1 + A₁) ^ 2 - 4 * γ)) / 2 : ℝ) : ℂ) := by
    unfold modeEigenvalueMinus
    dsimp only
    rw [ite_eq_left h1]
  have hroot2 : modeEigenvalueMinus γ A₂ =
      ((((γ + 1 + A₂) - Real.sqrt ((γ + 1 + A₂) ^ 2 - 4 * γ)) / 2 : ℝ) : ℂ) := by
    unfold modeEigenvalueMinus
    dsimp only
    rw [ite_eq_left h2]
  rw [hroot1, hroot2, Complex.ofReal_re, Complex.ofReal_re]
  have hrt0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hdisc_lt : (γ + 1 + A₂) ^ 2 - 4 * γ < (γ + 1 + A₁) ^ 2 - 4 * γ := by nlinarith
  have hsqrt_lt : Real.sqrt ((γ + 1 + A₂) ^ 2 - 4 * γ) <
      Real.sqrt ((γ + 1 + A₁) ^ 2 - 4 * γ) :=
    Real.sqrt_lt_sqrt h2 hdisc_lt
  linarith

/-- For `γ < 1`, `λ_w^- = -1` holds if and only if `A_w = -2 * (1 + γ)` (Appendix B, line 283). -/
theorem modeEigenvalueMinus_eq_neg_one_iff {γ A : ℝ} (hγ1 : γ < 1) :
    modeEigenvalueMinus γ A = (-1 : ℂ) ↔ A = -2 * (1 + γ) := by
  constructor
  · intro h
    rw [← isRoot_modeCharpoly_neg_one_iff, isRoot_modeCharpoly_iff]
    exact Or.inr h.symm
  · exact modeEigenvalueMinus_eq_neg_one_of_eq hγ1

/-- For `γ ∈ (0, 1)`, `Re(λ^-(γ, A)) < -1 ↔ A < -2 * (1 + γ)` (Appendix B, line 283). -/
theorem modeEigenvalueMinus_re_lt_neg_one_iff {γ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (modeEigenvalueMinus γ A).re < -1 ↔ A < -2 * (1 + γ) := by
  set b := γ + 1 + A
  set disc := b ^ 2 - 4 * γ
  by_cases hdisc : 0 ≤ disc
  · have hroot : (modeEigenvalueMinus γ A).re = (b - Real.sqrt disc) / 2 := by
      unfold modeEigenvalueMinus
      dsimp only
      rw [ite_eq_left hdisc, Complex.ofReal_re]
    rw [hroot]
    have hsqrt_nonneg : 0 ≤ Real.sqrt disc := Real.sqrt_nonneg _
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hle_b2 : Real.sqrt disc ≤ b + 2 := by
        rw [Real.sqrt_le_left (by dsimp [b]; linarith)]
        dsimp [disc, b]
        nlinarith
      linarith
    · intro hlt
      have hb_lt : b < -(1 + γ) := by dsimp [b]; linarith
      have hlt_b2 : b + 2 < Real.sqrt disc := by
        by_cases hb2 : b + 2 < 0
        · linarith
        · push Not at hb2
          rw [Real.lt_sqrt hb2]
          dsimp [disc, b]
          nlinarith
      linarith
  · have hroot : (modeEigenvalueMinus γ A).re = b / 2 := by
      unfold modeEigenvalueMinus
      dsimp only
      rw [ite_eq_right hdisc]
    rw [hroot]
    have hnot_lt : ¬ (A < -2 * (1 + γ)) := by
      intro hlt
      have hb_lt : b < -(1 + γ) := by dsimp [b]; linarith
      have hrt_lt : Real.sqrt γ < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]
        linarith
      have h1g : -(1 + γ) < -2 * Real.sqrt γ := by
        have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
        nlinarith [sq_nonneg (1 - Real.sqrt γ)]
      have hdisc_pos : 0 ≤ disc := by
        dsimp [disc]
        have hsq : 4 * γ ≤ b ^ 2 := by
          have : (2 * Real.sqrt γ) ^ 2 ≤ (-b) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          nlinarith [Real.sq_sqrt hγ0.le]
        linarith
      exact hdisc hdisc_pos
    have hnot_re : ¬ (b / 2 < -1) := by
      intro hlt
      exact hnot_lt (by dsimp [b] at hlt; linarith)
    exact ⟨fun h ↦ absurd h hnot_re, fun h ↦ absurd h hnot_lt⟩

/-- Complete unit-disk characterization for the lower branch `λ^-` when `A < -1` and `γ ∈ (0, 1)`:
`‖λ^-‖ < 1 ↔ -2 * (1 + γ) < A` (Appendix B, line 283). -/
theorem norm_modeEigenvalueMinus_lt_one_iff {γ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hA : A < -1) :
    ‖modeEigenvalueMinus γ A‖ < 1 ↔ -2 * (1 + γ) < A := by
  set b := γ + 1 + A
  set disc := b ^ 2 - 4 * γ
  by_cases hdisc : 0 ≤ disc
  · have hroot : modeEigenvalueMinus γ A = (((b - Real.sqrt disc) / 2 : ℝ) : ℂ) := by
      unfold modeEigenvalueMinus
      dsimp only
      rw [ite_eq_left hdisc]
    have hb_neg : b < 0 := by
      by_contra hb0
      push Not at hb0
      have hb_sq : b ^ 2 < γ ^ 2 := by dsimp [b] at *; nlinarith
      have hγ_sq : γ ^ 2 < 4 * γ := by nlinarith
      dsimp [disc] at hdisc
      linarith
    have hneg_root : (b - Real.sqrt disc) / 2 < 0 := by
      have := Real.sqrt_nonneg disc
      linarith
    have hnorm : ‖modeEigenvalueMinus γ A‖ = -((b - Real.sqrt disc) / 2) := by
      rw [hroot, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg_root]
    rw [hnorm]
    have hre : (modeEigenvalueMinus γ A).re = (b - Real.sqrt disc) / 2 := by
      rw [hroot, Complex.ofReal_re]
    have hiff := modeEigenvalueMinus_re_lt_neg_one_iff hγ0 hγ1 (A := A)
    rw [hre] at hiff
    constructor
    · intro hlt
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hltA | rfl
      · have := hiff.mpr hltA
        linarith
      · have hsq : ((γ + 1 + -2 * (1 + γ)) ^ 2 - 4 * γ) = (1 - γ) ^ 2 := by ring
        have hsqrt : Real.sqrt disc = 1 - γ := by
          dsimp [disc, b]
          rw [hsq, Real.sqrt_sq (by linarith)]
        dsimp [b] at hlt
        rw [hsqrt] at hlt
        linarith
    · intro hgt
      have hnot : ¬ ((b - Real.sqrt disc) / 2 < -1) := by
        rw [hiff]
        linarith
      have hne : -((b - Real.sqrt disc) / 2) ≠ 1 := by
        intro heq
        have heq_root : modeEigenvalueMinus γ A = (-1 : ℂ) := by
          rw [hroot]
          exact_mod_cast (by linarith : (b - Real.sqrt disc) / 2 = -1)
        have hA_eq := (modeEigenvalueMinus_eq_neg_one_iff hγ1).mp heq_root
        linarith
      exact lt_of_le_of_ne (by linarith) hne
  · have hnsq : Complex.normSq (modeEigenvalueMinus γ A) = γ := by
      unfold modeEigenvalueMinus
      dsimp only
      rw [ite_eq_right hdisc, Complex.normSq_mk]
      have hneg : 0 ≤ -disc := by linarith
      have hsq := Real.sq_sqrt hneg
      dsimp [disc] at hsq
      linarith
    have hnorm : ‖modeEigenvalueMinus γ A‖ = Real.sqrt γ := by
      rw [Complex.norm_def, hnsq]
    rw [hnorm]
    have hlt1 : Real.sqrt γ < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    constructor
    · intro _
      by_contra hle
      push Not at hle
      have h1g : -(1 + γ) < -2 * Real.sqrt γ := by
        have hsq := Real.sq_sqrt hγ0.le
        nlinarith [sq_nonneg (1 - Real.sqrt γ)]
      have hb_le : b ≤ -(1 + γ) := by dsimp [b]; linarith
      have hdisc_nonneg : 0 ≤ disc := by
        dsimp [disc]
        have : (2 * Real.sqrt γ) ^ 2 ≤ (-b) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith [Real.sq_sqrt hγ0.le]
      exact hdisc hdisc_nonneg
    · intro _
      exact hlt1

end ModeEigenvalues

section Criticality

/-- Discrete minimum `S_min = min_{l : Fin N} cosineSum Pc (2 * π * l / N)` for `N ≥ 1`. -/
noncomputable def discreteCosineSumMin (N Pc : ℕ) [NeZero N] : ℝ :=
  (Finset.univ.image (fun l : Fin N ↦ cosineSum Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))).min'
    (Finset.univ_nonempty.image _)

theorem discreteCosineSumMin_le (N Pc : ℕ) [NeZero N] (l : Fin N) :
    discreteCosineSumMin N Pc ≤ cosineSum Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))

theorem exists_eq_discreteCosineSumMin (N Pc : ℕ) [NeZero N] :
    ∃ l : Fin N, cosineSum Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) = discreteCosineSumMin N Pc := by
  rcases Finset.mem_image.mp (Finset.min'_mem
    (Finset.univ.image (fun l : Fin N ↦ cosineSum Pc (2 * Real.pi * (l : ℕ) / (N : ℝ))))
    (Finset.univ_nonempty.image _)) with ⟨l, _, hl⟩
  exact ⟨l, hl⟩

/-- For even `N ≥ 2` and any `Pc ≥ 1`, `discreteCosineSumMin N Pc ≤ 0 < Pc`, so the denominator
`Pc - S_min` in `Eq. (2)` is strictly positive. -/
theorem discreteCosineSumMin_le_zero_of_even {N : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N)
    (Pc : ℕ) :
    discreteCosineSumMin N Pc ≤ 0 := by
  rcases heven with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  let lHalf : Fin (m + m) := ⟨m, by omega⟩
  have hw : 2 * Real.pi * (lHalf : ℕ) / ((m + m : ℕ) : ℝ) = Real.pi := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    dsimp [lHalf]
    push_cast
    field_simp [hm_ne]
    ring
  calc
    discreteCosineSumMin (m + m) Pc ≤
        cosineSum Pc (2 * Real.pi * (lHalf : ℕ) / ((m + m : ℕ) : ℝ)) :=
      discreteCosineSumMin_le (m + m) Pc lHalf
    _ = cosineSum Pc Real.pi := by rw [hw]
    _ ≤ 0 := cosineSum_pi_le_zero Pc

theorem sub_discreteCosineSumMin_pos_of_even {N : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N)
    {Pc : ℕ} (hPc : 1 ≤ Pc) :
    0 < (Pc : ℝ) - discreteCosineSumMin N Pc := by
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : discreteCosineSumMin N Pc ≤ 0 := discreteCosineSumMin_le_zero_of_even hN heven Pc
  linarith

/-- Critical coupling strength `K_crit = (2 * (1 + γ) - K₀) * (Pc / (Pc - S_min))`
(Section III.A `Eq. (2)`, lines 93–98). -/
@[expose] noncomputable def periodDoublingCriticalCoupling (N Pc : ℕ) [NeZero N] (γ K₀ : ℝ) : ℝ :=
  (2 * (1 + γ) - K₀) * ((Pc : ℝ) / ((Pc : ℝ) - discreteCosineSumMin N Pc))

theorem periodDoublingCriticalCoupling_def (N Pc : ℕ) [NeZero N] (γ K₀ : ℝ) :
    periodDoublingCriticalCoupling N Pc γ K₀ =
      (2 * (1 + γ) - K₀) * ((Pc : ℝ) / ((Pc : ℝ) - discreteCosineSumMin N Pc)) :=
  rfl

/-- Exact period-doubling criticality equivalence (Section III.A `Eq. (2)` and Appendix B):
for even `N ≥ 2`, `Pc ≥ 1`, and `K > 0`, the minimum discrete mode
coefficient `min_l A(2πl/N)` equals `-2 * (1 + γ)` iff `K = periodDoublingCriticalCoupling`. -/
theorem periodDoublingCriticalCoupling_iff {N Pc : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N)
    (hPc : 1 ≤ Pc) {γ K₀ K : ℝ} (hK : 0 < K) :
    (∀ l : Fin N, -2 * (1 + γ) ≤
        modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ))) ∧
      (∃ l : Fin N,
        modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) = -2 * (1 + γ)) ↔
    K = periodDoublingCriticalCoupling N Pc γ K₀ := by
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (Pc : ℝ) - discreteCosineSumMin N Pc :=
    sub_discreteCosineSumMin_pos_of_even hN heven hPc
  have hmin_iff :
      ((∀ l : Fin N, -2 * (1 + γ) ≤
          modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ))) ∧
        (∃ l : Fin N,
          modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) = -2 * (1 + γ))) ↔
      -(K₀ + K) + (K / (Pc : ℝ)) * discreteCosineSumMin N Pc = -2 * (1 + γ) := by
    constructor
    · rintro ⟨hall, l₀, hl₀⟩
      have hle1 : discreteCosineSumMin N Pc ≤
          cosineSum Pc (2 * Real.pi * (l₀ : ℕ) / (N : ℝ)) :=
        discreteCosineSumMin_le N Pc l₀
      rcases exists_eq_discreteCosineSumMin N Pc with ⟨l₁, hl₁⟩
      have hall1 := hall l₁
      rw [modeCouplingCoeff_def, hl₁] at hall1
      rw [modeCouplingCoeff_def] at hl₀
      have hle2 : (K / (Pc : ℝ)) * discreteCosineSumMin N Pc ≤
          (K / (Pc : ℝ)) * cosineSum Pc (2 * Real.pi * (l₀ : ℕ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hle1 (div_nonneg hK.le hPc_pos.le)
      linarith
    · intro heq
      refine ⟨fun l ↦ ?_, ?_⟩
      · rw [modeCouplingCoeff_def]
        have hle := mul_le_mul_of_nonneg_left
          (discreteCosineSumMin_le N Pc l) (div_nonneg hK.le hPc_pos.le)
        linarith
      · rcases exists_eq_discreteCosineSumMin N Pc with ⟨l₁, hl₁⟩
        refine ⟨l₁, ?_⟩
        rw [modeCouplingCoeff_def, hl₁, heq]
  rw [hmin_iff, periodDoublingCriticalCoupling]
  constructor
  · intro heq
    have hmul : K * ((Pc : ℝ) - discreteCosineSumMin N Pc) =
        (2 * (1 + γ) - K₀) * (Pc : ℝ) := by
      have h1 : (K / (Pc : ℝ)) * discreteCosineSumMin N Pc - K = K₀ - 2 * (1 + γ) := by linarith
      have h2 : ((K / (Pc : ℝ)) * discreteCosineSumMin N Pc - K) * (Pc : ℝ) =
          (K₀ - 2 * (1 + γ)) * (Pc : ℝ) := congrArg (· * (Pc : ℝ)) h1
      have h3 : (K / (Pc : ℝ)) * discreteCosineSumMin N Pc * (Pc : ℝ) =
          K * discreteCosineSumMin N Pc := by
        field_simp [hPc_pos.ne']
      linarith
    rw [← mul_div_assoc, eq_div_iff hden_pos.ne']
    exact hmul
  · intro hK_eq
    have hmul : K * ((Pc : ℝ) - discreteCosineSumMin N Pc) =
        (2 * (1 + γ) - K₀) * (Pc : ℝ) := by
      rw [hK_eq, ← mul_div_assoc, div_mul_cancel₀ _ hden_pos.ne']
    have hdiv : (K / (Pc : ℝ)) * discreteCosineSumMin N Pc =
        K * discreteCosineSumMin N Pc / (Pc : ℝ) := by ring
    rw [hdiv]
    have hnum : K * discreteCosineSumMin N Pc = (K + K₀ - 2 * (1 + γ)) * (Pc : ℝ) := by linarith
    rw [hnum, mul_div_cancel_right₀ _ hPc_pos.ne']
    ring

/-- Nearest-neighbor specialization (`Pc = 1`, `N ≥ 2` even, Section III.A):
`S_min = -1` (attained at `w = π`) and the critical parameter line is
`K₀ = -2 * K + 2 * (1 + γ)`. -/
theorem nearestNeighbor_discreteCosineSumMin {N : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N) :
    discreteCosineSumMin N 1 = -1 := by
  apply le_antisymm
  · rcases heven with ⟨m, rfl⟩
    have hm : 0 < m := by omega
    let lHalf : Fin (m + m) := ⟨m, by omega⟩
    have hw : 2 * Real.pi * (lHalf : ℕ) / ((m + m : ℕ) : ℝ) = Real.pi := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      dsimp [lHalf]
      push_cast
      field_simp [hm_ne]
      ring
    calc
      discreteCosineSumMin (m + m) 1 ≤
          cosineSum 1 (2 * Real.pi * (lHalf : ℕ) / ((m + m : ℕ) : ℝ)) :=
        discreteCosineSumMin_le (m + m) 1 lHalf
      _ = cosineSum 1 Real.pi := by rw [hw]
      _ = -1 := by simp
  · rcases exists_eq_discreteCosineSumMin N 1 with ⟨l₀, hl₀⟩
    rw [← hl₀, cosineSum_one]
    exact Real.neg_one_le_cos _

theorem nearestNeighborCriticalCurve {N : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N)
    (γ K₀ K : ℝ) :
    K = periodDoublingCriticalCoupling N 1 γ K₀ ↔ K₀ = -2 * K + 2 * (1 + γ) := by
  rw [periodDoublingCriticalCoupling, nearestNeighbor_discreteCosineSumMin hN heven]
  norm_num
  constructor <;> intro h <;> linarith

/-- Continuum vs finite-`N` onset comparison (Section III.A, lines 115–116): since
`sInf (Set.range (cosineSum Pc)) ≤ discreteCosineSumMin N Pc ≤ 0 < Pc`, the continuum critical
coupling is at most the finite-`N` critical coupling whenever `K₀ ≤ 2 * (1 + γ)`. -/
theorem continuumCriticalCoupling_le_discrete {N Pc : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N)
    (hPc : 1 ≤ Pc) {γ K₀ : ℝ} (hK₀ : K₀ ≤ 2 * (1 + γ)) :
    (2 * (1 + γ) - K₀) * ((Pc : ℝ) / ((Pc : ℝ) - sInf (Set.range (cosineSum Pc)))) ≤
      periodDoublingCriticalCoupling N Pc γ K₀ := by
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbdd : BddBelow (Set.range (cosineSum Pc)) := by
    refine ⟨-(Pc : ℝ), ?_⟩
    rintro _ ⟨w, rfl⟩
    simp only [cosineSum_def]
    calc
      -(Pc : ℝ) = ∑ _k ∈ Finset.Icc 1 Pc, (-1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 Pc, Real.cos (w * (k : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ Real.neg_one_le_cos _
  have hinf_le : sInf (Set.range (cosineSum Pc)) ≤ discreteCosineSumMin N Pc := by
    rcases exists_eq_discreteCosineSumMin N Pc with ⟨l₀, hl₀⟩
    rw [← hl₀]
    exact csInf_le hbdd ⟨_, rfl⟩
  have hden_pos : 0 < (Pc : ℝ) - discreteCosineSumMin N Pc :=
    sub_discreteCosineSumMin_pos_of_even hN heven hPc
  have hden_le : (Pc : ℝ) - discreteCosineSumMin N Pc ≤
      (Pc : ℝ) - sInf (Set.range (cosineSum Pc)) := by linarith
  have hfrac : (Pc : ℝ) / ((Pc : ℝ) - sInf (Set.range (cosineSum Pc))) ≤
      (Pc : ℝ) / ((Pc : ℝ) - discreteCosineSumMin N Pc) :=
    div_le_div_of_nonneg_left hPc_pos.le hden_pos hden_le
  rw [periodDoublingCriticalCoupling]
  exact mul_le_mul_of_nonneg_left hfrac (by linarith)

/-- Subcritical stability and supercritical instability dichotomy for `Eq. (2)` (Section III.A,
lines 93–98, and Appendix B, line 283): for even `N ≥ 2`, `Pc ≥ 1`, `γ ∈ (0, 1)`, and `K₀ > 1`:
1. If `0 < K < K_crit`, then every Fourier mode has both eigenvalues strictly inside the open unit
   disk (`‖λ_l^+‖ < 1` and `‖λ_l^-‖ < 1`).
2. If `K_crit < K` (and `0 < K`), then some discrete Fourier mode `l : Fin N` is unstable with
   `Re(λ_l^-) < -1` and `1 < ‖λ_l^-‖`. -/
theorem critical_coupling_dichotomy {N Pc : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N)
    (hPc : 1 ≤ Pc) {γ K₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hK₀ : 1 < K₀) :
    (∀ K : ℝ, 0 < K → K < periodDoublingCriticalCoupling N Pc γ K₀ →
      ∀ l : Fin N,
        ‖modeEigenvaluePlus γ
          (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))‖ < 1 ∧
        ‖modeEigenvalueMinus γ
          (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))‖ < 1) ∧
    (∀ K : ℝ, 0 < K → periodDoublingCriticalCoupling N Pc γ K₀ < K →
      ∃ l : Fin N,
        (modeEigenvalueMinus γ
          (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))).re < -1 ∧
        1 < ‖modeEigenvalueMinus γ
          (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))‖) := by
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (Pc : ℝ) - discreteCosineSumMin N Pc :=
    sub_discreteCosineSumMin_pos_of_even hN heven hPc
  have hcrit_eq :
      periodDoublingCriticalCoupling N Pc γ K₀ *
          ((Pc : ℝ) - discreteCosineSumMin N Pc) =
        (2 * (1 + γ) - K₀) * (Pc : ℝ) := by
    rw [periodDoublingCriticalCoupling, ← mul_div_assoc, div_mul_cancel₀ _ hden_pos.ne']
  constructor
  · intro K hK0 hKlt l
    have hA_lt1 : modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) < -1 := by
      have hle := modeCouplingCoeff_le_neg_K₀ (K₀ := K₀) hK0.le hPc
        (2 * Real.pi * (l : ℕ) / (N : ℝ))
      linarith
    refine ⟨norm_modeEigenvaluePlus_lt_one hγ0 hγ1 hK₀ hK0 hPc _, ?_⟩
    rw [norm_modeEigenvalueMinus_lt_one_iff hγ0 hγ1 hA_lt1]
    have hmul : K * ((Pc : ℝ) - discreteCosineSumMin N Pc) <
        (2 * (1 + γ) - K₀) * (Pc : ℝ) := by
      nlinarith
    have hdiv : -2 * (1 + γ) < -(K₀ + K) + (K / (Pc : ℝ)) * discreteCosineSumMin N Pc := by
      have hid : (-(K₀ + K) + (K / (Pc : ℝ)) * discreteCosineSumMin N Pc - (-2 * (1 + γ))) *
          (Pc : ℝ) =
          (2 * (1 + γ) - K₀) * (Pc : ℝ) - K * ((Pc : ℝ) - discreteCosineSumMin N Pc) := by
        field_simp [hPc_pos.ne']
        ring
      nlinarith
    have hmin_le : (K / (Pc : ℝ)) * discreteCosineSumMin N Pc ≤
        (K / (Pc : ℝ)) * cosineSum Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (discreteCosineSumMin_le N Pc l) (div_nonneg hK0.le hPc_pos.le)
    rw [modeCouplingCoeff_def]
    linarith
  · intro K _ hKgt
    rcases exists_eq_discreteCosineSumMin N Pc with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have hmul : (2 * (1 + γ) - K₀) * (Pc : ℝ) <
        K * ((Pc : ℝ) - discreteCosineSumMin N Pc) := by
      nlinarith
    have hA_lt : modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) < -2 * (1 + γ) := by
      rw [modeCouplingCoeff_def, hl]
      have hid : (-(K₀ + K) + (K / (Pc : ℝ)) * discreteCosineSumMin N Pc - (-2 * (1 + γ))) *
          (Pc : ℝ) =
          (2 * (1 + γ) - K₀) * (Pc : ℝ) - K * ((Pc : ℝ) - discreteCosineSumMin N Pc) := by
        field_simp [hPc_pos.ne']
        ring
      nlinarith
    have hre : (modeEigenvalueMinus γ
        (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))).re < -1 :=
      (modeEigenvalueMinus_re_lt_neg_one_iff hγ0 hγ1).mpr hA_lt
    have hneg : 1 < -(modeEigenvalueMinus γ
        (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))).re := by
      linarith
    have habs : 1 < |(modeEigenvalueMinus γ
        (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)))).re| :=
      lt_of_lt_of_le hneg ((le_abs_self _).trans (abs_neg _).le)
    exact ⟨hre, lt_of_lt_of_le habs (Complex.abs_re_le_norm _)⟩

/-- Positivity of `periodDoublingCriticalCoupling` whenever `N ≥ 2` is even, `Pc ≥ 1`,
and `K₀ < 2 * (1 + γ)` (covering the main regime `(γ, K₀) = (0.8, 2)`). -/
theorem periodDoublingCriticalCoupling_pos {N Pc : ℕ} [NeZero N] (hN : 2 ≤ N) (heven : Even N)
    (hPc : 1 ≤ Pc) {γ K₀ : ℝ} (hK₀ : K₀ < 2 * (1 + γ)) :
    0 < periodDoublingCriticalCoupling N Pc γ K₀ := by
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (Pc : ℝ) - discreteCosineSumMin N Pc :=
    sub_discreteCosineSumMin_pos_of_even hN heven hPc
  rw [periodDoublingCriticalCoupling]
  exact mul_pos (by linarith) (div_pos hPc_pos hden_pos)

end Criticality

end Papers.arxiv_2506_10828
