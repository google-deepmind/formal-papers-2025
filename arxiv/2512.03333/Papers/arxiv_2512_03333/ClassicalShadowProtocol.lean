module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03333.PauliSubsystems
public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Analysis.Matrix.PosSemidefProjection
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Random Pauli Classical Shadow Protocol and Unbiasedness

This module formalizes the single-qubit and multi-qubit random Pauli classical shadow protocol
(`huang2020predicting`) from `arXiv:2512.03333v2` (`sn-article.tex` §2, §3.2, §4.2):

* Single-qubit Pauli eigenprojectors `singlePauliProj` and single-qubit snapshots `singleSnapshot`.
* Multi-qubit measurement projectors `pauliMeasurementProj`, outcome probability `pauliOutcomeProb`,
  induced PMF `pauliOutcomePMF`, shadow snapshots `shadowSnapshot`, and batch empirical means
  `shadowMean`.
* Single-shot (`sum_pauliOutcomeProb_smul_shadowSnapshot`), observable
  (`integral_re_trace_mul_shadowSnapshot`), and batch (`integral_re_trace_mul_shadowMean`)
  unbiasedness.

## Source correspondence

* `sn-article.tex`: `\label{eqn: formula of rho hat}` (L407–416).
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Single-qubit random Pauli projectors and classical-shadow snapshots -/

section SingleQubitShadow

/-- Single-qubit Pauli eigenprojector `(1/2)(I ± σ_b)` for basis `b : Fin 3` and outcome
`s : Fin 2` (`0 ↦ +1`, `1 ↦ -1`). -/
noncomputable def singlePauliProj (b : Fin 3) (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (if s = 0 then (1 : ℂ) else -1) • pauliAxis b)

theorem singlePauliProj_def (b : Fin 3) (s : Fin 2) : singlePauliProj b s =
    ((1 / 2 : ℝ) : ℂ) • (1 + (if s = 0 then (1 : ℂ) else -1) • pauliAxis b) := by rfl

@[simp, grind =]
theorem singlePauliProj_apply (b : Fin 3) (s i j : Fin 2) :
    singlePauliProj b s i j = ((1 / 2 : ℝ) : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      (if s = 0 then (1 : ℂ) else -1) * pauliAxis b i j) := by
  rw [singlePauliProj_def, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]

theorem isHermitian_singlePauliProj (b : Fin 3) (s : Fin 2) :
    (singlePauliProj b s).IsHermitian := by
  have hsign : star (if s = 0 then (1 : ℂ) else -1) = if s = 0 then (1 : ℂ) else -1 := by
    fin_cases s <;> simp
  rw [singlePauliProj_def, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_add, conjTranspose_one, conjTranspose_smul, hsign, (isHermitian_pauliAxis b).eq]

theorem singlePauliProj_mul_self (b : Fin 3) (s : Fin 2) :
    singlePauliProj b s * singlePauliProj b s = singlePauliProj b s := by
  have hσ : (if s = 0 then (1 : ℂ) else -1) * (if s = 0 then (1 : ℂ) else -1) = 1 := by
    fin_cases s <;> simp
  rw [singlePauliProj_def]; set σ : ℂ := if s = 0 then 1 else -1
  calc (((1 / 2 : ℝ) : ℂ) • (1 + σ • pauliAxis b)) *
        (((1 / 2 : ℝ) : ℂ) • (1 + σ • pauliAxis b))
      = ((1 / 4 : ℝ) : ℂ) • ((1 + σ • pauliAxis b) * (1 + σ • pauliAxis b)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; norm_num
    _ = ((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • (1 + σ • pauliAxis b)) := by
        congr 1; simp only [add_mul, mul_add, mul_one, one_mul, Matrix.smul_mul,
          Matrix.mul_smul, pauliAxis_mul_self, smul_smul, hσ, one_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = ((1 / 2 : ℝ) : ℂ) • (1 + σ • pauliAxis b) := by rw [smul_smul]; norm_num

theorem posSemidef_singlePauliProj (b : Fin 3) (s : Fin 2) :
    (singlePauliProj b s).PosSemidef := by
  have h : (singlePauliProj b s)ᴴ * singlePauliProj b s = singlePauliProj b s := by
    rw [(isHermitian_singlePauliProj b s).eq, singlePauliProj_mul_self]
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem sum_singlePauliProj (b : Fin 3) : ∑ s : Fin 2, singlePauliProj b s = 1 := by
  rw [Fin.sum_univ_two]; ext i j
  simp only [Matrix.add_apply, singlePauliProj_apply, Matrix.one_apply]; norm_num; ring

@[simp]
theorem trace_singlePauliProj (b : Fin 3) (s : Fin 2) : (singlePauliProj b s).trace = 1 := by
  rw [singlePauliProj_def, trace_smul, trace_add, trace_one, Fintype.card_fin, trace_smul,
    trace_pauliAxis, smul_zero, add_zero, smul_eq_mul]; norm_num

/-- Single-qubit classical shadow snapshot `3 P_{b,s} - I`. -/
noncomputable def singleSnapshot (b : Fin 3) (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (3 : ℂ) • singlePauliProj b s - 1

theorem singleSnapshot_def (b : Fin 3) (s : Fin 2) :
    singleSnapshot b s = (3 : ℂ) • singlePauliProj b s - 1 := by rfl

theorem singleSnapshot_eq (b : Fin 3) (s : Fin 2) :
    singleSnapshot b s = ((1 / 2 : ℝ) : ℂ) • 1 +
      ((3 / 2 : ℝ) : ℂ) • (if s = 0 then (1 : ℂ) else -1) • pauliAxis b := by
  fin_cases s <;> ext i j <;> simp [singleSnapshot_def, singlePauliProj_apply] <;> ring

@[simp, grind =]
theorem singleSnapshot_apply (b : Fin 3) (s i j : Fin 2) :
    singleSnapshot b s i j =
      (3 : ℂ) * singlePauliProj b s i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  simp [singleSnapshot_def]

theorem isHermitian_singleSnapshot (b : Fin 3) (s : Fin 2) :
    (singleSnapshot b s).IsHermitian := by
  rw [singleSnapshot_def, IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    (isHermitian_singlePauliProj b s).eq]; simp

@[simp]
theorem trace_singleSnapshot (b : Fin 3) (s : Fin 2) : (singleSnapshot b s).trace = 1 := by
  rw [singleSnapshot_def, trace_sub, trace_smul, trace_singlePauliProj, trace_one,
    Fintype.card_fin, smul_eq_mul]; norm_num

private lemma singleQubit_shadow_channel (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ b : Fin 3, ∑ s : Fin 2,
      (((1 / 3 : ℝ) : ℂ) * (A * singlePauliProj b s).trace) • singleSnapshot b s = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

end SingleQubitShadow

/-! ### 2. Multi-qubit Pauli measurement PMF, shadow snapshots, and batch means -/

section MultiQubitShadow

/-- `n`-qubit random Pauli measurement projector `⨂_{l} P_{b_l, s_l}`. -/
noncomputable def pauliMeasurementProj {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker fun l ↦ singlePauliProj (b l) (s l)

theorem pauliMeasurementProj_def {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    pauliMeasurementProj b s = Matrix.piKronecker fun l ↦ singlePauliProj (b l) (s l) := by rfl

@[simp, grind =]
theorem pauliMeasurementProj_apply {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2)
    (x y : Fin n → Fin 2) :
    pauliMeasurementProj b s x y = ∏ l : Fin n, singlePauliProj (b l) (s l) (x l) (y l) := by
  simp [pauliMeasurementProj_def]

theorem isHermitian_pauliMeasurementProj {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    (pauliMeasurementProj b s).IsHermitian :=
  Matrix.IsHermitian.piKronecker fun l ↦ isHermitian_singlePauliProj (b l) (s l)

theorem posSemidef_pauliMeasurementProj {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    (pauliMeasurementProj b s).PosSemidef :=
  Matrix.PosSemidef.piKronecker fun l ↦ posSemidef_singlePauliProj (b l) (s l)

@[simp]
theorem sum_pauliMeasurementProj_outcomes {n : ℕ} (b : Fin n → Fin 3) :
    ∑ s : Fin n → Fin 2, pauliMeasurementProj b s = 1 := by
  ext x y; simp only [Matrix.sum_apply, pauliMeasurementProj_apply, Matrix.one_apply]
  rw [← Fintype.prod_sum fun l sl ↦ singlePauliProj (b l) sl (x l) (y l)]
  have hsite : ∀ l : Fin n,
      (∑ sl : Fin 2, singlePauliProj (b l) sl (x l) (y l)) = if x l = y l then 1 else 0 :=
    fun l ↦ by
      simpa [Matrix.sum_apply, Matrix.one_apply] using
        congrFun₂ (sum_singlePauliProj (b l)) (x l) (y l)
  simp_rw [hsite]
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨l, hl⟩ := Function.ne_iff.mp hxy
    simp only [eq_false hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

/-- Joint probability `3^{-n} Re tr(ρ P_{b,s})` of Pauli basis `b` and outcome `s` on `ρ`. -/
noncomputable def pauliOutcomeProb {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x : (Fin n → Fin 3) × (Fin n → Fin 2)) : ℝ :=
  (1 / 3 : ℝ) ^ n * ((ρ * pauliMeasurementProj x.1 x.2).trace).re

theorem pauliOutcomeProb_def {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x : (Fin n → Fin 3) × (Fin n → Fin 2)) : pauliOutcomeProb ρ x =
    (1 / 3 : ℝ) ^ n * ((ρ * pauliMeasurementProj x.1 x.2).trace).re := by rfl

@[simp, grind =]
theorem pauliOutcomeProb_apply {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (b : Fin n → Fin 3) (s : Fin n → Fin 2) : pauliOutcomeProb ρ (b, s) =
    (1 / 3 : ℝ) ^ n * ((ρ * pauliMeasurementProj b s).trace).re := by rfl

theorem pauliOutcomeProb_nonneg {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (x : (Fin n → Fin 3) × (Fin n → Fin 2)) : 0 ≤ pauliOutcomeProb ρ x := by
  have h := hρ.re_frobenius_inner_nonneg (posSemidef_pauliMeasurementProj x.1 x.2)
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hρ.isHermitian.eq] at h
  exact mul_nonneg (by positivity) h

theorem sum_pauliOutcomeProb {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (htr : ρ.trace = 1) :
    ∑ x : (Fin n → Fin 3) × (Fin n → Fin 2), pauliOutcomeProb ρ x = 1 := by
  rw [Fintype.sum_prod_type]; simp only [pauliOutcomeProb_apply, ← Finset.mul_sum]
  have hinner : ∀ b : Fin n → Fin 3,
      ∑ s : Fin n → Fin 2, ((ρ * pauliMeasurementProj b s).trace).re = 1 := fun b ↦ by
    have hsum : ∑ s : Fin n → Fin 2, ρ * pauliMeasurementProj b s = ρ := by
      rw [← Finset.mul_sum, sum_pauliMeasurementProj_outcomes, Matrix.mul_one]
    have hre : (∑ s : Fin n → Fin 2, (ρ * pauliMeasurementProj b s).trace).re = (ρ.trace).re := by
      rw [← Matrix.trace_sum, hsum]
    simpa [Complex.re_sum, htr] using hre
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]; norm_num

/-- Probability mass function on `(Fin n → Fin 3) × (Fin n → Fin 2)` induced by random Pauli
measurements on a density matrix `ρ`. -/
noncomputable def pauliOutcomePMF {n : ℕ}
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hρ : ρ.IsDensityMatrix) :
    PMF ((Fin n → Fin 3) × (Fin n → Fin 2)) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (pauliOutcomeProb ρ x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ pauliOutcomeProb_nonneg hρ.posSemidef x),
      sum_pauliOutcomeProb hρ.trace, ENNReal.ofReal_one]

@[simp, grind =]
theorem pauliOutcomePMF_apply {n : ℕ}
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hρ : ρ.IsDensityMatrix)
    (x : (Fin n → Fin 3) × (Fin n → Fin 2)) :
    pauliOutcomePMF ρ hρ x = ENNReal.ofReal (pauliOutcomeProb ρ x) := by rfl

/-- `n`-qubit classical shadow snapshot `⨂_{l} M_{b_l, s_l}` (`huang2020predicting`). -/
noncomputable def shadowSnapshot {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker fun l ↦ singleSnapshot (b l) (s l)

theorem shadowSnapshot_def {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    shadowSnapshot b s = Matrix.piKronecker fun l ↦ singleSnapshot (b l) (s l) := by rfl

@[simp, grind =]
theorem shadowSnapshot_apply {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2)
    (x y : Fin n → Fin 2) :
    shadowSnapshot b s x y = ∏ l : Fin n, singleSnapshot (b l) (s l) (x l) (y l) := by
  simp [shadowSnapshot_def]

theorem isHermitian_shadowSnapshot {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    (shadowSnapshot b s).IsHermitian :=
  Matrix.IsHermitian.piKronecker fun l ↦ isHermitian_singleSnapshot (b l) (s l)

@[simp]
theorem trace_shadowSnapshot {n : ℕ} (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    (shadowSnapshot b s).trace = 1 := by
  rw [shadowSnapshot_def, Matrix.trace_piKronecker]; simp [trace_singleSnapshot]

/-- Empirical classical shadow estimator `ρ̂ = (1/B) ∑_{j=1}^B ⨂_{l=1}^n M_l^{(j)}`. -/
noncomputable def shadowMean {n B : ℕ}
    (batch : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ((1 / (B : ℝ) : ℝ) : ℂ) • ∑ j : Fin B, shadowSnapshot (batch j).1 (batch j).2

theorem shadowMean_def {n B : ℕ} (batch : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    shadowMean batch =
      ((1 / (B : ℝ) : ℝ) : ℂ) • ∑ j : Fin B, shadowSnapshot (batch j).1 (batch j).2 := by rfl

@[simp, grind =]
theorem shadowMean_apply {n B : ℕ} (batch : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2))
    (x y : Fin n → Fin 2) : shadowMean batch x y =
    ((1 / (B : ℝ) : ℝ) : ℂ) * ∑ j : Fin B, shadowSnapshot (batch j).1 (batch j).2 x y := by
  simp [shadowMean_def, Matrix.sum_apply]

theorem isHermitian_shadowMean {n B : ℕ} (batch : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    (shadowMean batch).IsHermitian := by
  rw [shadowMean_def, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (isHermitian_shadowSnapshot _ _).eq)

theorem trace_shadowMean {n B : ℕ} (hB : 1 ≤ B)
    (batch : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) : (shadowMean batch).trace = 1 := by
  have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [shadowMean_def, trace_smul, trace_sum]
  simp only [trace_shadowSnapshot, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul, one_div, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hB0]

end MultiQubitShadow

/-! ### 3. Unbiasedness of single snapshots and shadow batch means -/

section Unbiasedness

private def piProdEquivPi {ι : Type*} (α β : ι → Type*) :
    ((i : ι) → α i) × ((i : ι) → β i) ≃ ((i : ι) → α i × β i) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_sum_prod_eq_prod_sum {n : ℕ} (g : Fin n → Fin 3 → Fin 2 → ℂ) :
    (∑ b : Fin n → Fin 3, ∑ s : Fin n → Fin 2, ∏ l : Fin n, g l (b l) (s l)) =
      ∏ l : Fin n, ∑ b : Fin 3, ∑ s : Fin 2, g l b s := by
  rw [← Fintype.sum_prod_type (f := fun q : (Fin n → Fin 3) × (Fin n → Fin 2) ↦
    ∏ l : Fin n, g l (q.1 l) (q.2 l))]
  rw [Fintype.sum_equiv (piProdEquivPi (fun _ ↦ Fin 3) (fun _ ↦ Fin 2))
    (fun q : (Fin n → Fin 3) × (Fin n → Fin 2) ↦ ∏ l : Fin n, g l (q.1 l) (q.2 l))
    (fun p : Fin n → Fin 3 × Fin 2 ↦ ∏ l : Fin n, g l (p l).1 (p l).2) fun _ ↦ rfl]
  rw [← Fintype.prod_sum (fun l (q : Fin 3 × Fin 2) ↦ g l q.1 q.2)]
  exact Finset.prod_congr rfl fun l _ ↦ Fintype.sum_prod_type _

private lemma sum_piKronecker_shadow_inverse {n : ℕ} (F : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
      ((((1 / 3 : ℝ) ^ n : ℝ) : ℂ) *
        (Matrix.piKronecker F * pauliMeasurementProj x.1 x.2).trace) •
        shadowSnapshot x.1 x.2 = Matrix.piKronecker F := by
  ext a c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shadowSnapshot_apply]
  rw [Fintype.sum_prod_type]
  have hfactor : ∀ (b : Fin n → Fin 3) (s : Fin n → Fin 2),
      (((1 / 3 : ℝ) ^ n : ℝ) : ℂ) * (Matrix.piKronecker F * pauliMeasurementProj b s).trace *
          (∏ l : Fin n, singleSnapshot (b l) (s l) (a l) (c l)) =
        ∏ l : Fin n, (((1 / 3 : ℝ) : ℂ) * (F l * singlePauliProj (b l) (s l)).trace *
            singleSnapshot (b l) (s l) (a l) (c l)) := fun b s ↦ by
    rw [pauliMeasurementProj_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
    simp only [Complex.ofReal_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp_rw [hfactor]
  rw [sum_sum_prod_eq_prod_sum (fun l bl sl ↦
    ((1 / 3 : ℝ) : ℂ) * (F l * singlePauliProj bl sl).trace * singleSnapshot bl sl (a l) (c l)),
    Matrix.piKronecker_apply]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    congrFun₂ (singleQubit_shadow_channel (F l)) (a l) (c l)

private lemma trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace).im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- **Single-shot unbiasedness**: `∑ x, pauliOutcomeProb ρ x • shadowSnapshot x.1 x.2 = ρ`. -/
theorem sum_pauliOutcomeProb_smul_shadowSnapshot {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    ∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
      pauliOutcomeProb ρ x • shadowSnapshot x.1 x.2 = ρ := by
  have hcast : ∀ x : (Fin n → Fin 3) × (Fin n → Fin 2),
      pauliOutcomeProb ρ x • shadowSnapshot x.1 x.2 =
        ((((1 / 3 : ℝ) ^ n : ℝ) : ℂ) * (ρ * pauliMeasurementProj x.1 x.2).trace) •
          shadowSnapshot x.1 x.2 := fun x ↦ by
    have htr : (((ρ * pauliMeasurementProj x.1 x.2).trace).re : ℂ) =
        (ρ * pauliMeasurementProj x.1 x.2).trace := Complex.ext rfl
      (trace_mul_im_eq_zero_of_isHermitian hρ (isHermitian_pauliMeasurementProj x.1 x.2)).symm
    ext a c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, pauliOutcomeProb_def,
      Complex.ofReal_mul, htr]
  simp_rw [hcast]
  conv_lhs => arg 2; ext x; arg 1; arg 2; arg 1; rw [← eq_sum_trace_mul_pauliString n ρ]
  simp_rw [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [← eq_sum_trace_mul_pauliString n ρ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmove :
      (∑ x : (Fin n → Fin 3) × (Fin n → Fin 2), ((((1 / 3 : ℝ) ^ n : ℝ) : ℂ) *
        ((ρ * pauliString n i).trace * (pauliString n i * pauliMeasurementProj x.1 x.2).trace)) •
          shadowSnapshot x.1 x.2) =
      (ρ * pauliString n i).trace • ∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
        ((((1 / 3 : ℝ) ^ n : ℝ) : ℂ) * (pauliString n i * pauliMeasurementProj x.1 x.2).trace) •
          shadowSnapshot x.1 x.2 := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]; congr 1; ring
  rw [hmove, pauliString_def, sum_piKronecker_shadow_inverse]

/-- **Single-shot observable unbiasedness**: `E[Re tr(O * shadowSnapshot)] = Re tr(O * ρ)`. -/
theorem integral_re_trace_mul_shadowSnapshot {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∫ x, ((O * shadowSnapshot x.1 x.2).trace).re ∂(pauliOutcomePMF ρ hρ).toMeasure =
      ((O * ρ).trace).re := by
  rw [PMF.integral_eq_sum]
  have hprob : ∀ x, (pauliOutcomePMF ρ hρ x).toReal • ((O * shadowSnapshot x.1 x.2).trace).re =
      ((O * (pauliOutcomeProb ρ x • shadowSnapshot x.1 x.2)).trace).re := fun x ↦ by
    rw [pauliOutcomePMF_apply, ENNReal.toReal_ofReal (pauliOutcomeProb_nonneg hρ.posSemidef x),
      smul_eq_mul]
    have hsm : O * (pauliOutcomeProb ρ x • shadowSnapshot x.1 x.2) =
        (pauliOutcomeProb ρ x : ℂ) • (O * shadowSnapshot x.1 x.2) := by
      ext a c; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm, Complex.real_smul]
    rw [hsm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp_rw [hprob, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
    sum_pauliOutcomeProb_smul_shadowSnapshot hρ.isHermitian]

theorem re_trace_mul_shadowMean_eq_sampleMean {n B : ℕ}
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (batch : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    ((O * shadowMean batch).trace).re = ProbabilityTheory.sampleMean fun j ↦
      ((O * shadowSnapshot (batch j).1 (batch j).2).trace).re := by
  rw [shadowMean_def, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_sum, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  ring

/-- **Batch unbiasedness**: for `1 ≤ B`, under `Measure.pi`,
`E[Re tr(O * shadowMean)] = Re tr(O * ρ)`. -/
theorem integral_re_trace_mul_shadowMean {n B : ℕ} (hB : 1 ≤ B)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∫ ω, ((O * shadowMean ω).trace).re
        ∂(Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure) = ((O * ρ).trace).re := by
  let ν := (pauliOutcomePMF ρ hρ).toMeasure
  have : IsProbabilityMeasure ν := inferInstance
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [re_trace_mul_shadowMean_eq_sampleMean, ProbabilityTheory.sampleMean_apply,
    Fintype.card_fin, integral_div]
  rw [integral_finsetSum _ fun j _ ↦ Integrable.of_finite]
  have hcoord : ∀ j : Fin B, ∫ ω : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2),
      ((O * shadowSnapshot (ω j).1 (ω j).2).trace).re ∂(Measure.pi fun _ ↦ ν) =
      ((O * ρ).trace).re := fun j ↦
    (integral_comp_eval (μ := fun _ : Fin B ↦ ν) (i := j)
      (f := fun x : (Fin n → Fin 3) × (Fin n → Fin 2) ↦
        ((O * shadowSnapshot x.1 x.2).trace).re)
      Measurable.of_discrete.aestronglyMeasurable).trans
      (integral_re_trace_mul_shadowSnapshot hρ O)
  rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hB0]

end Unbiasedness


end Papers.arxiv_2512_03333
