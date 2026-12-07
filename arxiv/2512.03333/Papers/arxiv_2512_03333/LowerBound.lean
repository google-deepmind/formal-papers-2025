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

public import Papers.arxiv_2512_03333.ClassicalShadowProtocol
public import Papers.arxiv_2512_03333.LowerBoundTools
public import Papers.arxiv_2512_03333.MPOClass
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound

import TauCeti.InformationTheory.KullbackLeibler.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Information-Theoretic Minimax and Sample-Complexity Lower Bounds for MPO Tomography

Formalizes the information-theoretic minimax lower bound (`\label{prop:lower bound formal}`,
`sn-article.tex:1120–1129`, `1213–1333`) and the informal sample-complexity lower bound
(`\label{prop:lower bound}`, `sn-article.tex:195–198`, `1336–1338`) for estimating an `n`-qubit
matrix product operator density matrix in `mpoClass n r 1` from `B` random-Pauli classical shadow
measurements, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Product-state Pauli measurement KL tensorization (`pauliOutcomeProb_piKronecker`,
  `klDiv_pauliOutcomePMF_piKronecker_le`, `klDiv_pi_pauliOutcomePMF_piKronecker_le`).
* Varshamov–Gilbert packing in `mpoClass n r 1` and Frobenius separation
  (`one_sub_one_sub_pow_ge`, `vgProductState_mem_mpoClass`, `exists_vg_packing_mpoClass`).
* Fano constant bound (`fano_const_ge_one_twentieth`), pointwise and minimax Frobenius lower bounds
  (`lower_bound_formal_pointwise`, `lower_bound_formal_div_eight`, `lower_bound_formal`), and
  sample-complexity lower bound (`lower_bound_sample_complexity`).

## Source correspondence

* `sn-article.tex`: `\label{prop:lower bound}` (L195–198), `\label{prop:lower bound formal}`
  (L1120–1129), and Section 7 proof (L1213–1338).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius ENNReal NNReal InnerProductSpace

/-! ### 1. Product-state Pauli measurement KL tensorization and 1-qubit KL bound -/

section ProductPauliKL

/-- Single-qubit random-Pauli measurement outcome probability `(1/3) * Re tr(A * P_{b, s})`. -/
noncomputable def singleQubitPauliProb (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 3 × Fin 2) : ℝ :=
  (1 / 3 : ℝ) * ((A * singlePauliProj x.1 x.2).trace).re

/-- Definitional expansion of `singleQubitPauliProb`. -/
theorem singleQubitPauliProb_def (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 3 × Fin 2) :
    singleQubitPauliProb A x = (1 / 3 : ℝ) * ((A * singlePauliProj x.1 x.2).trace).re := by rfl

/-- Entry evaluation of `singleQubitPauliProb` at `(b, s)`. -/
@[simp, grind =]
theorem singleQubitPauliProb_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 3) (s : Fin 2) :
    singleQubitPauliProb A (b, s) = (1 / 3 : ℝ) * ((A * singlePauliProj b s).trace).re := by rfl

private lemma trace_mul_im_zero_of_herm {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace).im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For a product of Hermitian 1-qubit matrices, `pauliOutcomeProb` factors sitewise. -/
theorem pauliOutcomeProb_piKronecker {n : ℕ} {f : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ l, (f l).IsHermitian) (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    pauliOutcomeProb (Matrix.piKronecker f) (b, s) =
      ∏ l : Fin n, singleQubitPauliProb (f l) (b l, s l) := by
  rw [pauliOutcomeProb_apply, pauliMeasurementProj_def, Matrix.piKronecker_mul,
    Matrix.trace_piKronecker]
  have hre : (∏ l : Fin n, (f l * singlePauliProj (b l) (s l)).trace).re =
      ∏ l : Fin n, ((f l * singlePauliProj (b l) (s l)).trace).re := by
    have hfactor : ∀ l : Fin n, (f l * singlePauliProj (b l) (s l)).trace =
        (((f l * singlePauliProj (b l) (s l)).trace).re : ℂ) := fun l ↦
      Complex.ext rfl (trace_mul_im_zero_of_herm (hf l) (isHermitian_singlePauliProj (b l) (s l)))
    calc (∏ l : Fin n, (f l * singlePauliProj (b l) (s l)).trace).re
        = (∏ l : Fin n, (((f l * singlePauliProj (b l) (s l)).trace).re : ℂ)).re := by
          congr 1; exact Finset.prod_congr rfl fun l _ ↦ hfactor l
      _ = ∏ l : Fin n, ((f l * singlePauliProj (b l) (s l)).trace).re := by
          rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hre, show (1 / 3 : ℝ) ^ n = ∏ _l : Fin n, (1 / 3 : ℝ) by
    simp [Finset.prod_const], ← Finset.prod_mul_distrib]
  rfl

private lemma sum_singleQubitPauliProb_of_trace_one {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.trace = 1) :
    ∑ x : Fin 3 × Fin 2, singleQubitPauliProb A x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [singleQubitPauliProb_apply, ← Finset.mul_sum]
  have hinner : ∀ b : Fin 3, ∑ s : Fin 2, ((A * singlePauliProj b s).trace).re = 1 := fun b ↦ by
    have hsum : ∑ s : Fin 2, A * singlePauliProj b s = A := by
      rw [← Finset.mul_sum, sum_singlePauliProj, Matrix.mul_one]
    have hre : (∑ s : Fin 2, (A * singlePauliProj b s).trace).re = (A.trace).re := by
      rw [← Matrix.trace_sum, hsum]
    simpa [Complex.re_sum, hA] using hre
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

private lemma trace_pauli_singlePauliProj (b : Fin 3) (s : Fin 2) :
    (pauliAxis 0 * singlePauliProj b s).trace =
      (if b = 0 then (if s = 0 then (1 : ℂ) else -1) else 0) ∧
    (pauliAxis 1 * singlePauliProj b s).trace =
      (if b = 1 then (if s = 0 then (1 : ℂ) else -1) else 0) ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) * singlePauliProj b s).trace = 1 := by
  refine ⟨?_, ?_, by rw [Matrix.one_mul, trace_singlePauliProj]⟩
  · fin_cases b <;> fin_cases s <;>
      simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        pauliAxis_zero, pauliAxis_one, pauliAxis_two] <;> ring_nf
  · fin_cases b <;> fin_cases s <;>
      simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        pauliAxis_zero, pauliAxis_one, pauliAxis_two] <;> ring_nf <;> simp [Complex.I_sq]

private lemma trace_qubitMinusX_mul_singlePauliProj (γ : ℝ) (b : Fin 3) (s : Fin 2) :
    (qubitMinusX γ * singlePauliProj b s).trace =
      ((1 / 2 : ℝ) : ℂ) -
        ((Real.sqrt γ / 2 : ℝ) : ℂ) *
          (if b = 0 then (if s = 0 then (1 : ℂ) else -1) else 0) +
        ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) *
          (if b = 1 then (if s = 0 then (1 : ℂ) else -1) else 0) := by
  have h := trace_pauli_singlePauliProj b s
  rw [qubitMinusX_def, add_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, h.1, h.2.1, h.2.2, mul_one]

private lemma trace_qubitPlusX_mul_singlePauliProj (γ : ℝ) (b : Fin 3) (s : Fin 2) :
    (qubitPlusX γ * singlePauliProj b s).trace =
      ((1 / 2 : ℝ) : ℂ) +
        ((Real.sqrt γ / 2 : ℝ) : ℂ) *
          (if b = 0 then (if s = 0 then (1 : ℂ) else -1) else 0) +
        ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) *
          (if b = 1 then (if s = 0 then (1 : ℂ) else -1) else 0) := by
  have h := trace_pauli_singlePauliProj b s
  rw [qubitPlusX_def, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, h.1, h.2.1, h.2.2, mul_one]

/-- `X`-basis outcome probabilities for `qubitMinusX γ`. -/
theorem singleQubitPauliProb_qubitMinusX_zero (γ : ℝ) (s : Fin 2) :
    singleQubitPauliProb (qubitMinusX γ) (0, s) =
      (1 / 3 : ℝ) * ((1 - (if s = 0 then Real.sqrt γ else -Real.sqrt γ)) / 2) := by
  fin_cases s <;>
    simp [singleQubitPauliProb_apply, trace_qubitMinusX_mul_singlePauliProj] <;> ring

/-- `X`-basis outcome probabilities for `qubitPlusX γ`. -/
theorem singleQubitPauliProb_qubitPlusX_zero (γ : ℝ) (s : Fin 2) :
    singleQubitPauliProb (qubitPlusX γ) (0, s) =
      (1 / 3 : ℝ) * ((1 + (if s = 0 then Real.sqrt γ else -Real.sqrt γ)) / 2) := by
  fin_cases s <;>
    simp [singleQubitPauliProb_apply, trace_qubitPlusX_mul_singlePauliProj] <;> ring

/-- `Y`-basis outcome probabilities for `qubitMinusX γ`. -/
theorem singleQubitPauliProb_qubitMinusX_one (γ : ℝ) (s : Fin 2) :
    singleQubitPauliProb (qubitMinusX γ) (1, s) =
      (1 / 3 : ℝ) * ((1 + (if s = 0 then Real.sqrt (1 - γ) else -Real.sqrt (1 - γ))) / 2) := by
  fin_cases s <;>
    simp [singleQubitPauliProb_apply, trace_qubitMinusX_mul_singlePauliProj] <;> ring

/-- `Y`-basis outcome probabilities for `qubitPlusX γ` match `qubitMinusX γ`. -/
theorem singleQubitPauliProb_qubitPlusX_one (γ : ℝ) (s : Fin 2) :
    singleQubitPauliProb (qubitPlusX γ) (1, s) =
      (1 / 3 : ℝ) * ((1 + (if s = 0 then Real.sqrt (1 - γ) else -Real.sqrt (1 - γ))) / 2) := by
  fin_cases s <;>
    simp [singleQubitPauliProb_apply, trace_qubitPlusX_mul_singlePauliProj] <;> ring

/-- `Z`-basis outcome probabilities for `qubitMinusX γ` equal `1 / 6`. -/
theorem singleQubitPauliProb_qubitMinusX_two (γ : ℝ) (s : Fin 2) :
    singleQubitPauliProb (qubitMinusX γ) (2, s) = 1 / 6 := by
  simp [singleQubitPauliProb_apply, trace_qubitMinusX_mul_singlePauliProj]; norm_num

/-- `Z`-basis outcome probabilities for `qubitPlusX γ` equal `1 / 6`. -/
theorem singleQubitPauliProb_qubitPlusX_two (γ : ℝ) (s : Fin 2) :
    singleQubitPauliProb (qubitPlusX γ) (2, s) = 1 / 6 := by
  simp [singleQubitPauliProb_apply, trace_qubitPlusX_mul_singlePauliProj]; norm_num

private lemma sqrt_lt_one_of_pos_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4) :
    Real.sqrt (1 - γ) < 1 := by
  have h := Real.sqrt_lt_sqrt (sub_nonneg.mpr (by linarith)) (by linarith : 1 - γ < 1)
  simpa using h

private lemma sqrt_le_half_of_le {γ : ℝ} (hγ1 : γ ≤ 1 / 4) : Real.sqrt γ ≤ 1 / 2 := by
  have h := Real.sqrt_le_sqrt hγ1
  have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [← show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [h14] at h

/-- Strict positivity of `singleQubitPauliProb (qubitMinusX γ)` for `0 < γ ≤ 1 / 4`. -/
theorem singleQubitPauliProb_qubitMinusX_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (x : Fin 3 × Fin 2) : 0 < singleQubitPauliProb (qubitMinusX γ) x := by
  have hs0 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hs1 : Real.sqrt γ ≤ 1 / 2 := sqrt_le_half_of_le hγ1
  have h1s0 : 0 ≤ Real.sqrt (1 - γ) := Real.sqrt_nonneg _
  have h1s1 : Real.sqrt (1 - γ) < 1 := sqrt_lt_one_of_pos_le hγ0 hγ1
  rcases x with ⟨b, s⟩
  fin_cases b <;> fin_cases s
  · change 0 < singleQubitPauliProb (qubitMinusX γ) (0, 0)
    rw [singleQubitPauliProb_qubitMinusX_zero]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitMinusX γ) (0, 1)
    rw [singleQubitPauliProb_qubitMinusX_zero]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitMinusX γ) (1, 0)
    rw [singleQubitPauliProb_qubitMinusX_one]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitMinusX γ) (1, 1)
    rw [singleQubitPauliProb_qubitMinusX_one]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitMinusX γ) (2, 0)
    rw [singleQubitPauliProb_qubitMinusX_two]; norm_num
  · change 0 < singleQubitPauliProb (qubitMinusX γ) (2, 1)
    rw [singleQubitPauliProb_qubitMinusX_two]; norm_num

/-- Strict positivity of `singleQubitPauliProb (qubitPlusX γ)` for `0 < γ ≤ 1 / 4`. -/
theorem singleQubitPauliProb_qubitPlusX_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (x : Fin 3 × Fin 2) : 0 < singleQubitPauliProb (qubitPlusX γ) x := by
  have hs0 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hs1 : Real.sqrt γ ≤ 1 / 2 := sqrt_le_half_of_le hγ1
  have h1s0 : 0 ≤ Real.sqrt (1 - γ) := Real.sqrt_nonneg _
  have h1s1 : Real.sqrt (1 - γ) < 1 := sqrt_lt_one_of_pos_le hγ0 hγ1
  rcases x with ⟨b, s⟩
  fin_cases b <;> fin_cases s
  · change 0 < singleQubitPauliProb (qubitPlusX γ) (0, 0)
    rw [singleQubitPauliProb_qubitPlusX_zero]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitPlusX γ) (0, 1)
    rw [singleQubitPauliProb_qubitPlusX_zero]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitPlusX γ) (1, 0)
    rw [singleQubitPauliProb_qubitPlusX_one]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitPlusX γ) (1, 1)
    rw [singleQubitPauliProb_qubitPlusX_one]; simp; linarith
  · change 0 < singleQubitPauliProb (qubitPlusX γ) (2, 0)
    rw [singleQubitPauliProb_qubitPlusX_two]; norm_num
  · change 0 < singleQubitPauliProb (qubitPlusX γ) (2, 1)
    rw [singleQubitPauliProb_qubitPlusX_two]; norm_num

private def piProdEquiv {ι : Type*} (α β : ι → Type*) :
    ((i : ι) → α i) × ((i : ι) → β i) ≃ ((i : ι) → α i × β i) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_prod_mul_coord {n : ℕ} {Y : Type*} [Fintype Y]
    (p : Fin n → Y → ℝ) (hp : ∀ l : Fin n, ∑ y : Y, p l y = 1) (h : Fin n → Y → ℝ)
    (l : Fin n) :
    ∑ z : Fin n → Y, (∏ m : Fin n, p m (z m)) * h l (z l) = ∑ y : Y, p l y * h l y := by
  let g : Fin n → Y → ℝ := fun m y ↦ if m = l then p l y * h l y else p m y
  have hprod : ∀ z : Fin n → Y, (∏ m : Fin n, p m (z m)) * h l (z l) = ∏ m : Fin n, g m (z m) :=
    fun z ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ p m (z m)) (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ (fun m ↦ g m (z m)) (Finset.mem_univ l)]
      simp only [g, ↓reduceIte]
      rw [mul_right_comm]
      congr 1
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hml : m ≠ l := (Finset.mem_erase.mp hm).1
      simp only [hml, ↓reduceIte]
  simp_rw [hprod]
  calc ∑ z : Fin n → Y, ∏ m : Fin n, g m (z m)
      = ∏ m : Fin n, ∑ y : Y, g m y := (Fintype.prod_sum g).symm
    _ = ∑ y : Y, g l y :=
        Finset.prod_eq_single l (fun m _ hml ↦ by simp [g, hml, hp m])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ l)))
    _ = ∑ y : Y, p l y * h l y := by simp [g]

private lemma sum_prod_kl_eq_sum {n : ℕ} {Y : Type*} [Fintype Y]
    (p q : Fin n → Y → ℝ) (hp_pos : ∀ l y, 0 < p l y) (hq_pos : ∀ l y, 0 < q l y)
    (hp_sum : ∀ l, ∑ y : Y, p l y = 1) :
    ∑ z : Fin n → Y,
        (∏ l : Fin n, p l (z l)) * Real.log ((∏ l : Fin n, p l (z l)) / ∏ l : Fin n, q l (z l)) =
      ∑ l : Fin n, ∑ y : Y, p l y * Real.log (p l y / q l y) := by
  have hlog : ∀ z : Fin n → Y,
      Real.log ((∏ l : Fin n, p l (z l)) / ∏ l : Fin n, q l (z l)) =
        ∑ l : Fin n, Real.log (p l (z l) / q l (z l)) := fun z ↦ by
    rw [← Finset.prod_div_distrib, Real.log_prod]
    intro l _
    exact (div_pos (hp_pos l (z l)) (hq_pos l (z l))).ne'
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact sum_prod_mul_coord p hp_sum (fun m y ↦ Real.log (p m y / q m y)) l

private lemma singleQubit_kl_sum_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A = qubitMinusX γ ∨ A = qubitPlusX γ)
    (hB : B = qubitMinusX γ ∨ B = qubitPlusX γ) :
    ∑ y : Fin 3 × Fin 2,
        singleQubitPauliProb A y * Real.log (singleQubitPauliProb A y / singleQubitPauliProb B y) ≤
      if A = B then 0 else 4 * γ := by
  by_cases hAB : A = B
  · subst hAB
    have hpos : ∀ y, 0 < singleQubitPauliProb A y := fun y ↦ by
      rcases hA with rfl | rfl
      exacts [singleQubitPauliProb_qubitMinusX_pos hγ0 hγ1 y,
        singleQubitPauliProb_qubitPlusX_pos hγ0 hγ1 y]
    simp only [↓reduceIte]
    exact le_of_eq <| Finset.sum_eq_zero fun y _ ↦ by
      rw [div_self (hpos y).ne', Real.log_one, mul_zero]
  · simp only [hAB, ↓reduceIte]
    have hs1 : Real.sqrt γ ≤ 1 / 2 := sqrt_le_half_of_le hγ1
    have hs0 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    have hp_mem : (1 + Real.sqrt γ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hq_mem : (1 - Real.sqrt γ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let p : unitInterval := ⟨(1 + Real.sqrt γ) / 2, hp_mem⟩
    let q : unitInterval := ⟨(1 - Real.sqrt γ) / 2, hq_mem⟩
    have hq0 : 0 < (q : ℝ) := by simp [q]; linarith
    have hq1 : (q : ℝ) < 1 := by simp [q]; linarith
    have hbin : (p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) ≤ 4 * γ := by
      have hkl := toReal_binaryKL_symm_le hγ0.le hγ1 (p := p) (q := q) rfl rfl
      have hform := InformationTheory.binaryKL_of_pos_of_lt_one p hq0 hq1
      have hle := le_max_left ((p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))) 0
      rw [← ENNReal.toReal_ofReal' (r := (p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)))] at hle
      exact hle.trans (by simpa [hform] using hkl)
    have h1p : 1 - (p : ℝ) = (1 - Real.sqrt γ) / 2 := by simp [p]; ring
    have h1q : 1 - (q : ℝ) = (1 + Real.sqrt γ) / 2 := by simp [q]; ring
    have hpos_m : 0 < (1 - Real.sqrt γ) / 2 := by linarith
    have hpos_p : 0 < (1 + Real.sqrt γ) / 2 := by linarith
    have h1s_pos : 0 < (1 / 3 : ℝ) * ((1 + Real.sqrt (1 - γ)) / 2) ∧
        0 < (1 / 3 : ℝ) * ((1 - Real.sqrt (1 - γ)) / 2) := by
      have := sqrt_lt_one_of_pos_le hγ0 hγ1
      have := Real.sqrt_nonneg (1 - γ)
      exact ⟨by linarith, by linarith⟩
    have hr1 : ((1 / 3 : ℝ) * ((1 - Real.sqrt γ) / 2)) /
        ((1 / 3 : ℝ) * ((1 + Real.sqrt γ) / 2)) = (1 - (p : ℝ)) / (1 - q) := by
      rw [h1p, h1q]; field_simp
    have hr2 : ((1 / 3 : ℝ) * ((1 + Real.sqrt γ) / 2)) /
        ((1 / 3 : ℝ) * ((1 - Real.sqrt γ) / 2)) = (p : ℝ) / q := by
      simp [p, q]; field_simp
    have hsum_eq : ∑ y : Fin 3 × Fin 2, singleQubitPauliProb A y *
          Real.log (singleQubitPauliProb A y / singleQubitPauliProb B y) =
        (1 / 3 : ℝ) * ((p : ℝ) * Real.log ((p : ℝ) / q) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))) := by
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hAB
      · rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [singleQubitPauliProb_qubitMinusX_zero, singleQubitPauliProb_qubitPlusX_zero,
          singleQubitPauliProb_qubitMinusX_one, singleQubitPauliProb_qubitPlusX_one,
          singleQubitPauliProb_qubitMinusX_two, singleQubitPauliProb_qubitPlusX_two,
          Fin.isValue, ↓reduceIte, one_ne_zero, sub_neg_eq_add, ← sub_eq_add_neg]
        simp only [div_self h1s_pos.1.ne', div_self h1s_pos.2.ne',
          div_self (by norm_num : (1 / 6 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero,
          hr1, hr2, h1p]
        simp [p]; ring
      · rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [singleQubitPauliProb_qubitMinusX_zero, singleQubitPauliProb_qubitPlusX_zero,
          singleQubitPauliProb_qubitMinusX_one, singleQubitPauliProb_qubitPlusX_one,
          singleQubitPauliProb_qubitMinusX_two, singleQubitPauliProb_qubitPlusX_two,
          Fin.isValue, ↓reduceIte, one_ne_zero, sub_neg_eq_add, ← sub_eq_add_neg]
        simp only [div_self h1s_pos.1.ne', div_self h1s_pos.2.ne',
          div_self (by norm_num : (1 / 6 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero,
          hr1, hr2, h1p]
        simp [p]; ring
      · exact absurd rfl hAB
    rw [hsum_eq]
    nlinarith

/-- Single-shot product-state KL upper bound in terms of the number of differing sites. -/
theorem klDiv_pauliOutcomePMF_piKronecker_le_card {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    {f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ l, f l = qubitMinusX γ ∨ f l = qubitPlusX γ)
    (hg : ∀ l, g l = qubitMinusX γ ∨ g l = qubitPlusX γ)
    (hρf : (Matrix.piKronecker f).IsDensityMatrix)
    (hρg : (Matrix.piKronecker g).IsDensityMatrix) :
    InformationTheory.klDiv
        (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure
        (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure ≤
      ENNReal.ofReal (4 * ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) * γ) := by
  have hf_herm : ∀ l, (f l).IsHermitian := fun l ↦ by
    rcases hf l with h | h <;> rw [h]
    exacts [isHermitian_qubitMinusX γ, isHermitian_qubitPlusX γ]
  have hg_herm : ∀ l, (g l).IsHermitian := fun l ↦ by
    rcases hg l with h | h <;> rw [h]
    exacts [isHermitian_qubitMinusX γ, isHermitian_qubitPlusX γ]
  have hp_pos : ∀ l y, 0 < singleQubitPauliProb (f l) y := fun l y ↦ by
    rcases hf l with h | h <;> rw [h]
    exacts [singleQubitPauliProb_qubitMinusX_pos hγ0 hγ1 y,
      singleQubitPauliProb_qubitPlusX_pos hγ0 hγ1 y]
  have hq_pos : ∀ l y, 0 < singleQubitPauliProb (g l) y := fun l y ↦ by
    rcases hg l with h | h <;> rw [h]
    exacts [singleQubitPauliProb_qubitMinusX_pos hγ0 hγ1 y,
      singleQubitPauliProb_qubitPlusX_pos hγ0 hγ1 y]
  have hp_sum : ∀ l, ∑ y : Fin 3 × Fin 2, singleQubitPauliProb (f l) y = 1 := fun l ↦ by
    refine sum_singleQubitPauliProb_of_trace_one ?_
    rcases hf l with h | h <;> rw [h] <;> simp
  have hprob_f_pos : ∀ x, 0 < pauliOutcomeProb (Matrix.piKronecker f) x := fun x ↦ by
    rw [show x = (x.1, x.2) from rfl, pauliOutcomeProb_piKronecker hf_herm]
    exact Finset.prod_pos fun l _ ↦ hp_pos l _
  have hprob_g_pos : ∀ x, 0 < pauliOutcomeProb (Matrix.piKronecker g) x := fun x ↦ by
    rw [show x = (x.1, x.2) from rfl, pauliOutcomeProb_piKronecker hg_herm]
    exact Finset.prod_pos fun l _ ↦ hq_pos l _
  have hν_ne_zero : ∀ x, (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure {x} ≠ 0 :=
    fun x ↦ by
      rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), pauliOutcomePMF_apply]
      exact (ENNReal.ofReal_pos.mpr (hprob_g_pos x)).ne'
  have hμ_real : ∀ x, (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure.real {x} =
      pauliOutcomeProb (Matrix.piKronecker f) x := fun x ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      pauliOutcomePMF_apply, ENNReal.toReal_ofReal (hprob_f_pos x).le]
  have hν_real : ∀ x, (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure.real {x} =
      pauliOutcomeProb (Matrix.piKronecker g) x := fun x ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      pauliOutcomePMF_apply, ENNReal.toReal_ofReal (hprob_g_pos x).le]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne_zero, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [hμ_real, hν_real]
  have hrew : (∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
      pauliOutcomeProb (Matrix.piKronecker f) x *
        Real.log (pauliOutcomeProb (Matrix.piKronecker f) x /
          pauliOutcomeProb (Matrix.piKronecker g) x)) =
      ∑ z : Fin n → Fin 3 × Fin 2,
        (∏ l : Fin n, singleQubitPauliProb (f l) (z l)) *
          Real.log ((∏ l : Fin n, singleQubitPauliProb (f l) (z l)) /
            ∏ l : Fin n, singleQubitPauliProb (g l) (z l)) := by
    refine Fintype.sum_equiv (piProdEquiv (fun _ ↦ Fin 3) (fun _ ↦ Fin 2)) _ _ fun x ↦ ?_
    rw [show x = (x.1, x.2) from rfl, pauliOutcomeProb_piKronecker hf_herm,
      pauliOutcomeProb_piKronecker hg_herm]
    rfl
  rw [hrew, sum_prod_kl_eq_sum _ _ hp_pos hq_pos hp_sum]
  calc ∑ l : Fin n, ∑ y : Fin 3 × Fin 2,
        singleQubitPauliProb (f l) y *
          Real.log (singleQubitPauliProb (f l) y / singleQubitPauliProb (g l) y)
      ≤ ∑ l : Fin n, (if f l = g l then (0 : ℝ) else 4 * γ) :=
        Finset.sum_le_sum fun l _ ↦ singleQubit_kl_sum_le hγ0 hγ1 (hf l) (hg l)
    _ = 4 * ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) * γ := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hfg : f l = g l <;> simp [hfg]

/-- Single-shot product-state KL upper bound `≤ ENNReal.ofReal (4 * n * γ)`. -/
theorem klDiv_pauliOutcomePMF_piKronecker_le {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    {f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ l, f l = qubitMinusX γ ∨ f l = qubitPlusX γ)
    (hg : ∀ l, g l = qubitMinusX γ ∨ g l = qubitPlusX γ)
    (hρf : (Matrix.piKronecker f).IsDensityMatrix)
    (hρg : (Matrix.piKronecker g).IsDensityMatrix) :
    InformationTheory.klDiv
        (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure
        (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure ≤
      ENNReal.ofReal (4 * (n : ℝ) * γ) := by
  refine (klDiv_pauliOutcomePMF_piKronecker_le_card hγ0 hγ1 hf hg hρf hρg).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  nlinarith

/-- `B`-shot i.i.d. product-state KL bound in terms of differing sites, plus finiteness. -/
theorem klDiv_pi_pauliOutcomePMF_piKronecker_le_card {n B : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    {f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ l, f l = qubitMinusX γ ∨ f l = qubitPlusX γ)
    (hg : ∀ l, g l = qubitMinusX γ ∨ g l = qubitPlusX γ)
    (hρf : (Matrix.piKronecker f).IsDensityMatrix)
    (hρg : (Matrix.piKronecker g).IsDensityMatrix) :
    InformationTheory.klDiv
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure)
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure) ≤
      ENNReal.ofReal (4 * ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) *
        (B : ℝ) * γ) := by
  simp only [InformationTheory.klDiv_pi_const, Fintype.card_fin, ← ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (B : ℝ) * InformationTheory.klDiv
          (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure
          (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure
      ≤ ENNReal.ofReal (B : ℝ) *
          ENNReal.ofReal (4 * ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) * γ) := by
        gcongr
        exact klDiv_pauliOutcomePMF_piKronecker_le_card hγ0 hγ1 hf hg hρf hρg
    _ = ENNReal.ofReal ((B : ℝ) *
          (4 * ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) * γ)) :=
        (ENNReal.ofReal_mul (Nat.cast_nonneg B)).symm
    _ ≤ ENNReal.ofReal (4 * ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) *
          (B : ℝ) * γ) := ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- `B`-shot i.i.d. product-state KL bound `≤ ENNReal.ofReal (4 * n * B * γ)` and finiteness. -/
theorem klDiv_pi_pauliOutcomePMF_piKronecker_le {n B : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    {f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ l, f l = qubitMinusX γ ∨ f l = qubitPlusX γ)
    (hg : ∀ l, g l = qubitMinusX γ ∨ g l = qubitPlusX γ)
    (hρf : (Matrix.piKronecker f).IsDensityMatrix)
    (hρg : (Matrix.piKronecker g).IsDensityMatrix) :
    InformationTheory.klDiv
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure)
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure) ≤
      ENNReal.ofReal (4 * (n : ℝ) * (B : ℝ) * γ) ∧
    InformationTheory.klDiv
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure)
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure) ≠
      ⊤ := by
  have hle : InformationTheory.klDiv
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker f) hρf).toMeasure)
        (Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (Matrix.piKronecker g) hρg).toMeasure) ≤
      ENNReal.ofReal (4 * (n : ℝ) * (B : ℝ) * γ) := by
    refine (klDiv_pi_pauliOutcomePMF_piKronecker_le_card hγ0 hγ1 hf hg hρf hρg).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((Finset.univ.filter fun l : Fin n ↦ f l ≠ g l).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have hγnn : 0 ≤ γ := hγ0.le
    nlinarith [mul_nonneg hB0 hγnn]
  exact ⟨hle, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩

end ProductPauliKL

/-! ### 2. Varshamov–Gilbert family in `mpoClass n r 1` and Frobenius separation -/

section VarshamovGilbertFamily

/-- Bernoulli lower inequality: `(1 / 2) * d * t ≤ 1 - (1 - t) ^ d` for `0 ≤ t` and `d * t ≤ 1`. -/
theorem one_sub_one_sub_pow_ge :
    ∀ (d : ℕ) (t : ℝ), 0 ≤ t → (d : ℝ) * t ≤ 1 → (1 / 2 : ℝ) * (d : ℝ) * t ≤ 1 - (1 - t) ^ d := by
  intro d
  induction d with
  | zero => intro t _ _; simp
  | succ d ih =>
    intro t ht0 hdt
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [zero_add, pow_one]; linarith
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
      have ht_le_half : t ≤ 1 / 2 := by
        nlinarith [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; rfl]
      have hdt_le : (d : ℝ) * t ≤ 1 := by
        nlinarith [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; rfl]
      have hih := ih t ht0 hdt_le
      have h1mt : 0 ≤ 1 - t := by linarith
      have hpow : (1 - t) ^ (d + 1) ≤ (1 - t) * (1 - (1 / 2 : ℝ) * (d : ℝ) * t) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by linarith) h1mt
      have hid : 1 - (1 / 2 : ℝ) * ((d + 1 : ℕ) : ℝ) * t -
          (1 - t) * (1 - (1 / 2 : ℝ) * (d : ℝ) * t) =
          (1 / 2 : ℝ) * t * (1 - (d : ℝ) * t) := by push_cast; ring
      have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * t * (1 - (d : ℝ) * t) :=
        mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.mpr hdt_le)
      linarith

/-- Single-qubit factor embedding a binary string `v : Fin n₀ → Fin 2` onto `Fin n`. -/
noncomputable def vgQubitFactor (n n₀ : ℕ) (γ : ℝ) (v : Fin n₀ → Fin 2) (l : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if h : l.1 < n₀ then if v ⟨l.1, h⟩ = 1 then qubitMinusX γ else qubitPlusX γ
  else qubitPlusX γ

/-- `n`-qubit Varshamov–Gilbert tensor-product state associated with binary vector `v`. -/
noncomputable def vgProductState (n n₀ : ℕ) (γ : ℝ) (v : Fin n₀ → Fin 2) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker (vgQubitFactor n n₀ γ v)

/-- Definitional expansion of `vgProductState`. -/
theorem vgProductState_def (n n₀ : ℕ) (γ : ℝ) (v : Fin n₀ → Fin 2) :
    vgProductState n n₀ γ v = Matrix.piKronecker (vgQubitFactor n n₀ γ v) := by rfl

/-- Every `vgProductState n n₀ γ v` belongs to `mpoClass n r 1` for `1 ≤ n`, `2 ≤ r`,
`0 ≤ γ ≤ 1`. -/
theorem vgProductState_mem_mpoClass {n n₀ r : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : Fin n₀ → Fin 2) :
    vgProductState n n₀ γ v ∈ mpoClass n r 1 := by
  refine mpoClass_mono hr le_rfl ?_
  refine piKronecker_oneQubit_mem_mpoClass hn (by omega : 1 ≤ 2) (vgQubitFactor n n₀ γ v) fun l ↦ ?_
  dsimp only [vgQubitFactor]
  split_ifs
  · exact qubitMinusX_mem_mpoClass 2 hγ0 hγ1
  · exact qubitPlusX_mem_mpoClass 2 hγ0 hγ1
  · exact qubitPlusX_mem_mpoClass 2 hγ0 hγ1

private lemma vgQubitFactor_mem {n n₀ : ℕ} (γ : ℝ) (v : Fin n₀ → Fin 2) (l : Fin n) :
    vgQubitFactor n n₀ γ v l = qubitMinusX γ ∨ vgQubitFactor n n₀ γ v l = qubitPlusX γ := by
  dsimp only [vgQubitFactor]
  split_ifs <;> simp

private lemma piKronecker_conjTranspose {n : ℕ} (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.piKronecker f)ᴴ = Matrix.piKronecker fun l ↦ (f l)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.piKronecker_apply, star_prod]

private lemma frobenius_inner_piKronecker {n : ℕ} (f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪Matrix.piKronecker f, Matrix.piKronecker g⟫_ℂ = ∏ l : Fin n, ⟪f l, g l⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rw [piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.trace_piKronecker]

private lemma frobeniusNorm_piKronecker_eq_one {n : ℕ} (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ l, ‖f l‖ = 1) : ‖Matrix.piKronecker f‖ = 1 := by
  have hinner : ((‖Matrix.piKronecker f‖ ^ 2 : ℝ) : ℂ) =
      ⟪Matrix.piKronecker f, Matrix.piKronecker f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hfac : ∀ l, ⟪f l, f l⟫_ℂ = (1 : ℂ) := fun l ↦ by
    have h : ((‖f l‖ ^ 2 : ℝ) : ℂ) = ⟪f l, f l⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← h, hf l]; simp
  have hsq : ‖Matrix.piKronecker f‖ ^ 2 = 1 := Complex.ofReal_injective <| by
    rw [hinner, frobenius_inner_piKronecker]
    simp_rw [hfac]
    simp
  nlinarith [norm_nonneg (Matrix.piKronecker f)]

private lemma frobenius_inner_qubit_pair {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A = qubitMinusX γ ∨ A = qubitPlusX γ)
    (hB : B = qubitMinusX γ ∨ B = qubitPlusX γ) :
    ⟪A, B⟫_ℂ = if A = B then (1 : ℂ) else ((1 - γ : ℝ) : ℂ) := by
  by_cases hAB : A = B
  · subst hAB; simp only [↓reduceIte]
    have hnorm : ‖A‖ = 1 := by
      rcases hA with rfl | rfl
      exacts [frobeniusNorm_qubitMinusX hγ0 hγ1, frobeniusNorm_qubitPlusX hγ0 hγ1]
    have h : ((‖A‖ ^ 2 : ℝ) : ℂ) = ⟪A, A⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← h, hnorm]; simp
  · simp only [hAB, ↓reduceIte]
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact frobenius_inner_qubitMinusX_qubitPlusX hγ0 hγ1
    · rw [← inner_conj_symm, frobenius_inner_qubitMinusX_qubitPlusX hγ0 hγ1]
      simp
    · exact absurd rfl hAB

private lemma qubitMinusX_ne_qubitPlusX {γ : ℝ} (hγ0 : 0 < γ) : qubitMinusX γ ≠ qubitPlusX γ := by
  intro heq
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) heq
  simp only [qubitMinusX_def, qubitPlusX_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, pauliAxis_zero, pauliAxis_one] at h
  norm_num at h
  linarith [Real.sqrt_pos.mpr hγ0]

/-- Frobenius separation of `vgProductState` for `8 ∣ n₀`, `n₀ ≤ n`, and `(n₀ / 8) * γ ≤ 1`. -/
theorem frobeniusNorm_sq_vgProductState_sub_ge {n n₀ : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hn₀ : n₀ ≤ n) (hdiv : 8 ∣ n₀) (hdt : ((n₀ / 8 : ℕ) : ℝ) * γ ≤ 1)
    {u v : Fin n₀ → Fin 2}
    (hsep : n₀ / 8 ≤ (Finset.univ.filter fun l : Fin n₀ ↦ u l ≠ v l).card) :
    γ * (n₀ : ℝ) / 8 ≤ ‖vgProductState n n₀ γ u - vgProductState n n₀ γ v‖ ^ 2 := by
  have hnorm_u : ‖vgProductState n n₀ γ u‖ = 1 :=
    frobeniusNorm_piKronecker_eq_one _ fun l ↦ by
      rcases vgQubitFactor_mem γ u l with h | h <;> rw [h]
      exacts [frobeniusNorm_qubitMinusX hγ0.le hγ1, frobeniusNorm_qubitPlusX hγ0.le hγ1]
  have hnorm_v : ‖vgProductState n n₀ γ v‖ = 1 :=
    frobeniusNorm_piKronecker_eq_one _ fun l ↦ by
      rcases vgQubitFactor_mem γ v l with h | h <;> rw [h]
      exacts [frobeniusNorm_qubitMinusX hγ0.le hγ1, frobeniusNorm_qubitPlusX hγ0.le hγ1]
  let d : ℕ := (Finset.univ.filter fun l : Fin n ↦
    vgQubitFactor n n₀ γ u l ≠ vgQubitFactor n n₀ γ v l).card
  have hinner : ⟪vgProductState n n₀ γ u, vgProductState n n₀ γ v⟫_ℂ = (((1 - γ) ^ d : ℝ) : ℂ) := by
    rw [vgProductState_def, vgProductState_def, frobenius_inner_piKronecker]
    have hfac : ∀ l : Fin n, ⟪vgQubitFactor n n₀ γ u l, vgQubitFactor n n₀ γ v l⟫_ℂ =
        if vgQubitFactor n n₀ γ u l = vgQubitFactor n n₀ γ v l then (1 : ℂ)
        else ((1 - γ : ℝ) : ℂ) := fun l ↦
      frobenius_inner_qubit_pair hγ0.le hγ1 (vgQubitFactor_mem γ u l) (vgQubitFactor_mem γ v l)
    simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      ← Complex.ofReal_pow]
    rfl
  have hsq_eq : ‖vgProductState n n₀ γ u - vgProductState n n₀ γ v‖ ^ 2 =
      2 - 2 * (1 - γ) ^ d := by
    rw [@norm_sub_sq ℂ, hnorm_u, hnorm_v]
    have hre : RCLike.re ⟪vgProductState n n₀ γ u, vgProductState n n₀ γ v⟫_ℂ = (1 - γ) ^ d := by
      rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    rw [hre]; ring
  have hd_ge : n₀ / 8 ≤ d := by
    refine hsep.trans ?_
    refine Finset.card_le_card_of_injOn (fun l : Fin n₀ ↦ (⟨l.1, lt_of_lt_of_le l.2 hn₀⟩ : Fin n))
      (fun l hl ↦ ?_) (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    simp only [vgQubitFactor, l.2, ↓reduceDIte, Fin.eta]
    have hne : (u l = 1) ↔ ¬ (v l = 1) := by
      have hu : u l = 0 ∨ u l = 1 := by omega
      have hv : v l = 0 ∨ v l = 1 := by omega
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
    by_cases hu1 : u l = 1
    · have hv1 : v l ≠ 1 := hne.mp hu1
      simp only [hu1, ↓reduceIte, hv1]
      exact qubitMinusX_ne_qubitPlusX hγ0
    · have hv1 : v l = 1 := by by_contra h; exact hu1 (hne.mpr h)
      simp only [hu1, ↓reduceIte, hv1]
      exact (qubitMinusX_ne_qubitPlusX hγ0).symm
  have hpow_le : (1 - γ) ^ d ≤ (1 - γ) ^ (n₀ / 8) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hd_ge
  have hbern := one_sub_one_sub_pow_ge (n₀ / 8) γ hγ0.le hdt
  have hdiv_real : ((n₀ / 8 : ℕ) : ℝ) = (n₀ : ℝ) / 8 := by
    rw [Nat.cast_div hdiv (by norm_num)]; norm_num
  rw [hdiv_real] at hbern
  linarith

/-- Existence of a Varshamov–Gilbert packing of size `2 ^ ((8 * (n / 8)) / 8) + 1` in
`mpoClass n r 1` with pairwise squared Frobenius separation `≥ γ * n₀ / 8`. -/
theorem exists_vg_packing_mpoClass {n r : ℕ} {γ : ℝ} (hn : 8 ≤ n) (hr : 2 ≤ r)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hdt : ((n / 8 : ℕ) : ℝ) * γ ≤ 1) :
    let n₀ := 8 * (n / 8)
    let M := 2 ^ (n₀ / 8)
    ∃ f : Fin (M + 1) → Fin n → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j l, f j l = qubitMinusX γ ∨ f j l = qubitPlusX γ) ∧
      (∀ j l, n₀ ≤ l.1 → f j l = qubitPlusX γ) ∧
      (∀ j, (Matrix.piKronecker (f j)).IsDensityMatrix) ∧
      (∀ j, Matrix.piKronecker (f j) ∈ mpoClass n r 1) ∧
      (∀ j k, j ≠ k →
        γ * (n₀ : ℝ) / 8 ≤ ‖Matrix.piKronecker (f j) - Matrix.piKronecker (f k)‖ ^ 2) := by
  intro n₀ M
  have hn₀_pos : 0 < n₀ := by dsimp [n₀]; omega
  have hn₀_div : 8 ∣ n₀ := ⟨n / 8, rfl⟩
  have hn₀_le : n₀ ≤ n := Nat.mul_div_le n 8
  obtain ⟨τ, _, hτ_sep⟩ := varshamov_gilbert_binary hn₀_pos hn₀_div
  have hmpo : ∀ j, vgProductState n n₀ γ (τ j) ∈ mpoClass n r 1 := fun j ↦
    vgProductState_mem_mpoClass (by omega) hr hγ0.le hγ1 (τ j)
  refine ⟨fun j ↦ vgQubitFactor n n₀ γ (τ j), fun j l ↦ vgQubitFactor_mem γ (τ j) l,
    fun j l hl ↦ by simp [vgQubitFactor, show ¬ l.1 < n₀ by omega],
    fun j ↦ (mem_mpoClass_iff.mp (hmpo j)).1, hmpo, fun j k hjk ↦ ?_⟩
  have hdt' : ((n₀ / 8 : ℕ) : ℝ) * γ ≤ 1 := by
    simpa [n₀, Nat.mul_div_right _ (by decide : 0 < 8)] using hdt
  exact frobeniusNorm_sq_vgProductState_sub_ge hγ0 hγ1 hn₀_le hn₀_div hdt' (hτ_sep j k hjk)

end VarshamovGilbertFamily

/-! ### 3. Fano + nearest-neighbor classifier + Markov → formal & informal lower bounds -/

section MinimaxLowerBounds

/-- Numeric Fano lower bound `1 / 20 ≤ (√M / (1 + √M)) * (1 - 3 α_* / log M - 1 / (2 log M))`
for `M = 2 ^ (n₀ / 8)`, `α_* = n₀ / 400`, and `8 ≤ n₀`. -/
theorem fano_const_ge_one_twentieth {n₀ : ℕ} (hn₀ : 8 ≤ n₀) :
    let M : ℕ := 2 ^ (n₀ / 8)
    (1 / 20 : ℝ) ≤ (Real.sqrt M / (1 + Real.sqrt M)) *
      (1 - 3 * ((n₀ : ℝ) / 400) / Real.log M - 1 / (2 * Real.log M)) := by
  intro M
  have hm : 1 ≤ n₀ / 8 := by omega
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n₀ / 8) := Nat.pow_le_pow_right (by decide) hm
  have hM_real : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hs_ge1 : 1 ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (by linarith)
  have hs_pos : 0 < Real.sqrt M := by linarith
  have hrat : (1 / 2 : ℝ) ≤ Real.sqrt M / (1 + Real.sqrt M) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hlog2 : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM_eq : Real.log M = ((n₀ / 8 : ℕ) : ℝ) * Real.log 2 := by
    simp [M, Real.log_pow]
  have hm_real : (1 : ℝ) ≤ ((n₀ / 8 : ℕ) : ℝ) := by exact_mod_cast hm
  have hn₀_le : (n₀ : ℝ) ≤ 15 * ((n₀ / 8 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n₀ ≤ 15 * (n₀ / 8))
  have hlogM_pos : 0 < Real.log M := by rw [hlogM_eq]; positivity
  have hterm1 : 3 * ((n₀ : ℝ) / 400) / Real.log M ≤ 9 / (80 * Real.log 2) := by
    rw [hlogM_eq]
    have hnum : 3 * ((n₀ : ℝ) / 400) ≤ (45 / 400 : ℝ) * ((n₀ / 8 : ℕ) : ℝ) := by linarith
    calc 3 * ((n₀ : ℝ) / 400) / (((n₀ / 8 : ℕ) : ℝ) * Real.log 2)
        ≤ ((45 / 400 : ℝ) * ((n₀ / 8 : ℕ) : ℝ)) / (((n₀ / 8 : ℕ) : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 9 / (80 * Real.log 2) := by field_simp [(by linarith : ((n₀ / 8 : ℕ) : ℝ) ≠ 0)]; norm_num
  have hterm2 : 1 / (2 * Real.log M) ≤ 1 / (2 * Real.log 2) := by
    rw [hlogM_eq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hnum1 : 9 / (80 * Real.log 2) < (0.16231 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hnum2 : 1 / (2 * Real.log 2) < (0.72135 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hfac : (1 / 10 : ℝ) ≤ 1 - 3 * ((n₀ : ℝ) / 400) / Real.log M - 1 / (2 * Real.log M) := by
    linarith
  calc (1 / 20 : ℝ) = (1 / 2 : ℝ) * (1 / 10 : ℝ) := by norm_num
    _ ≤ (Real.sqrt M / (1 + Real.sqrt M)) * (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hrat (by norm_num)
    _ ≤ (Real.sqrt M / (1 + Real.sqrt M)) *
        (1 - 3 * ((n₀ : ℝ) / 400) / Real.log M - 1 / (2 * Real.log M)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)

private noncomputable def nearestNeighborIdx {n B M : ℕ}
    (ρ_fam : Fin (M + 1) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (ω : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) : Fin (M + 1) :=
  Classical.choose <| Finset.exists_min_image Finset.univ
    (fun j : Fin (M + 1) ↦ ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖)
    Finset.univ_nonempty

private lemma nearestNeighborIdx_le {n B M : ℕ}
    (ρ_fam : Fin (M + 1) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (ω : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) (j : Fin (M + 1)) :
    ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam (nearestNeighborIdx ρ_fam Θhat ω)‖ ≤
      ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖ :=
  (Classical.choose_spec <| Finset.exists_min_image Finset.univ
    (fun k : Fin (M + 1) ↦ ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam k‖)
    Finset.univ_nonempty).2 j (Finset.mem_univ j)

private lemma unified_lower_bound_pointwise {n r B : ℕ} (hn : 8 ≤ n) (hr : 2 ≤ r) (hB : 1 ≤ B)
    (Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    let n₀ := 8 * (n / 8)
    let γ : ℝ := 1 / (1600 * (max n B : ℝ))
    ∃ ρ ∈ mpoClass n r 1, ∃ hρ : ρ.IsDensityMatrix,
      (1 / 40 : ℝ) * Real.sqrt (γ * (n₀ : ℝ) / 8) ≤
        ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ‖
          ∂(Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure) := by
  intro n₀ γ
  have hn₀ : 8 ≤ n₀ := by dsimp [n₀]; omega
  let M : ℕ := 2 ^ (n₀ / 8)
  have hM : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n₀ / 8) := Nat.pow_le_pow_right (by decide) (by dsimp [n₀]; omega)
  have hmax_ge : (8 : ℝ) ≤ (max n B : ℝ) := by exact_mod_cast hn.trans (le_max_left n B)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 / 4 := by
    dsimp [γ]; rw [div_le_iff₀ (by linarith)]; linarith
  have hdt : ((n / 8 : ℕ) : ℝ) * γ ≤ 1 := by
    have hn_le : ((n / 8 : ℕ) : ℝ) ≤ (max n B : ℝ) := by
      exact_mod_cast (Nat.div_le_self n 8).trans (le_max_left n B)
    dsimp [γ]
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  obtain ⟨f, hf_mem, hf_tail, hf_dens, hf_mpo, hf_sep⟩ :=
    exists_vg_packing_mpoClass hn hr hγ0 (hγ1.trans (by norm_num)) hdt
  let ρ_fam : Fin (M + 1) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun j ↦ Matrix.piKronecker (f j)
  let P : Fin (M + 1) → Measure (Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :=
    fun j ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF (ρ_fam j) (hf_dens j)).toMeasure
  have hP_prob : ∀ j, IsProbabilityMeasure (P j) := fun j ↦ by
    dsimp [P]; infer_instance
  let α_star : ℝ := (n₀ : ℝ) / 400
  have hα : 0 < α_star := by dsimp [α_star]; positivity
  have hkl_each : ∀ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≤
      ENNReal.ofReal α_star := fun j ↦ by
    refine (klDiv_pi_pauliOutcomePMF_piKronecker_le_card hγ0 hγ1 (hf_mem j.succ) (hf_mem 0)
      (hf_dens j.succ) (hf_dens 0)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hfilter_sub : (Finset.univ.filter fun l : Fin n ↦ f j.succ l ≠ f 0 l) ⊆
        Finset.univ.filter fun l : Fin n ↦ l.1 < n₀ := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      by_contra hge
      push Not at hge
      exact hl ((hf_tail j.succ l hge).trans (hf_tail 0 l hge).symm)
    have hcard_le : ((Finset.univ.filter fun l : Fin n ↦ f j.succ l ≠ f 0 l).card : ℝ) ≤ n₀ := by
      have hcard_n0 : (Finset.univ.filter fun l : Fin n ↦ l.1 < n₀).card ≤ n₀ := by
        calc (Finset.univ.filter fun l : Fin n ↦ l.1 < n₀).card
            ≤ (Finset.univ : Finset (Fin n₀)).card :=
              Finset.card_le_card_of_injOn
                (fun l : Fin n ↦ if h : l.1 < n₀ then ⟨l.1, h⟩ else ⟨0, by omega⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ by
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  simp only [ha, ↓reduceDIte, hb, Fin.mk.injEq] at hab
                  exact Fin.ext hab)
          _ = n₀ := Finset.card_fin n₀
      exact_mod_cast (Finset.card_le_card hfilter_sub).trans hcard_n0
    have hB_le : (B : ℝ) ≤ (max n B : ℝ) := by exact_mod_cast le_max_right n B
    dsimp [γ, α_star]
    have hfrac : (B : ℝ) * (1 / (1600 * (max n B : ℝ))) ≤ 1 / 1600 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h4nn : 0 ≤ 4 * (n₀ : ℝ) := by positivity
    calc 4 * ((Finset.univ.filter fun l : Fin n ↦ f j.succ l ≠ f 0 l).card : ℝ) * (B : ℝ) *
          (1 / (1600 * (max n B : ℝ)))
        ≤ 4 * (n₀ : ℝ) * ((B : ℝ) * (1 / (1600 * (max n B : ℝ)))) := by
          have : 0 ≤ (B : ℝ) * (1 / (1600 * (max n B : ℝ))) := by positivity
          nlinarith
      _ ≤ 4 * (n₀ : ℝ) * (1 / 1600) := mul_le_mul_of_nonneg_left hfrac h4nn
      _ = (n₀ : ℝ) / 400 := by ring
  have hkl_sum : ∑ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≤
      ENNReal.ofReal ((M : ℝ) * α_star) := by
    calc ∑ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0)
        ≤ ∑ _j : Fin M, ENNReal.ofReal α_star := Finset.sum_le_sum fun j _ ↦ hkl_each j
      _ = (M : ℝ≥0∞) * ENNReal.ofReal α_star := by simp [Finset.sum_const]
      _ = ENNReal.ofReal (M : ℝ) * ENNReal.ofReal α_star := by rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((M : ℝ) * α_star) := (ENNReal.ofReal_mul (Nat.cast_nonneg M)).symm
  let Ψ := nearestNeighborIdx ρ_fam Θhat
  obtain ⟨j, hj⟩ := exists_measureReal_ne_ge_fano_ennreal hM P hα hkl_sum Ψ Measurable.of_discrete
  have hj20 : (1 / 20 : ℝ) ≤ (P j).real {ω | Ψ ω ≠ j} :=
    (fano_const_ge_one_twentieth hn₀).trans hj
  let δ : ℝ := Real.sqrt (γ * (n₀ : ℝ) / 8)
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hsub : {ω | Ψ ω ≠ j} ⊆
      {ω | δ / 2 ≤ ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsep_sq : δ ^ 2 ≤ ‖ρ_fam j - ρ_fam (Ψ ω)‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact hf_sep j (Ψ ω) hω.symm
    have hsep_lin : δ ≤ ‖ρ_fam j - ρ_fam (Ψ ω)‖ := by
      nlinarith [norm_nonneg (ρ_fam j - ρ_fam (Ψ ω))]
    have hnn := nearestNeighborIdx_le ρ_fam Θhat ω j
    have htri : ‖ρ_fam j - ρ_fam (Ψ ω)‖ ≤
        ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖ +
        ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam (Ψ ω)‖ := by
      calc ‖ρ_fam j - ρ_fam (Ψ ω)‖
          = ‖(ρ_fam j - Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2)) +
              (Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam (Ψ ω))‖ := by
            congr 1; abel
        _ ≤ ‖ρ_fam j - Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2)‖ +
            ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam (Ψ ω)‖ :=
            norm_add_le _ _
        _ = ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖ +
            ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam (Ψ ω)‖ := by
            rw [norm_sub_rev]
    linarith
  have hmarkov : (δ / 2) * (P j).real
      {ω | δ / 2 ≤ ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖} ≤
      ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖ ∂(P j) := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P j)
      (f := fun ω ↦ ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖)
      (ae_of_all _ fun _ ↦ norm_nonneg _) Integrable.of_finite (δ / 2)
    simpa [Measure.real_def] using h
  have hprob_mono : (P j).real {ω | Ψ ω ≠ j} ≤
      (P j).real {ω | δ / 2 ≤ ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖} :=
    measureReal_mono hsub
  refine ⟨ρ_fam j, hf_mpo j, hf_dens j, ?_⟩
  calc (1 / 40 : ℝ) * δ = (δ / 2) * (1 / 20 : ℝ) := by ring
    _ ≤ (δ / 2) * (P j).real {ω | Ψ ω ≠ j} :=
        mul_le_mul_of_nonneg_left hj20 (by positivity)
    _ ≤ (δ / 2) * (P j).real
        {ω | δ / 2 ≤ ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖} :=
        mul_le_mul_of_nonneg_left hprob_mono (by positivity)
    _ ≤ ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ_fam j‖ ∂(P j) := hmarkov

private lemma one_div_sqrt_mul_sqrt_eq {c x : ℝ} (hx : 0 ≤ x) :
    (1 / (40 * Real.sqrt c)) * Real.sqrt x = (1 / 40 : ℝ) * Real.sqrt (x / c) := by
  rw [div_eq_mul_inv x c, Real.sqrt_mul hx, Real.sqrt_inv]
  ring

/-- Pointwise minimax lower bound for general `n ≥ 8`, `r ≥ 2`, `B ≥ n`. -/
theorem lower_bound_formal_pointwise {n r B : ℕ} (hn : 8 ≤ n) (hr : 2 ≤ r) (hB : n ≤ B)
    (Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∃ ρ ∈ mpoClass n r 1, ∃ hρ : ρ.IsDensityMatrix,
      (1 / (40 * Real.sqrt 25600)) * Real.sqrt ((n : ℝ) / (B : ℝ)) ≤
        ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ‖
          ∂(Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure) := by
  obtain ⟨ρ, hρ_mpo, hρ_dens, hbd⟩ := unified_lower_bound_pointwise hn hr (by omega) Θhat
  refine ⟨ρ, hρ_mpo, hρ_dens, le_trans ?_ hbd⟩
  have hmax : (max n B : ℝ) = (B : ℝ) := by exact_mod_cast max_eq_right hB
  have hn0_ge : (n : ℝ) ≤ 2 * ((8 * (n / 8) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (8 * (n / 8)))
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt (((n : ℝ) / (B : ℝ)) / 25600) ≤
      Real.sqrt (1 / (1600 * (max n B : ℝ)) * ((8 * (n / 8) : ℕ) : ℝ) / 8) := by
    refine Real.sqrt_le_sqrt ?_
    rw [hmax, show ((n : ℝ) / (B : ℝ)) / 25600 = (n : ℝ) / (25600 * (B : ℝ)) by ring,
      show (1 / (1600 * (B : ℝ))) * ((8 * (n / 8) : ℕ) : ℝ) / 8 =
        ((8 * (n / 8) : ℕ) : ℝ) / (12800 * (B : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [one_div_sqrt_mul_sqrt_eq (by positivity)]
  exact mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)

/-- Pointwise minimax lower bound when `8 ∣ n` (`sn-article.tex:1330`), improving the constant
to `1 / (40 * Real.sqrt 12800)`. -/
theorem lower_bound_formal_div_eight {n r B : ℕ} (hn : 8 ≤ n) (hdiv : 8 ∣ n)
    (hr : 2 ≤ r) (hB : n ≤ B)
    (Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∃ ρ ∈ mpoClass n r 1, ∃ hρ : ρ.IsDensityMatrix,
      (1 / (40 * Real.sqrt 12800)) * Real.sqrt ((n : ℝ) / (B : ℝ)) ≤
        ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ‖
          ∂(Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure) := by
  obtain ⟨ρ, hρ_mpo, hρ_dens, hbd⟩ := unified_lower_bound_pointwise hn hr (by omega) Θhat
  refine ⟨ρ, hρ_mpo, hρ_dens, le_trans ?_ hbd⟩
  have hn0_eq : 8 * (n / 8) = n := Nat.mul_div_cancel' hdiv
  have hmax : (max n B : ℝ) = (B : ℝ) := by exact_mod_cast max_eq_right hB
  rw [hn0_eq, hmax, one_div_sqrt_mul_sqrt_eq (by positivity)]
  exact le_of_eq (congrArg (fun x ↦ (1 / 40 : ℝ) * Real.sqrt x) (by ring))

/-- Boundedness of the expected Frobenius estimation error over `{ρ // ρ ∈ mpoClass n r 1}`. -/
theorem bddAbove_expectedFrobeniusError (n r B : ℕ)
    (Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    BddAbove (Set.range fun ρ : {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ //
        ρ ∈ mpoClass n r 1} ↦
      ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ.1‖
        ∂(Measure.pi fun _ : Fin B ↦
          (pauliOutcomePMF ρ.1 (mem_mpoClass_iff.mp ρ.2).1).toMeasure)) := by
  let M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun ω : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2) ↦
      ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2)‖
  refine ⟨M₀ + 1, ?_⟩
  rintro _ ⟨ρ, rfl⟩
  let μ : Measure (Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :=
    Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ.1 (mem_mpoClass_iff.mp ρ.2).1).toMeasure
  have hpt : ∀ ω : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2),
      ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ.1‖ ≤ M₀ + 1 := fun ω ↦ by
    have h1 := norm_sub_le (Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2)) ρ.1
    have h2 : ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2)‖ ≤ M₀ :=
      Finset.le_sup' (fun ω' : Fin B → (Fin n → Fin 3) × (Fin n → Fin 2) ↦
        ‖Θhat (fun b ↦ shadowSnapshot (ω' b).1 (ω' b).2)‖) (Finset.mem_univ ω)
    have h3 : ‖ρ.1‖ ≤ 1 := (mem_mpoClass_iff.mp ρ.2).2.1
    linarith
  have hint := integral_mono (μ := μ) Integrable.of_finite (integrable_const (M₀ + 1)) hpt
  simpa [μ, integral_const, measure_univ] using hint

/-- **Formal minimax lower bound (`\label{prop:lower bound formal}`, `sn-article.tex:1120–1129`)**:
for `n ≥ 8`, `r ≥ 2`, and `B ≥ n`, the minimax expected Frobenius error over `mpoClass n r 1` is at
least `(1 / (40 * √25600)) * √(n / B)`. -/
theorem lower_bound_formal {n r B : ℕ} (hn : 8 ≤ n) (hr : 2 ≤ r) (hB : n ≤ B) :
    (1 / (40 * Real.sqrt 25600)) * Real.sqrt ((n : ℝ) / (B : ℝ)) ≤
      ⨅ Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
          Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
        ⨆ ρ : {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ // ρ ∈ mpoClass n r 1},
          ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ.1‖
            ∂(Measure.pi fun _ : Fin B ↦
              (pauliOutcomePMF ρ.1 (mem_mpoClass_iff.mp ρ.2).1).toMeasure) := by
  refine le_ciInf fun Θhat ↦ ?_
  obtain ⟨ρ, hρ_mpo, hρ_dens, hpt⟩ := lower_bound_formal_pointwise hn hr hB Θhat
  exact hpt.trans (le_ciSup_of_le (bddAbove_expectedFrobeniusError n r B Θhat) ⟨ρ, hρ_mpo⟩ le_rfl)

/-- **Formal minimax lower bound when `8 ∣ n`** (`sn-article.tex:1330`), with constant
`1 / (40 * Real.sqrt 12800)`. -/
theorem lower_bound_formal_div_eight_minimax {n r B : ℕ} (hn : 8 ≤ n) (hdiv : 8 ∣ n)
    (hr : 2 ≤ r) (hB : n ≤ B) :
    (1 / (40 * Real.sqrt 12800)) * Real.sqrt ((n : ℝ) / (B : ℝ)) ≤
      ⨅ Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
          Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
        ⨆ ρ : {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ // ρ ∈ mpoClass n r 1},
          ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ.1‖
            ∂(Measure.pi fun _ : Fin B ↦
              (pauliOutcomePMF ρ.1 (mem_mpoClass_iff.mp ρ.2).1).toMeasure) := by
  refine le_ciInf fun Θhat ↦ ?_
  obtain ⟨ρ, hρ_mpo, _, hpt⟩ := lower_bound_formal_div_eight hn hdiv hr hB Θhat
  exact hpt.trans (le_ciSup_of_le (bddAbove_expectedFrobeniusError n r B Θhat) ⟨ρ, hρ_mpo⟩ le_rfl)

/-- **Informal / sample-complexity lower bound (`\label{prop:lower bound}`,
`sn-article.tex:195–198`)**: for `8 ≤ n`, `2 ≤ r`, `1 ≤ B`, and `0 < ε < 1 / (40 * √25600)`,
any estimator achieving worst-case expected Frobenius error `≤ ε` over `mpoClass n r 1` requires
`B ≥ (1 / 40960000) * (n / ε ^ 2)`. -/
theorem lower_bound_sample_complexity {n r B : ℕ} {ε : ℝ} (hn : 8 ≤ n) (hr : 2 ≤ r) (hB : 1 ≤ B)
    (hε0 : 0 < ε) (hε_lt : ε < 1 / (40 * Real.sqrt 25600))
    (Θhat : (Fin B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hΘ : ∀ ρ ∈ mpoClass n r 1, ∀ (hρ : ρ.IsDensityMatrix),
      ∫ ω, ‖Θhat (fun b ↦ shadowSnapshot (ω b).1 (ω b).2) - ρ‖
        ∂(Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure) ≤ ε) :
    (1 / (40960000 : ℝ)) * ((n : ℝ) / ε ^ 2) ≤ (B : ℝ) := by
  obtain ⟨ρ, hρ_mpo, hρ_dens, hpt⟩ := unified_lower_bound_pointwise hn hr hB Θhat
  have hbd : (1 / 40 : ℝ) * Real.sqrt ((1 / (1600 * (max n B : ℝ))) *
      ((8 * (n / 8) : ℕ) : ℝ) / 8) ≤ ε := hpt.trans (hΘ ρ hρ_mpo hρ_dens)
  have hn0_ge : (n : ℝ) ≤ 2 * ((8 * (n / 8) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (8 * (n / 8)))
  have hmax_pos : (0 : ℝ) < (max n B : ℝ) := by
    have : (8 : ℝ) ≤ (max n B : ℝ) := by exact_mod_cast hn.trans (le_max_left n B)
    linarith
  have hsqrt_ge : (1 / (40 * Real.sqrt 25600)) * Real.sqrt ((n : ℝ) / (max n B : ℝ)) ≤ ε := by
    refine le_trans ?_ hbd
    have hle : ((n : ℝ) / (max n B : ℝ)) / 25600 ≤
        (1 / (1600 * (max n B : ℝ))) * ((8 * (n / 8) : ℕ) : ℝ) / 8 := by
      rw [show ((n : ℝ) / (max n B : ℝ)) / 25600 = (n : ℝ) / (25600 * (max n B : ℝ)) by ring,
        show (1 / (1600 * (max n B : ℝ))) * ((8 * (n / 8) : ℕ) : ℝ) / 8 =
          ((8 * (n / 8) : ℕ) : ℝ) / (12800 * (max n B : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [one_div_sqrt_mul_sqrt_eq (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
  have hn_le_B : n ≤ B := by
    by_contra hlt
    push Not at hlt
    have hmax_n : (max n B : ℝ) = (n : ℝ) := by exact_mod_cast max_eq_left hlt.le
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [hmax_n, div_self hn_pos.ne', Real.sqrt_one, mul_one] at hsqrt_ge
    linarith
  have hmax_B : (max n B : ℝ) = (B : ℝ) := by exact_mod_cast max_eq_right hn_le_B
  rw [hmax_B] at hsqrt_ge
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hsq : ((1 / (40 * Real.sqrt 25600)) * Real.sqrt ((n : ℝ) / (B : ℝ))) ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsqrt_ge 2
  have h25600 : Real.sqrt 25600 ^ 2 = 25600 := Real.sq_sqrt (by norm_num)
  have hsqrt_nb : Real.sqrt ((n : ℝ) / (B : ℝ)) ^ 2 = (n : ℝ) / (B : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [mul_pow, div_pow, one_pow, mul_pow, h25600, hsqrt_nb] at hsq
  have hdiv : (1 / (40960000 : ℝ)) * ((n : ℝ) / (B : ℝ)) ≤ ε ^ 2 := by
    linarith [show (1 / (40 ^ 2 * 25600) : ℝ) * ((n : ℝ) / (B : ℝ)) =
      (1 / (40960000 : ℝ)) * ((n : ℝ) / (B : ℝ)) by norm_num]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  rw [show (1 / (40960000 : ℝ)) * ((n : ℝ) / ε ^ 2) =
      ((1 / (40960000 : ℝ)) * (n : ℝ)) / ε ^ 2 by ring,
    div_le_iff₀ hε2]
  rw [show (1 / (40960000 : ℝ)) * ((n : ℝ) / (B : ℝ)) =
      ((1 / (40960000 : ℝ)) * (n : ℝ)) / (B : ℝ) by ring,
    div_le_iff₀ hB_pos] at hdiv
  linarith

/-- Non-vacuity witness confirming the parameter constraints of `lower_bound_formal` and
`lower_bound_sample_complexity` are jointly satisfiable and `mpoClass 8 2 1` is nonempty. -/
theorem lower_bound_nonvacuous :
    (8 ≤ (8 : ℕ)) ∧ (2 ≤ (2 : ℕ)) ∧ ((8 : ℕ) ≤ 8) ∧
      (0 < (1 / 10000 : ℝ)) ∧ ((1 / 10000 : ℝ) < 1 / (40 * Real.sqrt 25600)) ∧
      (mpoClass 8 2 1).Nonempty := by
  refine ⟨le_rfl, le_rfl, le_rfl, by norm_num, ?_,
    ⟨vgProductState 8 8 (1 / 1600) (fun _ ↦ 0),
      vgProductState_mem_mpoClass (by omega) le_rfl (by norm_num) (by norm_num) _⟩⟩
  have hsq : Real.sqrt 25600 = 160 := by
    rw [← show (160 : ℝ) ^ 2 = 25600 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

end MinimaxLowerBounds

end Papers.arxiv_2512_03333
