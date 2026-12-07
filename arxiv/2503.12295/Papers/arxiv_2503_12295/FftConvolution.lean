module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.Radix2FFT
public import Papers.arxiv_2503_12295.Defs

import Mathlib.Tactic

/-!
# Instantiated Radix-2 FFT Convolution Circuit for `BaseConv`

Instantiates `NumericalAnalysis.polyMulRealCircuit` from
`PaperLib.NumericalAnalysis.FastFourier.Radix2FFT` to realize `acyclicVecConv` and `acyclicConv`
via an explicit `ArithmeticCircuit ℝ` (`fftAcyclicVecCircuit`) with exact gate-count complexity
`fftConvOpCount N = (fftAcyclicVecCircuit N).size ≤ 4 * N * (121 * Nat.log 2 N + 242)`
(`prop: single-baseconv`, `arXiv:2503.12295v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».fftAcyclicVecCircuit`: instantiated real radix-2 FFT arithmetic
  circuit (`ArithmeticCircuit ℝ (Fin N ⊕ Fin N) (Fin N)`) computing `acyclicVecConv`.
* `Papers.«arxiv-2503.12295».fftAcyclicVecCircuit_eval`: exact algebraic equality
  `(fftAcyclicVecCircuit N).eval (Sum.elim h u) = acyclicVecConv h u`.
* `Papers.«arxiv-2503.12295».fftAcyclicConv`,
  `Papers.«arxiv-2503.12295».fftAcyclicConv_eq`: columnwise FFT-circuit evaluation of
  `acyclicConv H u`.
* `Papers.«arxiv-2503.12295».fftConvOpCount`,
  `Papers.«arxiv-2503.12295».fftConvOpCount_le`: gate count `(fftAcyclicVecCircuit N).size` of
  the instantiated FFT circuit and its `O(N log N)` upper bound for `1 ≤ N`.
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix

/-- Instantiated real radix-2 FFT arithmetic circuit computing length-`N` causal (acyclic) vector
convolution via `NumericalAnalysis.polyMulRealCircuit (N - 1)` truncated to the first `N` terms. -/
noncomputable def fftAcyclicVecCircuit :
    (N : ℕ) → NumericalAnalysis.ArithmeticCircuit ℝ (Fin N ⊕ Fin N) (Fin N)
  | 0 =>
    { size := 0
      gates := fun k ↦ Fin.elim0 k
      outputs := fun i ↦ Fin.elim0 i }
  | n + 1 =>
    (NumericalAnalysis.polyMulRealCircuit n).reindexOutput
      (fun i : Fin (n + 1) ↦ ⟨i.1, by omega⟩)

theorem fftAcyclicVecCircuit_zero :
    fftAcyclicVecCircuit 0 =
      { size := 0
        gates := fun k ↦ Fin.elim0 k
        outputs := fun i ↦ Fin.elim0 i } := by rfl

theorem fftAcyclicVecCircuit_succ (n : ℕ) :
    fftAcyclicVecCircuit (n + 1) =
      (NumericalAnalysis.polyMulRealCircuit n).reindexOutput
        (fun i : Fin (n + 1) ↦ ⟨i.1, by omega⟩) := by rfl

/-- Exactness of the instantiated radix-2 FFT circuit:
`(fftAcyclicVecCircuit N).eval (Sum.elim h u) = acyclicVecConv h u`. -/
theorem fftAcyclicVecCircuit_eval :
    ∀ {N : ℕ} (h u : Fin N → ℝ),
      (fftAcyclicVecCircuit N).eval (Sum.elim h u) = acyclicVecConv h u
  | 0, _, _ => by ext i; exact Fin.elim0 i
  | n + 1, h, u => by
    ext i
    rw [fftAcyclicVecCircuit_succ, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
      NumericalAnalysis.polyMulRealCircuit_eval_eq_sum, acyclicVecConv_apply]
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 ≤ n := by have := k.isLt; have := i.isLt; omega
    have hik : i.1 - k.1 ≤ n := by have := i.isLt; omega
    simp [hk, hik]

/-- Columnwise evaluation of `acyclicConv H u` using the instantiated FFT circuit
`fftAcyclicVecCircuit N`. -/
noncomputable def fftAcyclicConv {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ (fftAcyclicVecCircuit N).eval (Sum.elim (fun k ↦ H k j) (fun k ↦ u k j)) i

theorem fftAcyclicConv_def {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ) :
    fftAcyclicConv H u =
      Matrix.of fun i j ↦
        (fftAcyclicVecCircuit N).eval (Sum.elim (fun k ↦ H k j) (fun k ↦ u k j)) i := by rfl

@[simp, grind =] theorem fftAcyclicConv_apply {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) :
    fftAcyclicConv H u i j =
      (fftAcyclicVecCircuit N).eval (Sum.elim (fun k ↦ H k j) (fun k ↦ u k j)) i := by rfl

/-- Correctness of `fftAcyclicConv`: `fftAcyclicConv H u = acyclicConv H u`. -/
theorem fftAcyclicConv_eq {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ) :
    fftAcyclicConv H u = acyclicConv H u := by
  ext i j
  rw [fftAcyclicConv_apply, fftAcyclicVecCircuit_eval, acyclicConv_apply]

/-- Gate count of the instantiated radix-2 FFT circuit `fftAcyclicVecCircuit N`. -/
noncomputable def fftConvOpCount (N : ℕ) : ℕ := (fftAcyclicVecCircuit N).size

theorem fftConvOpCount_def (N : ℕ) : fftConvOpCount N = (fftAcyclicVecCircuit N).size := by rfl

/-- Upper bound `4 * N * (121 * Nat.log 2 N + 242)` on `fftConvOpCount N` for `1 ≤ N`. -/
theorem fftConvOpCount_le {N : ℕ} (hN : 1 ≤ N) :
    fftConvOpCount N ≤ 4 * N * (121 * Nat.log 2 N + 242) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [fftConvOpCount_def, fftAcyclicVecCircuit_succ,
    NumericalAnalysis.ArithmeticCircuit.reindexOutput_size]
  have hle := NumericalAnalysis.polyMulRealCircuit_size_le n
  have hpow_lt : 2 ^ NumericalAnalysis.fftPolyMulOrder n < 4 * (n + 1) :=
    NumericalAnalysis.two_pow_fftPolyMulOrder_lt n
  have hord_le : NumericalAnalysis.fftPolyMulOrder n ≤ Nat.log 2 (n + 1) + 2 := by
    rw [NumericalAnalysis.fftPolyMulOrder, Nat.clog_le_iff_le_pow (by decide)]
    have hlog : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (n + 1)
    rw [Nat.pow_succ']
    omega
  calc (NumericalAnalysis.polyMulRealCircuit n).size
      ≤ 121 * NumericalAnalysis.fftPolyMulOrder n * 2 ^ NumericalAnalysis.fftPolyMulOrder n := hle
    _ ≤ 121 * (Nat.log 2 (n + 1) + 2) * (4 * (n + 1)) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 121 hord_le) (le_of_lt hpow_lt)
    _ = 4 * (n + 1) * (121 * Nat.log 2 (n + 1) + 242) := by ring

end Papers.arxiv_2503_12295
