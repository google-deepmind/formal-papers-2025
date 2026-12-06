module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.DuhamelSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition `tree_series` Error Bounds and Cubic NLS Non-Vacuity Witness

This module completes the formalization of Proposition `tree_series` (`arXiv:2511.07838`,
Section 2, `\eqref{genscheme}`): the B-series $U_k^r(t, u_0)$ built from decorated Duhamel trees
approximates the Fourier coefficients $u_k(t)$ of any mild Duhamel solution to `\eqref{dis}` up to
order $O(|t|^{r+1})$, both in $\ell^1(\mathbb{Z}^d)$ and pointwise per Fourier mode. A genuine
joint non-vacuity witness from the exact spatially constant cubic NLS wave solution is also proved.

## Main declarations

- `duhamelTreeErrConst`, `duhamelTreeErrConst_nonneg`: explicit nonnegative error constant for
  Proposition `tree_series`.
- `tsum_norm_sub_treeSeries_le`, `norm_sub_treeSeries_le`: Proposition `tree_series` error bounds
  in $\ell^1(\mathbb{Z}^d)$ and per Fourier mode $k \in \mathbb{Z}^d$.
- `duhamelNlsPhase`, `duhamelNlsMult`, `duhamelNlsWeight`, `constNlsInit`, `constNlsWave`,
  `duhamelNls_dispersiveSymmetry`, `constNlsWave_isDuhamelSolution`,
  `constNlsWave_weightedL1Bound`, `constNlsWave_zero_ne_zero`, `constNlsWave_treeSeries_err`:
  genuine-carrier joint non-vacuity witness on the exact spatially constant cubic NLS wave.

## Source correspondence

- Proposition `tree_series` and B-series `\eqref{genscheme}` (`arXiv:2511.07838`, Section 2):
  `duhamelTreeErrConst`, `tsum_norm_sub_treeSeries_le`, `norm_sub_treeSeries_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Explicit constants and auxiliary weighted $\ell^1$ bounds -/

private lemma abs_le_of_mem_uIcc_zero' {t s : ℝ} (hs : s ∈ Set.uIcc 0 t) : |s| ≤ |t| := by
  rcases Set.mem_uIcc.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
  · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]; linarith

private noncomputable def planarOrdConst (nPos nNeg r : ℕ) (CW Cμ M : ℝ) (j : ℕ) : ℝ :=
  ∑ π ∈ planarShapesOfOrd nPos nNeg j,
    Cμ ^ j * CW ^ ((nPos + nNeg + 3) * j * (r + 1)) * M ^ Fintype.card π.Leaf

private lemma planarOrdConst_nonneg (nPos nNeg r : ℕ) {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hCμ : 0 ≤ Cμ) (hM : 0 ≤ M) (j : ℕ) :
    0 ≤ planarOrdConst nPos nNeg r CW Cμ M j :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg hCμ _) (pow_nonneg (zero_le_one.trans hCW) _))
      (pow_nonneg hM _)

private noncomputable def treeSeriesBound (nPos nNeg r : ℕ) (CW Cμ M T : ℝ) : ℝ :=
  M + ∑ j ∈ Finset.range (r + 1), planarOrdConst nPos nNeg r CW Cμ M j * |T| ^ j

private lemma treeSeriesBound_nonneg (nPos nNeg r : ℕ) {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hCμ : 0 ≤ Cμ) (hM : 0 ≤ M) (T : ℝ) :
    0 ≤ treeSeriesBound nPos nNeg r CW Cμ M T :=
  add_nonneg hM (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (planarOrdConst_nonneg nPos nNeg r hCW hCμ hM j) (pow_nonneg (abs_nonneg T) _))

private def allOrderPairs (nPos nNeg m : ℕ) : Finset ((Fin nPos → ℕ) × (Fin nNeg → ℕ)) :=
  (Fintype.piFinset fun _ : Fin nPos ↦ Finset.range (m + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin nNeg ↦ Finset.range (m + 1))

private def highOrderSplits (nPos nNeg m : ℕ) : Finset ((Fin nPos → ℕ) × (Fin nNeg → ℕ)) :=
  (allOrderPairs nPos nNeg m).filter fun pq ↦ m < (∑ i, pq.1 i) + (∑ j, pq.2 j)

private noncomputable def highSplitConst (nPos nNeg r : ℕ) (CW Cμ M T : ℝ) (m : ℕ) : ℝ :=
  ∑ pq ∈ highOrderSplits nPos nNeg m,
    CW ^ ((nPos + nNeg + 3) * (r - m)) *
      (∏ i, planarOrdConst nPos nNeg r CW Cμ M (pq.1 i)) *
      (∏ j, planarOrdConst nPos nNeg r CW Cμ M (pq.2 j)) *
      |T| ^ ((∑ i, pq.1 i) + (∑ j, pq.2 j) - (m + 1))

private lemma highSplitConst_nonneg (nPos nNeg r : ℕ) {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hCμ : 0 ≤ Cμ) (hM : 0 ≤ M) (T : ℝ) (m : ℕ) :
    0 ≤ highSplitConst nPos nNeg r CW Cμ M T m :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hCW) _)
      (Finset.prod_nonneg fun _ _ ↦ planarOrdConst_nonneg nPos nNeg r hCW hCμ hM _))
      (Finset.prod_nonneg fun _ _ ↦ planarOrdConst_nonneg nPos nNeg r hCW hCμ hM _))
      (pow_nonneg (abs_nonneg T) _)

private noncomputable def duhamelStepConst (nPos nNeg r : ℕ) (CW Cμ M T : ℝ) : ℕ → ℝ
  | 0 => Cμ * CW ^ ((nPos + nNeg + 3) * (r + 1)) * M ^ (nPos + nNeg)
  | m + 1 =>
      let Mtot := treeSeriesBound nPos nNeg r CW Cμ M T
      Cμ * (((nPos + nNeg : ℝ) * CW ^ ((nPos + nNeg + 3) * (r - m)) *
          Mtot ^ (nPos + nNeg - 1)) * duhamelStepConst nPos nNeg r CW Cμ M T m +
        highSplitConst nPos nNeg r CW Cμ M T m)

private lemma duhamelStepConst_nonneg (nPos nNeg r : ℕ) {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hCμ : 0 ≤ Cμ) (hM : 0 ≤ M) (T : ℝ) (m : ℕ) :
    0 ≤ duhamelStepConst nPos nNeg r CW Cμ M T m := by
  induction m with
  | zero =>
    exact mul_nonneg (mul_nonneg hCμ (pow_nonneg (zero_le_one.trans hCW) _)) (pow_nonneg hM _)
  | succ m ih =>
    dsimp only [duhamelStepConst]
    refine mul_nonneg hCμ (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (zero_le_one.trans hCW) _))
      (pow_nonneg (treeSeriesBound_nonneg nPos nNeg r hCW hCμ hM T) _)) ih)
      (highSplitConst_nonneg nPos nNeg r hCW hCμ hM T m))

/-- Explicit nonnegative error constant for Proposition `tree_series` (`\eqref{genscheme}`),
independent of `t` and the Fourier mode `k`. -/
noncomputable def duhamelTreeErrConst (nPos nNeg r : ℕ) (CW Cμ M T : ℝ) : ℝ :=
  duhamelStepConst nPos nNeg r CW Cμ M T r

/-- Nonnegativity of `duhamelTreeErrConst`. -/
theorem duhamelTreeErrConst_nonneg (nPos nNeg r : ℕ) {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hCμ : 0 ≤ Cμ) (hM : 0 ≤ M) (T : ℝ) :
    0 ≤ duhamelTreeErrConst nPos nNeg r CW Cμ M T :=
  duhamelStepConst_nonneg nPos nNeg r hCW hCμ hM T r

private lemma duhamelSolution_zero {d nPos nNeg : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T) (k : Fin d → ℤ) :
    u 0 k = u₀ k := by
  have h := hsol.duhamel_eq 0 Set.left_mem_uIcc k
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_same, sub_zero] at h
  exact h

private lemma weighted_u_le_of_exp_le {d r : ℕ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {e : ℕ} (he : e ≤ r + 1) {s : ℝ} (hs : s ∈ Set.uIcc 0 T) :
    (Summable fun k ↦ W k ^ e * ‖u s k‖) ∧ (∑' k, W k ^ e * ‖u s k‖) ≤ M := by
  have hdom : ∀ k, W k ^ e * ‖u s k‖ ≤ W k ^ (r + 1) * ‖u s k‖ := fun k ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hbd.weight_ge_one k) he) (norm_nonneg _)
  have hsum : Summable fun k ↦ W k ^ e * ‖u s k‖ :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hbd.weight_ge_one k)) _) (norm_nonneg _))
      hdom (hbd.summable_weight s hs)
  exact ⟨hsum, (hsum.tsum_le_tsum hdom (hbd.summable_weight s hs)).trans (hbd.tsum_weight_le s hs)⟩

private lemma planarTermOrd_weighted_const_bound {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ}
    (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M)
    (j e : ℕ) (he : e + j ≤ r + 1) (s : ℝ) :
    (Summable fun k ↦ W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖) ∧
      (∑' k, W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖) ≤
        planarOrdConst nPos nNeg r CW Cμ M j * |s| ^ j := by
  classical
  have hM : 0 ≤ M := (tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 k)) _) (norm_nonneg _)).trans hu₀_le
  have hpi : ∀ π ∈ planarShapesOfOrd nPos nNeg j,
      Summable fun k ↦ W k ^ e * ‖planarTerm nPos nNeg ω μ .pos π k s u₀‖ := fun π hπ ↦
    (planarTerm_mode_summable (ω := ω) (μ := μ) hCW hW1 hW0 hWneg hWadd hCμ hμ
      hu₀_sum hu₀_le .pos π e ((mem_planarShapesOfOrd.mp hπ).symm ▸ he) s).2.1
  have hdom : ∀ k, W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖ ≤
      ∑ π ∈ planarShapesOfOrd nPos nNeg j, W k ^ e * ‖planarTerm nPos nNeg ω μ .pos π k s u₀‖ :=
    fun k ↦ by
      rw [planarTermOrd_def, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (pow_nonneg (zero_le_one.trans (hW1 k)) _)
  have hsum : Summable fun k ↦ W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖ :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 k)) _) (norm_nonneg _))
      hdom (summable_sum hpi)
  refine ⟨hsum, ?_⟩
  calc
    ∑' k, W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖
      ≤ ∑' k, ∑ π ∈ planarShapesOfOrd nPos nNeg j,
          W k ^ e * ‖planarTerm nPos nNeg ω μ .pos π k s u₀‖ :=
        hsum.tsum_le_tsum hdom (summable_sum hpi)
    _ = ∑ π ∈ planarShapesOfOrd nPos nNeg j,
          ∑' k, W k ^ e * ‖planarTerm nPos nNeg ω μ .pos π k s u₀‖ := Summable.tsum_finsetSum hpi
    _ ≤ ∑ π ∈ planarShapesOfOrd nPos nNeg j,
          (Cμ ^ j * CW ^ ((nPos + nNeg + 3) * j * (r + 1)) * M ^ Fintype.card π.Leaf) *
            |s| ^ j := Finset.sum_le_sum fun π hπ ↦ by
        have hord : π.ord = j := mem_planarShapesOfOrd.mp hπ
        have hb := (planarTerm_mode_summable (ω := ω) (μ := μ) hCW hW1 hW0 hWneg hWadd hCμ hμ
          hu₀_sum hu₀_le .pos π e (hord ▸ he) s).2.2
        rw [hord] at hb
        refine hb.trans ?_
        rw [mul_comm (|s| ^ j)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hCW (Nat.mul_le_mul_left _ he)) (pow_nonneg hCμ _))
            (pow_nonneg hM _)) (pow_nonneg (abs_nonneg s) _)
    _ = planarOrdConst nPos nNeg r CW Cμ M j * |s| ^ j := (Finset.sum_mul _ _ _).symm

private lemma treeSeries_weighted_le {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M T : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ}
    (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M)
    (m e : ℕ) (hm : m ≤ r) (he : e + m ≤ r + 1) {s : ℝ} (hs : s ∈ Set.uIcc 0 T) :
    (Summable fun k ↦ W k ^ e * ‖treeSeries nPos nNeg ω μ m k s u₀‖) ∧
      (∑' k, W k ^ e * ‖treeSeries nPos nNeg ω μ m k s u₀‖) ≤
        treeSeriesBound nPos nNeg r CW Cμ M T := by
  have hM : 0 ≤ M := (tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 k)) _) (norm_nonneg _)).trans hu₀_le
  have hj : ∀ j ∈ Finset.range (m + 1),
      (Summable fun k ↦ W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖) ∧
        (∑' k, W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖) ≤
          planarOrdConst nPos nNeg r CW Cμ M j * |T| ^ j := fun j hj_mem ↦ by
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hb := planarTermOrd_weighted_const_bound (nPos := nPos) (nNeg := nNeg) (ω := ω) (μ := μ)
      hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum hu₀_le j e (by omega) s
    exact ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) (abs_le_of_mem_uIcc_zero' hs) _)
      (planarOrdConst_nonneg nPos nNeg r hCW hCμ hM j))⟩
  have hdom : ∀ k, W k ^ e * ‖treeSeries nPos nNeg ω μ m k s u₀‖ ≤
      ∑ j ∈ Finset.range (m + 1), W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖ :=
    fun k ↦ by
      rw [treeSeries_eq_sum_planarTermOrd, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (pow_nonneg (zero_le_one.trans (hW1 k)) _)
  have hsum : Summable fun k ↦ W k ^ e * ‖treeSeries nPos nNeg ω μ m k s u₀‖ :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 k)) _) (norm_nonneg _))
      hdom (summable_sum fun j hjm ↦ (hj j hjm).1)
  refine ⟨hsum, ?_⟩
  calc
    ∑' k, W k ^ e * ‖treeSeries nPos nNeg ω μ m k s u₀‖
      ≤ ∑' k, ∑ j ∈ Finset.range (m + 1),
          W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖ :=
        hsum.tsum_le_tsum hdom (summable_sum fun j hjm ↦ (hj j hjm).1)
    _ = ∑ j ∈ Finset.range (m + 1),
          ∑' k, W k ^ e * ‖planarTermOrd nPos nNeg ω μ .pos j k s u₀‖ :=
        Summable.tsum_finsetSum fun j hjm ↦ (hj j hjm).1
    _ ≤ ∑ j ∈ Finset.range (m + 1), planarOrdConst nPos nNeg r CW Cμ M j * |T| ^ j :=
        Finset.sum_le_sum fun j hjm ↦ (hj j hjm).2
    _ ≤ ∑ j ∈ Finset.range (r + 1), planarOrdConst nPos nNeg r CW Cμ M j * |T| ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ ↦
          mul_nonneg (planarOrdConst_nonneg nPos nNeg r hCW hCμ hM j) (pow_nonneg (abs_nonneg T) _)
    _ ≤ treeSeriesBound nPos nNeg r CW Cμ M T := le_add_of_nonneg_left hM

private lemma convProd_treeSeries_eq_sum {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ}
    (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M)
    (m : ℕ) (hm : m ≤ r) (s : ℝ) (k : Fin d → ℤ) :
    convProd nPos nNeg (fun q ↦ treeSeries nPos nNeg ω μ m q s u₀) k =
      (∑ l ∈ Finset.range (m + 1), ∑ pq ∈ orderSplits nPos nNeg l,
        convTerm nPos nNeg
          (fun i q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.1 i) q s u₀)
          (fun j q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.2 j) q s u₀) k) +
      (∑ pq ∈ highOrderSplits nPos nNeg m,
        convTerm nPos nNeg
          (fun i q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.1 i) q s u₀)
          (fun j q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.2 j) q s u₀) k) := by
  classical
  have hterm_sum : ∀ pq ∈ allOrderPairs nPos nNeg m,
      Summable fun p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ) ↦
        if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
          (∏ i, planarTermOrd nPos nNeg ω μ .pos (pq.1 i) (p.1 i) s u₀) *
            (∏ j, star (planarTermOrd nPos nNeg ω μ .pos (pq.2 j) (p.2 j) s u₀))
        else 0 := fun pq hpq ↦ by
    simp only [allOrderPairs, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hpq
    have hp1 : ∀ i, (Summable fun q ↦
          W q ^ 0 * ‖planarTermOrd nPos nNeg ω μ .pos (pq.1 i) q s u₀‖) ∧
        (∑' q, W q ^ 0 * ‖planarTermOrd nPos nNeg ω μ .pos (pq.1 i) q s u₀‖) ≤
          planarOrdConst nPos nNeg r CW Cμ M (pq.1 i) * |s| ^ (pq.1 i) := fun i ↦
      planarTermOrd_weighted_const_bound hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum hu₀_le
        (pq.1 i) 0 (by have := hpq.1 i; omega) s
    have hp2 : ∀ j, (Summable fun q ↦
          W q ^ 0 * ‖planarTermOrd nPos nNeg ω μ .pos (pq.2 j) q s u₀‖) ∧
        (∑' q, W q ^ 0 * ‖planarTermOrd nPos nNeg ω μ .pos (pq.2 j) q s u₀‖) ≤
          planarOrdConst nPos nNeg r CW Cμ M (pq.2 j) * |s| ^ (pq.2 j) := fun j ↦
      planarTermOrd_weighted_const_bound hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum hu₀_le
        (pq.2 j) 0 (by have := hpq.2 j; omega) s
    exact ((convTerm_weighted_l1_le hCW hW1 hW0 hWneg hWadd 0
      (fun i q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.1 i) q s u₀)
      (fun j q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.2 j) q s u₀)
      (fun i ↦ planarOrdConst nPos nNeg r CW Cμ M (pq.1 i) * |s| ^ (pq.1 i))
      (fun j ↦ planarOrdConst nPos nNeg r CW Cμ M (pq.2 j) * |s| ^ (pq.2 j))
      (fun i ↦ (hp1 i).1) (fun i ↦ (hp1 i).2)
      (fun j ↦ (hp2 j).1) (fun j ↦ (hp2 j).2)).1 k).1.of_norm
  have hall : convProd nPos nNeg (fun q ↦ treeSeries nPos nNeg ω μ m q s u₀) k =
      ∑ pq ∈ allOrderPairs nPos nNeg m,
        convTerm nPos nNeg
          (fun i q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.1 i) q s u₀)
          (fun j q ↦ planarTermOrd nPos nNeg ω μ .pos (pq.2 j) q s u₀) k := by
    rw [convProd_def]
    simp_rw [convTerm_def]
    rw [← Summable.tsum_finsetSum hterm_sum]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : (∑ i, p.1 i) - (∑ j, p.2 j) = k
    · simp only [hp, ↓reduceIte, treeSeries_eq_sum_planarTermOrd, Complex.star_def, map_sum,
        Finset.prod_univ_sum, Finset.sum_mul_sum, allOrderPairs, Finset.sum_product]
    · simp [hp]
  have hbiu : (Finset.range (m + 1)).biUnion (orderSplits nPos nNeg) =
      (allOrderPairs nPos nNeg m).filter fun pq ↦ ¬ m < (∑ i, pq.1 i) + (∑ j, pq.2 j) := by
    ext pq
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_orderSplits, Finset.mem_filter,
      allOrderPairs, Finset.mem_product, Fintype.mem_piFinset, not_lt]
    constructor
    · rintro ⟨l, hl, hsum⟩
      refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, by omega⟩
      · have := Finset.single_le_sum (f := pq.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      · have := Finset.single_le_sum (f := pq.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
    · rintro ⟨_, hle⟩
      exact ⟨(∑ i, pq.1 i) + (∑ j, pq.2 j), by omega, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ) (orderSplits nPos nNeg) := by
    intro l₁ _ l₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq h1 h2
    exact hne ((mem_orderSplits.mp h1).symm.trans (mem_orderSplits.mp h2))
  rw [hall, ← Finset.sum_filter_add_sum_filter_not (allOrderPairs nPos nNeg m)
    (fun pq ↦ m < (∑ i, pq.1 i) + (∑ j, pq.2 j)), add_comm]
  congr 1
  rw [← hbiu, Finset.sum_biUnion hdisj]

/-! ### 2. Inductive proof of Proposition `tree_series` -/

private lemma weighted_tsum_sub_treeSeries_ind {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsym : DispersiveSymmetry ω μ)
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M) :
    ∀ m : ℕ, m ≤ r → ∀ t ∈ Set.uIcc 0 T,
      (Summable fun k ↦ W k ^ (r - m) * ‖u t k - treeSeries nPos nNeg ω μ m k t u₀‖) ∧
        (∑' k, W k ^ (r - m) * ‖u t k - treeSeries nPos nNeg ω μ m k t u₀‖) ≤
          |t| ^ (m + 1) * duhamelStepConst nPos nNeg r CW Cμ M T m := by
  have hW0' : ∀ k, 0 ≤ W k := fun k ↦ zero_le_one.trans (hbd.weight_ge_one k)
  have hu₀_eq : u 0 = u₀ := funext (duhamelSolution_zero hsol)
  have hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖ := by
    simpa only [hu₀_eq] using hbd.summable_weight 0 Set.left_mem_uIcc
  have hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M := by
    simpa only [hu₀_eq] using hbd.tsum_weight_le 0 Set.left_mem_uIcc
  have hint_u : ∀ t ∈ Set.uIcc 0 T, ∀ k,
      IntervalIntegrable (fun s ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
        convProd nPos nNeg (u s) k) MeasureTheory.volume 0 t := fun t ht k ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc Set.left_mem_uIcc ht
    simp_rw [convProd_eq_convTerm]
    exact intervalIntegrable_exp_mul_convTerm hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
      hbd.weight_neg hbd.weight_add_le (r + 1) ω .pos k t
      (fun _ ↦ u) (fun _ ↦ u) (fun _ ↦ M) (fun _ ↦ M)
      (fun _ q ↦ (hsol.continuousOn_mode q).mono hsub)
      (fun _ q ↦ (hsol.continuousOn_mode q).mono hsub)
      (fun _ s hs ↦ hbd.summable_weight s (hsub hs))
      (fun _ s hs ↦ hbd.tsum_weight_le s (hsub hs))
      (fun _ s hs ↦ hbd.summable_weight s (hsub hs))
      (fun _ s hs ↦ hbd.tsum_weight_le s (hsub hs))
  intro m
  induction m with
  | zero =>
    intro _ t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc Set.left_mem_uIcc ht
    let E : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦
      Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) * convProd nPos nNeg (u s) k
    have hE_l1 : ∀ s ∈ Set.uIcc 0 t,
        (Summable fun k ↦ W k ^ (r + 1) * ‖E k s‖) ∧
          (∑' k, W k ^ (r + 1) * ‖E k s‖) ≤
            CW ^ ((nPos + nNeg + 3) * (r + 1)) * M ^ (nPos + nNeg) := fun s hs ↦ by
      have hc := convTerm_weighted_l1_le (nPos := nPos) (nNeg := nNeg)
        hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le
        (r + 1) (fun _ ↦ u s) (fun _ ↦ u s) (fun _ ↦ M) (fun _ ↦ M)
        (fun _ ↦ hbd.summable_weight s (hsub hs)) (fun _ ↦ hbd.tsum_weight_le s (hsub hs))
        (fun _ ↦ hbd.summable_weight s (hsub hs)) (fun _ ↦ hbd.tsum_weight_le s (hsub hs))
      have heq : (fun k ↦ W k ^ (r + 1) * ‖E k s‖) =
          fun k ↦ W k ^ (r + 1) * ‖convTerm nPos nNeg (fun _ ↦ u s) (fun _ ↦ u s) k‖ :=
        funext fun k ↦ by
          dsimp only [E]
          rw [norm_mul, norm_exp_I_mul_real, one_mul, convProd_eq_convTerm]
      rw [heq]
      refine ⟨hc.2.1, hc.2.2.trans_eq ?_⟩
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_assoc, ← pow_add]
    have hint_bound := weighted_tsum_norm_integral_le hW0' (r + 1) t
      (CW ^ ((nPos + nNeg + 3) * (r + 1)) * M ^ (nPos + nNeg)) E
      (hint_u t ht) (fun s hs ↦ (hE_l1 s hs).1) (fun s hs ↦ (hE_l1 s hs).2)
    have hdom : ∀ k, W k ^ (r - 0) * ‖u t k - treeSeries nPos nNeg ω μ 0 k t u₀‖ ≤
        Cμ * (W k ^ (r + 1) * ‖∫ s in (0 : ℝ)..t, E k s‖) := fun k ↦ by
      have hdiff : u t k - treeSeries nPos nNeg ω μ 0 k t u₀ =
          (-Complex.I * μ .pos k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ))) *
            ∫ s in (0 : ℝ)..t, E k s := by
        rw [hsol.duhamel_eq t ht k, treeSeries_eq_sum_planarTermOrd, Finset.sum_range_one,
          planarTermOrd_zero]
        dsimp only [E]; ring
      rw [hdiff, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_exp_I_mul_real, mul_one, Nat.sub_zero]
      calc
        W k ^ r * (‖μ .pos k‖ * ‖∫ s in (0 : ℝ)..t, E k s‖)
          ≤ W k ^ r * ((Cμ * W k) * ‖∫ s in (0 : ℝ)..t, E k s‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbd.mult_le .pos k) (norm_nonneg _))
              (pow_nonneg (hW0' k) _)
        _ = Cμ * (W k ^ (r + 1) * ‖∫ s in (0 : ℝ)..t, E k s‖) := by rw [pow_succ]; ring
    have hsum : Summable fun k ↦ W k ^ (r - 0) * ‖u t k - treeSeries nPos nNeg ω μ 0 k t u₀‖ :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (hW0' k) _) (norm_nonneg _))
        hdom (hint_bound.1.mul_left Cμ)
    refine ⟨hsum, (hsum.tsum_le_tsum hdom (hint_bound.1.mul_left Cμ)).trans ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hint_bound.2 hbd.cμ_nonneg).trans_eq ?_
    dsimp only [duhamelStepConst]; rw [pow_one]; ring
  | succ m ih =>
    intro hmr t ht
    have hm : m ≤ r := by omega
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc Set.left_mem_uIcc ht
    let P : ℕ → ℝ → (Fin d → ℤ) → ℂ := fun j s q ↦ planarTermOrd nPos nNeg ω μ .pos j q s u₀
    let Q : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦
      ∑ l ∈ Finset.range (m + 1), ∑ pq ∈ orderSplits nPos nNeg l,
        convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k
    let E : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦
      Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
        (convProd nPos nNeg (u s) k - Q k s)
    have hint_pq : ∀ l ∈ Finset.range (m + 1), ∀ pq ∈ orderSplits nPos nNeg l, ∀ k,
        IntervalIntegrable (fun s ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
          convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k)
          MeasureTheory.volume 0 t := fun l hl pq hpq k ↦ by
      have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hsum_pq := mem_orderSplits.mp hpq
      have hi_le : ∀ i, pq.1 i ≤ r := fun i ↦ by
        have := Finset.single_le_sum (f := pq.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hj_le : ∀ j, pq.2 j ≤ r := fun j ↦ by
        have := Finset.single_le_sum (f := pq.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      refine intervalIntegrable_exp_mul_convTerm hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
        hbd.weight_neg hbd.weight_add_le 0 ω .pos k t
        (fun i s q ↦ P (pq.1 i) s q) (fun j s q ↦ P (pq.2 j) s q)
        (fun i ↦ planarOrdConst nPos nNeg r CW Cμ M (pq.1 i) * |T| ^ (pq.1 i))
        (fun j ↦ planarOrdConst nPos nNeg r CW Cμ M (pq.2 j) * |T| ^ (pq.2 j))
        (fun i q ↦ (continuous_planarTermOrd hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
          hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le hu₀_sum .pos (pq.1 i)
          (hi_le i) q).continuousOn)
        (fun j q ↦ (continuous_planarTermOrd hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
          hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le hu₀_sum .pos (pq.2 j)
          (hj_le j) q).continuousOn)
        (fun i s _ ↦ (planarTermOrd_weighted_const_bound hbd.cw_ge_one hbd.weight_ge_one
          hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le
          hu₀_sum hu₀_le (pq.1 i) 0 (by have := hi_le i; omega) s).1)
        (fun i s hs ↦ (planarTermOrd_weighted_const_bound hbd.cw_ge_one hbd.weight_ge_one
          hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le
          hu₀_sum hu₀_le (pq.1 i) 0 (by have := hi_le i; omega) s).2.trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg s) (abs_le_of_mem_uIcc_zero' (hsub hs)) _)
            (planarOrdConst_nonneg nPos nNeg r hbd.cw_ge_one hbd.cμ_nonneg hbd.m_nonneg _)))
        (fun j s _ ↦ (planarTermOrd_weighted_const_bound hbd.cw_ge_one hbd.weight_ge_one
          hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le
          hu₀_sum hu₀_le (pq.2 j) 0 (by have := hj_le j; omega) s).1)
        (fun j s hs ↦ (planarTermOrd_weighted_const_bound hbd.cw_ge_one hbd.weight_ge_one
          hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le
          hu₀_sum hu₀_le (pq.2 j) 0 (by have := hj_le j; omega) s).2.trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg s) (abs_le_of_mem_uIcc_zero' (hsub hs)) _)
            (planarOrdConst_nonneg nPos nNeg r hbd.cw_ge_one hbd.cμ_nonneg hbd.m_nonneg _)))
    have hint_l : ∀ l ∈ Finset.range (m + 1), ∀ k,
        IntervalIntegrable (fun s ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
          ∑ pq ∈ orderSplits nPos nNeg l,
            convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k)
          MeasureTheory.volume 0 t := fun l hl k ↦ by
      have hsum_int := IntervalIntegrable.sum (orderSplits nPos nNeg l) (fun pq hpq ↦
        hint_pq l hl pq hpq k)
      have hfn : (∑ pq ∈ orderSplits nPos nNeg l, fun s : ℝ ↦
          Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
            convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k) =
          fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
            ∑ pq ∈ orderSplits nPos nNeg l,
              convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k :=
        funext fun s ↦ by rw [Finset.sum_apply, Finset.mul_sum]
      exact hfn ▸ hsum_int
    have hint_Q : ∀ k, IntervalIntegrable
        (fun s ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) * Q k s)
        MeasureTheory.volume 0 t := fun k ↦ by
      have hsum_int := IntervalIntegrable.sum (Finset.range (m + 1)) (fun l hl ↦ hint_l l hl k)
      have hfn : (∑ l ∈ Finset.range (m + 1), fun s : ℝ ↦
          Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
            ∑ pq ∈ orderSplits nPos nNeg l,
              convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k) =
          fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) * Q k s :=
        funext fun s ↦ by dsimp only [Q]; rw [Finset.sum_apply, Finset.mul_sum]
      exact hfn ▸ hsum_int
    have hint_E : ∀ k, IntervalIntegrable (E k) MeasureTheory.volume 0 t := fun k ↦ by
      have hfn : E k = (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
          convProd nPos nNeg (u s) k) -
          (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) * Q k s) :=
        funext fun s ↦ by dsimp only [E, Pi.sub_apply]; rw [mul_sub]
      rw [hfn]; exact (hint_u t ht k).sub (hint_Q k)
    have hdiff_eq : ∀ k, u t k - treeSeries nPos nNeg ω μ (m + 1) k t u₀ =
        (-Complex.I * μ .pos k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ))) *
          ∫ s in (0 : ℝ)..t, E k s := fun k ↦ by
      have hts : treeSeries nPos nNeg ω μ (m + 1) k t u₀ =
          Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ)) * u₀ k +
            (-Complex.I * μ .pos k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ))) *
              ∫ s in (0 : ℝ)..t,
                Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) * Q k s := by
        rw [treeSeries_eq_sum_planarTermOrd, Finset.sum_range_succ', planarTermOrd_zero, add_comm]
        congr 1
        rw [Finset.sum_congr rfl fun l hl ↦
          planarTermOrd_succ_eq_integral hsym hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
            hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le hu₀_sum hu₀_le l
            (by have := Finset.mem_range.mp hl; omega) k t]
        rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun l hl ↦ hint_l l hl k]
        congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [Q]; rw [Finset.mul_sum]
      rw [hsol.duhamel_eq t ht k, hts]
      have hsub_int : (∫ s in (0 : ℝ)..t, E k s) =
          (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
            convProd nPos nNeg (u s) k) -
          (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
            Q k s) := by
        rw [← intervalIntegral.integral_sub (hint_u t ht k) (hint_Q k)]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [E]; rw [mul_sub]
      rw [hsub_int]; ring
    let Mtot : ℝ := treeSeriesBound nPos nNeg r CW Cμ M T
    let B : ℝ := |t| ^ (m + 1) *
      (((nPos + nNeg : ℝ) * CW ^ ((nPos + nNeg + 3) * (r - m)) * Mtot ^ (nPos + nNeg - 1)) *
        duhamelStepConst nPos nNeg r CW Cμ M T m +
        highSplitConst nPos nNeg r CW Cμ M T m)
    have hE_l1 : ∀ s ∈ Set.uIcc 0 t,
        (Summable fun k ↦ W k ^ (r - m) * ‖E k s‖) ∧
          (∑' k, W k ^ (r - m) * ‖E k s‖) ≤ B := fun s hs ↦ by
      have hsT : s ∈ Set.uIcc 0 T := hsub hs
      have hih := ih hm s hsT
      have hu_b := weighted_u_le_of_exp_le hbd (e := r - m) (by omega) hsT
      have hts_b := treeSeries_weighted_le (nPos := nPos) (nNeg := nNeg) (ω := ω) (μ := μ) (T := T)
        hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le
        hbd.cμ_nonneg hbd.mult_le hu₀_sum hu₀_le m (r - m) hm (by omega) hsT
      have hu_le_tot : (∑' k, W k ^ (r - m) * ‖u s k‖) ≤ Mtot :=
        hu_b.2.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (planarOrdConst_nonneg nPos nNeg r hbd.cw_ge_one hbd.cμ_nonneg hbd.m_nonneg j)
            (pow_nonneg (abs_nonneg T) _)))
      have hD_le : (∑' k, W k ^ (r - m) * ‖u s k - treeSeries nPos nNeg ω μ m k s u₀‖) ≤
          |t| ^ (m + 1) * duhamelStepConst nPos nNeg r CW Cμ M T m :=
        hih.2.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg s) (abs_le_of_mem_uIcc_zero' hs) _)
          (duhamelStepConst_nonneg nPos nNeg r hbd.cw_ge_one hbd.cμ_nonneg hbd.m_nonneg T m))
      have hlip := convProd_sub_weighted_l1_le (nPos := nPos) (nNeg := nNeg)
        hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le
        (r - m) hu_b.1 hu_le_tot hts_b.1 hts_b.2 hih.1 hD_le
      have hhi : ∀ pq ∈ highOrderSplits nPos nNeg m,
          (Summable fun k ↦ W k ^ (r - m) *
            ‖convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k‖) ∧
          (∑' k, W k ^ (r - m) *
            ‖convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k‖) ≤
            |t| ^ (m + 1) *
              (CW ^ ((nPos + nNeg + 3) * (r - m)) *
                (∏ i, planarOrdConst nPos nNeg r CW Cμ M (pq.1 i)) *
                (∏ j, planarOrdConst nPos nNeg r CW Cμ M (pq.2 j)) *
                |T| ^ ((∑ i, pq.1 i) + (∑ j, pq.2 j) - (m + 1))) := fun pq hpq ↦ by
        simp only [highOrderSplits, Finset.mem_filter, allOrderPairs, Finset.mem_product,
          Fintype.mem_piFinset, Finset.mem_range] at hpq
        have hp1 : ∀ i, (Summable fun q ↦ W q ^ (r - m) * ‖P (pq.1 i) s q‖) ∧
            (∑' q, W q ^ (r - m) * ‖P (pq.1 i) s q‖) ≤
              planarOrdConst nPos nNeg r CW Cμ M (pq.1 i) * |s| ^ (pq.1 i) := fun i ↦
          planarTermOrd_weighted_const_bound hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
            hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le hu₀_sum hu₀_le
            (pq.1 i) (r - m) (by have := hpq.1.1 i; omega) s
        have hp2 : ∀ j, (Summable fun q ↦ W q ^ (r - m) * ‖P (pq.2 j) s q‖) ∧
            (∑' q, W q ^ (r - m) * ‖P (pq.2 j) s q‖) ≤
              planarOrdConst nPos nNeg r CW Cμ M (pq.2 j) * |s| ^ (pq.2 j) := fun j ↦
          planarTermOrd_weighted_const_bound hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
            hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le hu₀_sum hu₀_le
            (pq.2 j) (r - m) (by have := hpq.1.2 j; omega) s
        have hc := convTerm_weighted_l1_le hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le
          hbd.weight_neg hbd.weight_add_le (r - m)
          (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s)
          (fun i ↦ planarOrdConst nPos nNeg r CW Cμ M (pq.1 i) * |s| ^ (pq.1 i))
          (fun j ↦ planarOrdConst nPos nNeg r CW Cμ M (pq.2 j) * |s| ^ (pq.2 j))
          (fun i ↦ (hp1 i).1) (fun i ↦ (hp1 i).2)
          (fun j ↦ (hp2 j).1) (fun j ↦ (hp2 j).2)
        refine ⟨hc.2.1, hc.2.2.trans ?_⟩
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        have hpow_s : |s| ^ (∑ i, pq.1 i) * |s| ^ (∑ j, pq.2 j) ≤
            |t| ^ (m + 1) * |T| ^ ((∑ i, pq.1 i) + (∑ j, pq.2 j) - (m + 1)) := by
          rw [← pow_add]
          have hsplit : (∑ i, pq.1 i) + (∑ j, pq.2 j) =
              (m + 1) + ((∑ i, pq.1 i) + (∑ j, pq.2 j) - (m + 1)) := by
            have := hpq.2; omega
          conv_lhs => rw [hsplit, pow_add]
          exact mul_le_mul
            (pow_le_pow_left₀ (abs_nonneg s) (abs_le_of_mem_uIcc_zero' hs) _)
            (pow_le_pow_left₀ (abs_nonneg s) (abs_le_of_mem_uIcc_zero' hsT) _)
            (pow_nonneg (abs_nonneg s) _) (pow_nonneg (abs_nonneg t) _)
        have hcoeff_nn : 0 ≤ CW ^ ((nPos + nNeg + 3) * (r - m)) *
            (∏ i, planarOrdConst nPos nNeg r CW Cμ M (pq.1 i)) *
            (∏ j, planarOrdConst nPos nNeg r CW Cμ M (pq.2 j)) :=
          mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hbd.cw_ge_one) _)
            (Finset.prod_nonneg fun _ _ ↦
              planarOrdConst_nonneg nPos nNeg r hbd.cw_ge_one hbd.cμ_nonneg hbd.m_nonneg _))
            (Finset.prod_nonneg fun _ _ ↦
              planarOrdConst_nonneg nPos nNeg r hbd.cw_ge_one hbd.cμ_nonneg hbd.m_nonneg _)
        calc
          CW ^ ((nPos + nNeg + 3) * (r - m)) *
              ((∏ i, planarOrdConst nPos nNeg r CW Cμ M (pq.1 i)) * |s| ^ (∑ i, pq.1 i)) *
              ((∏ j, planarOrdConst nPos nNeg r CW Cμ M (pq.2 j)) * |s| ^ (∑ j, pq.2 j))
            = (CW ^ ((nPos + nNeg + 3) * (r - m)) *
                (∏ i, planarOrdConst nPos nNeg r CW Cμ M (pq.1 i)) *
                (∏ j, planarOrdConst nPos nNeg r CW Cμ M (pq.2 j))) *
                (|s| ^ (∑ i, pq.1 i) * |s| ^ (∑ j, pq.2 j)) := by ring
          _ ≤ (CW ^ ((nPos + nNeg + 3) * (r - m)) *
                (∏ i, planarOrdConst nPos nNeg r CW Cμ M (pq.1 i)) *
                (∏ j, planarOrdConst nPos nNeg r CW Cμ M (pq.2 j))) *
                (|t| ^ (m + 1) * |T| ^ ((∑ i, pq.1 i) + (∑ j, pq.2 j) - (m + 1))) :=
              mul_le_mul_of_nonneg_left hpow_s hcoeff_nn
          _ = _ := by ring
      have hsplit_E : ∀ k, convProd nPos nNeg (u s) k - Q k s =
          (convProd nPos nNeg (u s) k -
            convProd nPos nNeg (fun q ↦ treeSeries nPos nNeg ω μ m q s u₀) k) +
          ∑ pq ∈ highOrderSplits nPos nNeg m,
            convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k := fun k ↦ by
        have hconv := convProd_treeSeries_eq_sum (nPos := nPos) (nNeg := nNeg) (ω := ω) (μ := μ)
          hbd.cw_ge_one hbd.weight_ge_one hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le
          hbd.cμ_nonneg hbd.mult_le hu₀_sum hu₀_le m hm s k
        dsimp only [Q, P]; rw [hconv]; ring
      have hdom_E : ∀ k, W k ^ (r - m) * ‖E k s‖ ≤
          W k ^ (r - m) * ‖convProd nPos nNeg (u s) k -
              convProd nPos nNeg (fun q ↦ treeSeries nPos nNeg ω μ m q s u₀) k‖ +
            ∑ pq ∈ highOrderSplits nPos nNeg m, W k ^ (r - m) *
              ‖convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k‖ := fun k ↦ by
        dsimp only [E]
        rw [norm_mul, norm_exp_I_mul_real, one_mul, hsplit_E k, ← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
          (pow_nonneg (hW0' k) _)
      have hsum_hi : Summable fun k ↦ ∑ pq ∈ highOrderSplits nPos nNeg m, W k ^ (r - m) *
          ‖convTerm nPos nNeg (fun i ↦ P (pq.1 i) s) (fun j ↦ P (pq.2 j) s) k‖ :=
        summable_sum fun pq hpq ↦ (hhi pq hpq).1
      have hsum_E : Summable fun k ↦ W k ^ (r - m) * ‖E k s‖ :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (hW0' k) _) (norm_nonneg _))
          hdom_E (hlip.1.add hsum_hi)
      refine ⟨hsum_E, (hsum_E.tsum_le_tsum hdom_E (hlip.1.add hsum_hi)).trans ?_⟩
      rw [Summable.tsum_add hlip.1 hsum_hi, Summable.tsum_finsetSum fun pq hpq ↦ (hhi pq hpq).1]
      refine (add_le_add hlip.2 (Finset.sum_le_sum fun pq hpq ↦ (hhi pq hpq).2)).trans_eq ?_
      rw [← Finset.mul_sum]
      dsimp only [B, highSplitConst, Mtot]; ring
    have hint_bound := weighted_tsum_norm_integral_le hW0' (r - m) t B E hint_E
      (fun s hs ↦ (hE_l1 s hs).1) (fun s hs ↦ (hE_l1 s hs).2)
    have hdom_fin : ∀ k,
        W k ^ (r - (m + 1)) * ‖u t k - treeSeries nPos nNeg ω μ (m + 1) k t u₀‖ ≤
          Cμ * (W k ^ (r - m) * ‖∫ s in (0 : ℝ)..t, E k s‖) := fun k ↦ by
      rw [hdiff_eq k, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_exp_I_mul_real, mul_one]
      have hexp : r - (m + 1) + 1 = r - m := by omega
      calc
        W k ^ (r - (m + 1)) * (‖μ .pos k‖ * ‖∫ s in (0 : ℝ)..t, E k s‖)
          ≤ W k ^ (r - (m + 1)) * ((Cμ * W k) * ‖∫ s in (0 : ℝ)..t, E k s‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbd.mult_le .pos k) (norm_nonneg _))
              (pow_nonneg (hW0' k) _)
        _ = Cμ * ((W k ^ (r - (m + 1)) * W k) * ‖∫ s in (0 : ℝ)..t, E k s‖) := by ring
        _ = Cμ * (W k ^ (r - m) * ‖∫ s in (0 : ℝ)..t, E k s‖) := by rw [← pow_succ, hexp]
    have hsum_fin : Summable fun k ↦
        W k ^ (r - (m + 1)) * ‖u t k - treeSeries nPos nNeg ω μ (m + 1) k t u₀‖ :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (hW0' k) _) (norm_nonneg _))
        hdom_fin (hint_bound.1.mul_left Cμ)
    refine ⟨hsum_fin, (hsum_fin.tsum_le_tsum hdom_fin (hint_bound.1.mul_left Cμ)).trans ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hint_bound.2 hbd.cμ_nonneg).trans_eq ?_
    dsimp only [B, duhamelStepConst, Mtot]
    rw [pow_succ]; ring

/-- Proposition `tree_series` in $\ell^1(\mathbb{Z}^d)$: the order-`r` B-series `treeSeries`
approximates any mild Duhamel solution to order `|t| ^ (r + 1)` uniformly across all Fourier
modes on `Set.uIcc 0 T`. -/
theorem tsum_norm_sub_treeSeries_le {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsym : DispersiveSymmetry ω μ)
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) :
    (Summable fun k ↦ ‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖) ∧
      (∑' k, ‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖) ≤
        |t| ^ (r + 1) * duhamelTreeErrConst nPos nNeg r CW Cμ M T := by
  simpa only [Nat.sub_self, pow_zero, one_mul, duhamelTreeErrConst] using
    weighted_tsum_sub_treeSeries_ind hsym hsol hbd r (le_refl r) t ht

/-- Proposition `tree_series` (`\eqref{genscheme}`), pointwise Fourier-mode bound: for every mode
`k` and time `t ∈ Set.uIcc 0 T`, `‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖` is bounded by
`|t| ^ (r + 1) * duhamelTreeErrConst nPos nNeg r CW Cμ M T`. -/
theorem norm_sub_treeSeries_le {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsym : DispersiveSymmetry ω μ)
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin d → ℤ) :
    ‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖ ≤
      |t| ^ (r + 1) * duhamelTreeErrConst nPos nNeg r CW Cμ M T := by
  have h := tsum_norm_sub_treeSeries_le hsym hsol hbd ht
  exact (h.1.le_tsum k fun _ _ ↦ norm_nonneg _).trans h.2

/-! ### 3. Joint non-vacuity witness: exact spatially constant cubic NLS wave -/

/-- Cubic 1D NLS dispersive edge phases `ω` with `ω (.t1, .pos) k = -k^2` and
`ω (.t2, .pos) k = k^2`. -/
def duhamelNlsPhase : EdgeLabel → (Fin 1 → ℤ) → ℝ
  | (.t1, .pos), k => -((k 0 : ℝ) ^ 2)
  | (.t1, .conj), k => (k 0 : ℝ) ^ 2
  | (.t2, .pos), k => (k 0 : ℝ) ^ 2
  | (.t2, .conj), k => -((k 0 : ℝ) ^ 2)

/-- Cubic 1D NLS Fourier multiplier `μ` with `μ .pos k = 1` and `μ .conj k = -1`. -/
def duhamelNlsMult : EdgeParity → (Fin 1 → ℤ) → ℂ
  | .pos, _ => 1
  | .conj, _ => -1

/-- Constant Fourier weight `W k = 1` for the spatially constant cubic NLS wave witness. -/
def duhamelNlsWeight : (Fin 1 → ℤ) → ℝ := fun _ ↦ 1

/-- Spatially constant initial Fourier datum supported at the zero mode with amplitude `c`. -/
def constNlsInit (c : ℂ) : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then c else 0

/-- Exact spatially constant cubic NLS wave in Fourier space:
`u(t, 0) = c * exp (-I * t * ‖c‖^2)` and `u(t, k) = 0` for `k ≠ 0`. -/
noncomputable def constNlsWave (c : ℂ) (t : ℝ) : (Fin 1 → ℤ) → ℂ :=
  fun k ↦ if k = 0 then c * Complex.exp (-Complex.I * (t : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) else 0

@[simp]
theorem duhamelNlsPhase_t1_pos (k : Fin 1 → ℤ) :
    duhamelNlsPhase (.t1, .pos) k = -((k 0 : ℝ) ^ 2) := by rfl

@[simp]
theorem duhamelNlsPhase_t1_conj (k : Fin 1 → ℤ) :
    duhamelNlsPhase (.t1, .conj) k = (k 0 : ℝ) ^ 2 := by rfl

@[simp]
theorem duhamelNlsPhase_t2_pos (k : Fin 1 → ℤ) :
    duhamelNlsPhase (.t2, .pos) k = (k 0 : ℝ) ^ 2 := by rfl

@[simp]
theorem duhamelNlsPhase_t2_conj (k : Fin 1 → ℤ) :
    duhamelNlsPhase (.t2, .conj) k = -((k 0 : ℝ) ^ 2) := by rfl

@[simp]
theorem duhamelNlsMult_pos (k : Fin 1 → ℤ) : duhamelNlsMult .pos k = 1 := by rfl

@[simp]
theorem duhamelNlsMult_conj (k : Fin 1 → ℤ) : duhamelNlsMult .conj k = -1 := by rfl

@[simp]
theorem duhamelNlsWeight_apply (k : Fin 1 → ℤ) : duhamelNlsWeight k = 1 := by rfl

@[simp]
theorem constNlsInit_apply (c : ℂ) (k : Fin 1 → ℤ) :
    constNlsInit c k = if k = 0 then c else 0 := by rfl

@[simp]
theorem constNlsWave_apply (c : ℂ) (t : ℝ) (k : Fin 1 → ℤ) :
    constNlsWave c t k =
      if k = 0 then c * Complex.exp (-Complex.I * (t : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) else 0 := by rfl

/-- The cubic NLS phase and multiplier satisfy `DispersiveSymmetry`. -/
theorem duhamelNls_dispersiveSymmetry : DispersiveSymmetry duhamelNlsPhase duhamelNlsMult where
  phase_t1_conj k := by simp [duhamelNlsPhase]
  phase_t2_conj k := by simp [duhamelNlsPhase]
  mult_conj k := by simp [duhamelNlsMult]

private lemma convProd_constNlsWave (c : ℂ) (s : ℝ) (k : Fin 1 → ℤ) :
    convProd 2 1 (constNlsWave c s) k =
      if k = 0 then
        c * ((‖c‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))
      else 0 := by
  classical
  rw [convProd_def]
  let z : ℂ := c * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))
  have hterm : ∀ p : (Fin 2 → Fin 1 → ℤ) × (Fin 1 → Fin 1 → ℤ),
      (if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
        (∏ i, constNlsWave c s (p.1 i)) * (∏ j, star (constNlsWave c s (p.2 j))) else 0) =
      if p = (0, 0) then if k = 0 then z * z * star z else 0 else 0 := fun p ↦ by
    by_cases hp : p = (0, 0)
    · subst hp
      by_cases hk : k = 0
      · subst hk
        simp only [constNlsWave, ↓reduceIte, Fin.prod_univ_two, Fin.prod_univ_one,
          Pi.zero_apply, Finset.sum_const_zero, sub_self, z]
      · have hne : (0 : Fin 1 → ℤ) ≠ k := Ne.symm hk
        simp [hk, hne]
    · simp only [hp, ↓reduceIte]
      have hne : (∃ i : Fin 2, p.1 i ≠ 0) ∨ (∃ j : Fin 1, p.2 j ≠ 0) := by
        by_contra h
        push Not at h
        exact hp (Prod.ext (funext h.1) (funext h.2))
      split_ifs
      · rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
        · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [constNlsWave, hi]), zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [constNlsWave, hj]), mul_zero]
      · rfl
  rw [tsum_congr hterm, tsum_ite_eq]
  split_ifs
  · dsimp only [z]
    have hexp_star : star (Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
      change (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have hmul_exp : Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : -Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hcs : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_mul, hexp_star]
    calc
      c * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) *
          (c * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) * star c)
        = c * (c * star c) * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))) := by ring
      _ = c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hcs, hmul_exp, mul_one]
  · rfl

/-- The exact spatially constant cubic NLS wave satisfies `IsDuhamelSolution` on every interval
`Set.uIcc 0 T`. -/
theorem constNlsWave_isDuhamelSolution (c : ℂ) (T : ℝ) :
    IsDuhamelSolution 2 1 duhamelNlsPhase duhamelNlsMult (constNlsInit c) (constNlsWave c) T where
  continuousOn_mode k := by
    by_cases hk : k = 0
    · subst hk
      have hfun : (fun t : ℝ ↦ constNlsWave c t 0) =
          fun t : ℝ ↦ c * Complex.exp (-Complex.I * (t : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) :=
        funext fun _ ↦ by simp [constNlsWave]
      rw [hfun]
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).continuousOn
    · have hfun : (fun t : ℝ ↦ constNlsWave c t k) = fun _ : ℝ ↦ 0 :=
        funext fun _ ↦ by simp [constNlsWave, hk]
      rw [hfun]; exact continuousOn_const
  duhamel_eq t _ k := by
    by_cases hk : k = 0
    · subst hk
      have hph1 : duhamelNlsPhase (.t1, .pos) 0 = 0 := by simp [duhamelNlsPhase]
      have hph2 : duhamelNlsPhase (.t2, .pos) 0 = 0 := by simp [duhamelNlsPhase]
      simp only [constNlsWave, constNlsInit, ↓reduceIte, duhamelNlsMult, hph1, hph2,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one, convProd_constNlsWave]
      let F : ℝ → ℂ := fun s ↦ c * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))
      let f : ℝ → ℂ := fun s ↦
        -Complex.I * (c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)))
      have hderiv : ∀ s : ℝ, HasDerivAt F (f s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))
            (-Complex.I * ((‖c‖ ^ 2 : ℝ) : ℂ)) s := by
          have h1 := (((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I)).mul_const
            ((‖c‖ ^ 2 : ℝ) : ℂ)
          simpa using h1
        have hexp := (Complex.hasDerivAt_exp _).comp s hlin
        have hmul := hexp.const_mul c
        exact hmul.congr_deriv (by dsimp only [f]; ring)
      have hf_cont : Continuous f :=
        continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
      have hftc : (∫ s in (0 : ℝ)..t, f s) = F t - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hf_cont.intervalIntegrable 0 t)
      have hF0 : F 0 = c := by simp [F]
      have hint_eq : (-Complex.I) * ∫ s in (0 : ℝ)..t,
          c * ((‖c‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) =
          F t - c := by
        rw [← intervalIntegral.integral_const_mul]
        change (∫ s in (0 : ℝ)..t, f s) = F t - c
        rw [hftc, hF0]
      change F t = c - Complex.I * ∫ s in (0 : ℝ)..t,
        c * ((‖c‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))
      have hneg : c - Complex.I * ∫ s in (0 : ℝ)..t,
          c * ((‖c‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) =
          c + (-Complex.I) * ∫ s in (0 : ℝ)..t,
            c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by ring
      rw [hneg, hint_eq]; ring
    · simp only [constNlsWave, constNlsInit, hk, ↓reduceIte, convProd_constNlsWave,
        mul_zero, intervalIntegral.integral_zero, sub_zero]

private lemma constNlsWave_weighted_eq (c : ℂ) (r : ℕ) (s : ℝ) :
    (fun k : Fin 1 → ℤ ↦ duhamelNlsWeight k ^ (r + 1) * ‖constNlsWave c s k‖) =
      fun k ↦ if k = 0 then ‖c‖ else 0 := by
  ext k; by_cases hk : k = 0
  · subst hk
    have hexp : ‖Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))‖ = 1 := by
      have h : -Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) =
          ((-(s * ‖c‖ ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    simp only [duhamelNlsWeight, constNlsWave, ↓reduceIte, one_pow, one_mul, norm_mul, hexp,
      mul_one]
  · simp [duhamelNlsWeight, constNlsWave, hk]

/-- The exact spatially constant cubic NLS wave satisfies `WeightedL1Bound` with weight `1`,
constants `CW = 1`, `Cμ = 1`, and bound `M = ‖c‖`. -/
theorem constNlsWave_weightedL1Bound (c : ℂ) (T : ℝ) (r : ℕ) :
    WeightedL1Bound duhamelNlsMult (constNlsWave c) T r duhamelNlsWeight 1 1 ‖c‖ where
  weight_ge_one _ := le_refl 1
  weight_neg _ := rfl
  cw_ge_one := le_refl 1
  weight_zero_le := le_refl 1
  weight_add_le _ _ := by norm_num [duhamelNlsWeight]
  cμ_nonneg := zero_le_one
  mult_le a _ := by cases a <;> simp [duhamelNlsMult, duhamelNlsWeight]
  m_nonneg := norm_nonneg c
  summable_weight s _ := by
    rw [constNlsWave_weighted_eq]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
  tsum_weight_le s _ := by
    rw [constNlsWave_weighted_eq, tsum_ite_eq]

/-- Non-degeneracy: for any nonzero amplitude `c`, the zero Fourier mode of `constNlsWave c`
is nonzero at every time `t`. -/
theorem constNlsWave_zero_ne_zero {c : ℂ} (hc : c ≠ 0) (t : ℝ) :
    constNlsWave c t 0 ≠ 0 := by
  simp [constNlsWave, hc, Complex.exp_ne_zero]

/-- Direct instantiation of Proposition `tree_series` (`norm_sub_treeSeries_le`) on the exact
spatially constant cubic NLS wave solution. -/
theorem constNlsWave_treeSeries_err (c : ℂ) (T : ℝ) (r : ℕ)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin 1 → ℤ) :
    ‖constNlsWave c t k - treeSeries 2 1 duhamelNlsPhase duhamelNlsMult r k t (constNlsInit c)‖ ≤
      |t| ^ (r + 1) * duhamelTreeErrConst 2 1 r 1 1 ‖c‖ T :=
  norm_sub_treeSeries_le duhamelNls_dispersiveSymmetry (constNlsWave_isDuhamelSolution c T)
    (constNlsWave_weightedL1Bound c T r) ht k

end Papers.arxiv_2511_07838
