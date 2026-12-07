module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Camellini, Wissam Ghantous,
   Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z.
   Yildirim, "On a Roll Again: Analysis of a Dice Removal Game", arXiv:2512.12262,
   https://arxiv.org/abs/2512.12262v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2512_12262.SeriesAndGeneratingFunctions
public import Papers.arxiv_2512_12262.SubsequentThrows

/-!
# Expected Value Bounds for the Dice Removal Game

This module formalizes the elementary expected value bounds of Appendix C, the improved pairwise
expected value bounds of Section 5.1, and the analytical bound comparisons illustrated in Figure 1
of Camellini, Ghantous, Lanocita, Mangiapanello, Miller, Tresch, and Yildirim, *On a Roll Again:
Analysis of a Dice Removal Game* (`arXiv:2512.12262v3`). All proofs are carried out in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2512_12262.expectedValue_maxThrow_ge`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow_le_mul`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow_elementary_bounds`: lower bound `s`, elementary
  upper bound `n * s`, and combined chain `n ≤ s ≤ E[Y_n^s] ≤ n * s` for `0 < n ≤ s`.
* `Papers.arxiv_2512_12262.expectedValue_maxThrow_isBigO_right`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow_isBigO_left`: asymptotic `O(n)` and `O(s)`
  estimates for the canonical i.i.d. shifted geometric model.
* `Papers.arxiv_2512_12262.expectedValue_maxThrow_two`,
  `Papers.arxiv_2512_12262.vecMax_two_le_sum_pairs`,
  `Papers.arxiv_2512_12262.vecMax_two_add_one_le_sum_pairs`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow_le_of_even`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow_le_odd_sharp`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow_le_of_odd`: exact two-die expectation
  `(3 s^2 - 2 s) / (2 s - 1)`, deterministic pair-maximum decompositions, and improved upper
  bounds for even and odd numbers of dice.
* `Papers.arxiv_2512_12262.even_pair_bound_lt_elementary`,
  `Papers.arxiv_2512_12262.even_pair_bound_le_elementary`,
  `Papers.arxiv_2512_12262.odd_sharp_pair_bound_le_elementary`,
  `Papers.arxiv_2512_12262.odd_pair_bound_le_elementary`: analytical comparisons showing when
  the pairwise bounds improve upon the elementary `n * s` bound.

## Source correspondence

* Appendix C, Proposition C.1, Equation (C.1):
  `expectedValue_maxThrow_ge`, `expectedValue_maxThrow_le_mul`,
  `expectedValue_maxThrow_elementary_bounds`.
* Appendix C, asymptotic remarks following Proposition C.1:
  `expectedValue_maxThrow_isBigO_right`, `expectedValue_maxThrow_isBigO_left`.
* Section 5.1, Proposition 5.1, Equation (5.1), Equation (5.2): `expectedValue_maxThrow_two`,
  `vecMax_two_le_sum_pairs`, `vecMax_two_add_one_le_sum_pairs`,
  `expectedValue_maxThrow_le_of_even`, `expectedValue_maxThrow_le_odd_sharp`,
  `expectedValue_maxThrow_le_of_odd`.
* Section 5.1, Figure 1: `even_pair_bound_lt_elementary`,
  `even_pair_bound_le_elementary`, `odd_sharp_pair_bound_le_elementary`,
  `odd_pair_bound_le_elementary`.
-/

public section

namespace Papers.arxiv_2512_12262

open Finset MeasureTheory ProbabilityTheory Set

/-! ### Appendix C: Elementary Expected Value Bounds and Asymptotics -/

private theorem nonneg_expectedValue_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    0 ≤ P[maxThrow Z] := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ Z i ω :=
    ae_all_iff.2 fun i ↦ ae_one_le_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  refine integral_nonneg_of_ae ?_
  refine hall.mono fun ω hω ↦ ?_
  rw [maxThrow_apply]
  exact nonneg_vecMax_of_nonneg fun i ↦ by linarith [hω i]

/-- Lower bound in Proposition C.1: for `0 < n` and `0 < s`, the expected maximum elimination
turn `P[maxThrow Z]` is at least the single-die expectation `s`. -/
theorem expectedValue_maxThrow_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    (s : ℝ) ≤ P[maxThrow Z] := by
  have hint_zero : Integrable (Z ⟨0, hn⟩) P :=
    integrable_of_hasLaw_shiftedGeometricRealLaw hs (hZ ⟨0, hn⟩)
  have hint_max : Integrable (maxThrow Z) P := integrable_maxThrow_of_pos hs hZ
  have hle : Z ⟨0, hn⟩ ≤ maxThrow Z := fun ω ↦ le_maxThrow Z ⟨0, hn⟩ ω
  calc
    (s : ℝ) = P[Z ⟨0, hn⟩] := (integral_of_hasLaw_shiftedGeometricRealLaw hs (hZ ⟨0, hn⟩)).symm
    _ ≤ P[maxThrow Z] := integral_mono hint_zero hint_max hle

/-- Elementary upper bound in Proposition C.1: for `0 < s`, the expected maximum elimination turn
`P[maxThrow Z]` is at most `n * s`. -/
theorem expectedValue_maxThrow_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] ≤ (n : ℝ) * (s : ℝ) := by
  have hint_max : Integrable (maxThrow Z) P := integrable_maxThrow_of_pos hs hZ
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, Z i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ Z i ω :=
    ae_all_iff.2 fun i ↦ ae_one_le_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  have hle_ae : maxThrow Z ≤ᵐ[P] (fun ω ↦ ∑ i : Fin n, Z i ω) := by
    refine hall.mono fun ω hω ↦ ?_
    rw [maxThrow_apply]
    exact vecMax_le_sum_of_nonneg fun i ↦ by linarith [hω i]
  have hsum_int : P[fun ω ↦ ∑ i : Fin n, Z i ω] = ∑ i : Fin n, P[Z i] :=
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  have hsum_val : (∑ i : Fin n, P[Z i]) = (n : ℝ) * (s : ℝ) := by
    have hcongr : (∑ i : Fin n, P[Z i]) = ∑ _i : Fin n, (s : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ integral_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
    rw [hcongr]
    simp
  exact (integral_mono_ae hint_max hint_sum hle_ae).trans (by rw [hsum_int, hsum_val])

/-- Proposition C.1: for `0 < n ≤ s` and identically distributed `shiftedGeometricRealLaw s`
elimination times `Z : Fin n → Ω → ℝ`, the expected game duration satisfies
`n ≤ s ≤ P[maxThrow Z] ≤ n * s`. -/
theorem expectedValue_maxThrow_elementary_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    (n : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ P[maxThrow Z] ∧ P[maxThrow Z] ≤ (n : ℝ) * (s : ℝ) := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  exact ⟨by exact_mod_cast hns, expectedValue_maxThrow_ge hn hs hZ,
    expectedValue_maxThrow_le_mul hs hZ⟩

/-- Asymptotic growth in `n`: for fixed `0 < s`, the expected game duration `E[Y_n^s]` is
`O(n)` as `n → ∞`. -/
theorem expectedValue_maxThrow_isBigO_right {s : ℕ} (hs : 0 < s) :
    (fun n : ℕ ↦ (canonicalGeomSpace n s)[maxThrow (canonicalGeomVars n)]) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(s : ℝ), Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hnonneg : 0 ≤ (canonicalGeomSpace n s)[maxThrow (canonicalGeomVars n)] :=
    nonneg_expectedValue_maxThrow hs (hasLaw_canonicalGeomVars n s)
  have hle : (canonicalGeomSpace n s)[maxThrow (canonicalGeomVars n)] ≤ (n : ℝ) * (s : ℝ) :=
    expectedValue_maxThrow_le_mul hs (hasLaw_canonicalGeomVars n s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (Nat.cast_nonneg n)]
  linarith [mul_comm (n : ℝ) (s : ℝ)]

/-- Asymptotic growth in `s`: for fixed `0 < n`, the expected game duration `E[Y_n^s]` is
`O(s)` as `s → ∞`. -/
theorem expectedValue_maxThrow_isBigO_left {n : ℕ} (hn : 0 < n) :
    (fun s : ℕ ↦ (canonicalGeomSpace n s)[maxThrow (canonicalGeomVars n)]) =O[Filter.atTop]
      (fun s : ℕ ↦ (s : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(n : ℝ), Filter.eventually_atTop.2 ⟨n, fun s hns ↦ ?_⟩⟩
  have hs : 0 < s := lt_of_lt_of_le hn hns
  have hnonneg : 0 ≤ (canonicalGeomSpace n s)[maxThrow (canonicalGeomVars n)] :=
    nonneg_expectedValue_maxThrow hs (hasLaw_canonicalGeomVars n s)
  have hle : (canonicalGeomSpace n s)[maxThrow (canonicalGeomVars n)] ≤ (n : ℝ) * (s : ℝ) :=
    expectedValue_maxThrow_le_mul hs (hasLaw_canonicalGeomVars n s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (Nat.cast_nonneg s)]
  exact hle

/-! ### Section 5.1: Pairwise Upper Bounds on Expected Value -/

/-- Exact expected value for `n = 2` i.i.d. `s`-faced dice (`0 < s`):
`E[Y_2^s] = (3 s^2 - 2 s) / (2 s - 1)`. -/
theorem expectedValue_maxThrow_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) {Z : Fin 2 → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] = (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1) := by
  rw [expectedValue_maxThrow_eq_formula_of_pos (by decide : 0 < 2) hs hindep hZ, ← one_div]
  exact nonRecExpectedValueFormula_two_inv (by exact_mod_cast hs)

/-- Deterministic pair-maximum upper bound for an even-length nonnegative vector
`x : Fin (2 * m) → ℝ`: the overall maximum is at most the sum of the `m` adjacent pair maxima. -/
theorem vecMax_two_le_sum_pairs {m : ℕ} {x : Fin (2 * m) → ℝ} (hx : ∀ i, 0 ≤ x i) :
    vecMax x ≤ ∑ j : Fin m, vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_vecMax (by omega : 0 < 2 * m) x
    have hi_lt : i.1 < 2 * m := i.2
    have hj_lt : i.1 / 2 < m := by omega
    let j : Fin m := ⟨i.1 / 2, hj_lt⟩
    have hpair_nonneg : ∀ k : Fin m,
        0 ≤ vecMax ![x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩] := fun k ↦ by
      refine nonneg_vecMax_of_nonneg fun a ↦ ?_
      fin_cases a <;> exact hx _
    have hi_le_pair : x i ≤ vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] := by
      rcases (by omega : i.1 = 2 * (i.1 / 2) ∨ i.1 = 2 * (i.1 / 2) + 1) with h0 | h1
      · have hval : x i = (![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩]) 0 := by
          simp only [Matrix.cons_val_zero]
          congr 1
          exact Fin.ext h0
        rw [hval]
        exact le_vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] 0
      · have hval : x i = (![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩]) 1 := by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          congr 1
          exact Fin.ext h1
        rw [hval]
        exact le_vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] 1
    rw [← hi]
    exact hi_le_pair.trans
      (Finset.single_le_sum (fun k _ ↦ hpair_nonneg k) (Finset.mem_univ j))

/-- Deterministic pair-maximum upper bound for an odd-length nonnegative vector
`x : Fin (2 * m + 1) → ℝ`: the overall maximum is at most the sum of the `m` adjacent pair maxima
plus the trailing entry `x ⟨2 * m, _⟩`. -/
theorem vecMax_two_add_one_le_sum_pairs {m : ℕ} {x : Fin (2 * m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) :
    vecMax x ≤
      (∑ j : Fin m, vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩]) +
        x ⟨2 * m, by omega⟩ := by
  obtain ⟨i, hi⟩ := exists_eq_vecMax (Nat.succ_pos _) x
  have hi_lt : i.1 < 2 * m + 1 := i.2
  have hpair_nonneg : ∀ k : Fin m,
      0 ≤ vecMax ![x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩] := fun k ↦ by
    refine nonneg_vecMax_of_nonneg fun a ↦ ?_
    fin_cases a <;> exact hx _
  have hsum_nonneg :
      0 ≤ ∑ j : Fin m, vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] :=
    Finset.sum_nonneg fun k _ ↦ hpair_nonneg k
  rw [← hi]
  rcases (by omega : i.1 < 2 * m ∨ i.1 = 2 * m) with hlt | hlast
  · have hj_lt : i.1 / 2 < m := by omega
    let j : Fin m := ⟨i.1 / 2, hj_lt⟩
    have hi_le_pair : x i ≤ vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] := by
      rcases (by omega : i.1 = 2 * (i.1 / 2) ∨ i.1 = 2 * (i.1 / 2) + 1) with h0 | h1
      · have hval : x i = (![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩]) 0 := by
          simp only [Matrix.cons_val_zero]
          congr 1
          exact Fin.ext h0
        rw [hval]
        exact le_vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] 0
      · have hval : x i = (![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩]) 1 := by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          congr 1
          exact Fin.ext h1
        rw [hval]
        exact le_vecMax ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] 1
    have hle_sum := hi_le_pair.trans
      (Finset.single_le_sum (fun k _ ↦ hpair_nonneg k) (Finset.mem_univ j))
    linarith [hx ⟨2 * m, by omega⟩]
  · have hval : x i = x ⟨2 * m, by omega⟩ := by
      congr 1
      exact Fin.ext hlast
    rw [hval]
    linarith

private theorem integrable_pair_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) (i₀ i₁ : Fin n) :
    Integrable (fun ω ↦ vecMax ![Z i₀ ω, Z i₁ ω]) P := by
  let ι : Fin 2 → Fin n := ![i₀, i₁]
  have hfun : (fun ω ↦ vecMax ![Z i₀ ω, Z i₁ ω]) = maxThrow (fun a ↦ Z (ι a)) := by
    ext ω
    rw [maxThrow_apply]
    congr 1
    ext a
    fin_cases a <;> rfl
  rw [hfun]
  exact integrable_maxThrow_of_pos hs fun a ↦ hZ (ι a)

private theorem expectedValue_pair_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P)
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    P[fun ω ↦ vecMax ![Z i₀ ω, Z i₁ ω]] =
      (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1) := by
  let ι : Fin 2 → Fin n := ![i₀, i₁]
  have hinj : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [ι]
  have hfun : (fun ω ↦ vecMax ![Z i₀ ω, Z i₁ ω]) = maxThrow (fun a ↦ Z (ι a)) := by
    ext ω
    rw [maxThrow_apply]
    congr 1
    ext a
    fin_cases a <;> rfl
  rw [hfun]
  exact expectedValue_maxThrow_two hs (iIndepFun.precomp hinj hindep) fun a ↦ hZ (ι a)

/-- Proposition 5.1 (1): for even `n` with `0 < n ≤ s` and i.i.d. `shiftedGeometricRealLaw s`
elimination times `Z : Fin n → Ω → ℝ`,
`P[maxThrow Z] ≤ (n / 2) * ((3 s^2 - 2 s) / (2 s - 1))`. -/
theorem expectedValue_maxThrow_le_of_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) (hEven : Even n)
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] ≤ ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  obtain ⟨m, hm⟩ := hEven
  have hn2 : n = 2 * m := by omega
  have hint_max : Integrable (maxThrow Z) P := integrable_maxThrow_of_pos hs hZ
  have hint_pair : ∀ j : Fin m,
      Integrable (fun ω ↦ vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]) P :=
    fun j ↦ integrable_pair_maxThrow hs hZ ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
  let rhs : Ω → ℝ :=
    fun ω ↦ ∑ j : Fin m, vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]
  have hint_sum : Integrable rhs P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair j
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ Z i ω :=
    ae_all_iff.2 fun i ↦ ae_one_le_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  have hle_ae : maxThrow Z ≤ᵐ[P] rhs := by
    refine hall.mono fun ω hω ↦ ?_
    let x : Fin (2 * m) → ℝ := fun k ↦ Z ⟨k.1, by omega⟩ ω
    have hmax_eq : maxThrow Z ω = vecMax x := by
      apply le_antisymm
      · rw [maxThrow_apply, vecMax_le_iff hn]
        intro i
        have hi_lt : i.1 < 2 * m := by omega
        have hi_eq : Z i ω = x ⟨i.1, hi_lt⟩ := by dsimp [x]
        rw [hi_eq]
        exact le_vecMax x ⟨i.1, hi_lt⟩
      · rw [vecMax_le_iff (by omega : 0 < 2 * m)]
        intro k
        have hk_lt : k.1 < n := by omega
        exact le_maxThrow Z ⟨k.1, hk_lt⟩ ω
    dsimp [rhs]
    rw [hmax_eq]
    exact vecMax_two_le_sum_pairs (x := x) fun k ↦ by
      have hk_lt : k.1 < n := by omega
      linarith [hω ⟨k.1, hk_lt⟩]
  have hsum_int :
      P[rhs] =
        ∑ j : Fin m, P[fun ω ↦ vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]] :=
    integral_finsetSum Finset.univ fun j _ ↦ hint_pair j
  have hpair_val : ∀ j : Fin m,
      P[fun ω ↦ vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]] =
        (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1) := by
    intro j
    refine expectedValue_pair_maxThrow hs hindep hZ ?_
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  have hm_cast : (m : ℝ) = (n : ℝ) / 2 := by
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn2
    linarith
  have hmono : P[maxThrow Z] ≤ P[rhs] := integral_mono_ae hint_max hint_sum hle_ae
  rw [hsum_int, Finset.sum_congr rfl fun j _ ↦ hpair_val j, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hm_cast] at hmono
  exact hmono

/-- Sharp odd-`n` pairwise bound from the proof of Proposition 5.1: for odd `n` with `0 < n ≤ s`
and i.i.d. `shiftedGeometricRealLaw s` elimination times `Z : Fin n → Ω → ℝ`,
`P[maxThrow Z] ≤ ((n - 1) / 2) * ((3 s^2 - 2 s) / (2 s - 1)) + s`. -/
theorem expectedValue_maxThrow_le_odd_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) (hOdd : Odd n)
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] ≤
      (((n : ℝ) - 1) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) + (s : ℝ) := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  obtain ⟨m, hn2⟩ := hOdd
  have hint_max : Integrable (maxThrow Z) P := integrable_maxThrow_of_pos hs hZ
  have hint_pair : ∀ j : Fin m,
      Integrable (fun ω ↦ vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]) P :=
    fun j ↦ integrable_pair_maxThrow hs hZ ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
  let pairSum : Ω → ℝ :=
    fun ω ↦ ∑ j : Fin m, vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]
  have hint_pairs : Integrable pairSum P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair j
  have hint_last : Integrable (Z ⟨2 * m, by omega⟩) P :=
    integrable_of_hasLaw_shiftedGeometricRealLaw hs (hZ ⟨2 * m, by omega⟩)
  let rhs : Ω → ℝ := fun ω ↦ pairSum ω + Z ⟨2 * m, by omega⟩ ω
  have hint_rhs : Integrable rhs P := hint_pairs.add hint_last
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ Z i ω :=
    ae_all_iff.2 fun i ↦ ae_one_le_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  have hle_ae : maxThrow Z ≤ᵐ[P] rhs := by
    refine hall.mono fun ω hω ↦ ?_
    let x : Fin (2 * m + 1) → ℝ := fun k ↦ Z ⟨k.1, by omega⟩ ω
    have hmax_eq : maxThrow Z ω = vecMax x := by
      apply le_antisymm
      · rw [maxThrow_apply, vecMax_le_iff hn]
        intro i
        have hi_lt : i.1 < 2 * m + 1 := by omega
        have hi_eq : Z i ω = x ⟨i.1, hi_lt⟩ := by dsimp [x]
        rw [hi_eq]
        exact le_vecMax x ⟨i.1, hi_lt⟩
      · rw [vecMax_le_iff (Nat.succ_pos _)]
        intro k
        have hk_lt : k.1 < n := by omega
        exact le_maxThrow Z ⟨k.1, hk_lt⟩ ω
    dsimp [rhs, pairSum]
    rw [hmax_eq]
    exact vecMax_two_add_one_le_sum_pairs (x := x) fun k ↦ by
      have hk_lt : k.1 < n := by omega
      linarith [hω ⟨k.1, hk_lt⟩]
  have hsum_int :
      P[rhs] =
        (∑ j : Fin m, P[fun ω ↦ vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]]) +
          P[Z ⟨2 * m, by omega⟩] := by
    change P[fun ω ↦ pairSum ω + Z ⟨2 * m, by omega⟩ ω] = _
    rw [integral_add hint_pairs hint_last,
      integral_finsetSum Finset.univ fun j _ ↦ hint_pair j]
  have hpair_val : ∀ j : Fin m,
      P[fun ω ↦ vecMax ![Z ⟨2 * j.1, by omega⟩ ω, Z ⟨2 * j.1 + 1, by omega⟩ ω]] =
        (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1) := by
    intro j
    refine expectedValue_pair_maxThrow hs hindep hZ ?_
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  have hm_cast : (m : ℝ) = ((n : ℝ) - 1) / 2 := by
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hn2
    linarith
  have hmono : P[maxThrow Z] ≤ P[rhs] := integral_mono_ae hint_max hint_rhs hle_ae
  rw [hsum_int, Finset.sum_congr rfl fun j _ ↦ hpair_val j,
    integral_of_hasLaw_shiftedGeometricRealLaw hs (hZ ⟨2 * m, by omega⟩),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm_cast] at hmono
  exact hmono

/-- Proposition 5.1 (2): for odd `n` with `0 < n ≤ s` and i.i.d. `shiftedGeometricRealLaw s`
elimination times `Z : Fin n → Ω → ℝ`,
`P[maxThrow Z] ≤ (n / 2) * ((3 s^2 - 2 s) / (2 s - 1)) + s`. -/
theorem expectedValue_maxThrow_le_of_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) (hOdd : Odd n)
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] ≤
      ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) + (s : ℝ) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast lt_of_lt_of_le hn hns
  have hpair_nonneg : 0 ≤ (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1) := by
    have hnum : 0 ≤ 3 * (s : ℝ) ^ 2 - 2 * (s : ℝ) := by nlinarith
    have hden : 0 < 2 * (s : ℝ) - 1 := by linarith
    exact div_nonneg hnum hden.le
  have hhalf_le : ((n : ℝ) - 1) / 2 ≤ (n : ℝ) / 2 := by linarith
  have hsharp := expectedValue_maxThrow_le_odd_sharp hn hns hOdd hindep hZ
  have hmul := mul_le_mul_of_nonneg_right hhalf_le hpair_nonneg
  linarith

/-! ### Figure 1: Analytical Comparison Against the Elementary `n * s` Bound -/

/-- Strict analytical comparison for the even pairwise bound (Figure 1): for `0 < n` and `1 ≤ s`,
`(n / 2) * ((3 s^2 - 2 s) / (2 s - 1)) < n * s`. -/
theorem even_pair_bound_lt_elementary {n s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) :
    ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) < (n : ℝ) * (s : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hden : (0 : ℝ) < 2 * (s : ℝ) - 1 := by linarith
  have hden2 : (0 : ℝ) < 2 * (2 * (s : ℝ) - 1) := by linarith
  have hdiff :
      (n : ℝ) * (s : ℝ) -
        ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) =
      ((n : ℝ) * (s : ℝ) ^ 2) / (2 * (2 * (s : ℝ) - 1)) := by
    rw [eq_div_iff hden2.ne']
    have hcancel :
        ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) *
          (2 * (2 * (s : ℝ) - 1)) = (n : ℝ) * (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) := by
      calc
        ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) *
            (2 * (2 * (s : ℝ) - 1))
          = (n : ℝ) *
              (((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) * (2 * (s : ℝ) - 1)) := by
            ring
        _ = (n : ℝ) * (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) := by
            rw [div_mul_cancel₀ _ hden.ne']
    rw [sub_mul, hcancel]
    ring
  have hdiff_pos : 0 < ((n : ℝ) * (s : ℝ) ^ 2) / (2 * (2 * (s : ℝ) - 1)) :=
    div_pos (mul_pos hn_pos (sq_pos_of_pos hs_pos)) hden2
  linarith

/-- Non-strict analytical comparison for the even pairwise bound (Figure 1): for `0 < n` and
`1 ≤ s`, `(n / 2) * ((3 s^2 - 2 s) / (2 s - 1)) ≤ n * s`. -/
theorem even_pair_bound_le_elementary {n s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) :
    ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) ≤ (n : ℝ) * (s : ℝ) :=
  (even_pair_bound_lt_elementary hn hs).le

/-- Analytical comparison for the sharp odd pairwise bound: for `1 ≤ n` and `1 ≤ s`,
`((n - 1) / 2) * ((3 s^2 - 2 s) / (2 s - 1)) + s ≤ n * s`. -/
theorem odd_sharp_pair_bound_le_elementary {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (((n : ℝ) - 1) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) + (s : ℝ) ≤
      (n : ℝ) * (s : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hden : (0 : ℝ) < 2 * (s : ℝ) - 1 := by linarith
  have hden2 : (0 : ℝ) < 2 * (2 * (s : ℝ) - 1) := by linarith
  have hdiff :
      (n : ℝ) * (s : ℝ) -
        ((((n : ℝ) - 1) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) + (s : ℝ)) =
      (((n : ℝ) - 1) * (s : ℝ) ^ 2) / (2 * (2 * (s : ℝ) - 1)) := by
    rw [eq_div_iff hden2.ne']
    have hcancel :
        (((n : ℝ) - 1) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) *
          (2 * (2 * (s : ℝ) - 1)) = ((n : ℝ) - 1) * (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) := by
      calc
        (((n : ℝ) - 1) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) *
            (2 * (2 * (s : ℝ) - 1))
          = ((n : ℝ) - 1) *
              (((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) * (2 * (s : ℝ) - 1)) := by
            ring
        _ = ((n : ℝ) - 1) * (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) := by
            rw [div_mul_cancel₀ _ hden.ne']
    rw [sub_mul, add_mul, hcancel]
    ring
  have hdiff_nonneg : 0 ≤ (((n : ℝ) - 1) * (s : ℝ) ^ 2) / (2 * (2 * (s : ℝ) - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hden2.le
  linarith

/-- Analytical comparison for the relaxed odd pairwise bound (Figure 1): for `4 ≤ n` and `1 ≤ s`,
`(n / 2) * ((3 s^2 - 2 s) / (2 s - 1)) + s ≤ n * s`. -/
theorem odd_pair_bound_le_elementary {n s : ℕ} (hn : 4 ≤ n) (hs : 1 ≤ s) :
    ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) + (s : ℝ) ≤
      (n : ℝ) * (s : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hden : (0 : ℝ) < 2 * (s : ℝ) - 1 := by linarith
  have hden2 : (0 : ℝ) < 2 * (2 * (s : ℝ) - 1) := by linarith
  have hdiff :
      (n : ℝ) * (s : ℝ) -
        (((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) + (s : ℝ)) =
      ((s : ℝ) * (((n : ℝ) - 4) * (s : ℝ) + 2)) / (2 * (2 * (s : ℝ) - 1)) := by
    rw [eq_div_iff hden2.ne']
    have hcancel :
        ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) *
          (2 * (2 * (s : ℝ) - 1)) = (n : ℝ) * (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) := by
      calc
        ((n : ℝ) / 2) * ((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) *
            (2 * (2 * (s : ℝ) - 1))
          = (n : ℝ) *
              (((3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) * (2 * (s : ℝ) - 1)) := by
            ring
        _ = (n : ℝ) * (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) := by
            rw [div_mul_cancel₀ _ hden.ne']
    rw [sub_mul, add_mul, hcancel]
    ring
  have hnum_nonneg : 0 ≤ (s : ℝ) * (((n : ℝ) - 4) * (s : ℝ) + 2) := by
    have hlin : 0 ≤ ((n : ℝ) - 4) * (s : ℝ) := mul_nonneg (by linarith) hs_pos.le
    exact mul_nonneg hs_pos.le (by linarith)
  have hdiff_nonneg :
      0 ≤ ((s : ℝ) * (((n : ℝ) - 4) * (s : ℝ) + 2)) / (2 * (2 * (s : ℝ) - 1)) :=
    div_nonneg hnum_nonneg hden2.le
  linarith

end Papers.arxiv_2512_12262
