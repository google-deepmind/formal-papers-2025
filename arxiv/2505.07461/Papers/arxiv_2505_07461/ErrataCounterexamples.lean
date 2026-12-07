/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Ayberk Çakmak, Özgür Sarıoğlu,
   "Chern-Simons potentials of higher-dimensional Pontryagin densities", arXiv:2505.07461 (v3),
   https://arxiv.org/abs/2505.07461. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07461.EuclideanExamples
public import Papers.arxiv_2505_07461.SymbolicIBP
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Smooth-Form Counterexamples for Algorithm Step 2 and Table 2 Rank

This module establishes genuine smooth differential-form counterexamples on Euclidean Darboux
manifolds (`DarbouxSpace 4` of real dimension `8` and `DarbouxSpace 6` of real dimension `12`)
clarifying two discrepancies in `arXiv:2505.07461v3`:

1. **Ungraded subtraction in the Step 2 prose rule**: replacing a chosen `dω` (`0`) by `ω` (`1`)
   inside `d(...)` and uniformly subtracting `-1` times every single-atom `1 ↦ 0` flip omits the
   graded Leibniz alternating signs `(-1)^{\deg}`. While the ungraded formula holds on `110110`
   because its two odd correction words cancel under cyclic trace, on `00011` (`(dω)^3 ∧ ω^2`) it
   differs from the true identity by `-(2 : ℝ) • \mathrm{Tr}((dω)^3 ∧ ω^2)`, which is non-zero for
   the non-abelian `Matrix (Fin 2) (Fin 2) ℝ` connection `erratumConn8` on `DarbouxSpace 4`.
2. **Independent total-derivative rank in `D = 12`, sector `(\bar{4}, 2)`**: the six `12`-form
   total-derivative functionals `d12TotalDeriv` on smooth `Matrix (Fin 12) (Fin 12) ℝ` connections
   over `12`-dimensional `DarbouxSpace 6` satisfy `-d u_2 + d u_3 - d u_4 + d u_6 = 0` while their
   first five components are `ℝ`-linearly independent, so their `ℝ`-span has dimension `5 ≠ 4`.

## Main declarations

* `Papers.arxiv_2505_07461.mextDerivₗ_evalFormWord`: exterior derivative of any traced `(dω, ω)`
  word equals the traced evaluation of its formal graded Leibniz list `derivWordTerms`.
* `Papers.arxiv_2505_07461.ungradedFlipTerms`,
  `Papers.arxiv_2505_07461.ungradedStep2Corrections`, and
  `Papers.arxiv_2505_07461.ungradedStep2_holds_on_110110`: literal `-1` flip rule and its
  validity on the cancellation benchmark `110110`.
* `Papers.arxiv_2505_07461.ungradedStep2_discrepancy_00011`,
  `Papers.arxiv_2505_07461.erratumConn8`, and
  `Papers.arxiv_2505_07461.erratum_appB_step2_counterexample`: discrepancy formula on `00011`
  and explicit `8`-manifold smooth connection counterexample.
* `Papers.arxiv_2505_07461.d12PotWord`, `Papers.arxiv_2505_07461.d12TotalDeriv`,
  `Papers.arxiv_2505_07461.d12TotalDeriv_four_term_rel`, and
  `Papers.arxiv_2505_07461.d12TotalDeriv_five_eq`: six `11`-form potential words, `12`-form
  exterior-derivative functionals, and their exact four-term linear dependence.
* `Papers.arxiv_2505_07461.linearIndependent_d12TotalDeriv_first_five`,
  `Papers.arxiv_2505_07461.erratum_table2_d12_sector_4_2_rank_five`, and
  `Papers.arxiv_2505_07461.not_exists_four_spanning_d12TotalDeriv`: linear independence of the
  first five functionals and proof that the sector span has real dimension `5 ≠ 4` under standard
  Lean axioms.

## Source correspondence

* Section 3, Table 2 (`\label{tab:mTable}`, lines 500–501, Footnote 4) and
  Eqs. `\label{eq:D12_ex}`, `\label{eq:deriv_rel}` (lines 592–609): six `11`-form potential terms
  in `D = 12, (\bar{4}, 2)` and the single four-term total-derivative relation.
* Appendix A (`\{\bar{3}, 1\}`, line 826) & Appendix B (`\label{sec:app}`, Step 2, lines 981–986):
  graded symbolic integration by parts on `(dω)^3 ∧ ω^2` vs. prose `1 ↦ 0` rule and `110110`.

## Formalization Notes

* Appendix B, Step 2 (`arXiv:2505.07461v3`, lines 981–986) states in prose that after converting
  the chosen `0` (`dω`) to `1` (`ω`), each remaining `1` (`ω`) is converted to `0` (`dω`) one at a
  time and subtracted from `d(...)`. Differentiating past preceding `ω` factors introduces
  alternating graded Leibniz signs `(-1)^{\deg}` (used in Appendix A, line 826). On `110110`
  (line 985) the two odd terms cancel (`ungradedStep2_holds_on_110110`), whereas on `00011` the
  ungraded rule fails on `DarbouxSpace 4` (`erratum_appB_step2_counterexample`).
* Section 3, Table 2, row `D = 12, (\bar{4}, 2)` (`arXiv:2505.07461v3`,
  lines 500–501, Footnote 4) prints `m^{\{\bar{4}, 2\}} = 4` (and `8` redundant equations) by
  subtracting `1` for Eq. `\label{eq:deriv_rel}` from `5` instead of from the `6` terms in
  Eq. `\label{eq:D12_ex}` (lines 593–598). Theorem `erratum_table2_d12_sector_4_2_rank_five`
  proves on `DarbouxSpace 6` that those `6` total-derivative functionals span a `5`-space.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_07461

/-! ### 1. Matrix Single-Entry Wedge Calculus and Formal Word Differentiation -/

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem single_mul_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c d : ι) (s t : ℝ) :
    Matrix.single a b s * Matrix.single c d t =
      if b = c then Matrix.single a d (s * t) else 0 := by
  by_cases hbc : b = c
  · subst hbc; simp only [↓reduceIte]; ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · by_cases hai : a = i <;> by_cases hdj : d = j <;> simp [hai, hdj]
    · intro x _ hxb; rw [show Matrix.single a b s i x = 0 by simp [Ne.symm hxb], zero_mul]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · simp only [hbc, ↓reduceIte]; ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxb : x = b
    · subst hxb; rw [show Matrix.single c d t x j = 0 by simp [Ne.symm hbc], mul_zero]
    · rw [show Matrix.single a b s i x = 0 by simp [Ne.symm hxb], zero_mul]

private theorem formWedge_mapCoeff_matrixSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k l : ℕ} (a b c d : ι) (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ l) :
    formWedge (SmoothForm.mapCoeff (matrixSingleCLM a b) α)
        (SmoothForm.mapCoeff (matrixSingleCLM c d) β) =
      if b = c then SmoothForm.mapCoeff (matrixSingleCLM a d) (formWedge α β) else 0 := by
  split_ifs with hbc
  · subst hbc; rw [formWedge_def, formWedge_def]
    refine (SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)) (matrixSingleCLM a b) (matrixSingleCLM b d)
      (matrixSingleCLM a d) (fun s t ↦ ?_) α β).symm
    simp only [ContinuousLinearMap.mul_apply', matrixSingleCLM_apply, single_mul_single_eq,
      ↓reduceIte]
  · rw [formWedge_def]
    let zCLM := (0 : ℝ) • matrixSingleCLM a d
    have hmul :
        SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ))
            (SmoothForm.mapCoeff (matrixSingleCLM a b) α)
            (SmoothForm.mapCoeff (matrixSingleCLM c d) β) =
          SmoothForm.mapCoeff zCLM (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) α β) :=
      (SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)) (matrixSingleCLM a b) (matrixSingleCLM c d)
        zCLM (fun s t ↦ by
          simp only [zCLM, zero_smul, zero_apply,
            ContinuousLinearMap.mul_apply', matrixSingleCLM_apply, single_mul_single_eq, hbc,
            ↓reduceIte]) α β).symm
    rw [hmul]; ext x v
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    simp [zCLM]

private theorem trForm_mapCoeff_matrixSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (a b : ι) (α : SmoothForm I M ℝ k) :
    trForm (matrixCyclicTrace ι) (SmoothForm.mapCoeff (matrixSingleCLM a b) α) =
      if a = b then α else 0 := by
  ext x v
  rw [trForm_def, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, matrixCyclicTrace_tr_apply, matrixSingleCLM_apply]
  by_cases hab : a = b
  · subst hab; simp [Matrix.trace]
  · simp [Matrix.trace, hab]

private def realIdTrace : CyclicTrace ℝ where
  tr := ContinuousLinearMap.id ℝ ℝ
  tr_mul_comm a b := mul_comm a b

private theorem trForm_realIdTrace {k : ℕ} (α : SmoothForm I M ℝ k) :
    trForm realIdTrace α = α := by
  rw [trForm_def, realIdTrace, SmoothForm.mapCoeff_id, LinearMap.id_apply]

private theorem smoothForm_neg_smul {k : ℕ} (r : ℝ) (α : SmoothForm I M ℝ k) :
    (-r) • α = -(r • α) := by
  ext x v; exact neg_mul r (α.1 x v)

private theorem smoothForm_neg_one_smul {k : ℕ} (α : SmoothForm I M ℝ k) :
    (-1 : ℝ) • α = -α := by
  rw [smoothForm_neg_smul, one_smul]

private theorem formWedge_assoc' {k l m : ℕ} (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ l)
    (γ : SmoothForm I M ℝ m) :
    formWedge (formWedge α β) γ =
      castForm (Nat.add_assoc k l m).symm (formWedge α (formWedge β γ)) := by
  rw [← formWedge_assoc, castForm_castForm, castForm_rfl]

private theorem formWedge_real_even_comm {m k : ℕ}
    (α : SmoothForm I M ℝ k) (Ψ : SmoothForm I M ℝ (2 * m)) :
    formWedge α Ψ = castForm (Nat.add_comm (2 * m) k) (formWedge Ψ α) := by
  have h := trForm_wedge_comm realIdTrace α Ψ
  have hev : (-1 : ℝ) ^ (k * (2 * m)) = 1 := Even.neg_one_pow ⟨k * m, by ring⟩
  rw [trForm_realIdTrace, trForm_realIdTrace, hev, one_smul] at h
  exact h

end Helpers

section WordDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem evalSignedWordList_nil_eq (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (d : ℕ) : evalSignedWordList τ conn d [] = 0 := by
  rw [evalSignedWordList_def, evalSignedRawList_nil, trForm_zero]

private theorem evalSignedWordList_cons_of_deg (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {d : ℕ} (s : ℤ) {L : List FormAtom} (hd : formWordDeg L = d)
    (ts : List (ℤ × List FormAtom)) :
    evalSignedWordList τ conn d ((s, L) :: ts) =
      (s : ℝ) • castForm hd (evalFormWord τ conn L) + evalSignedWordList τ conn d ts := by
  rw [evalSignedWordList_def, evalSignedRawList_cons]
  simp only [hd, ↓reduceDIte, trForm_add, trForm_smul, trForm_castForm, ← evalFormWord_def,
    ← evalSignedWordList_def]

private theorem evalSignedRawList_cast_deg (conn : SmoothForm I M A 1) {d₁ d₂ : ℕ}
    (hd : d₁ = d₂) :
    ∀ (ts : List (ℤ × List FormAtom)),
      evalSignedRawList conn d₁ ts = castForm hd.symm (evalSignedRawList conn d₂ ts)
  | [] => by simp
  | (s, N) :: ts => by
    simp only [evalSignedRawList_cons, castForm_add, evalSignedRawList_cast_deg conn hd ts]
    congr 1
    split_ifs with h1 h2 h2
    · rw [castForm_smul, castForm_castForm]
    · exact absurd (h1.trans hd) h2
    · exact absurd (h2.trans hd.symm) h1
    · simp

private theorem evalSignedRawList_map_prepend (conn : SmoothForm I M A 1) (a : FormAtom)
    (c : ℤ) (d : ℕ) :
    ∀ (ts : List (ℤ × List FormAtom)),
      evalSignedRawList conn (a.deg + d) (ts.map fun (s, N) ↦ (c * s, a :: N)) =
        (c : ℝ) • formWedge (evalFormAtom conn a) (evalSignedRawList conn d ts)
  | [] => by simp [formWedge_zero_right (A := A)]
  | (s, N) :: ts => by
    simp only [List.map_cons, evalSignedRawList_cons, formWedge_add_right, smul_add]
    rw [evalSignedRawList_map_prepend conn a c d ts]
    congr 1
    have hiff : formWordDeg (a :: N) = a.deg + d ↔ formWordDeg N = d := by
      simp only [formWordDeg_cons]; omega
    split_ifs with h1 h2 h2
    · rw [evalFormWordRaw_cons, Int.cast_mul, mul_smul, formWedge_smul_right,
        formWedge_castForm_right]; rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rw [formWedge_zero_right (A := A), smul_zero]

private theorem evalSignedRawList_derivWordTerms_eq (conn : SmoothForm I M A 1) :
    ∀ (L : List FormAtom),
      evalSignedRawList conn (formWordDeg L + 1) (derivWordTerms L) =
        mextDerivₗ I (formWordDeg L) (evalFormWordRaw conn L)
  | [] => by
    rw [derivWordTerms_nil, evalSignedRawList_nil]
    change 0 = mextDerivₗ I 0 (evalFormWordRaw conn [])
    rw [evalFormWordRaw_nil]
    exact mextDerivₗ_constOneForm.symm
  | .dw :: L => by
    have hd :
        mextDerivₗ I (formWordDeg (.dw :: L)) (evalFormWordRaw conn (.dw :: L)) =
          castForm (by simp only [formWordDeg_cons, FormAtom.deg_dw]; omega)
            (formWedge (mextDerivₗ I 1 conn)
              (mextDerivₗ I (formWordDeg L) (evalFormWordRaw conn L))) := by
      rw [evalFormWordRaw_cons, evalFormAtom_dw]
      change mextDerivₗ I (2 + formWordDeg L)
        (formWedge (mextDerivₗ I 1 conn) (evalFormWordRaw conn L)) = _
      rw [mextDerivₗ_formWedge (mextDerivₗ I 1 conn) (evalFormWordRaw conn L),
        mextDerivₗ_twice, formWedge_zero_left (A := A), castForm_zero, zero_add]
      have hev : (-1 : ℝ) ^ (2 : ℕ) = 1 := Even.neg_one_pow ⟨1, rfl⟩
      rw [hev, one_smul]; rfl
    have hmap :
        derivWordTerms (.dw :: L) =
          (derivWordTerms L).map fun (s, N) ↦ ((1 : ℤ) * s, FormAtom.dw :: N) := by
      rw [derivWordTerms_dw]; simp
    have hdeg : formWordDeg (.dw :: L) + 1 = FormAtom.dw.deg + (formWordDeg L + 1) := by
      simp only [formWordDeg_cons, FormAtom.deg_dw]; omega
    rw [hd, hmap, evalSignedRawList_cast_deg conn hdeg, evalSignedRawList_map_prepend,
      evalSignedRawList_derivWordTerms_eq conn L, evalFormAtom_dw, Int.cast_one, one_smul]
    rfl
  | .w :: L => by
    have hdeg : formWordDeg (.w :: L) + 1 = FormAtom.w.deg + (formWordDeg L + 1) := by
      simp only [formWordDeg_cons, FormAtom.deg_w]; omega
    have hmap :
        ((derivWordTerms L).map fun (s, N) ↦ (-s, FormAtom.w :: N)) =
          ((derivWordTerms L).map fun (s, N) ↦ ((-1 : ℤ) * s, FormAtom.w :: N)) := by simp
    rw [derivWordTerms_w, evalSignedRawList_cons, hmap]
    have h0 : formWordDeg (.dw :: L) = formWordDeg (.w :: L) + 1 := by
      simp only [formWordDeg_cons, FormAtom.deg_dw, FormAtom.deg_w]; omega
    simp only [h0, ↓reduceDIte]
    rw [evalSignedRawList_cast_deg conn hdeg, evalSignedRawList_map_prepend,
      evalSignedRawList_derivWordTerms_eq conn L, evalFormWordRaw_cons, evalFormWordRaw_cons,
      evalFormAtom_dw, evalFormAtom_w, castForm_smul, Int.cast_one, one_smul]
    change castForm h0 (formWedge (mextDerivₗ I 1 conn) (evalFormWordRaw conn L)) +
        ((-1 : ℤ) : ℝ) •
          castForm _ (formWedge conn (mextDerivₗ I (formWordDeg L) (evalFormWordRaw conn L))) =
      mextDerivₗ I (1 + formWordDeg L) (formWedge conn (evalFormWordRaw conn L))
    rw [mextDerivₗ_formWedge conn (evalFormWordRaw conn L)]
    have h1 : ((-1 : ℤ) : ℝ) = (-1 : ℝ) ^ (1 : ℕ) := by norm_num
    rw [h1]; rfl

/-- Exterior differentiation of a traced `(dω, ω)` differential-form word agrees with the traced
evaluation of its formal graded Leibniz list `derivWordTerms`. -/
theorem mextDerivₗ_evalFormWord (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (L : List FormAtom) :
    mextDerivₗ I (formWordDeg L) (evalFormWord τ conn L) =
      evalSignedWordList τ conn (formWordDeg L + 1) (derivWordTerms L) := by
  rw [evalFormWord_def, mextDerivₗ_trForm, evalSignedWordList_def,
    evalSignedRawList_derivWordTerms_eq]

end WordDeriv

/-! ### 2. Smooth-Form Counterexample for Ungraded Step 2 Subtraction (`D = 8`) -/

/-- Ungraded single-atom flip terms converting each `.w` factor in a `FormAtom` list to `.dw` one
at a time with uniform coefficient `-1` (omitting graded Leibniz alternating signs). -/
def ungradedFlipTerms : List FormAtom → List (ℤ × List FormAtom)
  | [] => []
  | .dw :: L => (ungradedFlipTerms L).map fun (s, M) ↦ (s, .dw :: M)
  | .w :: L => (-1, .dw :: L) :: (ungradedFlipTerms L).map fun (s, M) ↦ (s, .w :: M)

/-- The empty word produces no ungraded flip terms. -/
@[simp] theorem ungradedFlipTerms_nil : ungradedFlipTerms [] = [] := by rfl

/-- Prepending `.dw` maps `.dw :: ·` across `ungradedFlipTerms`. -/
@[simp] theorem ungradedFlipTerms_dw (L : List FormAtom) :
    ungradedFlipTerms (.dw :: L) = (ungradedFlipTerms L).map fun (s, M) ↦ (s, .dw :: M) := by
  rfl

/-- Prepending `.w` emits `(-1, .dw :: L)` followed by `.w :: ·` mapped across
`ungradedFlipTerms L`. -/
@[simp] theorem ungradedFlipTerms_w (L : List FormAtom) :
    ungradedFlipTerms (.w :: L) =
      (-1, .dw :: L) :: (ungradedFlipTerms L).map fun (s, M) ↦ (s, .w :: M) := by
  rfl

/-- Ungraded correction word list for a split `pre ++ [.dw] ++ post`, formed by flipping each `.w`
in `pre` and `post` to `.dw` with uniform coefficient `-1`. -/
def ungradedStep2Corrections (pre post : List FormAtom) : List (ℤ × List FormAtom) :=
  (ungradedFlipTerms pre).map (fun (s, pre') ↦ (s, pre' ++ [.w] ++ post)) ++
    (ungradedFlipTerms post).map (fun (s, post') ↦ (s, pre ++ [.w] ++ post'))

/-- Definitional formula for `ungradedStep2Corrections`. -/
theorem ungradedStep2Corrections_def (pre post : List FormAtom) :
    ungradedStep2Corrections pre post =
      (ungradedFlipTerms pre).map (fun (s, pre') ↦ (s, pre' ++ [.w] ++ post)) ++
        (ungradedFlipTerms post).map (fun (s, post') ↦ (s, pre ++ [.w] ++ post')) := by
  rfl

section Step2General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- On the `8`-form word `110110` (`[.w, .w] ++ [.dw] ++ [.w, .w, .dw]`), the ungraded subtraction
formula agrees with the true exterior-derivative identity because the two odd correction words
cancel each other under cyclic trace. -/
theorem ungradedStep2_holds_on_110110 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    evalFormWord τ conn [.w, .w, .dw, .w, .w, .dw] =
      castForm (by decide)
          (mextDerivₗ I 7 (evalFormWord τ conn [.w, .w, .w, .w, .w, .dw])) +
        evalSignedWordList τ conn 8
          (ungradedStep2Corrections [.w, .w] [.w, .w, .dw]) := by
  let LHS : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .w, .dw, .w, .w, .dw]
  let POT : SmoothForm I M ℝ 7 := evalFormWord τ conn [.w, .w, .w, .w, .w, .dw]
  let EA : SmoothForm I M ℝ 8 := evalFormWord τ conn [.dw, .w, .w, .w, .w, .dw]
  let OA : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .dw, .w, .w, .w, .dw]
  let OB : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .w, .w, .dw, .w, .dw]
  let EB : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .w, .w, .w, .dw, .dw]
  have hdisp : LHS = mextDerivₗ I 7 POT - EA - OA - OB - EB :=
    (example_step2_110110 τ conn).2.2.2.2.2
  have hcorr :
      evalSignedWordList τ conn 8 (ungradedStep2Corrections [.w, .w] [.w, .w, .dw]) =
        -EA - OA - OB - EB := by
    have hlist : ungradedStep2Corrections [.w, .w] [.w, .w, .dw] =
        [(-1, [.dw, .w, .w, .w, .w, .dw]), (-1, [.w, .dw, .w, .w, .w, .dw]),
          (-1, [.w, .w, .w, .dw, .w, .dw]), (-1, [.w, .w, .w, .w, .dw, .dw])] := by decide
    rw [hlist, evalSignedWordList_cons_of_deg τ conn (-1) (by decide),
      evalSignedWordList_cons_of_deg τ conn (-1) (by decide),
      evalSignedWordList_cons_of_deg τ conn (-1) (by decide),
      evalSignedWordList_cons_of_deg τ conn (-1) (by decide), evalSignedWordList_nil_eq]
    simp only [Int.cast_neg, Int.cast_one, smoothForm_neg_one_smul, add_zero]
    change -EA + (-OA + (-OB + -EB)) = -EA - OA - OB - EB; abel
  change LHS = castForm _ (mextDerivₗ I 7 POT) + _
  rw [castForm_rfl, hcorr, hdisp]; abel

/-- On the `8`-form word `00011` (`[] ++ [.dw] ++ [.dw, .dw, .w, .w]`, representing
`\mathrm{Tr}((d\omega)^3 \wedge \omega^2)`), `\mathrm{Tr}(00011)` differs from the ungraded
subtraction formula by `-(2 : ℝ) • \mathrm{Tr}((d\omega)^3 \wedge \omega^2)`. -/
theorem ungradedStep2_discrepancy_00011 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let F0 : SmoothForm I M ℝ 8 := evalFormWord τ conn [.dw, .dw, .dw, .w, .w]
    let P0 : SmoothForm I M ℝ 7 := evalFormWord τ conn [.w, .dw, .dw, .w, .w]
    F0 - (mextDerivₗ I 7 P0 +
        evalSignedWordList τ conn 8 (ungradedStep2Corrections [] [.dw, .dw, .w, .w])) =
      -(2 : ℝ) • F0 := by
  intro F0 P0
  let C1 : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .dw, .dw, .dw, .w]
  let C2 : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .dw, .dw, .w, .dw]
  have hcorr_ibp : (symbolicIBP [] [.dw, .dw, .w, .w]).correctionTerms =
      [(1, [.w, .dw, .dw, .dw, .w]), (-1, [.w, .dw, .dw, .w, .dw])] := by
    rw [symbolicIBP_def]; simp
  have htrue : F0 = mextDerivₗ I 7 P0 + (C1 + -C2) := by
    have htrue0 :
        F0 = ((1 : ℤ) : ℝ) • castForm (by decide) (mextDerivₗ I 7 P0) +
          evalSignedWordList τ conn 8 (symbolicIBP [] [.dw, .dw, .w, .w]).correctionTerms :=
      evalFormWord_symbolicIBP_split τ conn [] [.dw, .dw, .w, .w]
    rw [Int.cast_one, one_smul, castForm_rfl, hcorr_ibp,
      evalSignedWordList_cons_of_deg τ conn 1 (by decide),
      evalSignedWordList_cons_of_deg τ conn (-1) (by decide), evalSignedWordList_nil_eq] at htrue0
    simp only [Int.cast_one, Int.cast_neg, one_smul, smoothForm_neg_one_smul, add_zero] at htrue0
    exact htrue0
  have hungr :
      evalSignedWordList τ conn 8 (ungradedStep2Corrections [] [.dw, .dw, .w, .w]) =
        -C1 - C2 := by
    have hlist : ungradedStep2Corrections [] [.dw, .dw, .w, .w] =
        [(-1, [.w, .dw, .dw, .dw, .w]), (-1, [.w, .dw, .dw, .w, .dw])] := by decide
    rw [hlist, evalSignedWordList_cons_of_deg τ conn (-1) (by decide),
      evalSignedWordList_cons_of_deg τ conn (-1) (by decide), evalSignedWordList_nil_eq]
    simp only [Int.cast_neg, Int.cast_one, smoothForm_neg_one_smul, add_zero]
    change -C1 + -C2 = -C1 - C2; abel
  have hcyc : C1 = -F0 := by
    have h := evalFormWord_append_comm τ conn [.w] [.dw, .dw, .dw, .w]
    have hexp : (-1 : ℝ) ^ (formWordDeg [.w] * formWordDeg [.dw, .dw, .dw, .w]) = -1 := by
      simp only [formWordDeg_cons, formWordDeg_nil, FormAtom.deg_w, FormAtom.deg_dw]; norm_num
    simp only [List.cons_append, List.nil_append, hexp, smoothForm_neg_one_smul] at h; exact h
  rw [hungr]; nth_rw 1 [htrue]; rw [hcyc, smoothForm_neg_smul, two_smul]; abel

end Step2General

/-- Explicit smooth non-abelian `Matrix (Fin 2) (Fin 2) ℝ` connection `1`-form on `8`-dimensional
`DarbouxSpace 4`, placing `liouvilleForm 4` in entry `(0, 0)`, `darbouxOneForm 4 (0, 0)` in entry
`(0, 1)`, and `darbouxOneForm 4 (0, 1)` in entry `(1, 0)`. -/
def erratumConn8 :
    SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) (Matrix (Fin 2) (Fin 2) ℝ) 1 :=
  SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 2) 0) (liouvilleForm 4) +
    SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 2) 1) (darbouxOneForm 4 (0, 0)) +
    SmoothForm.mapCoeff (matrixSingleCLM (1 : Fin 2) 0) (darbouxOneForm 4 (0, 1))

/-- Definitional formula for `erratumConn8`. -/
theorem erratumConn8_def :
    erratumConn8 =
      SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 2) 0) (liouvilleForm 4) +
        SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 2) 1) (darbouxOneForm 4 (0, 0)) +
        SmoothForm.mapCoeff (matrixSingleCLM (1 : Fin 2) 0) (darbouxOneForm 4 (0, 1)) := by
  rfl

private theorem matrixEntryForm_erratumConn8 (i j : Fin 2) :
    matrixEntryForm erratumConn8 i j =
      if i = 0 ∧ j = 0 then liouvilleForm 4
      else if i = 0 ∧ j = 1 then darbouxOneForm 4 (0, 0)
      else if i = 1 ∧ j = 0 then darbouxOneForm 4 (0, 1)
      else 0 := by
  ext x v; rw [erratumConn8_def, matrixEntryForm_apply]
  fin_cases i <;> fin_cases j <;> simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

private theorem matrixEntryForm_mextDeriv_erratumConn8 (i j : Fin 2) :
    matrixEntryForm (mextDerivₗ 𝓘(ℝ, DarbouxSpace 4) 1 erratumConn8) i j =
      if i = 0 ∧ j = 0 then symplecticTwoForm 4 else 0 := by
  rw [matrixEntryForm_def, ← SmoothForm.mextDerivₗ_mapCoeff, ← matrixEntryForm_def,
    matrixEntryForm_erratumConn8]
  fin_cases i <;> fin_cases j <;> simp

private theorem matrixEntryForm_sq_erratumConn8 (i j : Fin 2) :
    matrixEntryForm (formWedge erratumConn8 erratumConn8) i j =
      if i = 0 ∧ j = 0 then formWedge (darbouxOneForm 4 (0, 0)) (darbouxOneForm 4 (0, 1))
      else if i = 0 ∧ j = 1 then formWedge (liouvilleForm 4) (darbouxOneForm 4 (0, 0))
      else if i = 1 ∧ j = 0 then formWedge (darbouxOneForm 4 (0, 1)) (liouvilleForm 4)
      else formWedge (darbouxOneForm 4 (0, 1)) (darbouxOneForm 4 (0, 0)) := by
  rw [matrixEntryForm_formWedge, Fin.sum_univ_two]; simp only [matrixEntryForm_erratumConn8]
  fin_cases i <;> fin_cases j <;> simp [formWedge_oneForm_self]

private theorem matrixEntryForm_wedge_dconn {k : ℕ}
    (Φ : SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) (Matrix (Fin 2) (Fin 2) ℝ) k)
    (i j : Fin 2) :
    matrixEntryForm (formWedge (mextDerivₗ 𝓘(ℝ, DarbouxSpace 4) 1 erratumConn8) Φ) i j =
      if i = 0 then formWedge (symplecticTwoForm 4) (matrixEntryForm Φ 0 j) else 0 := by
  rw [matrixEntryForm_formWedge, Fin.sum_univ_two, matrixEntryForm_mextDeriv_erratumConn8,
    matrixEntryForm_mextDeriv_erratumConn8]
  fin_cases i <;> simp

private theorem formWedge_three_eq_formPow3 {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (om β : SmoothForm I M ℝ 2) :
    formWedge om (formWedge om (formWedge om β)) = formWedge (formPow om 3) β := by
  have h3 : formPow om 3 = formWedge (formWedge om om) om := by
    rw [formPow_succ, formPow_two, formWedge_castForm_left, castForm_rfl]
  have ha1 : formWedge (formWedge (formWedge om om) om) β =
      formWedge (formWedge om om) (formWedge om β) := by
    have h := formWedge_assoc (formWedge om om) om β; rw [castForm_rfl] at h; exact h
  have ha2 : formWedge (formWedge om om) (formWedge om β) =
      formWedge om (formWedge om (formWedge om β)) := by
    have h := formWedge_assoc om om (formWedge om β); rw [castForm_rfl] at h; exact h
  rw [h3, ha1, ha2]

private theorem evalFormWordRaw_00011 {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (conn : SmoothForm I M A 1) :
    evalFormWordRaw conn [.dw, .dw, .dw, .w, .w] =
      formWedge (mextDerivₗ I 1 conn)
        (formWedge (mextDerivₗ I 1 conn)
          (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn))) := by
  have hw1 : evalFormWordRaw conn [.w] = conn := by
    rw [evalFormWordRaw_cons, evalFormWordRaw_nil, evalFormAtom_w]
    exact formWedge_constOneForm_right conn
  have hw2 : evalFormWordRaw conn [.w, .w] = formWedge conn conn := by
    rw [evalFormWordRaw_cons, hw1, evalFormAtom_w]; rfl
  rw [evalFormWordRaw_cons, evalFormWordRaw_cons, evalFormWordRaw_cons, hw2, evalFormAtom_dw]; rfl

private theorem evalFormWord_00011 {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    evalFormWord τ conn [.dw, .dw, .dw, .w, .w] =
      trForm τ (formWedge (mextDerivₗ I 1 conn)
        (formWedge (mextDerivₗ I 1 conn)
          (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn)))) := by
  rw [evalFormWord_def, evalFormWordRaw_00011]; rfl

/-- Exact formula for `\mathrm{Tr}((d\omega)^3 \wedge \omega^2)` evaluated on `erratumConn8`: it
equals `(symplecticTwoForm 4)^{∧ 3} ∧ (dx_{(0,0)} ∧ dx_{(0,1)})`. -/
theorem evalFormWord_erratumConn8_00011_eq :
    evalFormWord (matrixCyclicTrace (Fin 2)) erratumConn8 [.dw, .dw, .dw, .w, .w] =
      formWedge (formPow (symplecticTwoForm 4) 3)
        (formWedge (darbouxOneForm 4 (0, 0)) (darbouxOneForm 4 (0, 1))) := by
  have hd0 : ∀ {k : ℕ}
      (Φ : SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) (Matrix (Fin 2) (Fin 2) ℝ) k),
      matrixEntryForm (formWedge (mextDerivₗ 𝓘(ℝ, DarbouxSpace 4) 1 erratumConn8) Φ) 0 0 =
        formWedge (symplecticTwoForm 4) (matrixEntryForm Φ 0 0) := fun Φ ↦ by
    rw [matrixEntryForm_wedge_dconn]; simp only [↓reduceIte]
  have hd1 : ∀ {k : ℕ}
      (Φ : SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) (Matrix (Fin 2) (Fin 2) ℝ) k),
      matrixEntryForm (formWedge (mextDerivₗ 𝓘(ℝ, DarbouxSpace 4) 1 erratumConn8) Φ) 1 1 = 0 :=
    fun Φ ↦ by rw [matrixEntryForm_wedge_dconn]; simp
  have hsq0 : matrixEntryForm (formWedge erratumConn8 erratumConn8) 0 0 =
      formWedge (darbouxOneForm 4 (0, 0)) (darbouxOneForm 4 (0, 1)) := by
    rw [matrixEntryForm_sq_erratumConn8]; simp
  rw [evalFormWord_00011, trForm_matrix_eq_sum_diag, Fin.sum_univ_two,
    hd1, add_zero, hd0, hd0, hd0, hsq0, formWedge_three_eq_formPow3]

private theorem commRing_four_cube_mul_eq_fourth {R : Type*} [CommRing R] (x0 x1 x2 x3 : R)
    (h0 : x0 ^ 2 = 0) (h1 : x1 ^ 2 = 0) (h2 : x2 ^ 2 = 0) (h3 : x3 ^ 2 = 0) :
    4 * ((x0 + x1 + x2 + x3) ^ 3 * x0) = (x0 + x1 + x2 + x3) ^ 4 := by
  let u := x0 + x1; let v := x2 + x3
  have hu3 : u ^ 3 = 0 := by linear_combination (x0 + 3 * x1) * h0 + (3 * x0 + x1) * h1
  have hv3 : v ^ 3 = 0 := by linear_combination (x2 + 3 * x3) * h2 + (3 * x2 + x3) * h3
  have hu2x0 : u ^ 2 * x0 = 0 := by linear_combination (x0 + 2 * x1) * h0 + x0 * h1
  have hux0 : 2 * u * x0 - u ^ 2 = 0 := by linear_combination h0 - h1
  rw [show x0 + x1 + x2 + x3 = u + v by ring]
  linear_combination (4 * x0 - u - 4 * v) * hu3 + (4 * x0 - 4 * u - v) * hv3 +
    12 * v * hu2x0 + 6 * v ^ 2 * hux0

/-- The connection `erratumConn8` is non-abelian: `erratumConn8 ∧ erratumConn8 ≠ 0`. -/
theorem formWedge_erratumConn8_ne_zero : formWedge erratumConn8 erratumConn8 ≠ 0 := by
  intro h0
  let z0 : DarbouxSpace 4 := 0
  let e0 : TangentSpace 𝓘(ℝ, DarbouxSpace 4) z0 := Pi.single ((0 : Fin 4), (0 : Fin 2)) 1
  let e1 : TangentSpace 𝓘(ℝ, DarbouxSpace 4) z0 := Pi.single ((0 : Fin 4), (1 : Fin 2)) 1
  have hentry := congrArg (fun Φ ↦ (matrixEntryForm Φ 0 0).1 z0 ![e0, e1]) h0
  rw [matrixEntryForm_sq_erratumConn8] at hentry; simp only [and_self, ↓reduceIte] at hentry
  rw [formWedge_def, SmoothForm.wedgeWith_apply_one_one, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply', darbouxOneForm_apply_single, darbouxOneForm_apply_single,
    darbouxOneForm_apply_single, darbouxOneForm_apply_single] at hentry
  have he00 : e0 (0, 0) = 1 := Pi.single_eq_same _ _
  have he11 : e1 (0, 1) = 1 := Pi.single_eq_same _ _
  have he01 : e0 (0, 1) = 0 := Pi.single_eq_of_ne (by simp) _
  have he10 : e1 (0, 0) = 0 := Pi.single_eq_of_ne (by simp) _
  have hrhs : (matrixEntryForm
      (0 : SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) (Matrix (Fin 2) (Fin 2) ℝ) 2)
      0 0).1 z0 ![e0, e1] = 0 := by rw [matrixEntryForm_apply]; rfl
  rw [he00, he11, he01, he10, hrhs] at hentry; norm_num at hentry

/-- For `erratumConn8` on `DarbouxSpace 4`, `\mathrm{Tr}((d\omega)^3 \wedge \omega^2)` is a
non-zero smooth `8`-form. -/
theorem evalFormWord_erratumConn8_00011_ne_zero :
    evalFormWord (matrixCyclicTrace (Fin 2)) erratumConn8 [.dw, .dw, .dw, .w, .w] ≠ 0 := by
  intro h0
  have h0' : formWedge (formPow (symplecticTwoForm 4) 3)
      (formWedge (darbouxOneForm 4 (0, 0)) (darbouxOneForm 4 (0, 1))) = 0 := by
    have heq := evalFormWord_erratumConn8_00011_eq; rw [h0] at heq; exact heq.symm
  let B : Fin 4 → SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) ℝ 2 :=
    fun i ↦ formWedge (darbouxOneForm 4 (i, 0)) (darbouxOneForm 4 (i, 1))
  let b : Fin 4 → EvenSmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) :=
    fun i ↦ EvenSmoothForm.ofDegree 1 (B i)
  have hb_sq : ∀ i : Fin 4, b i ^ 2 = 0 := fun i ↦ by
    rw [sq, EvenSmoothForm.ofDegree_mul_ofDegree,
      formWedge_two_oneForms_sq_eq_zero (darbouxOneForm 4 (i, 0)) (darbouxOneForm 4 (i, 1)),
      castForm_zero, map_zero]
  let om := symplecticTwoForm 4
  let sEven : EvenSmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) := EvenSmoothForm.ofDegree 1 om
  have hs_eq : sEven = b 0 + b 1 + b 2 + b 3 := by
    dsimp only [sEven, om, b, B]
    rw [symplecticTwoForm_eq_sum 4, Fin.sum_univ_four, map_add, map_add, map_add]
  have hring : 4 * (sEven ^ 3 * b 0) = sEven ^ 4 := by
    rw [hs_eq]
    exact commRing_four_cube_mul_eq_fourth (b 0) (b 1) (b 2) (b 3)
      (hb_sq 0) (hb_sq 1) (hb_sq 2) (hb_sq 3)
  have hs2 : sEven ^ 2 = EvenSmoothForm.ofDegree 2 (formPow om 2) := by
    rw [sq, EvenSmoothForm.ofDegree_mul_ofDegree, formPow_two, castForm_rfl]
  have hs3 : sEven ^ 3 = EvenSmoothForm.ofDegree 3 (formPow om 3) := by
    rw [show sEven ^ 3 = sEven ^ 2 * sEven by ring, hs2,
      EvenSmoothForm.ofDegree_mul_ofDegree]; rfl
  have hs4 : sEven ^ 4 = EvenSmoothForm.ofDegree 4 (formPow om 4) := by
    rw [show sEven ^ 4 = sEven ^ 3 * sEven by ring, hs3,
      EvenSmoothForm.ofDegree_mul_ofDegree]; rfl
  have hmul0 : sEven ^ 3 * b 0 = 0 := by
    rw [hs3]
    change EvenSmoothForm.ofDegree 3 (formPow om 3) * EvenSmoothForm.ofDegree 1 (B 0) = 0
    rw [EvenSmoothForm.ofDegree_mul_ofDegree, h0', castForm_zero, map_zero]
  rw [hmul0, mul_zero] at hring
  have hcomp := congrArg (EvenSmoothForm.component 4) hring.symm
  rw [hs4, EvenSmoothForm.component_ofDegree_self, map_zero] at hcomp
  exact formPow_symplecticTwoForm_ne_zero 4 hcomp

/-- **Smooth-form counterexample to ungraded single-atom flip subtraction**: on `8`-dimensional
`DarbouxSpace 4`, the non-abelian `Matrix (Fin 2) (Fin 2) ℝ` connection `erratumConn8` has
non-vanishing `\mathrm{Tr}((d\omega)^3 \wedge \omega^2)` and therefore refutes the ungraded `-1`
flip formula on `00011` (`[] ++ [.dw] ++ [.dw, .dw, .w, .w]`). -/
theorem erratum_appB_step2_counterexample :
    Module.finrank ℝ (DarbouxSpace 4) = 8 ∧
      formWedge erratumConn8 erratumConn8 ≠ 0 ∧
      evalFormWord (matrixCyclicTrace (Fin 2)) erratumConn8 [.dw, .dw, .dw, .w, .w] ≠ 0 ∧
      evalFormWord (matrixCyclicTrace (Fin 2)) erratumConn8 [.dw, .dw, .dw, .w, .w] ≠
        castForm (by decide)
            (mextDerivₗ 𝓘(ℝ, DarbouxSpace 4) 7
              (evalFormWord (matrixCyclicTrace (Fin 2)) erratumConn8 [.w, .dw, .dw, .w, .w])) +
          evalSignedWordList (matrixCyclicTrace (Fin 2)) erratumConn8 8
            (ungradedStep2Corrections [] [.dw, .dw, .w, .w]) := by
  refine ⟨by rw [finrank_darbouxSpace], formWedge_erratumConn8_ne_zero,
    evalFormWord_erratumConn8_00011_ne_zero, fun heq ↦ ?_⟩
  rw [castForm_rfl] at heq
  let F0 : SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) ℝ 8 :=
    evalFormWord (matrixCyclicTrace (Fin 2)) erratumConn8 [.dw, .dw, .dw, .w, .w]
  let P0 : SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) ℝ 7 :=
    evalFormWord (matrixCyclicTrace (Fin 2)) erratumConn8 [.w, .dw, .dw, .w, .w]
  let U0 : SmoothForm 𝓘(ℝ, DarbouxSpace 4) (DarbouxSpace 4) ℝ 8 :=
    evalSignedWordList (matrixCyclicTrace (Fin 2)) erratumConn8 8
      (ungradedStep2Corrections [] [.dw, .dw, .w, .w])
  have hsub : F0 - (mextDerivₗ 𝓘(ℝ, DarbouxSpace 4) 7 P0 + U0) = 0 := sub_eq_zero.mpr heq
  have hdisc : F0 - (mextDerivₗ 𝓘(ℝ, DarbouxSpace 4) 7 P0 + U0) = -(2 : ℝ) • F0 :=
    ungradedStep2_discrepancy_00011 (matrixCyclicTrace (Fin 2)) erratumConn8
  have hzero : (2 : ℝ) • F0 = 0 :=
    neg_eq_zero.mp (by rw [← smoothForm_neg_smul]; exact hdisc.symm.trans hsub)
  exact evalFormWord_erratumConn8_00011_ne_zero ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)

/-! ### 3. Smooth-Form Rank-`5` Counterexample for `D = 12`, Sector `(\bar{4}, 2)` -/

/-- The six `11`-form potential words in sector `(\bar{4}, 2)` of `D = 12`:
`0`: `\omega \wedge (d\omega)^3 \wedge \omega^4`,
`1`: `\omega \wedge (d\omega)^2 \wedge \omega^4 \wedge d\omega`,
`2`: `\omega \wedge d\omega \wedge \omega^4 \wedge (d\omega)^2`,
`3`: `\omega \wedge (d\omega)^2 \wedge \omega^2 \wedge d\omega \wedge \omega^2`,
`4`: `\omega \wedge d\omega \wedge \omega^2 \wedge d\omega \wedge \omega^2 \wedge d\omega`,
`5`: `\omega \wedge d\omega \wedge \omega^2 \wedge (d\omega)^2 \wedge \omega^2`. -/
def d12PotWord : Fin 6 → List FormAtom
  | 0 => [.w, .dw, .dw, .dw, .w, .w, .w, .w] | 1 => [.w, .dw, .dw, .w, .w, .w, .w, .dw]
  | 2 => [.w, .dw, .w, .w, .w, .w, .dw, .dw] | 3 => [.w, .dw, .dw, .w, .w, .dw, .w, .w]
  | 4 => [.w, .dw, .w, .w, .dw, .w, .w, .dw] | 5 => [.w, .dw, .w, .w, .dw, .dw, .w, .w]

/-- First potential word `\omega \wedge (d\omega)^3 \wedge \omega^4`. -/
@[simp] theorem d12PotWord_zero : d12PotWord 0 = [.w, .dw, .dw, .dw, .w, .w, .w, .w] := by rfl
/-- Second potential word `\omega \wedge (d\omega)^2 \wedge \omega^4 \wedge d\omega`. -/
@[simp] theorem d12PotWord_one : d12PotWord 1 = [.w, .dw, .dw, .w, .w, .w, .w, .dw] := by rfl
/-- Third potential word `\omega \wedge d\omega \wedge \omega^4 \wedge (d\omega)^2`. -/
@[simp] theorem d12PotWord_two : d12PotWord 2 = [.w, .dw, .w, .w, .w, .w, .dw, .dw] := by rfl
/-- Fourth potential word `\omega \wedge (d\omega)^2 \wedge \omega^2 \wedge d\omega \wedge
\omega^2`. -/
@[simp] theorem d12PotWord_three : d12PotWord 3 = [.w, .dw, .dw, .w, .w, .dw, .w, .w] := by rfl
/-- Fifth potential word `\omega \wedge d\omega \wedge \omega^2 \wedge d\omega \wedge \omega^2
\wedge d\omega`. -/
@[simp] theorem d12PotWord_four : d12PotWord 4 = [.w, .dw, .w, .w, .dw, .w, .w, .dw] := by rfl
/-- Sixth potential word `\omega \wedge d\omega \wedge \omega^2 \wedge (d\omega)^2 \wedge
\omega^2`. -/
@[simp] theorem d12PotWord_five : d12PotWord 5 = [.w, .dw, .w, .w, .dw, .dw, .w, .w] := by rfl

/-- Each of the six potential words `d12PotWord r` has exterior degree `11`. -/
@[simp] theorem formWordDeg_d12PotWord (r : Fin 6) : formWordDeg (d12PotWord r) = 11 := by
  fin_cases r <;> decide

/-- The six `12`-form total-derivative functionals `conn ↦ d(\mathrm{Tr}(d12PotWord r))` on smooth
`Matrix (Fin 12) (Fin 12) ℝ` connection `1`-forms over `12`-dimensional `DarbouxSpace 6`. -/
def d12TotalDeriv (r : Fin 6)
    (conn : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) (Matrix (Fin 12) (Fin 12) ℝ) 1) :
    SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 12 :=
  castForm (by rw [formWordDeg_d12PotWord])
    (mextDerivₗ 𝓘(ℝ, DarbouxSpace 6) (formWordDeg (d12PotWord r))
      (evalFormWord (matrixCyclicTrace (Fin 12)) conn (d12PotWord r)))

/-- Definitional formula for `d12TotalDeriv`. -/
theorem d12TotalDeriv_def (r : Fin 6)
    (conn : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) (Matrix (Fin 12) (Fin 12) ℝ) 1) :
    d12TotalDeriv r conn =
      castForm (by rw [formWordDeg_d12PotWord])
        (mextDerivₗ 𝓘(ℝ, DarbouxSpace 6) (formWordDeg (d12PotWord r))
           (evalFormWord (matrixCyclicTrace (Fin 12)) conn (d12PotWord r))) := by rfl

/-- Expansion of `d12TotalDeriv r conn` as the traced evaluation of
`derivWordTerms (d12PotWord r)` in degree `12`. -/
theorem d12TotalDeriv_eq_evalSignedWordList (r : Fin 6)
    (conn : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) (Matrix (Fin 12) (Fin 12) ℝ) 1) :
    d12TotalDeriv r conn =
      evalSignedWordList (matrixCyclicTrace (Fin 12)) conn 12
        (derivWordTerms (d12PotWord r)) := by
  rw [d12TotalDeriv_def, mextDerivₗ_evalFormWord, evalSignedWordList_def, evalSignedWordList_def,
    ← trForm_castForm]; congr 1
  have hd : formWordDeg (d12PotWord r) + 1 = 12 := by rw [formWordDeg_d12PotWord]
  rw [evalSignedRawList_cast_deg conn hd, castForm_castForm, castForm_rfl]

section FourTermRelation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Exterior derivative of `\mathrm{Tr}((d\omega)^2 \wedge \omega^6)` decomposes into the
alternating combination `u_2 - u_3 + u_4 - u_6` of four `11`-form potential words. -/
theorem mextDerivₗ_dw2_w6_eq_four_potentials (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 10 (evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w, .w, .w]) =
      castForm (formWordDeg_d12PotWord 1) (evalFormWord τ conn (d12PotWord 1)) -
        castForm (formWordDeg_d12PotWord 2) (evalFormWord τ conn (d12PotWord 2)) +
        castForm (formWordDeg_d12PotWord 3) (evalFormWord τ conn (d12PotWord 3)) -
        castForm (formWordDeg_d12PotWord 5) (evalFormWord τ conn (d12PotWord 5)) := by
  let T1 : SmoothForm I M ℝ 11 := evalFormWord τ conn [.dw, .dw, .dw, .w, .w, .w, .w, .w]
  let T2 : SmoothForm I M ℝ 11 := evalFormWord τ conn [.dw, .dw, .w, .dw, .w, .w, .w, .w]
  let T3 : SmoothForm I M ℝ 11 := evalFormWord τ conn [.dw, .dw, .w, .w, .dw, .w, .w, .w]
  let T4 : SmoothForm I M ℝ 11 := evalFormWord τ conn [.dw, .dw, .w, .w, .w, .dw, .w, .w]
  let T5 : SmoothForm I M ℝ 11 := evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w, .dw, .w]
  let T6 : SmoothForm I M ℝ 11 := evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w, .w, .dw]
  let U1 := castForm (formWordDeg_d12PotWord 1) (evalFormWord τ conn (d12PotWord 1))
  let U2 := castForm (formWordDeg_d12PotWord 2) (evalFormWord τ conn (d12PotWord 2))
  let U3 := castForm (formWordDeg_d12PotWord 3) (evalFormWord τ conn (d12PotWord 3))
  let U5 := castForm (formWordDeg_d12PotWord 5) (evalFormWord τ conn (d12PotWord 5))
  have hd_eq : (mextDerivₗ I 10 (evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w, .w, .w]) :
      SmoothForm I M ℝ 11) =
    evalSignedWordList τ conn 11 (derivWordTerms [.dw, .dw, .w, .w, .w, .w, .w, .w]) :=
    mextDerivₗ_evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w, .w, .w]
  have hlist : derivWordTerms [.dw, .dw, .w, .w, .w, .w, .w, .w] =
      [(1, [.dw, .dw, .dw, .w, .w, .w, .w, .w]), (-1, [.dw, .dw, .w, .dw, .w, .w, .w, .w]),
        (1, [.dw, .dw, .w, .w, .dw, .w, .w, .w]), (-1, [.dw, .dw, .w, .w, .w, .dw, .w, .w]),
        (1, [.dw, .dw, .w, .w, .w, .w, .dw, .w]), (-1, [.dw, .dw, .w, .w, .w, .w, .w, .dw])] := by
    simp
  rw [hd_eq, hlist, evalSignedWordList_cons_of_deg τ conn 1 (by decide),
    evalSignedWordList_cons_of_deg τ conn (-1) (by decide),
    evalSignedWordList_cons_of_deg τ conn 1 (by decide),
    evalSignedWordList_cons_of_deg τ conn (-1) (by decide),
    evalSignedWordList_cons_of_deg τ conn 1 (by decide),
    evalSignedWordList_cons_of_deg τ conn (-1) (by decide), evalSignedWordList_nil_eq]
  simp only [Int.cast_one, Int.cast_neg, one_smul, smoothForm_neg_one_smul, add_zero]
  have hc6 : T6 = T1 := by
    have h := evalFormWord_append_comm τ conn [.dw, .dw, .w, .w, .w, .w, .w] [.dw]
    rw [Even.neg_one_pow ⟨9, by decide⟩, one_smul] at h; exact h
  have hc2 : T2 = U2 := by
    have h := evalFormWord_append_comm τ conn [.dw, .dw] [.w, .dw, .w, .w, .w, .w]
    rw [Even.neg_one_pow ⟨14, by decide⟩, one_smul] at h; exact h
  have hc3 : T3 = U3 := by
    have h := evalFormWord_append_comm τ conn [.dw, .dw, .w, .w, .dw, .w, .w] [.w]
    rw [Even.neg_one_pow ⟨5, by decide⟩, one_smul] at h; exact h
  have hc4 : T4 = U5 := by
    have h := evalFormWord_append_comm τ conn [.dw, .dw, .w, .w] [.w, .dw, .w, .w]
    rw [Even.neg_one_pow ⟨15, by decide⟩, one_smul] at h; exact h
  have hc5 : T5 = U1 := by
    have h := evalFormWord_append_comm τ conn [.dw, .dw, .w, .w, .w, .w, .dw] [.w]
    rw [Even.neg_one_pow ⟨5, by decide⟩, one_smul] at h; exact h
  change T1 + (-T2 + (T3 + (-T4 + (T5 + -T6)))) = U1 - U2 + U3 - U5
  rw [hc6, hc2, hc3, hc4, hc5]; abel

end FourTermRelation

/-- Exact four-term linear dependence `-d u_2 + d u_3 - d u_4 + d u_6 = 0` among the `12`-form
total-derivative functionals `d12TotalDeriv`, deduced from `d^2 = 0` on
`\mathrm{Tr}((d\omega)^2 \wedge \omega^6)`. -/
theorem d12TotalDeriv_four_term_rel
    (conn : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) (Matrix (Fin 12) (Fin 12) ℝ) 1) :
    -d12TotalDeriv 1 conn + d12TotalDeriv 2 conn - d12TotalDeriv 3 conn +
        d12TotalDeriv 5 conn = 0 := by
  have hd := congrArg (mextDerivₗ 𝓘(ℝ, DarbouxSpace 6) 11)
    (mextDerivₗ_dw2_w6_eq_four_potentials (I := 𝓘(ℝ, DarbouxSpace 6))
      (matrixCyclicTrace (Fin 12)) conn)
  have h20 : mextDerivₗ 𝓘(ℝ, DarbouxSpace 6) 11
      (mextDerivₗ 𝓘(ℝ, DarbouxSpace 6) 10
        (evalFormWord (matrixCyclicTrace (Fin 12)) conn
          [.dw, .dw, .w, .w, .w, .w, .w, .w])) = 0 := mextDerivₗ_twice _
  rw [h20, map_sub, map_add, map_sub, mextDerivₗ_castForm, mextDerivₗ_castForm,
    mextDerivₗ_castForm, mextDerivₗ_castForm, ← d12TotalDeriv_def, ← d12TotalDeriv_def,
    ← d12TotalDeriv_def, ← d12TotalDeriv_def] at hd
  calc -d12TotalDeriv 1 conn + d12TotalDeriv 2 conn - d12TotalDeriv 3 conn + d12TotalDeriv 5 conn
      = -(d12TotalDeriv 1 conn - d12TotalDeriv 2 conn + d12TotalDeriv 3 conn -
          d12TotalDeriv 5 conn) := by abel
    _ = 0 := by rw [← hd, neg_zero]

/-- Functional identity expressing the sixth total-derivative functional `d12TotalDeriv 5` as
`d12TotalDeriv 1 - d12TotalDeriv 2 + d12TotalDeriv 3`. -/
theorem d12TotalDeriv_five_eq :
    d12TotalDeriv 5 = d12TotalDeriv 1 - d12TotalDeriv 2 + d12TotalDeriv 3 := by
  ext conn : 1; simp only [Pi.add_apply, Pi.sub_apply]
  have h := d12TotalDeriv_four_term_rel conn
  calc d12TotalDeriv 5 conn
      = (-d12TotalDeriv 1 conn + d12TotalDeriv 2 conn - d12TotalDeriv 3 conn +
          d12TotalDeriv 5 conn) +
          (d12TotalDeriv 1 conn - d12TotalDeriv 2 conn + d12TotalDeriv 3 conn) := by abel
    _ = d12TotalDeriv 1 conn - d12TotalDeriv 2 conn + d12TotalDeriv 3 conn := by rw [h, zero_add]

/-! ### 4. Zero-Shuffle `8`-Cycle Evaluation on `DarbouxSpace 6` and Linear Independence -/

private def emb8 (k : Fin 8) : Fin 12 := ⟨k.1, by omega⟩
private def shift8 (s : Fin 8) (j : ℕ) : Fin 8 := ⟨(s.1 + j) % 8, by omega⟩
private def next8 (k : Fin 8) : Fin 12 := emb8 (shift8 k 1)
private theorem emb8_inj {a b : Fin 8} (h : emb8 a = emb8 b) : a = b := by
  cases a; cases b; cases h; rfl
private theorem shift8_eight (s : Fin 8) : shift8 s 8 = s := by
  apply Fin.ext; change (s.1 + 8) % 8 = s.1; omega
private theorem shift8_add (s : Fin 8) (a b : ℕ) : shift8 (shift8 s a) b = shift8 s (a + b) := by
  apply Fin.ext; change ((s.1 + a) % 8 + b) % 8 = (s.1 + (a + b)) % 8; omega

private def wSlotIdx (wSlots : Fin 4 → Fin 8) (k : Fin 8) : Option (Fin 4) :=
  if k = wSlots 0 then some 0 else if k = wSlots 1 then some 1
  else if k = wSlots 2 then some 2 else if k = wSlots 3 then some 3 else none

private def patOfSlots (wSlots : Fin 4 → Fin 8) (k : Fin 8) : FormAtom :=
  match wSlotIdx wSlots k with | some _ => .w | none => .dw

private def alphaForm (p q : Fin 6) :
    Fin 4 → SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 1
  | 0 => darbouxOneForm 6 (p, 0) | 1 => darbouxOneForm 6 (p, 1)
  | 2 => darbouxOneForm 6 (q, 0) | 3 => darbouxOneForm 6 (q, 1)

private theorem mextDerivₗ_alphaForm (p q : Fin 6) (j : Fin 4) :
    mextDerivₗ 𝓘(ℝ, DarbouxSpace 6) 1 (alphaForm p q j) = 0 := by
  fin_cases j <;> simp [alphaForm]

private def slotOneForm (wSlots : Fin 4 → Fin 8) (p q : Fin 6) (k : Fin 8) :
    SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 1 :=
  match wSlotIdx wSlots k with | some j => alphaForm p q j | none => liouvilleForm 6

private def cycleConn12 (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) (Matrix (Fin 12) (Fin 12) ℝ) 1 :=
  ∑ k : Fin 8,
    SmoothForm.mapCoeff (matrixSingleCLM (emb8 k) (next8 k)) (slotOneForm wSlots p q k)

private def slotAtomForm (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    (a : FormAtom) → Fin 8 → SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ a.deg
  | .dw, k => mextDerivₗ 𝓘(ℝ, DarbouxSpace 6) 1 (slotOneForm wSlots p q k)
  | .w, k => slotOneForm wSlots p q k

private theorem evalFormAtom_cycleConn12 (wSlots : Fin 4 → Fin 8) (p q : Fin 6) (a : FormAtom) :
    evalFormAtom (cycleConn12 wSlots p q) a =
      ∑ k : Fin 8,
        SmoothForm.mapCoeff (matrixSingleCLM (emb8 k) (next8 k))
          (slotAtomForm wSlots p q a k) := by
  cases a
  · rw [evalFormAtom_dw, cycleConn12, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SmoothForm.mextDerivₗ_mapCoeff]; rfl
  · rw [evalFormAtom_w]; rfl

private def chainForm (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    (L : List FormAtom) → Fin 8 →
      SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ (formWordDeg L)
  | [], _ => constOneForm
  | a :: L, s => formWedge (slotAtomForm wSlots p q a s) (chainForm wSlots p q L (shift8 s 1))

private theorem evalFormWordRaw_cycleConn12_nonempty (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    ∀ (L : List FormAtom), L ≠ [] →
      evalFormWordRaw (cycleConn12 wSlots p q) L =
        ∑ s : Fin 8,
          SmoothForm.mapCoeff (matrixSingleCLM (emb8 s) (emb8 (shift8 s L.length)))
            (chainForm wSlots p q L s)
  | [], hne => absurd rfl hne
  | [a], _ => by
    rw [evalFormWordRaw_cons, evalFormWordRaw_nil]
    change formWedge (evalFormAtom (cycleConn12 wSlots p q) a)
        (constOneForm : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6)
          (Matrix (Fin 12) (Fin 12) ℝ) 0) =
      ∑ s : Fin 8, SmoothForm.mapCoeff (matrixSingleCLM (emb8 s) (emb8 (shift8 s 1)))
        (formWedge (slotAtomForm wSlots p q a s)
          (constOneForm : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 0))
    rw [formWedge_constOneForm_right, evalFormAtom_cycleConn12]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [formWedge_constOneForm_right]; rfl
  | a :: b :: L, _ => by
    have hmain :
        formWedge (evalFormAtom (cycleConn12 wSlots p q) a)
            (evalFormWordRaw (cycleConn12 wSlots p q) (b :: L)) =
          ∑ k : Fin 8,
            SmoothForm.mapCoeff (matrixSingleCLM (emb8 k) (emb8 (shift8 k (a :: b :: L).length)))
              (formWedge (slotAtomForm wSlots p q a k)
                (chainForm wSlots p q (b :: L) (shift8 k 1))) := by
      rw [evalFormWordRaw_cycleConn12_nonempty wSlots p q (b :: L) (by simp),
        evalFormAtom_cycleConn12, map_sum formWedge, LinearMap.sum_apply]
      simp_rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (shift8 k 1)]
      · simp only [formWedge_mapCoeff_matrixSingle, next8, ↓reduceIte, shift8_add]
        rw [Nat.add_comm 1 (b :: L).length]; rfl
      · intro s _ hsk
        rw [formWedge_mapCoeff_matrixSingle, ite_eq_right_iff]
        exact fun heq ↦ absurd (emb8_inj heq.symm) hsk
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    exact (evalFormWordRaw_cons (cycleConn12 wSlots p q) a (b :: L)).trans hmain

private theorem evalFormWord_cycleConn12_len8 (wSlots : Fin 4 → Fin 8) (p q : Fin 6)
    (L : List FormAtom) (hlen : L.length = 8) :
    evalFormWord (matrixCyclicTrace (Fin 12)) (cycleConn12 wSlots p q) L =
      ∑ s : Fin 8, chainForm wSlots p q L s := by
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  rw [evalFormWord_def, evalFormWordRaw_cycleConn12_nonempty wSlots p q L hne,
    trForm_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← trForm_def, hlen, shift8_eight, trForm_mapCoeff_matrixSingle]; simp only [↓reduceIte]

private def slotModelForm (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    (a : FormAtom) → Fin 8 → SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ a.deg
  | .dw, k => match wSlotIdx wSlots k with | some _ => 0 | none => symplecticTwoForm 6
  | .w, k => match wSlotIdx wSlots k with | some j => alphaForm p q j | none => 0

private theorem smoothForm_sum_eval_at {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (s : Finset ι) (f : ι → SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) F k)
    (x : DarbouxSpace 6) : (∑ i ∈ s, f i).1 x = ∑ i ∈ s, (f i).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]; exact congrArg ((f j).1 x + ·) ih

private theorem liouvilleForm_eval_zero : (liouvilleForm 6).1 (0 : DarbouxSpace 6) = 0 := by
  ext v; rw [liouvilleForm_def, smoothForm_sum_eval_at, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [castForm_apply, formWedge_def, SmoothForm.wedgeWith_flip,
    SmoothForm.wedgeWith_apply_zero_right, darbouxCoordForm_apply]; simp

private theorem slotAtomForm_eval_zero (wSlots : Fin 4 → Fin 8) (p q : Fin 6)
    (a : FormAtom) (k : Fin 8) :
    (slotAtomForm wSlots p q a k).1 0 = (slotModelForm wSlots p q a k).1 0 := by
  cases a <;> rcases h : wSlotIdx wSlots k with _ | j <;>
    simp only [slotAtomForm, slotModelForm, slotOneForm, h]
  · exact congrArg (fun Φ ↦ Φ.1 0) (mextDerivₗ_liouvilleForm 6)
  · exact congrArg (fun Φ ↦ Φ.1 0) (mextDerivₗ_alphaForm p q j)
  · exact liouvilleForm_eval_zero

private theorem formWedge_eval_congr {k l : ℕ}
    {α₁ α₂ : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ k}
    {β₁ β₂ : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ l}
    {x : DarbouxSpace 6} (hα : α₁.1 x = α₂.1 x) (hβ : β₁.1 x = β₂.1 x) :
    (formWedge α₁ β₁).1 x = (formWedge α₂ β₂).1 x := by
  ext v; rw [formWedge_def, formWedge_def, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply,
    hα, hβ]

private def chainModelAux (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    (L : List FormAtom) → List (Fin 8) →
      SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ (formWordDeg L)
  | [], _ => constOneForm
  | _ :: _, [] => 0
  | a :: L, k :: ks => formWedge (slotModelForm wSlots p q a k) (chainModelAux wSlots p q L ks)

private def shiftRangeList (s : Fin 8) : ℕ → List (Fin 8)
  | 0 => []
  | n + 1 => s :: shiftRangeList (shift8 s 1) n

private theorem chainForm_eval_zero_eq_model (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    ∀ (L : List FormAtom) (s : Fin 8),
      (chainForm wSlots p q L s).1 0 =
        (chainModelAux wSlots p q L (shiftRangeList s L.length)).1 0
  | [], _ => rfl
  | a :: L, s => by
    dsimp only [chainForm, List.length_cons, shiftRangeList, chainModelAux]
    exact formWedge_eval_congr (slotAtomForm_eval_zero wSlots p q a s)
      (chainForm_eval_zero_eq_model wSlots p q L (shift8 s 1))

private def atomDwCount : List FormAtom → ℕ
  | [] => 0
  | .dw :: L => atomDwCount L + 1
  | .w :: L => atomDwCount L

private def wIndices (wSlots : Fin 4 → Fin 8) : List (Fin 8) → List (Fin 4)
  | [] => []
  | k :: ks =>
    match wSlotIdx wSlots k with
    | some j => j :: wIndices wSlots ks
    | none => wIndices wSlots ks

private def wedgeAlphaList (p q : Fin 6) :
    (js : List (Fin 4)) → SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ js.length
  | [] => constOneForm
  | j :: js =>
    castForm (Nat.add_comm 1 js.length) (formWedge (alphaForm p q j) (wedgeAlphaList p q js))

private theorem formWordDeg_map_patOfSlots (wSlots : Fin 4 → Fin 8) :
    ∀ (ks : List (Fin 8)),
      2 * atomDwCount (ks.map (patOfSlots wSlots)) + (wIndices wSlots ks).length =
        formWordDeg (ks.map (patOfSlots wSlots))
  | [] => rfl
  | k :: ks => by
    have ih := formWordDeg_map_patOfSlots wSlots ks
    rcases h : wSlotIdx wSlots k with _ | j
    · simp only [List.map_cons, patOfSlots, wIndices, h, atomDwCount, formWordDeg_cons,
        FormAtom.deg_dw]; omega
    · simp only [List.map_cons, patOfSlots, wIndices, h, atomDwCount, List.length_cons,
        formWordDeg_cons, FormAtom.deg_w]; omega

private theorem deg_eq_of_pat_eq {wSlots : Fin 4 → Fin 8} {ks : List (Fin 8)}
    {L : List FormAtom} (h : L = ks.map (patOfSlots wSlots)) :
    2 * atomDwCount L + (wIndices wSlots ks).length = formWordDeg L := by
  subst h; exact formWordDeg_map_patOfSlots wSlots ks

private theorem slotModelForm_eq_zero_of_ne (wSlots : Fin 4 → Fin 8) (p q : Fin 6)
    {a : FormAtom} {k : Fin 8} (hne : a ≠ patOfSlots wSlots k) :
    slotModelForm wSlots p q a k = 0 := by
  rcases h : wSlotIdx wSlots k with _ | j <;> cases a <;>
    simp [patOfSlots, slotModelForm, h] at hne ⊢

private theorem castForm_wedgeAlphaList_eq {m d : ℕ}
    (α : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ m) (p q : Fin 6)
    {js₁ js₂ : List (Fin 4)} (hjs : js₁ = js₂)
    (h₁ : m + js₁.length = d) (h₂ : m + js₂.length = d) :
    castForm h₁ (formWedge α (wedgeAlphaList p q js₁)) =
      castForm h₂ (formWedge α (wedgeAlphaList p q js₂)) := by
  subst hjs; rfl

private theorem chainModelAux_eq_ite (wSlots : Fin 4 → Fin 8) (p q : Fin 6) :
    ∀ (ks : List (Fin 8)) (L : List FormAtom), L.length = ks.length →
      chainModelAux wSlots p q L ks =
        if h : L = ks.map (patOfSlots wSlots) then
          castForm (deg_eq_of_pat_eq h)
            (formWedge (formPow (symplecticTwoForm 6) (atomDwCount L))
              (wedgeAlphaList p q (wIndices wSlots ks)))
        else 0
  | [], [], _ => by
    split_ifs with h
    · dsimp only [chainModelAux, atomDwCount, wIndices, wedgeAlphaList, List.length_nil]
      change constOneForm = castForm _
        (formWedge (formPow (symplecticTwoForm 6) 0)
          (constOneForm : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 0))
      rw [formPow_zero, formWedge_constOneForm_right, castForm_rfl]
    · exact absurd rfl h
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | k :: ks, a :: L, hlen => by
    have hlen' : L.length = ks.length := Nat.succ.inj hlen
    split_ifs with hcons
    · have ha : a = patOfSlots wSlots k := (List.cons.inj hcons).1
      have hL : L = ks.map (patOfSlots wSlots) := (List.cons.inj hcons).2
      rcases hidx : wSlotIdx wSlots k with _ | j
      · have ha' : a = .dw := ha.trans (by simp [patOfSlots, hidx])
        subst ha'
        have hlhs : chainModelAux wSlots p q (.dw :: L) (k :: ks) =
            formWedge (symplecticTwoForm 6) (chainModelAux wSlots p q L ks) :=
          congrArg (fun α : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 2 ↦
            formWedge α (chainModelAux wSlots p q L ks)) (by simp [slotModelForm, hidx])
        have hstep :
            formWedge (symplecticTwoForm 6) (chainModelAux wSlots p q L ks) =
              castForm
                (show 2 * (atomDwCount L + 1) + (wIndices wSlots ks).length = 2 + formWordDeg L by
                  have hd := deg_eq_of_pat_eq hL; omega)
                (formWedge (formPow (symplecticTwoForm 6) (atomDwCount L + 1))
                  (wedgeAlphaList p q (wIndices wSlots ks))) := by
          rw [chainModelAux_eq_ite wSlots p q ks L hlen']; simp only [hL, ↓reduceDIte]
          rw [formWedge_castForm_right, ← formWedge_assoc,
            ← formWedge_self_formPow (symplecticTwoForm 6) (atomDwCount L),
            formWedge_castForm_left]
          simp only [castForm_castForm]
        have hw : wIndices wSlots (k :: ks) = wIndices wSlots ks := by simp [wIndices, hidx]
        exact hlhs.trans (hstep.trans
          (castForm_wedgeAlphaList_eq (formPow (symplecticTwoForm 6) (atomDwCount L + 1)) p q
            hw.symm _ (deg_eq_of_pat_eq hcons)))
      · have ha' : a = .w := ha.trans (by simp [patOfSlots, hidx])
        subst ha'
        have hlhs : chainModelAux wSlots p q (.w :: L) (k :: ks) =
            formWedge (alphaForm p q j) (chainModelAux wSlots p q L ks) :=
          congrArg (fun α : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 1 ↦
            formWedge α (chainModelAux wSlots p q L ks)) (by simp [slotModelForm, hidx])
        have hstep :
            formWedge (alphaForm p q j) (chainModelAux wSlots p q L ks) =
              castForm
                (show 2 * atomDwCount L + (j :: wIndices wSlots ks).length = 1 + formWordDeg L by
                  have hd := deg_eq_of_pat_eq hL; simp only [List.length_cons]; omega)
                (formWedge (formPow (symplecticTwoForm 6) (atomDwCount L))
                  (wedgeAlphaList p q (j :: wIndices wSlots ks))) := by
          rw [chainModelAux_eq_ite wSlots p q ks L hlen']; simp only [hL, ↓reduceDIte]
          dsimp only [wedgeAlphaList]
          rw [formWedge_castForm_right, ← formWedge_assoc,
            formWedge_real_even_comm (alphaForm p q j)
              (formPow (symplecticTwoForm 6) (atomDwCount L)),
            formWedge_castForm_left, formWedge_assoc', formWedge_castForm_right]
          simp only [castForm_castForm]
        have hw : wIndices wSlots (k :: ks) = j :: wIndices wSlots ks := by simp [wIndices, hidx]
        exact hlhs.trans (hstep.trans
          (castForm_wedgeAlphaList_eq (formPow (symplecticTwoForm 6) (atomDwCount L)) p q
            hw.symm _ (deg_eq_of_pat_eq (L := .w :: L) hcons)))
    · by_cases hL : L = ks.map (patOfSlots wSlots)
      · have ha : a ≠ patOfSlots wSlots k := fun ha ↦ hcons (by simp [ha, hL])
        change formWedge (slotModelForm wSlots p q a k) (chainModelAux wSlots p q L ks) =
          (0 : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ (a.deg + formWordDeg L))
        rw [slotModelForm_eq_zero_of_ne wSlots p q ha, formWedge_zero_left]
      · change formWedge (slotModelForm wSlots p q a k) (chainModelAux wSlots p q L ks) =
          (0 : SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ (a.deg + formWordDeg L))
        rw [chainModelAux_eq_ite wSlots p q ks L hlen']; simp only [hL, ↓reduceDIte]
        rw [formWedge_zero_right]

private def rotFourSign : List (Fin 4) → Option ℤ
  | [0, 1, 2, 3] => some 1 | [1, 2, 3, 0] => some (-1)
  | [2, 3, 0, 1] => some 1 | [3, 0, 1, 2] => some (-1)
  | _ => none

private def wedgeFour1 {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (α₀ α₁ α₂ α₃ : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 4 :=
  formWedge α₀ (formWedge α₁ (formWedge α₂ α₃))

private theorem wedgeFour1_cycle {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (α₀ α₁ α₂ α₃ : SmoothForm I M ℝ 1) :
    wedgeFour1 α₁ α₂ α₃ α₀ = -wedgeFour1 α₀ α₁ α₂ α₃ := by
  dsimp only [wedgeFour1]
  have hcomm := trForm_wedge_comm realIdTrace α₀ (formWedge α₁ (formWedge α₂ α₃))
  rw [trForm_realIdTrace, trForm_realIdTrace] at hcomm
  have hexp : (-1 : ℝ) ^ (1 * (1 + (1 + 1))) = -1 := by norm_num
  rw [hexp, smoothForm_neg_one_smul, castForm_rfl] at hcomm
  have ha1 : formWedge (formWedge α₁ (formWedge α₂ α₃)) α₀ =
      formWedge α₁ (formWedge (formWedge α₂ α₃) α₀) := by
    have h := formWedge_assoc α₁ (formWedge α₂ α₃) α₀; rw [castForm_rfl] at h; exact h
  have ha2 : formWedge (formWedge α₂ α₃) α₀ = formWedge α₂ (formWedge α₃ α₀) := by
    have h := formWedge_assoc α₂ α₃ α₀; rw [castForm_rfl] at h; exact h
  rw [ha1, ha2] at hcomm; rw [hcomm, neg_neg]

private theorem wedgeAlphaList_four_eq (p q : Fin 6) (i₀ i₁ i₂ i₃ : Fin 4) :
    wedgeAlphaList p q [i₀, i₁, i₂, i₃] =
      wedgeFour1 (alphaForm p q i₀) (alphaForm p q i₁) (alphaForm p q i₂) (alphaForm p q i₃) := by
  dsimp only [wedgeAlphaList, wedgeFour1, List.length_cons, List.length_nil]
  simp only [castForm_rfl, formWedge_constOneForm_right]

private theorem wedgeAlphaList_of_rotFourSign (p q : Fin 6) {js : List (Fin 4)} {sgn : ℤ}
    (hrot : rotFourSign js = some sgn) :
    ∃ hlen : js.length = 4,
      castForm hlen (wedgeAlphaList p q js) =
        (sgn : ℝ) • wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
          (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1)) := by
  match js, hrot with
  | [0, 1, 2, 3], rfl =>
    exact ⟨rfl, by rw [castForm_rfl, wedgeAlphaList_four_eq, Int.cast_one, one_smul]; rfl⟩
  | [1, 2, 3, 0], rfl =>
    exact ⟨rfl, by rw [castForm_rfl, wedgeAlphaList_four_eq, wedgeFour1_cycle, Int.cast_neg,
      Int.cast_one, smoothForm_neg_one_smul]; rfl⟩
  | [2, 3, 0, 1], rfl =>
    exact ⟨rfl, by rw [castForm_rfl, wedgeAlphaList_four_eq, wedgeFour1_cycle, wedgeFour1_cycle,
      neg_neg, Int.cast_one, one_smul]; rfl⟩
  | [3, 0, 1, 2], rfl =>
    exact ⟨rfl, by rw [castForm_rfl, wedgeAlphaList_four_eq, wedgeFour1_cycle, wedgeFour1_cycle,
      wedgeFour1_cycle, neg_neg, Int.cast_neg, Int.cast_one, smoothForm_neg_one_smul]; rfl⟩

private def shiftCoeff (wSlots : Fin 4 → Fin 8) (L : List FormAtom) (s : Fin 8) : ℤ :=
  if L == (shiftRangeList s 8).map (patOfSlots wSlots) then
    (rotFourSign (wIndices wSlots (shiftRangeList s 8))).getD 0
  else 0

private def wordCycleCoeff (wSlots : Fin 4 → Fin 8) (L : List FormAtom) : ℤ :=
  ((List.finRange 8).map (shiftCoeff wSlots L)).sum

private theorem wordCycleCoeff_eq_sum (wSlots : Fin 4 → Fin 8) (L : List FormAtom) :
    wordCycleCoeff wSlots L = ∑ s : Fin 8, shiftCoeff wSlots L s := by
  rw [wordCycleCoeff, ← Fin.sum_univ_def]

private def signedListCycleCoeff (wSlots : Fin 4 → Fin 8) : List (ℤ × List FormAtom) → ℤ
  | [] => 0
  | (c, L) :: ts => c * wordCycleCoeff wSlots L + signedListCycleCoeff wSlots ts

private def localDerivTerms : List FormAtom → List (ℤ × List FormAtom)
  | [] => []
  | .dw :: L => (localDerivTerms L).map fun (s, M) ↦ (s, .dw :: M)
  | .w :: L => (1, .dw :: L) :: (localDerivTerms L).map fun (s, M) ↦ (-s, .w :: M)

private theorem localDerivTerms_eq : ∀ L : List FormAtom, localDerivTerms L = derivWordTerms L
  | [] => by rw [localDerivTerms, derivWordTerms_nil]
  | .dw :: L => by rw [localDerivTerms, derivWordTerms_dw, localDerivTerms_eq L]
  | .w :: L => by rw [localDerivTerms, derivWordTerms_w, localDerivTerms_eq L]

private def darbouxBasis6 : Fin 12 → TangentSpace 𝓘(ℝ, DarbouxSpace 6) (0 : DarbouxSpace 6) :=
  fun r ↦ Pi.single (finProdFinEquiv.symm (Fin.cast (by decide : 12 = 6 * 2) r)) 1

private theorem sum_pq_model12_eval_basis :
    (∑ p : Fin 6, ∑ q : Fin 6,
      (formWedge (formPow (symplecticTwoForm 6) 4)
        (wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
          (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1)))).1 0 darbouxBasis6) =
      (Nat.factorial 6 : ℝ) := by
  have hw4 : ∀ p q : Fin 6,
      wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
          (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1)) =
        formWedge (formWedge (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1)))
          (formWedge (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1))) := fun p q ↦ by
    dsimp only [wedgeFour1]
    have h := formWedge_assoc (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
      (formWedge (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1)))
    rw [castForm_rfl] at h; exact h.symm
  have hform :
      (∑ p : Fin 6, ∑ q : Fin 6,
        formWedge (formPow (symplecticTwoForm 6) 4)
          (wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
            (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1)))) =
        formPow (symplecticTwoForm 6) 6 := by
    simp_rw [hw4, ← map_sum]
    have hsum_q : ∀ p : Fin 6,
        formWedge (formWedge (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1)))
          (∑ q : Fin 6, formWedge (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1))) =
        formWedge (formWedge (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1)))
          (symplecticTwoForm 6) := fun p ↦ by rw [← symplecticTwoForm_eq_sum 6]
    simp_rw [hsum_q]
    have hsum_p : (∑ p : Fin 6,
        formWedge (formWedge (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1)))
          (symplecticTwoForm 6)) = formWedge (symplecticTwoForm 6) (symplecticTwoForm 6) := by
      conv_rhs => enter [1]; rw [symplecticTwoForm_eq_sum 6, map_sum]
      rw [LinearMap.sum_apply]
    rw [hsum_p]
    have ha := formWedge_assoc (formPow (symplecticTwoForm 6) 4)
      (symplecticTwoForm 6) (symplecticTwoForm 6)
    rw [castForm_rfl] at ha; rw [← ha]; rfl
  have heval := congrArg (fun Φ ↦ Φ.1 0 darbouxBasis6) hform
  simp_rw [smoothForm_sum_eval_at, ContinuousAlternatingMap.sum_apply] at heval
  rw [heval]; exact symplecticTwoForm_formPow_eval 6 0

private theorem shiftRangeList_length (s : Fin 8) :
    ∀ n : ℕ, (shiftRangeList s n).length = n
  | 0 => rfl
  | n + 1 => by simp [shiftRangeList, shiftRangeList_length (shift8 s 1) n]

private theorem sum_pq_evalFormWord_len8 (wSlots : Fin 4 → Fin 8)
    (hValid : ∀ s : Fin 8, (rotFourSign (wIndices wSlots (shiftRangeList s 8))).isSome = true)
    {L : List FormAtom} (hlen : L.length = 8) (hdw : atomDwCount L = 4)
    (hdeg : formWordDeg L = 12) :
    (∑ p : Fin 6, ∑ q : Fin 6,
      (castForm hdeg
        (evalFormWord (matrixCyclicTrace (Fin 12)) (cycleConn12 wSlots p q) L)).1
        0 darbouxBasis6) =
      (wordCycleCoeff wSlots L : ℝ) * (Nat.factorial 6 : ℝ) := by
  let vL : Fin (formWordDeg L) → TangentSpace 𝓘(ℝ, DarbouxSpace 6) (0 : DarbouxSpace 6) :=
    darbouxBasis6 ∘ Fin.cast hdeg
  have hpow4_gen : ∀ {n : ℕ} (hn : n = 4),
      formPow (symplecticTwoForm 6) n =
        castForm (congrArg (2 * ·) hn.symm) (formPow (symplecticTwoForm 6) 4) := by
    rintro _ rfl; rfl
  have hpoint : ∀ (p q : Fin 6) (s : Fin 8),
      (chainForm wSlots p q L s).1 0 vL =
        (shiftCoeff wSlots L s : ℝ) *
          (formWedge (formPow (symplecticTwoForm 6) 4)
            (wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
              (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1)))).1 0 darbouxBasis6 := by
    intro p q s
    have hmodel := congrArg (fun ψ ↦ ψ vL) (chainForm_eval_zero_eq_model wSlots p q L s)
    rw [hlen, chainModelAux_eq_ite wSlots p q (shiftRangeList s 8) L
      (hlen.trans (shiftRangeList_length s 8).symm)] at hmodel
    rw [hmodel]; dsimp only [shiftCoeff]
    split_ifs with hmatch hbeq hbeq
    · rcases Option.isSome_iff_exists.mp (hValid s) with ⟨sgn, hsgn⟩
      rw [hsgn, Option.getD_some]
      obtain ⟨hwlen, hweq⟩ := wedgeAlphaList_of_rotFourSign p q hsgn
      have hw_uncast :
          wedgeAlphaList p q (wIndices wSlots (shiftRangeList s 8)) =
            castForm hwlen.symm
              ((sgn : ℝ) • wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
                (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1))) := by
        rw [← hweq, castForm_castForm, castForm_rfl]
      rw [hpow4_gen hdw, hw_uncast, formWedge_castForm_left, formWedge_castForm_right,
        castForm_castForm, castForm_castForm, formWedge_smul_right, castForm_smul]
      change ((sgn : ℝ) • castForm _
          (formWedge (formPow (symplecticTwoForm 6) 4)
            (wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
              (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1))))).1 0 vL = _
      have hvL : ∀ h12 : 2 * 4 + 4 = formWordDeg L, vL ∘ Fin.cast h12 = darbouxBasis6 := by
        intro h12; funext i; rfl
      rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        castForm_apply, hvL]; rfl
    · exact absurd (beq_iff_eq.mpr hmatch) hbeq
    · exact absurd (beq_iff_eq.mp hbeq) hmatch
    · change (0 : ℝ) = ((0 : ℤ) : ℝ) * _; rw [Int.cast_zero, zero_mul]
  have hpq : ∀ p q : Fin 6,
      (castForm hdeg
        (evalFormWord (matrixCyclicTrace (Fin 12)) (cycleConn12 wSlots p q) L)).1
        0 darbouxBasis6 =
        (wordCycleCoeff wSlots L : ℝ) *
          (formWedge (formPow (symplecticTwoForm 6) 4)
            (wedgeFour1 (darbouxOneForm 6 (p, 0)) (darbouxOneForm 6 (p, 1))
              (darbouxOneForm 6 (q, 0)) (darbouxOneForm 6 (q, 1)))).1 0 darbouxBasis6 := by
    intro p q
    rw [castForm_apply, evalFormWord_cycleConn12_len8 wSlots p q L hlen, smoothForm_sum_eval_at,
      ContinuousAlternatingMap.sum_apply]
    refine (Finset.sum_congr rfl fun s _ ↦ hpoint p q s).trans ?_
    rw [← Finset.sum_mul, wordCycleCoeff_eq_sum, Int.cast_sum]
  simp_rw [hpq, ← Finset.mul_sum, sum_pq_model12_eval_basis]

private def allValidWords12 : List (ℤ × List FormAtom) → Bool
  | [] => true
  | (_, L) :: ts =>
    (L.length == 8 && atomDwCount L == 4 && formWordDeg L == 12) && allValidWords12 ts

private theorem sum_pq_evalSignedWordList_12 (wSlots : Fin 4 → Fin 8)
    (hValid : ∀ s : Fin 8, (rotFourSign (wIndices wSlots (shiftRangeList s 8))).isSome = true) :
    ∀ (ts : List (ℤ × List FormAtom)), allValidWords12 ts = true →
      (∑ p : Fin 6, ∑ q : Fin 6,
        (evalSignedWordList (matrixCyclicTrace (Fin 12)) (cycleConn12 wSlots p q) 12 ts).1
          0 darbouxBasis6) =
        (signedListCycleCoeff wSlots ts : ℝ) * (Nat.factorial 6 : ℝ)
  | [], _ => by simp_rw [evalSignedWordList_nil_eq]; simp [signedListCycleCoeff]
  | (c, L) :: ts, hts => by
    dsimp only [allValidWords12] at hts
    simp only [Bool.and_eq_true, beq_iff_eq] at hts
    rcases hts with ⟨⟨⟨hlen, hdw⟩, hdeg⟩, hrest⟩
    have hstep : ∀ p q : Fin 6,
        (evalSignedWordList (matrixCyclicTrace (Fin 12)) (cycleConn12 wSlots p q) 12
          ((c, L) :: ts)).1 0 darbouxBasis6 =
        (c : ℝ) * (castForm hdeg
            (evalFormWord (matrixCyclicTrace (Fin 12)) (cycleConn12 wSlots p q) L)).1
            0 darbouxBasis6 +
          (evalSignedWordList (matrixCyclicTrace (Fin 12)) (cycleConn12 wSlots p q) 12 ts).1
            0 darbouxBasis6 := fun p q ↦ by
      rw [evalSignedWordList_cons_of_deg _ _ c hdeg]; rfl
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_pq_evalFormWord_len8 wSlots hValid hlen hdw hdeg,
      sum_pq_evalSignedWordList_12 wSlots hValid ts hrest, signedListCycleCoeff]
    push_cast; ring

private def potCycleCoeff (wSlots : Fin 4 → Fin 8) (r : Fin 6) : ℤ :=
  signedListCycleCoeff wSlots (localDerivTerms (d12PotWord r))

private theorem sum_pq_d12TotalDeriv_eval (wSlots : Fin 4 → Fin 8)
    (hValid : ∀ s : Fin 8, (rotFourSign (wIndices wSlots (shiftRangeList s 8))).isSome = true)
    (r : Fin 6) :
    (∑ p : Fin 6, ∑ q : Fin 6,
      (d12TotalDeriv r (cycleConn12 wSlots p q)).1 0 darbouxBasis6) =
      (potCycleCoeff wSlots r : ℝ) * (Nat.factorial 6 : ℝ) := by
  have hall : allValidWords12 (localDerivTerms (d12PotWord r)) = true := by
    fin_cases r <;> decide
  simp_rw [d12TotalDeriv_eq_evalSignedWordList, ← localDerivTerms_eq]
  exact sum_pq_evalSignedWordList_12 wSlots hValid (localDerivTerms (d12PotWord r)) hall

private def testSlots0 : Fin 4 → Fin 8 := ![4, 5, 6, 7]
private def testSlots1 : Fin 4 → Fin 8 := ![3, 4, 5, 7]
private def testSlots2 : Fin 4 → Fin 8 := ![2, 4, 6, 7]
private def testSlots3 : Fin 4 → Fin 8 := ![2, 3, 6, 7]
private def testSlots4 : Fin 4 → Fin 8 := ![2, 4, 5, 7]

private theorem linear_comb_zero_at_slots (c : Fin 5 → ℝ)
    (hc : ∑ r : Fin 5, c r • d12TotalDeriv r.castSucc = 0) (wSlots : Fin 4 → Fin 8)
    (hValid : ∀ s : Fin 8, (rotFourSign (wIndices wSlots (shiftRangeList s 8))).isSome = true) :
    c 0 * (potCycleCoeff wSlots 0 : ℝ) + c 1 * (potCycleCoeff wSlots 1 : ℝ) +
      c 2 * (potCycleCoeff wSlots 2 : ℝ) + c 3 * (potCycleCoeff wSlots 3 : ℝ) +
      c 4 * (potCycleCoeff wSlots 4 : ℝ) = 0 := by
  have happ : ∀ p q : Fin 6,
      ∑ r : Fin 5, c r * (d12TotalDeriv r.castSucc (cycleConn12 wSlots p q)).1 0 darbouxBasis6 =
        0 := fun p q ↦ by
    have h0 := congrArg (fun F ↦ (F (cycleConn12 wSlots p q)).1 0 darbouxBasis6) hc
    change (∑ r : Fin 5, c r • d12TotalDeriv r.castSucc (cycleConn12 wSlots p q)).1
      0 darbouxBasis6 = 0 at h0
    rw [smoothForm_sum_eval_at, ContinuousAlternatingMap.sum_apply] at h0; exact h0
  have hsum : ∑ r : Fin 5, ∑ p : Fin 6, ∑ q : Fin 6,
      c r * (d12TotalDeriv r.castSucc (cycleConn12 wSlots p q)).1 0 darbouxBasis6 = 0 := by
    calc
      ∑ r : Fin 5, ∑ p : Fin 6, ∑ q : Fin 6,
          c r * (d12TotalDeriv r.castSucc (cycleConn12 wSlots p q)).1 0 darbouxBasis6
        = ∑ p : Fin 6, ∑ r : Fin 5, ∑ q : Fin 6,
            c r * (d12TotalDeriv r.castSucc (cycleConn12 wSlots p q)).1 0 darbouxBasis6 :=
          Finset.sum_comm
      _ = ∑ p : Fin 6, ∑ q : Fin 6, ∑ r : Fin 5,
            c r * (d12TotalDeriv r.castSucc (cycleConn12 wSlots p q)).1 0 darbouxBasis6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = 0 := by simp [happ]
  simp_rw [← Finset.mul_sum, sum_pq_d12TotalDeriv_eval wSlots hValid] at hsum
  rw [Fin.sum_univ_five] at hsum
  change c 0 * ((potCycleCoeff wSlots 0 : ℝ) * (Nat.factorial 6 : ℝ)) +
      c 1 * ((potCycleCoeff wSlots 1 : ℝ) * (Nat.factorial 6 : ℝ)) +
      c 2 * ((potCycleCoeff wSlots 2 : ℝ) * (Nat.factorial 6 : ℝ)) +
      c 3 * ((potCycleCoeff wSlots 3 : ℝ) * (Nat.factorial 6 : ℝ)) +
      c 4 * ((potCycleCoeff wSlots 4 : ℝ) * (Nat.factorial 6 : ℝ)) = 0 at hsum
  have hfac : (Nat.factorial 6 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 6)
  have hmul :
      (c 0 * (potCycleCoeff wSlots 0 : ℝ) + c 1 * (potCycleCoeff wSlots 1 : ℝ) +
        c 2 * (potCycleCoeff wSlots 2 : ℝ) + c 3 * (potCycleCoeff wSlots 3 : ℝ) +
        c 4 * (potCycleCoeff wSlots 4 : ℝ)) * (Nat.factorial 6 : ℝ) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp hmul).resolve_right hfac

private theorem linear_comb_eval_five (c : Fin 5 → ℝ)
    (hc : ∑ r : Fin 5, c r • d12TotalDeriv r.castSucc = 0)
    (wSlots : Fin 4 → Fin 8) {a₀ a₁ a₂ a₃ a₄ : ℤ}
    (hValid : ∀ s : Fin 8, (rotFourSign (wIndices wSlots (shiftRangeList s 8))).isSome = true :=
      by decide)
    (ha₀ : potCycleCoeff wSlots 0 = a₀ := by decide)
    (ha₁ : potCycleCoeff wSlots 1 = a₁ := by decide)
    (ha₂ : potCycleCoeff wSlots 2 = a₂ := by decide)
    (ha₃ : potCycleCoeff wSlots 3 = a₃ := by decide)
    (ha₄ : potCycleCoeff wSlots 4 = a₄ := by decide) :
    c 0 * (a₀ : ℝ) + c 1 * (a₁ : ℝ) + c 2 * (a₂ : ℝ) + c 3 * (a₃ : ℝ) + c 4 * (a₄ : ℝ) = 0 := by
  have h := linear_comb_zero_at_slots c hc wSlots hValid; rwa [ha₀, ha₁, ha₂, ha₃, ha₄] at h

/-- The first five `12`-form total-derivative functionals
`(d12TotalDeriv 0, d12TotalDeriv 1, d12TotalDeriv 2, d12TotalDeriv 3, d12TotalDeriv 4)` are
linearly independent over `ℝ` on smooth `Matrix (Fin 12) (Fin 12) ℝ` connection `1`-forms on
`DarbouxSpace 6`. -/
theorem linearIndependent_d12TotalDeriv_first_five :
    LinearIndependent ℝ (fun r : Fin 5 ↦ d12TotalDeriv r.castSucc) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := linear_comb_eval_five (a₀ := 2) (a₁ := 1) (a₂ := 1) (a₃ := 0) (a₄ := 0) c hc
    testSlots0
  have h1 := linear_comb_eval_five (a₀ := -1) (a₁ := 1) (a₂ := 0) (a₃ := 0) (a₄ := 0) c hc
    testSlots1
  have h2 := linear_comb_eval_five (a₀ := 0) (a₁ := 0) (a₂ := 1) (a₃ := 0) (a₄ := 1) c hc
    testSlots2
  have h3 := linear_comb_eval_five (a₀ := 0) (a₁ := 0) (a₂ := 0) (a₃ := 2) (a₄ := 0) c hc
    testSlots3
  have h4 := linear_comb_eval_five (a₀ := 0) (a₁ := -1) (a₂ := -1) (a₃ := 0) (a₄ := 2) c hc
    testSlots4
  push_cast at h0 h1 h2 h3 h4
  intro r; fin_cases r
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · change c 3 = 0; linarith
  · change c 4 = 0; linarith

private theorem span_d12TotalDeriv_eq_first_five :
    Submodule.span ℝ (Set.range d12TotalDeriv) =
      Submodule.span ℝ (Set.range fun r : Fin 5 ↦ d12TotalDeriv r.castSucc) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · change d12TotalDeriv 5 ∈ _; rw [d12TotalDeriv_five_eq]
      exact Submodule.add_mem _
        (Submodule.sub_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩))
        (Submodule.subset_span ⟨3, rfl⟩)
  · apply Submodule.span_mono; rintro _ ⟨r, rfl⟩; exact ⟨r.castSucc, rfl⟩

/-- **Smooth-form rank-`5` theorem for `D = 12`, sector `(\bar{4}, 2)`**: on the `12`-dimensional
smooth manifold `DarbouxSpace 6` with connection algebra `Matrix (Fin 12) (Fin 12) ℝ`, the six
total-derivative `12`-form functionals `d12TotalDeriv` satisfy
`d12TotalDeriv 5 = d12TotalDeriv 1 - d12TotalDeriv 2 + d12TotalDeriv 3`, their first five
components are linearly independent over `ℝ`, and their real span has dimension `5` (`5 ≠ 4`). -/
theorem erratum_table2_d12_sector_4_2_rank_five :
    Module.finrank ℝ (DarbouxSpace 6) = 12 ∧
      LinearIndependent ℝ (fun r : Fin 5 ↦ d12TotalDeriv r.castSucc) ∧
      d12TotalDeriv 5 = d12TotalDeriv 1 - d12TotalDeriv 2 + d12TotalDeriv 3 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range d12TotalDeriv)) = 5 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range d12TotalDeriv)) ≠ 4 := by
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range d12TotalDeriv)) = 5 := by
    rw [span_d12TotalDeriv_eq_first_five,
      finrank_span_eq_card linearIndependent_d12TotalDeriv_first_five, Fintype.card_fin]
  exact ⟨by rw [finrank_darbouxSpace], linearIndependent_d12TotalDeriv_first_five,
    d12TotalDeriv_five_eq, hspan, by omega⟩

/-- No four functionals on smooth `Matrix (Fin 12) (Fin 12) ℝ` connection `1`-forms over
`DarbouxSpace 6` can span the six `12`-form total-derivative functionals `d12TotalDeriv`. -/
theorem not_exists_four_spanning_d12TotalDeriv :
    ¬ ∃ B : Fin 4 →
        (SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) (Matrix (Fin 12) (Fin 12) ℝ) 1 →
          SmoothForm 𝓘(ℝ, DarbouxSpace 6) (DarbouxSpace 6) ℝ 12),
      Set.range d12TotalDeriv ⊆ Submodule.span ℝ (Set.range B) := by
  classical
  rintro ⟨B, hsub⟩
  have hle : Submodule.span ℝ (Set.range d12TotalDeriv) ≤ Submodule.span ℝ (Set.range B) :=
    Submodule.span_le.mpr hsub
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range B)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range B)
  have hrank_le : Module.finrank ℝ (Submodule.span ℝ (Set.range d12TotalDeriv)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range B)) := Submodule.finrank_mono hle
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range B)) ≤ 4 := by
    refine (finrank_span_le_card (Set.range B)).trans ?_
    rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
  have h5 : Module.finrank ℝ (Submodule.span ℝ (Set.range d12TotalDeriv)) = 5 :=
    erratum_table2_d12_sector_4_2_rank_five.2.2.2.1
  omega

end Papers.arxiv_2505_07461
