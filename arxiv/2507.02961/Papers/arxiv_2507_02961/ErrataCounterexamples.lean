module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
   Henan Zhu, Yudai Honma, Ram M. Pendyala, "Flow-Through Tensors: A Unified Computational Graph
   Architecture for Multi-Layer Transportation Network Optimization", arXiv:2507.02961v2,
   https://arxiv.org/abs/2507.02961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02961.FTTNetwork
public import Papers.arxiv_2507_02961.PigouRotation
public import Papers.arxiv_2507_02961.BeckmannAndAD

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Repairs for Source Discrepancies

This module formalizes concrete counterexamples on genuine carriers (together with repaired
statements) for each mathematical discrepancy identified in
`main.tex` (`arXiv:2507.02961`), under standard Lean axioms.

## Main declarations

* Section 2.2 (`B_{OD,P}` dimension prose swap): `exampleNetwork_card_od_ne_card_path`,
  `exampleB_col_three_sum_ne_one`.
* Section 2.3 (`main.tex` line 348, `f_{od} = b_{od,p} f_p`): `ftt_od_eq_prob_mul_pathFlow_false`,
  `example_od_eq_prob_mul_pathFlow_false`.
* Section 3.1 (Theorem 1 / `\label{thm:pareto}` `"decreasing PoA"`):
  `pigouRotatedPoA_gt_zero_of_pareto`, `pigouRotatedPoA_not_antitoneOn`,
  `pigouRotatedPoA_beta_one_half_lt_one`.
* Appendix B (`(B.6)`–`(B.10)` transpose, sign, and gradient-label discrepancies):
  `squareErrataNetwork`, `squareErrataNetwork_pathLinkMatrix_eq`, `squareErrata_B8a_false`,
  `squareErrata_B6_B5f_mismatch`, `squareErrata_B9b_false`, `errataKKT_isKKTPoint`,
  `errataKKT_hasFDerivAt_obj`, `errataKKT_B7a_wrong_sign_false`,
  `errataKKT_B7b_wrong_sign_false`, `errataKKT_B10_label_swap_false`.

## Source correspondence

Companions to `README.md#formalization-notes`, citing exact line numbers in
`main.tex` (`arXiv:2507.02961`).
-/

@[expose] public section

namespace Papers.arxiv_2507_02961

open Finset Matrix

/-! ### 1. Section 2.2 and Section 2.3 Errata Counterexamples -/

section Section2Errata

/-- Counterexample for Section 2.2 (lines 322–323): on `exampleNetwork`, `|OD| = 4 ≠ 5 = |P|`,
so rows of `exampleB : Matrix (Fin 4) (Fin 5) ℝ` represent OD pairs and columns represent paths,
contradicting the prose claim that rows represent paths and columns represent OD pairs. -/
theorem exampleNetwork_card_od_ne_card_path :
    Fintype.card (Fin 4) ≠ Fintype.card (Fin 5) := by
  decide

/-- On `exampleNetwork`, column `3` (`p₄`) of `exampleB` does not sum to `1` (`0.3 ≠ 1`),
confirming columns index paths rather than probability distributions over OD pairs, whereas row
`3` sums to `1` by `exampleB_isODPathProb`. -/
theorem exampleB_col_three_sum_ne_one :
    ∑ k : Fin 4, exampleB k 3 ≠ 1 := by
  rw [Fin.sum_univ_four, exampleB_def]
  norm_num

/-- General structural counterexample for Section 2.3, item 1 (`main.tex` line 348,
`f_{od} = b_{od,p} f_p`): for any `TrafficNetwork` and `IsODPathProb` with positive demand
`0 < fOD k` on an OD pair `k` and a path `p` serving `k` with non-degenerate probability
`0 < B k p < 1`, we strictly have `B k p * fttPathFlow B fOD p < fOD k` (hence `≠ fOD k`). -/
theorem ftt_od_eq_prob_mul_pathFlow_false {V : Type*} {Q : V → V → Type*} {ι P L : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P] (N : TrafficNetwork V Q ι P L)
    {B : Matrix ι P ℝ} (hB : IsODPathProb N.odOf B) (fOD : ι → ℝ) {k : ι} {p : P}
    (hfOD : 0 < fOD k) (hkp : N.odOf p = k) (hB0 : 0 < B k p) (hB1 : B k p < 1) :
    B k p * fttPathFlow B fOD p < fOD k := by
  rw [fttPathFlow_apply_of_isODPathProb hB fOD p, hkp]
  have hsq : B k p * B k p < 1 := by nlinarith
  nlinarith

/-- Concrete Section 2.5 counterexample to Section 2.3 (`main.tex` line 348) together with the
repaired forward flow relation `f_p = b_{od,p} f_{od}` and OD flow conservation
`∑_{p ∈ P_{(o,d)}} f_p = f_{od}`. -/
theorem example_od_eq_prob_mul_pathFlow_false :
    exampleB 3 3 * exampleFP 3 ≠ exampleFOD 3 ∧
      ∑ p ∈ exampleNetwork.pathsForOD 3, exampleB 3 p * exampleFP p ≠ exampleFOD 3 ∧
      (∀ p : Fin 5,
        exampleFP p = exampleB (exampleNetwork.odOf p) p * exampleFOD (exampleNetwork.odOf p)) ∧
      (∀ k : Fin 4, ∑ p ∈ exampleNetwork.pathsForOD k, exampleFP p = exampleFOD k) := by
  refine ⟨example_scalarProduct_ne_demand, sum_pathsForOD_exampleB_mul_exampleFP_ne_demand,
    fun p ↦ ?_, fun k ↦ ?_⟩
  · have hfp := congr_fun example_fttPathFlow p
    have hfp_def : fttPathFlow exampleB exampleFOD p =
        exampleB (exampleNetwork.odOf p) p * exampleFOD (exampleNetwork.odOf p) :=
      fttPathFlow_apply_of_isODPathProb exampleB_isODPathProb exampleFOD p
    exact (congr_fun exampleFP_def p).trans (hfp.symm.trans hfp_def)
  · have hact : ∃ p : Fin 5, exampleNetwork.odOf p = k := by
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hsum := sum_fttPathFlow_eq_of_isODPathProb exampleB_isODPathProb exampleFOD hact
    have hfp : fttPathFlow exampleB exampleFOD = exampleFP := example_fttPathFlow
    rw [hfp] at hsum
    rw [TrafficNetwork.pathsForOD_def]
    exact hsum

end Section2Errata

/-! ### 2. Section 3.1 (Theorem 1 / `\label{thm:pareto}`) PoA Counterexamples -/

section Section3Errata

/-- Under the paper's definition `PoA = t_UE / t_SO` (line 756) and `t_SO(β, p) = p/2 +
(1 - p/2)^{β+1}` (`(C.1)`), for **every** `β ≥ 1` and `p ∈ (0, 1]`, the rotated `PoA` strictly
increases relative to pure UE (`1 = PoA(β, 0) < PoA(β, p)`), refuting `"decreasing PoA"` in
Theorem 1 (`\label{thm:pareto}`, line 841). -/
theorem pigouRotatedPoA_gt_zero_of_pareto {β p : ℝ} (hβ : 1 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    pigouRotatedPoA β 0 < pigouRotatedPoA β p := by
  have h0 : pigouRotatedPoA β 0 = 1 := by
    rw [pigouRotatedPoA_def, pigouUETime_eq_one, (pigou_zero_participation_witness β).2.2.1,
      div_one]
  rw [h0]
  exact (pigou_pareto_improvement hβ hp0 hp1).2.2.2.2.2

/-- Strict increase of `PoA(1, p)` from `p = 1 / 2` to `p = 1`: `16 / 13 < 4 / 3`. -/
theorem pigouRotatedPoA_beta_one_half_lt_one :
    pigouRotatedPoA 1 (1 / 2) < pigouRotatedPoA 1 1 :=
  pigouRotatedPoA_lt_of_beta_one (by norm_num) (by norm_num) le_rfl

/-- `p ↦ PoA(1, p)` is not antitone on `(0, 1]`, whereas the normalized system cost
`t_SO(1, p) / t_UE` is antitone on `[0, 1]`. -/
theorem pigouRotatedPoA_not_antitoneOn :
    ¬ AntitoneOn (pigouRotatedPoA 1) (Set.Ioc 0 1) ∧
      (∀ ⦃p₁ p₂ : ℝ⦄, p₁ ≤ p₂ → p₂ ≤ 1 →
        pigouRotatedSystemCost 1 p₂ / pigouUETime 1 ≤
          pigouRotatedSystemCost 1 p₁ / pigouUETime 1) := by
  refine ⟨fun hanti ↦ ?_, fun p₁ p₂ hp12 hp2 ↦
    pigou_normalizedSystemCost_beta_one_antitone hp12 hp2⟩
  have hle := hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
  linarith [pigouRotatedPoA_beta_one_half_lt_one]

end Section3Errata

/-! ### 3. Appendix B (`(B.6)`–`(B.10)`) Transpose, Sign, and Gradient-Label Counterexamples -/

section AppendixBErrata

/-- Directed simple graph on `4` vertices (`Fin 4`) with edges `0→1` (monitored link `0`),
`1→2` (monitored link `1`), `1→3`, and `2→3`. Its path-link incidence matrix `A = [[1, 0], [1, 1]]`
is square (`|P| = |L| = 2`) yet non-symmetric (`A ≠ Aᵀ`). -/
abbrev squareHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3))

/-- Simple walks for the two paths `p₀: 0-1-3` and `p₁: 0-1-2-3` between `(0, 3)` in `Fin 4`. -/
def squareWalk : ∀ _ : Fin 2, TauCeti.ArrowWalk squareHom 0 3
  | ⟨0, _⟩ => ((TauCeti.ArrowWalk.nil 0).cons (x := 1) ⟨by decide⟩).cons (x := 3) ⟨by decide⟩
  | ⟨1, _⟩ =>
    (((TauCeti.ArrowWalk.nil 0).cons (x := 1) ⟨by decide⟩).cons (x := 2) ⟨by decide⟩).cons
      (x := 3) ⟨by decide⟩

/-- Both walks in `squareWalk` are simple directed paths. -/
theorem squareWalk_isPath (p : Fin 2) : (squareWalk p).IsPath := by
  fin_cases p <;> simp [squareWalk, TauCeti.ArrowWalk.isPath_def]

/-- Injection sending links `0` (`0→1`) and `1` (`1→2`) into `Σ u v, squareHom u v`. -/
def squareLinkToArrow : Fin 2 → Σ u v, squareHom u v
  | ⟨0, _⟩ => ⟨0, 1, ⟨by decide⟩⟩
  | ⟨1, _⟩ => ⟨1, 2, ⟨by decide⟩⟩

/-- Distinct monitored links in `squareLinkToArrow` are distinct directed edges. -/
theorem squareLinkToArrow_injective : Function.Injective squareLinkToArrow := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [squareLinkToArrow]

/-- Genuine 4-vertex simple directed `TrafficNetwork` with `|OD| = 1`, `|P| = 2`, and `|L| = 2`. -/
def squareErrataNetwork : TrafficNetwork (Fin 4) squareHom (Fin 1) (Fin 2) (Fin 2) where
  s _ := 0
  t _ := 3
  odOf _ := 0
  walkOf := squareWalk
  isPath := squareWalk_isPath
  linkToArrow := squareLinkToArrow
  linkToArrow_injective := squareLinkToArrow_injective

/-- Path-to-link incidence matrix of `squareErrataNetwork` equals `Matrix.of ![![1, 0], ![1, 1]]`.
-/
theorem squareErrataNetwork_pathLinkMatrix_eq :
    squareErrataNetwork.pathLinkMatrix = Matrix.of ![![1, 0], ![1, 1]] := by
  ext p ℓ
  rw [TrafficNetwork.pathLinkMatrix_apply]
  fin_cases p <;> fin_cases ℓ <;>
    simp [squareErrataNetwork, squareWalk, squareLinkToArrow]

/-- Counterexample to `(B.8a)` (`f_L = A f_P`): even on the square network `squareErrataNetwork`
(`|P| = |L| = 2`), `A *ᵥ ![1, 0] = ![1, 1] ≠ ![1, 0] = Aᵀ *ᵥ ![1, 0]`, whereas the repaired
formula `(B.5d)` (`fttLinkFlow A f_P = Aᵀ *ᵥ f_P`) holds. -/
theorem squareErrata_B8a_false :
    let A := squareErrataNetwork.pathLinkMatrix
    let fP : Fin 2 → ℝ := ![1, 0]
    A *ᵥ fP ≠ fttLinkFlow A fP := by
  dsimp only
  intro h
  have h1 := congr_fun h 1
  rw [fttLinkFlow_apply, squareErrataNetwork_pathLinkMatrix_eq] at h1
  simp [Matrix.mulVec, dotProduct] at h1

/-- Counterexample to `(B.6)` (`t_P - Aᵀ t_L`): even on the square network `squareErrataNetwork`
(`|P| = |L| = 2`), `Aᵀ *ᵥ ![1, 2] = ![3, 2] ≠ ![1, 3] = A *ᵥ ![1, 2] = fttPathTime A ![1, 2]`,
contradicting `(B.5f)`. -/
theorem squareErrata_B6_B5f_mismatch :
    let A := squareErrataNetwork.pathLinkMatrix
    let tL : Fin 2 → ℝ := ![1, 2]
    Aᵀ *ᵥ tL ≠ fttPathTime A tL := by
  dsimp only
  intro h
  have h0 := congr_fun h 0
  rw [fttPathTime_apply, squareErrataNetwork_pathLinkMatrix_eq] at h0
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h0

/-- Counterexample to `(B.9b)` (`p_2 = ∇_{t_L} Z + A p_3`): even on the square network
`squareErrataNetwork` (`|P| = |L| = 2`), `![0, 0] + A *ᵥ ![0, 1] = ![0, 1] ≠ ![1, 1] =
fttAdjointP2 A ![0, 0] ![0, 1]`. -/
theorem squareErrata_B9b_false :
    let A := squareErrataNetwork.pathLinkMatrix
    let g_tL : Fin 2 → ℝ := ![0, 0]
    let p₃ : Fin 2 → ℝ := ![0, 1]
    g_tL + A *ᵥ p₃ ≠ fttAdjointP2 A g_tL p₃ := by
  dsimp only
  intro h
  have h0 := congr_fun h 0
  rw [fttAdjointP2_def, fttAdjointP3_def, squareErrataNetwork_pathLinkMatrix_eq] at h0
  simp at h0

/-- Free-flow travel times `![10, 12, 15]` for the genuine BPR KKT errata witness on
`exampleNetwork`. -/
def errataT0 : Fin 3 → ℝ := ![10, 12, 15]

/-- Link capacities `![15, 30, 15]` for the genuine BPR KKT errata witness on `exampleNetwork`. -/
def errataC : Fin 3 → ℝ := ![15, 30, 15]

/-- Sum-of-coordinates objective `Z(f_L, t_L, t_P) = ∑ ℓ, f_L ℓ + ∑ ℓ, t_L ℓ + ∑ p, t_P p`
for the BPR KKT witness on `exampleNetwork`. -/
def errataZ (fL tL : Fin 3 → ℝ) (tP : Fin 5 → ℝ) : ℝ :=
  ∑ ℓ : Fin 3, fL ℓ + ∑ ℓ : Fin 3, tL ℓ + ∑ p : Fin 5, tP p

private lemma errataZ_hasFDerivAt (u : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 5 → ℝ)) :
    HasFDerivAt (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 5 → ℝ) ↦ errataZ w.1 w.2.1 w.2.2)
      ((fttDotCLM fun _ ↦ 1).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
          ((Fin 3 → ℝ) × (Fin 5 → ℝ))) +
        (fttDotCLM fun _ ↦ 1).comp
          ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 5 → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 5 → ℝ)))) +
        (fttDotCLM fun _ ↦ 1).comp
          ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 5 → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 5 → ℝ)))))
      u := by
  let L : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 5 → ℝ) →L[ℝ] ℝ :=
    (fttDotCLM fun _ ↦ 1).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
        ((Fin 3 → ℝ) × (Fin 5 → ℝ))) +
      (fttDotCLM fun _ ↦ 1).comp
        ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 5 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 5 → ℝ)))) +
      (fttDotCLM fun _ ↦ 1).comp
        ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 5 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 5 → ℝ))))
  have hfun : (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 5 → ℝ) ↦ errataZ w.1 w.2.1 w.2.2) = L := by
    ext w
    simp [L, errataZ, fttDotCLM_apply]
  rw [hfun]
  exact L.hasFDerivAt

private lemma errataJ_eq :
    bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL =
      Matrix.diagonal ![1 / 3, 1 / 5, 1 / 2] := by
  ext i j
  simp only [bprLinkJacobian_def, errataT0, errataC, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    fin_cases i <;> norm_num
  · rfl

private lemma errata_exampleA_transpose_mulVec_ones :
    exampleAᵀ *ᵥ (fun _ : Fin 5 ↦ (1 : ℝ)) = ![2, 4, 1] := by
  ext ℓ
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have htr : ∀ (i : Fin 3) (j : Fin 5), exampleAᵀ i j = exampleA j i := fun _ _ ↦ rfl
  simp only [htr]
  simp only [exampleA_def]
  fin_cases ℓ <;> simp <;> norm_num

private lemma errata_p2_eq :
    fttAdjointP2 exampleA (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 5 ↦ (1 : ℝ)) = ![3, 5, 2] := by
  rw [fttAdjointP2_def, fttAdjointP3_def, errata_exampleA_transpose_mulVec_ones]
  ext ℓ
  fin_cases ℓ <;> simp <;> norm_num

private lemma errata_p1_eq :
    fttAdjointP1 exampleA (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
        (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 5 ↦ (1 : ℝ)) =
      ![2, 2, 2] := by
  ext ℓ
  rw [fttAdjointP1_def, errata_p2_eq, errataJ_eq, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  fin_cases ℓ <;> simp [Matrix.transpose_apply] <;> norm_num

private lemma errata_Ap1_eq :
    exampleA *ᵥ fttAdjointP1 exampleA (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
        (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 5 ↦ (1 : ℝ)) =
      ![4, 4, 2, 2, 2] := by
  ext p
  rw [errata_p1_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [exampleA_def]
  fin_cases p <;> simp <;> norm_num

private lemma errata_BI_transpose_mulVec :
    (odPathIncidence exampleODOf)ᵀ *ᵥ ![4, 4, 2, 2] = ![4, 4, 2, 2, 2] := by
  ext p
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases p <;>
    simp [Matrix.transpose_apply, odPathIncidence_apply, exampleODOf_def]

/-- On `exampleNetwork` with positive BPR parameters `errataT0 = ![10, 12, 15]`,
`errataC = ![15, 30, 15]`, `α = 1/2`, `β = 1`, and objective `errataZ`, the path flow
`x = WithLp.toLp 2 exampleFP` together with multipliers `λ = ![4, 4, 2, 2]` and `μ = 0` is a
genuine strictly-interior `IsKKTPoint` of `fttReducedNLP`. -/
theorem errataKKT_isKKTPoint :
    (fttReducedNLP exampleA (odPathIncidence exampleODOf) exampleFOD
      (bprLinkTimes errataT0 errataC (1 / 2) 1) errataZ).IsKKTPoint
      (WithLp.toLp 2 exampleFP) ![4, 4, 2, 2] (-0) := by
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 exampleFP
  have hx_fl : fttLinkFlow exampleA x.ofLp = exampleFL := example_fttLinkFlow
  have hφ : HasFDerivAt (bprLinkTimes errataT0 errataC (1 / 2) 1)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)))
      (fttLinkFlow exampleA x.ofLp) := by
    rw [hx_fl]
    exact hasFDerivAt_bprLinkTimes errataT0 errataC (1 / 2) 1
      (fun ℓ ↦ by fin_cases ℓ <;> norm_num [errataC]) exampleFL (fun _ ↦ Or.inr le_rfl)
  rw [fttReducedNLP_isKKTPoint_iff exampleA (odPathIncidence exampleODOf) exampleFOD
    (bprLinkTimes errataT0 errataC (1 / 2) 1) errataZ x
    (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) hφ (errataZ_hasFDerivAt _) ![4, 4, 2, 2] 0]
  refine ⟨?_, ?_, fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩
  · ext k
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases k <;>
      simp [x, odPathIncidence_apply, exampleODOf_def, exampleFP_def, exampleFOD_def]
    norm_num
  · intro p
    fin_cases p <;> simp [x, exampleFP_def]
  · rw [fttAdjointGradFP_def, errata_Ap1_eq, errata_BI_transpose_mulVec, sub_self, add_zero]

/-- At `x = WithLp.toLp 2 exampleFP`, the true Fréchet derivative of the reduced objective in
`(B.5a)` equals `A *ᵥ p₁ = ![4, 4, 2, 2, 2]`, matching `(B.11)`. -/
theorem errataKKT_hasFDerivAt_obj :
    let Jφ := bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL
    let p₁ := fttAdjointP1 exampleA Jφ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    HasFDerivAt
      (fttReducedNLP exampleA (odPathIncidence exampleODOf) exampleFOD
        (bprLinkTimes errataT0 errataC (1 / 2) 1) errataZ).obj
      (innerSL ℝ (WithLp.toLp 2 (exampleA *ᵥ p₁))) (WithLp.toLp 2 exampleFP) := by
  dsimp only
  have hfl : fttLinkFlow exampleA (WithLp.toLp 2 exampleFP).ofLp = exampleFL := example_fttLinkFlow
  have hφ : HasFDerivAt (bprLinkTimes errataT0 errataC (1 / 2) 1)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)))
      (fttLinkFlow exampleA (WithLp.toLp 2 exampleFP).ofLp) := by
    rw [hfl]
    exact hasFDerivAt_bprLinkTimes errataT0 errataC (1 / 2) 1
      (fun ℓ ↦ by fin_cases ℓ <;> norm_num [errataC]) exampleFL (fun _ ↦ Or.inr le_rfl)
  exact hasFDerivAt_fttReducedNLP_obj exampleA (odPathIncidence exampleODOf) exampleFOD
    (bprLinkTimes errataT0 errataC (1 / 2) 1) errataZ (WithLp.toLp 2 exampleFP)
    (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) hφ (errataZ_hasFDerivAt _)

/-- At the genuine KKT point `errataKKT_isKKTPoint`, the compiled sign in `(B.7a)` fails
(`g_fL - p₁ - J_φᵀ *ᵥ p₂ = ![-2, -2, -2] ≠ 0`), while the repaired sign `g_fL - p₁ + J_φᵀ *ᵥ p₂ =
0` holds. -/
theorem errataKKT_B7a_wrong_sign_false :
    let Jφ := bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL
    let g_fL : Fin 3 → ℝ := fun _ ↦ 1
    let g_tL : Fin 3 → ℝ := fun _ ↦ 1
    let g_tP : Fin 5 → ℝ := fun _ ↦ 1
    let p₂ := fttAdjointP2 exampleA g_tL g_tP
    let p₁ := fttAdjointP1 exampleA Jφ g_fL g_tL g_tP
    g_fL - p₁ - Jφᵀ *ᵥ p₂ ≠ 0 ∧ g_fL - p₁ + Jφᵀ *ᵥ p₂ = 0 := by
  dsimp only
  have hiff := (fttKKT_stationarity_iff_adjoint exampleA (odPathIncidence exampleODOf)
    (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fttAdjointP1 exampleA (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))
    (fttAdjointP2 exampleA (fun _ ↦ 1) (fun _ ↦ 1))
    (fttAdjointP3 (fun _ ↦ 1)) ![4, 4, 2, 2] 0).mpr
    ⟨rfl, rfl, rfl, by rw [fttAdjointGradFP_def, errata_Ap1_eq, errata_BI_transpose_mulVec,
      sub_self, add_zero]⟩
  refine ⟨fun h0 ↦ ?_, hiff.1⟩
  have h00 := congr_fun h0 0
  rw [Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, errata_p1_eq, errata_p2_eq, errataJ_eq,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h00
  simp [Matrix.transpose_apply] at h00

/-- At the genuine KKT point `errataKKT_isKKTPoint`, the compiled sign in `(B.7b)` fails
(`g_tL - p₂ - Aᵀ *ᵥ p₃ = ![-4, -8, -2] ≠ 0`), while the repaired sign `g_tL - p₂ + Aᵀ *ᵥ p₃ = 0`
holds. -/
theorem errataKKT_B7b_wrong_sign_false :
    let g_tL : Fin 3 → ℝ := fun _ ↦ 1
    let g_tP : Fin 5 → ℝ := fun _ ↦ 1
    let p₃ := fttAdjointP3 g_tP
    let p₂ := fttAdjointP2 exampleA g_tL g_tP
    g_tL - p₂ - exampleAᵀ *ᵥ p₃ ≠ 0 ∧ g_tL - p₂ + exampleAᵀ *ᵥ p₃ = 0 := by
  dsimp only
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h00 := congr_fun h0 0
    rw [Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, errata_p2_eq, fttAdjointP3_def,
      errata_exampleA_transpose_mulVec_ones] at h00
    simp only [Matrix.cons_val_zero] at h00
    norm_num at h00
  · ext ℓ
    rw [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, errata_p2_eq, fttAdjointP3_def,
      errata_exampleA_transpose_mulVec_ones]
    fin_cases ℓ <;> simp <;> norm_num

/-- At the genuine KKT point `errataKKT_isKKTPoint`, `(B.10)` writes `∇_{f_P} Z = A p₁ -
(B^I)ᵀ λ + μ`, conflating the KKT Lagrangian gradient `∇_{f_P} L = 0` with the objective gradient
`∂Z/∂f_P = A p₁ = ![4, 4, 2, 2, 2] ≠ 0` from `(B.11)`. -/
theorem errataKKT_B10_label_swap_false :
    let Jφ := bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL
    let p₁ := fttAdjointP1 exampleA Jφ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    let gradL := fttAdjointGradFP exampleA (odPathIncidence exampleODOf) Jφ
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ![4, 4, 2, 2] 0
    gradL = 0 ∧ exampleA *ᵥ p₁ = ![4, 4, 2, 2, 2] ∧ gradL ≠ exampleA *ᵥ p₁ := by
  dsimp only
  have hgradL : fttAdjointGradFP exampleA (odPathIncidence exampleODOf)
      (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ![4, 4, 2, 2] 0 = 0 := by
    rw [fttAdjointGradFP_def, errata_Ap1_eq, errata_BI_transpose_mulVec, sub_self, add_zero]
  have hAp1 : exampleA *ᵥ fttAdjointP1 exampleA
      (bprLinkJacobian errataT0 errataC (1 / 2) 1 exampleFL)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = ![4, 4, 2, 2, 2] := errata_Ap1_eq
  refine ⟨hgradL, hAp1, fun hne ↦ ?_⟩
  rw [hgradL, hAp1] at hne
  have h0 := congr_fun hne 0
  norm_num at h0

end AppendixBErrata

end Papers.arxiv_2507_02961
