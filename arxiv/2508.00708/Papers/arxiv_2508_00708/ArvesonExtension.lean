/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Papers.arxiv_2508_00708.CalkinSymbol

/-!
# Arveson's Exact Sequence and Continuous Symbols on $H_d^2$

This module formalizes Theorem 2.3 (Eq. (4)), Remark 1 (polynomial-plus-compact density),
and Definition 2.4 of Arya Gayathri Memana, *Szegő-Type Limit Theorem in the Drury-Arveson
Space* (`arXiv:2508.00708`), citing W. Arveson (`\cite{MR1668582}`).

## Main declarations

* `Papers.arxiv_2508_00708.arvesonSymbolHom`: surjective unital $*$-homomorphism
  $\pi : \mathcal{T}_d \to C(\partial\mathbb{B}_d, \mathbb{C})$ sending $S_i \mapsto z_i$ with
  kernel $\mathcal{K}(H_d^2) \cap \mathcal{T}_d$ (Theorem 2.3, Eq. (4)).
* `Papers.arxiv_2508_00708.arvesonSymbolHom_surjective`, `ker_arvesonSymbolHom`: exactness of
  Arveson's short exact sequence $0 \to \mathcal{K}(H_d^2) \to \mathcal{T}_d \xrightarrow{\pi}
  C(\partial\mathbb{B}_d) \to 0$.
* `Papers.arxiv_2508_00708.dense_span_shiftStar_mul_shift_add_compact`: operator-norm density
  of finite sums $\sum_m (S^{\alpha_m})^* S^{\beta_m} + K$ with $K \in \mathcal{K}(H_d^2)$ in
  $\mathcal{T}_d$ (Remark 1).
* `Papers.arxiv_2508_00708.continuousSymbol`: the continuous symbol $\pi(T) \in
  C(\partial\mathbb{B}_d, \mathbb{C})$ of a Toeplitz-like operator $T \in \mathcal{T}_d$
  (Definition 2.4).

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 2, Theorem 2.3 (Eq. (4), citing Arveson `\cite{MR1668582}`):
    `arvesonSymbolHom`, `arvesonSymbolHom_surjective`, `ker_arvesonSymbolHom`.
  * Section 2, Remark 1 (density): `dense_span_shiftStar_mul_shift_add_compact`.
  * Section 2, Definition 2.4: `continuousSymbol`, `continuousSymbol_daShift`,
    `continuousSymbol_of_mem_compactTwoSidedIdeal`, `continuousSymbol_nonneg_of_isPositive`.
-/

public section

open Filter Finset Metric Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2508_00708

/-- Every operator in $\mathcal{T}_d$ has its Calkin image inside `calkinToeplitzSubalgebra d`. -/
theorem calkinStarAlgHom_mem_calkinToeplitzSubalgebra {d : ℕ}
    {T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d} (hT : T ∈ toeplitzCStarAlgebra d) :
    ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T ∈ calkinToeplitzSubalgebra d := by
  let P : StarSubalgebra ℂ (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :=
    (calkinToeplitzSubalgebra d).comap (ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d))
  have hP_closed : IsClosed (P : Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) := by
    change IsClosed ((ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)) ⁻¹'
      (calkinToeplitzSubalgebra d : Set _))
    rw [calkinToeplitzSubalgebra_def]
    exact (calkinShiftStarSubalgebra d).isClosed_topologicalClosure.preimage
      (continuous_calkinStarAlgHom d)
  have hgen : Set.range (@daShift d) ⊆ (P : Set _) := by
    rintro _ ⟨i, rfl⟩
    exact calkin_daShift_mem_calkinToeplitzSubalgebra i
  rw [toeplitzCStarAlgebra_def] at hT
  have hadj_le : StarAlgebra.adjoin ℂ (Set.range (@daShift d)) ≤ P :=
    (StarAlgebra.adjoin_le_iff (S := P)).mpr hgen
  exact StarSubalgebra.topologicalClosure_minimal hadj_le hP_closed hT

/-- **Theorem 2.3 (Eq. (4), Arveson `\cite{MR1668582}`)**: The unital $C^*$-algebra
homomorphism $\pi : \mathcal{T}_d \to C(\partial\mathbb{B}_d, \mathbb{C})$ sending $S_i \mapsto z_i$
with kernel $\mathcal{K}(H_d^2) \cap \mathcal{T}_d$. -/
@[nolint defsWithUnderscore]
noncomputable def arvesonSymbolHom (d : ℕ) [NeZero d] :
    toeplitzCStarAlgebra d →⋆ₐ[ℂ] C(ComplexBallBoundary d, ℂ) :=
  (calkinToeplitzStarAlgEquiv d).toStarAlgHom.comp
    (((ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)).comp
      (toeplitzCStarAlgebra d).subtype).codRestrict
      (calkinToeplitzSubalgebra d) fun T =>
        calkinStarAlgHom_mem_calkinToeplitzSubalgebra T.property)

/-- $\pi(S_i) = z_i$ on $C(\partial\mathbb{B}_d, \mathbb{C})$. -/
@[simp]
theorem arvesonSymbolHom_daShift (d : ℕ) [NeZero d] (i : Fin d) :
    arvesonSymbolHom d ⟨daShift i, daShift_mem_toeplitzCStarAlgebra i⟩ = sphereCoord i := by
  unfold arvesonSymbolHom
  change (calkinToeplitzStarAlgEquiv d)
    ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (daShift i),
      calkin_daShift_mem_calkinToeplitzSubalgebra i⟩ = sphereCoord i
  exact calkinToeplitzStarAlgEquiv_calkinShift d i

private theorem calkinStarAlgHom_surjective_calkinToeplitz (d : ℕ) :
    ∀ y : calkinToeplitzSubalgebra d,
      ∃ T : toeplitzCStarAlgebra d,
        ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T.1 = y.1 := by
  have hmain :
      ∀ y : calkinToeplitzSubalgebra d,
        ∃ T : toeplitzCStarAlgebra d,
          ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T.1 = y.1 := by
    intro y
    have hS₀_surj :
        ∀ u : calkinToeplitzSubalgebra d,
          (u : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) ∈
            calkinShiftStarSubalgebra d →
          ∃ T : toeplitzCStarAlgebra d,
            ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T.1 = u.1 := by
      intro u hu
      have hspan := calkinShiftStarSubalgebra_le_span_normalMonomials d u hu
      clear hu
      induction hspan using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨⟨α, β⟩, rfl⟩
        refine ⟨⟨daShiftMulti α * star (daShiftMulti β),
          mul_mem (daShiftMulti_mem_toeplitzCStarAlgebra α)
            (star_mem (daShiftMulti_mem_toeplitzCStarAlgebra β))⟩, ?_⟩
        exact (calkinNormalMonomial_val d α β).symm
      | zero =>
        refine ⟨0, map_zero _⟩
      | add v₁ v₂ _ _ ih1 ih2 =>
        rcases ih1 with ⟨T₁, hT₁⟩
        rcases ih2 with ⟨T₂, hT₂⟩
        refine ⟨T₁ + T₂, ?_⟩
        change ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (T₁.1 + T₂.1) =
          v₁.1 + v₂.1
        rw [map_add, hT₁, hT₂]
      | smul c v _ ih =>
        rcases ih with ⟨T₁, hT₁⟩
        refine ⟨c • T₁, ?_⟩
        change ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (c • T₁.1) =
          c • v.1
        rw [map_smul, hT₁]
    have hy_clos := (mem_calkinToeplitzSubalgebra_iff y.1).mp y.2
    have hex_seq :
        ∀ n : ℕ, ∃ u : calkinToeplitzSubalgebra d,
          (u : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) ∈
            calkinShiftStarSubalgebra d ∧ ‖y - u‖ < (1 / 2 : ℝ) ^ n := by
      intro n
      obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp hy_clos ((1 / 2 : ℝ) ^ n) (by positivity)
      refine ⟨⟨a, (mem_calkinToeplitzSubalgebra_iff a).mpr (subset_closure ha)⟩, ha, ?_⟩
      change ‖y.1 - a‖ < (1 / 2 : ℝ) ^ n
      simpa [dist_eq_norm] using hdist
    choose u hu_mem hu_dist using hex_seq
    obtain ⟨T₀, hT₀⟩ := hS₀_surj (u 0) (hu_mem 0)
    have hex_step :
        ∀ n : ℕ, ∃ D : toeplitzCStarAlgebra d,
          ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) D.1 =
            (u (n + 1) - u n).1 ∧
          ‖D‖ ≤ ‖u (n + 1) - u n‖ + (1 / 2 : ℝ) ^ n := by
      intro n
      obtain ⟨D₀, hD₀⟩ := hS₀_surj (u (n + 1) - u n) (sub_mem (hu_mem (n + 1)) (hu_mem n))
      have hess :
          (D₀ : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d).essentialNorm =
            ‖u (n + 1) - u n‖ := by
        change (D₀ : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d).essentialNorm =
          ‖(u (n + 1) - u n).1‖
        rw [← ContinuousLinearMap.norm_calkinMk, ← ContinuousLinearMap.calkinStarAlgHom_apply,
          hD₀]
      rw [ContinuousLinearMap.essentialNorm_eq_sInf_norm_add] at hess
      let S_comp : Set ℝ :=
        (fun K : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d => ‖D₀.1 + K‖) ''
          {K | IsCompactOperator (K : DruryArvesonSpace d → DruryArvesonSpace d)}
      have hbdd : BddBelow S_comp := ⟨0, by rintro _ ⟨K, _, rfl⟩; exact norm_nonneg _⟩
      have hne : S_comp.Nonempty :=
        ⟨‖D₀.1 + (0 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)‖,
          ⟨0, isCompactOperator_zero, rfl⟩⟩
      have hlt : sInf S_comp < ‖u (n + 1) - u n‖ + (1 / 2 : ℝ) ^ n := by
        change (sInf ((fun K : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d => ‖D₀.1 + K‖) ''
          {K | IsCompactOperator (K : DruryArvesonSpace d → DruryArvesonSpace d)})) < _
        rw [hess]
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
      obtain ⟨r, ⟨K, hK_comp, rfl⟩, hr_lt⟩ := (csInf_lt_iff hbdd hne).mp hlt
      have hK : K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) :=
        ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hK_comp
      let Kel : toeplitzCStarAlgebra d := ⟨K, compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d hK⟩
      refine ⟨D₀ + Kel, ?_, hr_lt.le⟩
      change ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (D₀.1 + Kel.1) = _
      rw [map_add, hD₀, ContinuousLinearMap.calkinStarAlgHom_apply,
        ContinuousLinearMap.calkinMk_eq_zero_iff.mpr hK_comp, add_zero]
    choose D hD_proj hD_norm using hex_step
    let Tseq : ℕ → DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
      fun n => T₀.1 + ∑ k ∈ Finset.range n, (D k).1
    have hTseq_mem : ∀ n : ℕ, Tseq n ∈ toeplitzCStarAlgebra d := fun n =>
      add_mem T₀.property (sum_mem fun k _ => (D k).property)
    have hTseq_proj :
        ∀ n : ℕ,
          ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (Tseq n) = (u n).1 := by
      intro n
      induction n with
      | zero => simp [Tseq, hT₀]
      | succ n ihn =>
        dsimp only [Tseq]
        rw [Finset.sum_range_succ, ← add_assoc, map_add, ihn, hD_proj n]
        change (u n).1 + ((u (n + 1)).1 - (u n).1) = (u (n + 1)).1
        abel
    have hD_bound : ∀ n : ℕ, ‖(D n).1‖ ≤ 3 * (1 / 2 : ℝ) ^ n := by
      intro n
      have hu_step : ‖u (n + 1) - u n‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
        calc
          ‖u (n + 1) - u n‖ = ‖(y - u n) - (y - u (n + 1))‖ := by abel_nf
          _ ≤ ‖y - u n‖ + ‖y - u (n + 1)‖ := norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hu_dist n).le (hu_dist (n + 1)).le
          _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
              rw [pow_succ]
              linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
      linarith [show ‖(D n).1‖ ≤ ‖u (n + 1) - u n‖ + (1 / 2 : ℝ) ^ n from hD_norm n]
    have hTseq_cauchy : CauchySeq Tseq := by
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 3 (by norm_num) fun n => ?_
      rw [dist_eq_norm, norm_sub_rev]
      have hstep : Tseq (n + 1) - Tseq n = (D n).1 := by
        dsimp only [Tseq]
        rw [Finset.sum_range_succ, add_sub_add_left_eq_sub, add_sub_cancel_left]
      rw [hstep]
      exact hD_bound n
    obtain ⟨Tlim_op, hTlim_op⟩ := cauchySeq_tendsto_of_complete hTseq_cauchy
    have hTlim_mem : Tlim_op ∈ toeplitzCStarAlgebra d :=
      (isClosed_toeplitzCStarAlgebra d).mem_of_tendsto hTlim_op (Eventually.of_forall hTseq_mem)
    refine ⟨⟨Tlim_op, hTlim_mem⟩, ?_⟩
    have hlim1 :
        Tendsto
          (fun n => ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (Tseq n))
          atTop
          (𝓝 (ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) Tlim_op)) :=
      ((continuous_calkinStarAlgHom d).tendsto Tlim_op).comp hTlim_op
    have hlim2 : Tendsto (fun n => (u n).1) atTop (𝓝 y.1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      change ‖y - u n‖ < ε
      exact lt_of_lt_of_le (hu_dist n) (le_trans (pow_le_pow_of_le_one (by norm_num)
        (by norm_num) hn) hN.le)
    exact tendsto_nhds_unique (hlim1.congr hTseq_proj) hlim2
  exact hmain

/-- Exactness at $C(\partial\mathbb{B}_d)$ (Theorem 2.3): $\pi : \mathcal{T}_d \to
C(\partial\mathbb{B}_d)$ is surjective. -/
theorem arvesonSymbolHom_surjective (d : ℕ) [NeZero d] :
    Function.Surjective (arvesonSymbolHom d) := by
  intro f
  obtain ⟨T, hT⟩ :=
    calkinStarAlgHom_surjective_calkinToeplitz d ((calkinToeplitzStarAlgEquiv d).symm f)
  refine ⟨T, ?_⟩
  unfold arvesonSymbolHom
  have hsub :
      (⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T.1,
        calkinStarAlgHom_mem_calkinToeplitzSubalgebra T.property⟩ : calkinToeplitzSubalgebra d) =
      (calkinToeplitzStarAlgEquiv d).symm f := Subtype.ext hT
  change (calkinToeplitzStarAlgEquiv d)
    ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T.1,
      calkinStarAlgHom_mem_calkinToeplitzSubalgebra T.property⟩ = f
  rw [hsub, StarAlgEquiv.apply_symm_apply]

/-- Exactness at $\mathcal{T}_d$ (Theorem 2.3, Eq. (4)):
$\ker(\pi) = \{T \in \mathcal{T}_d : T \in \mathcal{K}(H_d^2)\}$. -/
theorem ker_arvesonSymbolHom (d : ℕ) [NeZero d] (T : toeplitzCStarAlgebra d) :
    arvesonSymbolHom d T = 0 ↔
      (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ∈
        ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
  unfold arvesonSymbolHom
  change (calkinToeplitzStarAlgEquiv d)
    ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T.1,
      calkinStarAlgHom_mem_calkinToeplitzSubalgebra T.property⟩ = 0 ↔ _
  rw [map_eq_zero_iff (calkinToeplitzStarAlgEquiv d) (calkinToeplitzStarAlgEquiv d).injective,
    Subtype.ext_iff, ZeroMemClass.coe_zero]
  dsimp only
  rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinMk_eq_zero_iff,
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]

theorem norm_arvesonSymbolHom_le (d : ℕ) [NeZero d] (A : toeplitzCStarAlgebra d) :
    ‖arvesonSymbolHom d A‖ ≤ ‖A‖ := by
  unfold arvesonSymbolHom
  change ‖(calkinToeplitzStarAlgEquiv d)
    ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) A.1,
      calkinStarAlgHom_mem_calkinToeplitzSubalgebra A.property⟩‖ ≤ ‖A‖
  have hiso : Isometry (calkinToeplitzStarAlgEquiv d) :=
    NonUnitalStarAlgHom.isometry (calkinToeplitzStarAlgEquiv d).toNonUnitalStarAlgHom
      (calkinToeplitzStarAlgEquiv d).injective
  rw [hiso.norm_map_of_map_zero (map_zero _), AddSubgroupClass.coe_norm,
    AddSubgroupClass.coe_norm]
  dsimp only
  rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.norm_calkinMk,
    ContinuousLinearMap.essentialNorm_eq_sInf_norm_add]
  exact csInf_le ⟨0, by rintro _ ⟨K, _, rfl⟩; exact norm_nonneg _⟩
    ⟨(0 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d), isCompactOperator_zero, by simp⟩

/-- **Remark 1 (Part 2)**: Finite sums of the form
$\sum_{m=1}^n (S^{\alpha_m})^* S^{\beta_m} + K$ with $K \in \mathcal{K}(H_d^2)$ are
operator-norm dense in $\mathcal{T}_d$. -/
theorem dense_span_shiftStar_mul_shift_add_compact (d : ℕ) :
    ∀ T ∈ toeplitzCStarAlgebra d, ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (c : Fin n → ℂ) (α β : Fin n → MultiIndex d)
        (K : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d),
        K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) ∧
        ‖T - ((∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))) + K)‖ < ε := by
  intro T hT ε hε
  have hqT := (mem_calkinToeplitzSubalgebra_iff _).mp
    (calkinStarAlgHom_mem_calkinToeplitzSubalgebra hT)
  obtain ⟨a, ha_shift, ha_dist⟩ := Metric.mem_closure_iff.mp hqT (ε / 2) (by positivity)
  rw [dist_eq_norm] at ha_dist
  let M_anti : Submodule ℂ (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :=
    Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
      star (daShiftMulti p.1) * daShiftMulti p.2)
  have hspan_anti :
      ∀ x ∈ Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
        calkinNormalMonomial d p.1 p.2),
        ∃ P ∈ M_anti,
          ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) P = x.1 := by
    intro x hmem_norm
    induction hmem_norm using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨⟨β, α⟩, rfl⟩
      refine ⟨star (daShiftMulti α) * daShiftMulti β,
        Submodule.subset_span ⟨(α, β), rfl⟩, ?_⟩
      change ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)
          (star (daShiftMulti α) * daShiftMulti β) =
        (calkinNormalMonomial d β α :
          ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d))
      rw [calkinNormalMonomial_val, map_mul, map_mul, map_star]
      exact congr_arg Subtype.val
        (calkinToeplitzSubalgebra_mul_comm d
          ⟨_, (mem_calkinToeplitzSubalgebra_iff _).mpr
            (subset_closure (star_mem (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra α)))⟩
          ⟨_, (mem_calkinToeplitzSubalgebra_iff _).mpr
            (subset_closure (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra β))⟩)
    | zero =>
      exact ⟨0, zero_mem _, map_zero _⟩
    | add v₁ v₂ _ _ ih1 ih2 =>
      rcases ih1 with ⟨P₁, hP₁, h1⟩; rcases ih2 with ⟨P₂, hP₂, h2⟩
      exact ⟨P₁ + P₂, add_mem hP₁ hP₂, by rw [map_add, h1, h2]; rfl⟩
    | smul c v _ ih =>
      rcases ih with ⟨P₁, hP₁, h1⟩
      exact ⟨c • P₁, M_anti.smul_mem c hP₁, by rw [map_smul, h1]; rfl⟩
  let xa : calkinToeplitzSubalgebra d :=
    ⟨a, (mem_calkinToeplitzSubalgebra_iff a).mpr (subset_closure ha_shift)⟩
  obtain ⟨P, hP_anti, hPa⟩ := hspan_anti xa
    (calkinShiftStarSubalgebra_le_span_normalMonomials d xa ha_shift)
  have hex_fin :
      ∀ Q ∈ M_anti,
        ∃ (n : ℕ) (c : Fin n → ℂ) (α β : Fin n → MultiIndex d),
          Q = ∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m)) := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨α, β⟩, rfl⟩
      exact ⟨1, fun _ => 1, fun _ => α, fun _ => β, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨n₁, c₁, α₁, β₁, rfl⟩; rcases ihy with ⟨n₂, c₂, α₂, β₂, rfl⟩
      refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append α₁ α₂, Fin.append β₁ β₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun m _ => by simp [Fin.append_left]
      · exact Finset.sum_congr rfl fun m _ => by simp [Fin.append_right]
    | smul r x _ ihx =>
      rcases ihx with ⟨n, c, α, β, rfl⟩
      exact ⟨n, fun m => r * c m, α, β,
        by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [smul_smul]⟩
  obtain ⟨n, c, α, β, rfl⟩ := hex_fin P hP_anti
  let S_sum : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    ∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))
  let S_comp : Set ℝ :=
    (fun K : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d => ‖(T - S_sum) + K‖) ''
      {K | IsCompactOperator (K : DruryArvesonSpace d → DruryArvesonSpace d)}
  have hbdd : BddBelow S_comp := ⟨0, by rintro _ ⟨K, _, rfl⟩; exact norm_nonneg _⟩
  have hne : S_comp.Nonempty :=
    ⟨‖(T - S_sum) + (0 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)‖,
      ⟨0, isCompactOperator_zero, rfl⟩⟩
  have hess :
      sInf S_comp =
        ‖ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) T - a‖ := by
    rw [← ContinuousLinearMap.essentialNorm_eq_sInf_norm_add,
      ← ContinuousLinearMap.norm_calkinMk, ← ContinuousLinearMap.calkinStarAlgHom_apply,
      map_sub, hPa]
  have hlt : sInf S_comp < ε := by
    rw [hess]
    linarith
  obtain ⟨r, ⟨K₀, hK₀_comp, rfl⟩, hr_lt⟩ := (csInf_lt_iff hbdd hne).mp hlt
  have hK₀ : K₀ ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) :=
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hK₀_comp
  refine ⟨n, c, α, β, -K₀, neg_mem hK₀, ?_⟩
  have heq_sub :
      T - ((∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))) + (-K₀)) =
        (T - ∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))) + K₀ := by
    abel
  rw [heq_sub]
  exact hr_lt

/-! ### 3. Continuous Symbol $\pi(T) \in C(\partial\mathbb{B}_d, \mathbb{C})$ (Definition 2.4) -/

/-- **Definition 2.4**: The continuous symbol $\pi(T) \in C(\partial\mathbb{B}_d, \mathbb{C})$ of
a Toeplitz-like operator $T \in \mathcal{T}_d$ ($d \ge 1$). -/
@[nolint defsWithUnderscore]
noncomputable def continuousSymbol {d : ℕ} [NeZero d]
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)
    (hT : T ∈ toeplitzCStarAlgebra d) : C(ComplexBallBoundary d, ℂ) :=
  arvesonSymbolHom d ⟨T, hT⟩

theorem continuousSymbol_def {d : ℕ} [NeZero d]
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)
    (hT : T ∈ toeplitzCStarAlgebra d) :
    continuousSymbol T hT = arvesonSymbolHom d ⟨T, hT⟩ := by
  unfold continuousSymbol; rfl

@[simp]
theorem continuousSymbol_daShift (d : ℕ) [NeZero d] (i : Fin d) :
    continuousSymbol (daShift i) (daShift_mem_toeplitzCStarAlgebra i) = sphereCoord i :=
  arvesonSymbolHom_daShift d i

@[simp]
theorem continuousSymbol_star_daShift (d : ℕ) [NeZero d] (i : Fin d) :
    continuousSymbol (star (daShift i)) (star_daShift_mem_toeplitzCStarAlgebra i) =
      star (sphereCoord i) := by
  unfold continuousSymbol
  have hst :
      (⟨star (daShift i), star_daShift_mem_toeplitzCStarAlgebra i⟩ : toeplitzCStarAlgebra d) =
        star ⟨daShift i, daShift_mem_toeplitzCStarAlgebra i⟩ := rfl
  rw [hst, map_star, arvesonSymbolHom_daShift]

@[simp]
theorem continuousSymbol_daShiftMulti (d : ℕ) [NeZero d] (α : MultiIndex d) :
    continuousSymbol (daShiftMulti α) (daShiftMulti_mem_toeplitzCStarAlgebra α) =
      sphereMonomial α := by
  have hpow_n :
      ∀ (i : Fin d) (k : ℕ),
        (arvesonSymbolHom d)
          ⟨daShiftMulti (k • basisIndex i),
            daShiftMulti_mem_toeplitzCStarAlgebra (k • basisIndex i)⟩ =
          sphereMonomial (k • basisIndex i) := by
    intro i k
    induction k with
    | zero =>
      have h0 :
          (⟨daShiftMulti ((0 : ℕ) • basisIndex i),
            daShiftMulti_mem_toeplitzCStarAlgebra ((0 : ℕ) • basisIndex i)⟩ :
              toeplitzCStarAlgebra d) = 1 := by
        apply Subtype.ext
        dsimp only
        rw [zero_smul, daShiftMulti_zero]
        rfl
      rw [h0, map_one, zero_smul, sphereMonomial_zero]
    | succ k ihk =>
      have hs :
          (⟨daShiftMulti ((k + 1) • basisIndex i),
            daShiftMulti_mem_toeplitzCStarAlgebra ((k + 1) • basisIndex i)⟩ :
              toeplitzCStarAlgebra d) =
            ⟨daShiftMulti (k • basisIndex i),
              daShiftMulti_mem_toeplitzCStarAlgebra (k • basisIndex i)⟩ *
            ⟨daShift i, daShift_mem_toeplitzCStarAlgebra i⟩ := by
        apply Subtype.ext
        dsimp only
        rw [succ_nsmul, daShiftMulti_add, daShiftMulti_basisIndex]
        rfl
      rw [hs, map_mul, ihk, arvesonSymbolHom_daShift, succ_nsmul, sphereMonomial_add,
        sphereMonomial_basisIndex]
  have hgen :
      ∀ m : Fin d →₀ ℕ,
        continuousSymbol (daShiftMulti (Finsupp.equivFunOnFinite m))
            (daShiftMulti_mem_toeplitzCStarAlgebra _) =
          sphereMonomial (Finsupp.equivFunOnFinite m) := by
    intro m
    induction m using Finsupp.induction with
    | zero =>
      unfold continuousSymbol
      have hz : (Finsupp.equivFunOnFinite (0 : Fin d →₀ ℕ) : MultiIndex d) = 0 := rfl
      have h1 :
          (⟨daShiftMulti (Finsupp.equivFunOnFinite (0 : Fin d →₀ ℕ)),
            daShiftMulti_mem_toeplitzCStarAlgebra _⟩ : toeplitzCStarAlgebra d) = 1 := by
        apply Subtype.ext
        dsimp only
        rw [hz, daShiftMulti_zero]
        rfl
      rw [h1, map_one, hz, sphereMonomial_zero]
    | single_add i n m _ _ ih =>
      have hsplit :
          (Finsupp.equivFunOnFinite (Finsupp.single i n + m) : MultiIndex d) =
            n • basisIndex i + Finsupp.equivFunOnFinite m := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [Finsupp.equivFunOnFinite_apply, basisIndex_self]
        · have hsing : (Finsupp.single i n : Fin d →₀ ℕ) j = 0 :=
            Finsupp.single_apply.trans (ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hj))
          simp [Finsupp.equivFunOnFinite_apply, basisIndex_of_ne hj, hsing]
      unfold continuousSymbol at ih ⊢
      have hmul :
          (⟨daShiftMulti (Finsupp.equivFunOnFinite (Finsupp.single i n + m)),
            daShiftMulti_mem_toeplitzCStarAlgebra _⟩ : toeplitzCStarAlgebra d) =
            ⟨daShiftMulti (n • basisIndex i),
              daShiftMulti_mem_toeplitzCStarAlgebra (n • basisIndex i)⟩ *
            ⟨daShiftMulti (Finsupp.equivFunOnFinite m),
              daShiftMulti_mem_toeplitzCStarAlgebra _⟩ := by
        apply Subtype.ext
        dsimp only
        rw [hsplit, daShiftMulti_add]
        rfl
      rw [hmul, map_mul, hpow_n i n, ih, hsplit, sphereMonomial_add]
  simpa using hgen (Finsupp.equivFunOnFinite.symm α)

/-- Compact operators in $\mathcal{T}_d$ have continuous symbol $0$. -/
@[simp]
theorem continuousSymbol_of_mem_compactTwoSidedIdeal {d : ℕ} [NeZero d]
    {K : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d}
    (hK : K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d)) :
    continuousSymbol K (compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d hK) = 0 :=
  (ker_arvesonSymbolHom d ⟨K, compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d hK⟩).mpr hK

/-- If $T \in \mathcal{T}_d$ is a positive Toeplitz-like operator ($T \ge 0$), then its
continuous symbol $\pi(T)$ is pointwise real and non-negative on $\partial\mathbb{B}_d$. -/
theorem continuousSymbol_nonneg_of_isPositive {d : ℕ} [NeZero d]
    {T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d}
    (hT : IsPositiveToeplitzLike T) (z : ComplexBallBoundary d) :
    0 ≤ (continuousSymbol T ((isPositiveToeplitzLike_iff T).mp hT).1 z).re ∧
      (continuousSymbol T ((isPositiveToeplitzLike_iff T).mp hT).1 z).im = 0 := by
  rcases (isPositiveToeplitzLike_iff T).mp hT with ⟨hT_mem, hT_pos⟩
  have hlim_T :
      Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) (T (radialStateVec z r)))
        (𝓝[<] 1) (𝓝 (continuousSymbol T hT_mem z)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, cm, αm, βm, Km, hKm, hdist⟩ :=
      dense_span_shiftStar_mul_shift_add_compact d T hT_mem (ε / 3) (by positivity)
    let P : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
      ∑ k : Fin m, cm k • (star (daShiftMulti (αm k)) * daShiftMulti (βm k))
    have hP_mem : P ∈ toeplitzCStarAlgebra d :=
      sum_mem fun k _ => SMulMemClass.smul_mem (cm k)
        (mul_mem (star_mem (daShiftMulti_mem_toeplitzCStarAlgebra (αm k)))
          (daShiftMulti_mem_toeplitzCStarAlgebra (βm k)))
    have hKm_mem : Km ∈ toeplitzCStarAlgebra d :=
      compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d hKm
    have hsym_PK :
        continuousSymbol (P + Km) (add_mem hP_mem hKm_mem) z =
          ∑ k : Fin m, cm k * (sphereConjMonomial (αm k) z * sphereMonomial (βm k) z) := by
      unfold continuousSymbol
      have hadd_el :
          (⟨P + Km, add_mem hP_mem hKm_mem⟩ : toeplitzCStarAlgebra d) =
            ⟨P, hP_mem⟩ + ⟨Km, hKm_mem⟩ := rfl
      rw [hadd_el, map_add, ContinuousMap.add_apply,
        show arvesonSymbolHom d ⟨Km, hKm_mem⟩ =
          continuousSymbol Km (compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d hKm) from rfl,
        continuousSymbol_of_mem_compactTwoSidedIdeal hKm, ContinuousMap.zero_apply, add_zero]
      have hP_eq :
          (⟨P, hP_mem⟩ : toeplitzCStarAlgebra d) =
            ∑ k : Fin m, cm k •
              (star ⟨daShiftMulti (αm k), daShiftMulti_mem_toeplitzCStarAlgebra (αm k)⟩ *
                ⟨daShiftMulti (βm k), daShiftMulti_mem_toeplitzCStarAlgebra (βm k)⟩) := by
        ext; simp [P]
      rw [hP_eq, map_sum, ContinuousMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_mul, map_star,
        ContinuousMap.smul_apply, ContinuousMap.mul_apply,
        ContinuousMap.star_apply, smul_eq_mul,
        show arvesonSymbolHom d ⟨daShiftMulti (αm k), _⟩ =
          continuousSymbol (daShiftMulti (αm k)) _ from rfl,
        show arvesonSymbolHom d ⟨daShiftMulti (βm k), _⟩ =
          continuousSymbol (daShiftMulti (βm k)) _ from rfl,
        continuousSymbol_daShiftMulti, continuousSymbol_daShiftMulti, sphereConjMonomial_apply,
        Complex.star_def]
    have hsym_diff :
        ‖continuousSymbol T hT_mem z - continuousSymbol (P + Km) (add_mem hP_mem hKm_mem) z‖ <
          ε / 3 := by
      unfold continuousSymbol
      rw [← ContinuousMap.sub_apply, ← map_sub]
      calc
        ‖(arvesonSymbolHom d (⟨T, hT_mem⟩ - ⟨P + Km, add_mem hP_mem hKm_mem⟩)) z‖
          ≤ ‖arvesonSymbolHom d (⟨T, hT_mem⟩ - ⟨P + Km, add_mem hP_mem hKm_mem⟩)‖ :=
            ContinuousMap.norm_coe_le_norm _ z
        _ ≤ ‖(⟨T, hT_mem⟩ - ⟨P + Km, add_mem hP_mem hKm_mem⟩ : toeplitzCStarAlgebra d)‖ :=
            norm_arvesonSymbolHom_le d _
        _ = ‖T - (P + Km)‖ := rfl
        _ < ε / 3 := hdist
    have hPK_lim :
        Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) ((P + Km) (radialStateVec z r)))
          (𝓝[<] 1) (𝓝 (continuousSymbol (P + Km) (add_mem hP_mem hKm_mem) z)) := by
      rw [hsym_PK]
      have hP_lim :
          Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) (P (radialStateVec z r)))
            (𝓝[<] 1)
            (𝓝 (∑ k : Fin m, cm k * (sphereConjMonomial (αm k) z * sphereMonomial (βm k) z))) := by
        have hsum_fn :
            (fun r : ℝ => inner ℂ (radialStateVec z r) (P (radialStateVec z r))) =
              fun r : ℝ => ∑ k : Fin m, cm k *
                inner ℂ (radialStateVec z r)
                  ((star (daShiftMulti (αm k)) * daShiftMulti (βm k)) (radialStateVec z r)) := by
          ext r
          simp only [P, sum_apply, smul_apply, inner_sum, inner_smul_right]
        rw [hsum_fn]
        have hterm :
            ∀ k : Fin m,
              Tendsto
                (fun r : ℝ => cm k *
                  inner ℂ (radialStateVec z r)
                    ((star (daShiftMulti (αm k)) * daShiftMulti (βm k)) (radialStateVec z r)))
                (𝓝[<] 1)
                (𝓝 (cm k * (sphereConjMonomial (αm k) z * sphereMonomial (βm k) z))) := by
          intro k
          let K_comm : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
            star (daShiftMulti (αm k)) * daShiftMulti (βm k) -
              daShiftMulti (βm k) * star (daShiftMulti (αm k))
          have hK_comm :
              K_comm ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
            rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff,
              ← ContinuousLinearMap.calkinMk_eq_zero_iff, map_sub,
              ← ContinuousLinearMap.calkinStarAlgHom_apply,
              ← ContinuousLinearMap.calkinStarAlgHom_apply,
              map_mul, map_mul]
            simp only [map_star, sub_eq_zero]
            exact congr_arg Subtype.val (calkinToeplitzSubalgebra_mul_comm d
              ⟨_, (mem_calkinToeplitzSubalgebra_iff _).mpr (subset_closure (star_mem
                (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra (αm k))))⟩
              ⟨_, (mem_calkinToeplitzSubalgebra_iff _).mpr (subset_closure
                (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra (βm k)))⟩)
          have hsplit_fn :
              ∀ r : ℝ, inner ℂ (radialStateVec z r)
                ((star (daShiftMulti (αm k)) * daShiftMulti (βm k)) (radialStateVec z r)) =
                  inner ℂ (radialStateVec z r)
                    ((daShiftMulti (βm k) * star (daShiftMulti (αm k))) (radialStateVec z r)) +
                  inner ℂ (radialStateVec z r) (K_comm (radialStateVec z r)) := by
            intro r
            have hop : (star (daShiftMulti (αm k)) * daShiftMulti (βm k)) (radialStateVec z r) =
                (daShiftMulti (βm k) * star (daShiftMulti (αm k))) (radialStateVec z r) +
                  K_comm (radialStateVec z r) := by dsimp only [K_comm]; simp [sub_apply]
            rw [hop, inner_add_right]
          have hcomm_lim :
              Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) (K_comm (radialStateVec z r)))
                (𝓝[<] 1) (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero_norm' ?_ (tendsto_norm_compact_apply_radialStateVec z hK_comm)
            filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
            rw [norm_norm]
            calc
              ‖inner ℂ (radialStateVec z r) (K_comm (radialStateVec z r))‖
                ≤ ‖radialStateVec z r‖ * ‖K_comm (radialStateVec z r)‖ := norm_inner_le_norm _ _
              _ = ‖K_comm (radialStateVec z r)‖ := by
                  rw [norm_radialStateVec z hr.1.le hr.2, one_mul]
          simp_rw [hsplit_fn]
          rw [mul_comm (sphereConjMonomial (αm k) z),
            ← add_zero (sphereMonomial (βm k) z * sphereConjMonomial (αm k) z)]
          exact ((tendsto_inner_daShiftMulti_mul_star_radialStateVec z (βm k) (αm k)).add
            hcomm_lim).const_mul (cm k)
        classical
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hterm a).add ih
      have hKm_lim :
          Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) (Km (radialStateVec z r)))
            (𝓝[<] 1) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ (tendsto_norm_compact_apply_radialStateVec z hKm)
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
        rw [norm_norm]
        calc
          ‖inner ℂ (radialStateVec z r) (Km (radialStateVec z r))‖
            ≤ ‖radialStateVec z r‖ * ‖Km (radialStateVec z r)‖ := norm_inner_le_norm _ _
          _ = ‖Km (radialStateVec z r)‖ := by
              rw [norm_radialStateVec z hr.1.le hr.2, one_mul]
      have hadd_fn :
          (fun r : ℝ => inner ℂ (radialStateVec z r) ((P + Km) (radialStateVec z r))) =
            fun r : ℝ =>
              inner ℂ (radialStateVec z r) (P (radialStateVec z r)) +
                inner ℂ (radialStateVec z r) (Km (radialStateVec z r)) := by
        ext r; rw [add_apply, inner_add_right]
      rw [hadd_fn, ← add_zero (∑ k : Fin m, _)]
      exact hP_lim.add hKm_lim
    rw [Metric.tendsto_nhds] at hPK_lim
    filter_upwards [hPK_lim (ε / 3) (by positivity),
      Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr_PK hr_Ioo
    rw [dist_eq_norm] at hr_PK ⊢
    have hdiff_r :
        ‖inner ℂ (radialStateVec z r) (T (radialStateVec z r)) -
            inner ℂ (radialStateVec z r) ((P + Km) (radialStateVec z r))‖ < ε / 3 := by
      rw [← inner_sub_right]
      calc
        ‖inner ℂ (radialStateVec z r) ((T - (P + Km)) (radialStateVec z r))‖
          ≤ ‖radialStateVec z r‖ * ‖(T - (P + Km)) (radialStateVec z r)‖ :=
            norm_inner_le_norm _ _
        _ = ‖(T - (P + Km)) (radialStateVec z r)‖ := by
            rw [norm_radialStateVec z hr_Ioo.1.le hr_Ioo.2, one_mul]
        _ ≤ ‖T - (P + Km)‖ * ‖radialStateVec z r‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖T - (P + Km)‖ := by rw [norm_radialStateVec z hr_Ioo.1.le hr_Ioo.2, mul_one]
        _ < ε / 3 := hdist
    let a₁ : ℂ := inner ℂ (radialStateVec z r) (T (radialStateVec z r)) -
      inner ℂ (radialStateVec z r) ((P + Km) (radialStateVec z r))
    let a₂ : ℂ := inner ℂ (radialStateVec z r) ((P + Km) (radialStateVec z r)) -
      continuousSymbol (P + Km) (add_mem hP_mem hKm_mem) z
    let a₃ : ℂ := continuousSymbol (P + Km) (add_mem hP_mem hKm_mem) z -
      continuousSymbol T hT_mem z
    calc
      ‖inner ℂ (radialStateVec z r) (T (radialStateVec z r)) - continuousSymbol T hT_mem z‖
        = ‖(a₁ + a₂) + a₃‖ := by dsimp only [a₁, a₂, a₃]; abel_nf
      _ ≤ ‖a₁ + a₂‖ + ‖a₃‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have ha₃ : ‖a₃‖ < ε / 3 := by dsimp only [a₃]; rw [norm_sub_rev]; exact hsym_diff
          linarith [norm_add_le a₁ a₂, hdiff_r, hr_PK]
      _ = ε := by ring
  have hre : 0 ≤ (continuousSymbol T hT_mem z).re := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim_T) ?_
    filter_upwards with r
    exact (Complex.le_def.mp (hT_pos.inner_nonneg_right (radialStateVec z r))).1
  have him : (continuousSymbol T hT_mem z).im = 0 := by
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim_T) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with r
    change 0 = (⟪radialStateVec z r, T (radialStateVec z r)⟫_ℂ).im
    exact (Complex.le_def.mp (hT_pos.inner_nonneg_right (radialStateVec z r))).2
  exact ⟨hre, him⟩

end Papers.arxiv_2508_00708
